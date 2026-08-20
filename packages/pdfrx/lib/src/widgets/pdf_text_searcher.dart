import 'dart:async';
import 'dart:collection';
import 'dart:ui' as ui;

import 'package:flutter/material.dart';
import 'package:pdfrx_engine/pdfrx_engine.dart';

import '../pdfrx_flutter.dart';
import 'pdf_viewer.dart';
import 'pdf_viewer_params.dart' show PdfViewerParams;

/// Lightweight text search match record.
///
/// Unlike [PdfPageTextRange], this holds only the page number and the
/// character offset range — no [PdfPageText] reference. A page's full
/// structured text (character bounding boxes) can be tens to hundreds of KB;
/// pinning it via every match on that page prevents GC of the whole page
/// text for as long as the match list is alive. For a large document with a
/// common search term, that can mean gigabytes retained. Bounds/highlighting
/// are computed lazily from [PdfTextSearcher] only when actually needed (see
/// [PdfTextSearcher.pageTextMatchPaintCallback], [PdfTextSearcher.goToMatch]).
class PdfTextSearchMatch {
  /// Creates a new instance of [PdfTextSearchMatch].
  const PdfTextSearchMatch({required this.pageNumber, required this.start, required this.end});

  /// Page number the match belongs to. The first page is 1.
  final int pageNumber;

  /// Match start index in the page's full text ([PdfPageText.fullText]).
  final int start;

  /// Match end index in the page's full text ([PdfPageText.fullText]).
  final int end;

  @override
  bool operator ==(Object other) {
    if (identical(this, other)) return true;
    return other is PdfTextSearchMatch && other.pageNumber == pageNumber && other.start == start && other.end == end;
  }

  @override
  int get hashCode => Object.hash(pageNumber, start, end);
}

/// Helper class to interactively search text in a PDF document.
///
/// To be notified when the search status change, use [addListener].
class PdfTextSearcher extends Listenable {
  /// Creates a new instance of [PdfTextSearcher].
  ///
  /// By default, the search scans the document already held by [controller]
  /// (the viewer's document). For very large documents, pass
  /// [openSearchDocument] to scan a *separate* document instance instead —
  /// this lets the scan periodically close and reopen its own handle
  /// ([searchDocumentProbeIntervalPages]/[searchDocumentMemoryThresholdBytes]/
  /// [searchDocumentFixedRecycleIntervalPages]) to flush PDFium's
  /// document-level native cache (parsed-page artifacts accumulate on the
  /// document handle and are only released by closing it — there's no
  /// per-page release for this cache), independent of the viewer's document
  /// lifecycle. Highlighting/navigation ([goToMatch]) always use the
  /// viewer's document via [loadText], which is unaffected by the search
  /// document's lifecycle since matches are page-number/offset-only records.
  PdfTextSearcher(
    this._controller, {
    Future<PdfDocument> Function()? openSearchDocument,
    Future<int> Function()? searchAvailableMemory,
    int searchDocumentProbeIntervalPages = 32,
    int searchDocumentMemoryThresholdBytes = 300 * 1024 * 1024,
    int searchDocumentFixedRecycleIntervalPages = 500,
    int searchMemoryFloorBytes = 300 * 1024 * 1024,
  }) : _openSearchDocument = openSearchDocument,
       _searchAvailableMemory = searchAvailableMemory,
       _searchDocumentProbeIntervalPages = searchDocumentProbeIntervalPages,
       _searchDocumentMemoryThresholdBytes = searchDocumentMemoryThresholdBytes,
       _searchDocumentFixedRecycleIntervalPages = searchDocumentFixedRecycleIntervalPages,
       _searchMemoryFloorBytes = searchMemoryFloorBytes {
    _registerForDocumentChanges();
  }

  final PdfViewerController _controller;

  /// Optional supplier of a search-only [PdfDocument] instance. See
  /// constructor doc. When null, the scan uses [controller]'s document
  /// (original behavior).
  final Future<PdfDocument> Function()? _openSearchDocument;

  /// Optional available-memory probe (bytes) used to decide when to recycle
  /// the search document. When null, recycling falls back to a fixed page
  /// count ([_searchDocumentFixedRecycleIntervalPages]).
  final Future<int> Function()? _searchAvailableMemory;

  /// How often (in pages) to consult [_searchAvailableMemory] while scanning.
  final int _searchDocumentProbeIntervalPages;

  /// Memory consumed (bytes, relative to the baseline captured right after
  /// opening/reopening the search document) that triggers a recycle.
  final int _searchDocumentMemoryThresholdBytes;

  /// Page count between forced recycles when [_searchAvailableMemory] is not
  /// provided.
  final int _searchDocumentFixedRecycleIntervalPages;

  /// Minimum available memory (bytes) below which a recycle is forced
  /// regardless of [_searchDocumentMemoryThresholdBytes] consumption, and
  /// below which — if a probe reading right after a fresh reopen is *still*
  /// under this floor — the search stops gracefully rather than running
  /// until an actual OS memory-exhaustion kill (see [stoppedByMemoryLimit]).
  /// Only meaningful when [_searchAvailableMemory] is provided.
  final int _searchMemoryFloorBytes;

  /// The [PdfViewerController] to use.
  PdfViewerController? get controller => _controller.isReady ? _controller : null;

  Timer? _searchTextTimer; // timer to start search
  int _searchSession = 0; // current search session
  List<PdfTextSearchMatch> _matches = const [];
  List<int> _matchesPageStartIndices = const [];
  _SearchCondition? _lastSearchCondition;
  int? _currentIndex;
  PdfTextSearchMatch? _currentMatch;
  int? _searchingPageNumber;
  int? _totalPageCount;
  bool _isSearching = false;

  /// Number of search-document recycles ([_searchWithOwnDocument]'s
  /// close+reopen) so far this search. See [recycleCount].
  int _recycleCount = 0;

  /// Bytes recovered by the most recent recycle. See [lastRecycleFreedBytes].
  int? _lastRecycleFreedBytes;

  /// Whether the current search stopped early on a memory floor breach. See
  /// [stoppedByMemoryLimit].
  bool _stoppedByMemoryLimit = false;

  /// Small LRU cache for highlight/navigation only — the search scan itself
  /// never populates this (see [_scanPageIntoMatches]); only [loadText] does,
  /// on demand for the visible page(s) being painted or navigated to.
  /// Reinsertion-on-hit (remove + put) keeps [LinkedHashMap]'s iteration
  /// order as recency order, so [_evictCachedTextIfNeeded] can evict the
  /// least-recently-used entry via `.keys.first`.
  final _cachedText = <int, PdfPageText>{};
  static const int _cachedTextMaxPages = 24;

  /// Pages with an in-flight [loadText] scheduled from
  /// [pageTextMatchPaintCallback], to avoid scheduling duplicate loads for
  /// the same page while one is already pending.
  final Set<int> _highlightLoadInFlight = <int>{};

  /// Search-only document instances currently open (when [_openSearchDocument]
  /// is used), tracked so [dispose] can close any left open by an in-flight
  /// scan.
  ///
  /// This is a *registry*, not a shared handle: each [_searchWithOwnDocument]
  /// call owns its document exclusively via its own local `searchDoc`
  /// variable — this set only ever gains an entry when that local variable
  /// is (re)assigned to a freshly opened document, and only ever loses that
  /// entry via [_closeSearchDocument]. Two concurrent search sessions (e.g.
  /// the user retyping while a large scan is still running) therefore never
  /// read or write each other's document through this set — each touches
  /// only the [PdfDocument] its own local variable refers to. (This used to
  /// be a single shared `PdfDocument?` field that any session's scan loop
  /// could overwrite/close out from under another session's in-flight
  /// recycle — see the task's defect record for the resulting cross-session
  /// close/leak.)
  ///
  /// [_closeSearchDocument] removes an entry *before* disposing it and
  /// disposes only if the removal actually took an entry out (`Set.remove`
  /// returns false if it's already gone) — so it's safe to call from both a
  /// scan's own cleanup (`finally`/recycle) and [dispose]'s wholesale drain
  /// without ever double-disposing the same instance, no matter which one
  /// gets there first.
  final Set<PdfDocument> _openSearchDocuments = <PdfDocument>{};

  StreamSubscription<PdfDocumentEvent>? _documentEventSubscription;

  DateTime? _lastNotifyTime;
  static const Duration _notifyThrottleDuration = Duration(milliseconds: 150);

  /// The current match index in [matches] if available.
  int? get currentIndex => _currentIndex;

  /// Get the current matches.
  List<PdfTextSearchMatch> get matches => UnmodifiableListView(_matches);

  /// Whether there are any matches or not (so far).
  bool get hasMatches => _currentIndex != null && matches.isNotEmpty;

  /// Whether the search task is currently running or not
  bool get isSearching => _isSearching;

  /// The page currently being searched.
  int? get searchingPageNumber => _searchingPageNumber;

  int? get totalPageCount => _totalPageCount;

  double? get searchProgress {
    if (_totalPageCount == null || _searchingPageNumber == null) return null;
    return _searchingPageNumber! / _totalPageCount!;
  }

  Pattern? get pattern => _lastSearchCondition?.pattern;

  int get searchSession => _searchSession;

  /// Number of times the search document has been recycled (closed and
  /// reopened, [_searchWithOwnDocument]) during the current search. Resets
  /// to 0 when a new search starts (see [startTextSearch]). Only meaningful
  /// when a search document opener was provided — [_searchWithControllerDocument]
  /// (no opener) never recycles.
  int get recycleCount => _recycleCount;

  /// Bytes of available memory recovered by the most recent recycle
  /// (the probe reading right after reopening minus the probe reading right
  /// before closing), or null if unavailable — no recycle has happened yet
  /// this search, or the last one happened without a memory probe provided
  /// (fixed-interval recycling has no probe reading to diff).
  int? get lastRecycleFreedBytes => _lastRecycleFreedBytes;

  /// Whether the current search stopped early because available memory
  /// stayed below the configured floor even right after a fresh recycle —
  /// i.e. recycling could no longer free enough headroom to keep scanning
  /// safely, so the search stopped gracefully instead of running until an
  /// actual OS memory-exhaustion kill. Resets to false when a new search
  /// starts or on [resetTextSearch]. When true, [searchingPageNumber] holds
  /// the last page reached (intentionally not cleared), and [matches] holds
  /// whatever was found up to that point.
  bool get stoppedByMemoryLimit => _stoppedByMemoryLimit;

  final List<VoidCallback> _listeners = [];

  void notifyListeners() {
    controller?.invalidate();
    for (final listener in _listeners) {
      listener();
    }
  }

  /// Throttled [notifyListeners] for the per-page scan loop — full-document
  /// scans over tens of thousands of pages would otherwise call
  /// [notifyListeners] (and thus trigger a repaint) once per page. [force]
  /// bypasses the throttle for search completion and first-match-found, so
  /// [goToFirstMatch] behavior and the final "done" state are never delayed.
  void _notifyThrottled({bool force = false}) {
    if (!force) {
      final last = _lastNotifyTime;
      if (last != null && DateTime.now().difference(last) < _notifyThrottleDuration) {
        return;
      }
    }
    _lastNotifyTime = DateTime.now();
    notifyListeners();
  }

  /// Start a new search.
  ///
  /// [pattern] is the text to search for. It can be a [String] or a [RegExp].
  /// If [caseInsensitive] is true, the search will be case insensitive.
  /// If [goToFirstMatch] is true, the viewer will automatically go to the first match.
  /// If [searchImmediately] is true, the search will start immediately,
  /// otherwise it will wait for a short delay not to make the process too heavy.
  void startTextSearch(
    Pattern pattern, {
    bool caseInsensitive = true,
    bool goToFirstMatch = true,
    bool searchImmediately = false,
  }) {
    // Checked *before* touching the session/timer (moved 2026-08-20, Phase 3
    // real-device fix — `.claude/exec/todo.md` task `manual-search-crash`):
    // this used to live inside `search()` below, by which point
    // `_cancelTextSearch()` had already bumped `_searchSession` — every scan
    // checkpoint treats that as "stop", so resubmitting the *same* pattern
    // while it was still scanning (the app always calls this with
    // `searchImmediately: true`) killed the running scan and then bailed out
    // here without restarting it, permanently stalling `isSearching`.
    // Returning immediately without cancelling leaves an in-flight scan for
    // this exact pattern running untouched. A `resetTextSearch()` in between
    // still restarts fine — it clears `_lastSearchCondition` to null, so the
    // next call for the same text is no longer "identical" to it.
    if (_isIdenticalPattern(_lastSearchCondition?.pattern, pattern)) return;
    _cancelTextSearch();
    final searchSession = ++_searchSession;

    void search() {
      _lastSearchCondition = _SearchCondition(
        pattern: pattern,
        caseInsensitive: caseInsensitive,
        goToFirstMatch: goToFirstMatch,
      );
      if (pattern.isEmpty) {
        _resetTextSearch();
        return;
      }
      _startTextSearchInternal(_lastSearchCondition!, searchSession);
    }

    if (searchImmediately) {
      search();
    } else {
      _searchTextTimer = Timer(const Duration(milliseconds: 500), search);
    }
  }

  /// Reset the current search.
  void resetTextSearch() => _resetTextSearch();

  /// Almost identical to [resetTextSearch], but does not notify listeners.
  void dispose() {
    _documentEventSubscription?.cancel();
    _listeners.clear();
    _cachedText.clear();
    _highlightLoadInFlight.clear();
    // Best-effort close of any search-only documents left open by in-flight
    // scans. Drain the registry synchronously first (no `await` between
    // `toList()` and `clear()`) so this claims every entry currently in it
    // before any scan's own cleanup can race for the same entries — a scan
    // whose document was claimed here finds it already gone from the set
    // when it later calls [_closeSearchDocument] and skips disposing it
    // again (see that method's doc). Conversely, a scan that closes its own
    // document first (via `finally`/recycle) removes it before this runs, so
    // this loop never sees it either way — no double-dispose regardless of
    // ordering.
    final docsToClose = _openSearchDocuments.toList();
    _openSearchDocuments.clear();
    for (final doc in docsToClose) {
      unawaited(doc.dispose());
    }
    _resetTextSearch(notify: false);
  }

  /// Removes [doc] from [_openSearchDocuments] and disposes it — but only if
  /// this call is the one that actually removes it (`Set.remove` returns
  /// false if [doc] is already gone, e.g. because [dispose] claimed it
  /// first). See [_openSearchDocuments] doc for why this makes concurrent
  /// close attempts (a scan's own cleanup vs. [dispose]'s drain) safe.
  Future<void> _closeSearchDocument(PdfDocument doc) async {
    if (!_openSearchDocuments.remove(doc)) return;
    await doc.dispose();
  }

  Future<int?> _safeProbeMemory() async {
    final probe = _searchAvailableMemory;
    if (probe == null) return null;
    try {
      return await probe();
    } catch (_) {
      // A failed probe is treated as "unknown" for this check — the next
      // check (after another [_searchDocumentProbeIntervalPages]) tries
      // again. It does not fall back to the fixed-interval policy, since a
      // probe being provided means the caller wants memory-based recycling.
      return null;
    }
  }

  void _resetTextSearch({bool notify = true, bool clearSearchCondition = true}) {
    _cancelTextSearch();
    _matches = const [];
    _matchesPageStartIndices = const [];
    _searchingPageNumber = null;
    _currentIndex = null;
    _currentMatch = null;
    _isSearching = false;
    _stoppedByMemoryLimit = false;
    if (clearSearchCondition) {
      _lastSearchCondition = null;
    }
    if (notify) {
      notifyListeners();
    }
  }

  void _cancelTextSearch() {
    _searchTextTimer?.cancel();
    ++_searchSession;
  }

  Future<void> _startTextSearchInternal(_SearchCondition condition, int searchSession) async {
    // A "new search starting" — reset the per-search instrumentation/flags
    // (see [recycleCount], [lastRecycleFreedBytes], [stoppedByMemoryLimit]
    // doc). `_stoppedByMemoryLimit` is also reset by [_resetTextSearch] (for
    // `resetTextSearch()`/empty-pattern calls); the recycle counters are not,
    // since they're only meaningful in the context of a specific scan run
    // and get reset here again the next time one actually starts.
    _recycleCount = 0;
    _lastRecycleFreedBytes = null;
    _stoppedByMemoryLimit = false;
    if (_openSearchDocument != null) {
      await _searchWithOwnDocument(condition, searchSession);
    } else {
      await _searchWithControllerDocument(condition, searchSession);
    }
  }

  /// Scans [controller]'s document (original behavior, used when
  /// [_openSearchDocument] is not provided).
  Future<void> _searchWithControllerDocument(_SearchCondition condition, int searchSession) async {
    await controller?.useDocument((document) async {
      final textMatches = <PdfTextSearchMatch>[];
      final textMatchesPageStartIndex = <int>[];
      _matches = textMatches;
      _matchesPageStartIndices = textMatchesPageStartIndex;
      var first = true;
      _isSearching = true;
      // Notify immediately — otherwise the first notify is after the first
      // page finishes scanning (via [_handlePageScanResult] below), so a
      // slow-to-open/slow-first-page document leaves the UI (spinner/status
      // banner) showing stale pre-search state for that whole stretch.
      _notifyThrottled(force: true);
      _totalPageCount = document.pages.length;
      for (final page in document.pages) {
        _searchingPageNumber = page.pageNumber;
        if (searchSession != _searchSession) return;
        final ok = await _scanPageIntoMatches(
          page: page,
          condition: condition,
          searchSession: searchSession,
          matches: textMatches,
          pageStartIndices: textMatchesPageStartIndex,
        );
        if (!ok) return;
        _isSearching = page.pageNumber < document.pages.length;
        first = _handlePageScanResult(matches: textMatches, first: first, condition: condition);
      }
    });
  }

  /// Scans a dedicated document opened via [_openSearchDocument], recycling
  /// (closing and reopening) it periodically to flush PDFium's document-level
  /// native cache. See constructor doc.
  Future<void> _searchWithOwnDocument(_SearchCondition condition, int searchSession) async {
    final textMatches = <PdfTextSearchMatch>[];
    final textMatchesPageStartIndex = <int>[];
    _matches = textMatches;
    _matchesPageStartIndices = textMatchesPageStartIndex;
    var first = true;
    _isSearching = true;
    // Notify immediately — see the same call in [_searchWithControllerDocument]
    // for why. Doubly relevant here since opening the search document itself
    // (below) is an `await` that can take a moment.
    _notifyThrottled(force: true);

    final bool hasProbe = _searchAvailableMemory != null;
    final int recycleCheckIntervalPages = hasProbe
        ? _searchDocumentProbeIntervalPages
        : _searchDocumentFixedRecycleIntervalPages;

    // The very first open runs before the try/finally below (nothing has
    // been opened yet, so there's nothing for `finally` to close) — a
    // failure here ends the search gracefully via [_endSearchAfterOpenFailure]
    // instead of throwing out of this unawaited async function (see
    // [_tryOpenSearchDocument] doc).
    final initialDoc = await _tryOpenSearchDocument('open');
    if (initialDoc == null) {
      _endSearchAfterOpenFailure();
      return;
    }
    // `searchDoc` is this call's *own* local handle — see [_openSearchDocuments]
    // doc for why registering/deregistering it there (rather than storing it
    // in a shared field) keeps two concurrent search sessions from ever
    // touching each other's document.
    var searchDoc = initialDoc;
    _openSearchDocuments.add(searchDoc);
    try {
      if (searchSession != _searchSession) return;
      _totalPageCount = searchDoc.pages.length;
      int? baselineMemory = hasProbe ? await _safeProbeMemory() : null;
      var pagesSinceCheck = 0;

      for (var pageNumber = 1; pageNumber <= _totalPageCount!; pageNumber++) {
        if (searchSession != _searchSession) return;
        _searchingPageNumber = pageNumber;

        pagesSinceCheck++;
        if (pagesSinceCheck >= recycleCheckIntervalPages) {
          pagesSinceCheck = 0;
          // Without a probe, the elapsed fixed interval itself is the
          // recycle condition. With a probe: either actual memory
          // consumption (relative to the baseline taken right after the
          // last open) reaching the threshold, OR the probe reading having
          // dropped below the floor outright — the floor check ignores the
          // consumption threshold entirely, since once available memory is
          // already below the floor there's no point waiting for a full
          // threshold's worth of *additional* consumption before recycling.
          var shouldRecycle = !hasProbe;
          int? preRecycleMemory;
          if (hasProbe) {
            preRecycleMemory = await _safeProbeMemory();
            final belowFloor = preRecycleMemory != null && preRecycleMemory < _searchMemoryFloorBytes;
            shouldRecycle =
                belowFloor ||
                (preRecycleMemory != null &&
                    baselineMemory != null &&
                    (baselineMemory - preRecycleMemory) >= _searchDocumentMemoryThresholdBytes);
          }
          if (shouldRecycle) {
            await _closeSearchDocument(searchDoc);
            if (searchSession != _searchSession) return;
            // Same failure policy as the initial open (`context: 'reopen'`
            // only changes the debug-only diagnostic): a failed recycle ends
            // the search gracefully rather than throwing mid-loop.
            // `searchDoc` was already removed from [_openSearchDocuments] by
            // the close above, so `finally`'s cleanup below is a no-op for it
            // in this case (there's nothing left registered under this call's
            // ownership until/unless a reopen below succeeds).
            final reopenedDoc = await _tryOpenSearchDocument('reopen');
            if (reopenedDoc == null) {
              _endSearchAfterOpenFailure();
              return;
            }
            searchDoc = reopenedDoc;
            _openSearchDocuments.add(searchDoc);
            if (searchSession != _searchSession) return;
            baselineMemory = hasProbe ? await _safeProbeMemory() : null;
            _recycleCount++;
            _lastRecycleFreedBytes = (preRecycleMemory != null && baselineMemory != null)
                ? baselineMemory - preRecycleMemory
                : null;
            // A large-enough document can be "recycle resistant": some
            // portion of it consumes memory fast enough (or via a sink
            // recycling doesn't reclaim — real-device Phase 3 measurement)
            // that closing+reopening the search document no longer restores
            // headroom above the floor. If a fresh reopen is *still* below
            // the floor, there's no more runway to make progress — stop
            // gracefully now instead of scanning on to an actual OS
            // memory-exhaustion kill.
            if (hasProbe && baselineMemory != null && baselineMemory < _searchMemoryFloorBytes) {
              await _stopSearchByMemoryLimit(searchDoc);
              return;
            }
          }
        }

        // Both fall-through paths above end in an `await` (the periodic
        // probe, whether or not it ends up triggering a recycle) with no
        // session check right after — re-check here, immediately before the
        // first thing that actually touches `searchDoc` this iteration, so a
        // session that went stale during that probe can't read from (or, via
        // [_scanPageIntoMatches], make a native call into) a `searchDoc` this
        // call may no longer own for much longer.
        if (searchSession != _searchSession) return;
        final ok = await _scanPageIntoMatches(
          page: searchDoc.pages[pageNumber - 1],
          condition: condition,
          searchSession: searchSession,
          matches: textMatches,
          pageStartIndices: textMatchesPageStartIndex,
        );
        if (!ok) return;
        _isSearching = pageNumber < _totalPageCount!;
        first = _handlePageScanResult(matches: textMatches, first: first, condition: condition);
      }
    } finally {
      await _closeSearchDocument(searchDoc);
    }
  }

  /// Opens a search document via [_openSearchDocument], returning null
  /// instead of letting a failure propagate. [context] is `'open'` for the
  /// initial open or `'reopen'` for a mid-scan recycle, so a debug-only
  /// diagnostic (via `assert`, stripped in release builds — this file has no
  /// existing logging convention to match, so this follows the framework's
  /// usual debug-only-side-effect pattern) can tell them apart.
  ///
  /// `_startTextSearchInternal` runs unawaited from [startTextSearch], so an
  /// uncaught exception from opening the search document would otherwise
  /// surface as an unhandled async error instead of the search simply ending.
  Future<PdfDocument?> _tryOpenSearchDocument(String context) async {
    try {
      return await _openSearchDocument!();
    } catch (e, st) {
      assert(() {
        // ignore: avoid_print
        print('[PdfTextSearcher] failed to $context search document: $e\n$st');
        return true;
      }());
      return null;
    }
  }

  /// Bookkeeping shared by both [_tryOpenSearchDocument] failure sites in
  /// [_searchWithOwnDocument]: end the search as a graceful failure —
  /// matches collected so far (if any, from a failed recycle) are kept, but
  /// no more pages will be scanned.
  void _endSearchAfterOpenFailure() {
    _isSearching = false;
    _searchingPageNumber = null;
    _notifyThrottled(force: true);
  }

  /// Ends the search as a graceful "out of memory runway" stop, called from
  /// the recycle check in [_searchWithOwnDocument] when a probe reading is
  /// still below [_searchMemoryFloorBytes] immediately after a fresh
  /// reopen. Unlike [_endSearchAfterOpenFailure], [_searchingPageNumber] is
  /// intentionally left as-is (the page reached, not cleared) so the app can
  /// show "search stopped at page N of totalPageCount" — see
  /// [stoppedByMemoryLimit] doc. [doc] is this call's own search document;
  /// closing goes through [_closeSearchDocument] like every other close site
  /// in this class.
  Future<void> _stopSearchByMemoryLimit(PdfDocument doc) async {
    await _closeSearchDocument(doc);
    _stoppedByMemoryLimit = true;
    _isSearching = false;
    _notifyThrottled(force: true);
  }

  /// Scans one page, converting matches to lightweight [PdfTextSearchMatch]
  /// records and appending them — read-and-discard: the page's
  /// [PdfPageText] (and its `pageText` reference held by the raw
  /// [PdfPageTextRange] yielded by [PdfPageText.allMatches]) is never stored
  /// in [_cachedText] or anywhere else, so it can be GC'd as soon as this
  /// function returns (this is the fix for sink 2 — matches used to pin the
  /// whole page's structured text via [PdfPageTextRange.pageText]).
  ///
  /// Returns false if the search session changed mid-scan, signaling the
  /// caller to stop.
  Future<bool> _scanPageIntoMatches({
    required PdfPage page,
    required _SearchCondition condition,
    required int searchSession,
    required List<PdfTextSearchMatch> matches,
    required List<int> pageStartIndices,
  }) async {
    // No `isLoaded`/`ensureLoaded()` guard here (removed 2026-08-20, Phase 3
    // real-device fix — `.claude/exec/todo.md` task `manual-search-crash`):
    // `loadStructuredText()`'s underlying native call
    // (`_PdfPagePdfium.loadText()`, `pdfrx_pdfium.dart`) does
    // `FPDF_LoadPage(doc, pageNumber - 1)` directly against the document
    // handle and no longer requires `isLoaded` (see that file's comment) —
    // it returns real text/match offsets for a not-yet-progressively-loaded
    // page too. `ensureLoaded()` would `await` `PdfPage.waitForLoaded()`,
    // which only ever completes via a page-status event that
    // `PdfDocument.loadPagesProgressively` fires; nothing calls that for the
    // app's `useProgressiveLoading: true` search document, so keeping this
    // guard would have been a permanent-hang trap for every such page.
    if (searchSession != _searchSession) return false;
    final pageText = await page.loadStructuredText();
    if (searchSession != _searchSession) return false;
    pageStartIndices.add(matches.length);
    await for (final m in pageText.allMatches(condition.pattern, caseInsensitive: condition.caseInsensitive)) {
      if (searchSession != _searchSession) return false;
      matches.add(PdfTextSearchMatch(pageNumber: m.pageNumber, start: m.start, end: m.end));
    }
    return true;
  }

  /// Shared post-page bookkeeping for both scan paths: throttled notify,
  /// and the "jump to first match" behavior that [startTextSearch]'s
  /// [_SearchCondition.goToFirstMatch] promises. Returns the (possibly
  /// updated) `first` flag for the caller to carry into the next iteration.
  bool _handlePageScanResult({
    required List<PdfTextSearchMatch> matches,
    required bool first,
    required _SearchCondition condition,
  }) {
    final bool foundFirstMatchNow = matches.isNotEmpty && first;
    _notifyThrottled(force: !_isSearching || foundFirstMatchNow);
    if (foundFirstMatchNow) {
      if (condition.goToFirstMatch) {
        _currentIndex = 0;
        _currentMatch = null;
        goToMatchOfIndex(_currentIndex!);
      }
      return false;
    }
    return first;
  }

  void _registerForDocumentChanges() {
    _documentEventSubscription?.cancel();
    _documentEventSubscription = controller!.document.events.listen((event) {
      if (event is PdfDocumentPageStatusChangedEvent) {
        // With a search-only document (`_openSearchDocument` provided —
        // `manual-search-crash` Phase 2/3), this event is about the
        // *viewer's* document's progressive-load page state (dummy→loaded),
        // which is unrelated to how matches were produced: they come from
        // the search document's own native text extraction, independent of
        // the viewer document's load state. Restarting on it would discard
        // partial matches and `stoppedByMemoryLimit` (the graceful-stop
        // state from `_stopSearchByMemoryLimit`) for no reason tied to
        // search correctness — e.g. scrolling a large document after a
        // memory-limit stop would otherwise wipe out the "stopped at page
        // N" state (D-02). This event only matters for the legacy path
        // (below), where matches genuinely do come from the same document
        // whose page load state just changed.
        if (_openSearchDocument != null) return;
        final changedPages = event.changes.keys.toSet();
        final needRestart = _matches.any((m) => changedPages.contains(m.pageNumber));
        if (needRestart) {
          _restartSearch();
        }
      }
    });
  }

  void _restartSearch() {
    // Capture and clear `_lastSearchCondition` *before* resetting/restarting
    // (D-02 fix — upstream `_restartSearch` never did this): `_resetTextSearch`
    // below is called with `clearSearchCondition: false` so the pattern
    // survives the reset, but `startTextSearch` now checks
    // `_isIdenticalPattern(_lastSearchCondition?.pattern, pattern)` *before*
    // doing anything else — passing the same still-set `_lastSearchCondition`
    // back in always matched that check and returned immediately, so this
    // "restart" was silently a no-op ever since `_restartSearch` was
    // introduced. Nulling it first makes the following `startTextSearch`
    // call see a genuinely different (non-identical) condition and actually
    // rescan.
    final previousCondition = _lastSearchCondition;
    _lastSearchCondition = null;
    _resetTextSearch(clearSearchCondition: false);
    _cachedText.clear();
    if (previousCondition != null) {
      startTextSearch(
        previousCondition.pattern,
        caseInsensitive: previousCondition.caseInsensitive,
        goToFirstMatch: previousCondition.goToFirstMatch,
      );
    }
  }

  /// Just a helper function to load the text of a page.
  ///
  /// This is the *only* thing that populates [_cachedText] (a small LRU used
  /// for highlight painting and navigation) — the search scan itself never
  /// does (see [_scanPageIntoMatches]). Reinsertion-on-hit keeps the
  /// underlying [LinkedHashMap]'s iteration order as recency order.
  Future<PdfPageText?> loadText({required int pageNumber}) async {
    final cached = _cachedText.remove(pageNumber);
    if (cached != null) {
      _cachedText[pageNumber] = cached;
      return cached;
    }
    return await controller?.useDocument((document) async {
      final existing = _cachedText.remove(pageNumber);
      if (existing != null) {
        _cachedText[pageNumber] = existing;
        return existing;
      }
      final text = await document.pages[pageNumber - 1].loadStructuredText();
      _cachedText[pageNumber] = text;
      _evictCachedTextIfNeeded();
      return text;
    });
  }

  void _evictCachedTextIfNeeded() {
    while (_cachedText.length > _cachedTextMaxPages) {
      _cachedText.remove(_cachedText.keys.first);
    }
  }

  /// Go to the previous match.
  Future<int> goToPrevMatch() async {
    if (_currentIndex == null) {
      _currentIndex = _matches.length - 1;
      return await goToMatchOfIndex(_currentIndex!);
    }
    if (_currentIndex! > 0) {
      _currentIndex = _currentIndex! - 1;
      return await goToMatchOfIndex(_currentIndex!);
    }
    return -1;
  }

  /// Go to the next match.
  Future<int> goToNextMatch() async {
    if (_currentIndex == null) {
      _currentIndex = 0;
      return await goToMatchOfIndex(_currentIndex!);
    }
    if (_currentIndex! + 1 < _matches.length) {
      _currentIndex = _currentIndex! + 1;
      return await goToMatchOfIndex(_currentIndex!);
    }
    return -1;
  }

  /// Go to the given match.
  ///
  /// [index] is an optional optimization for callers (namely
  /// [goToMatchOfIndex]) that already know the match's index in [matches],
  /// avoiding an O(N) [List.indexOf]. External callers that only have the
  /// match itself can omit it.
  Future<void> goToMatch(PdfTextSearchMatch match, {int? index}) async {
    _currentMatch = match;
    _currentIndex = index ?? _matches.indexOf(match);
    final pageText = await loadText(pageNumber: match.pageNumber);
    if (pageText == null) return;
    final bounds = pageText.charRects.boundingRect(start: match.start, end: match.end);
    await controller?.ensureVisible(
      controller!.calcRectForRectInsidePage(pageNumber: match.pageNumber, rect: bounds),
      margin: 50,
    );
    controller?.setCurrentPageNumber(match.pageNumber);
    // `notifyListeners()` (which also calls `controller?.invalidate()`
    // internally, so the old separate `controller?.invalidate()` call here
    // was redundant) — without this, `_currentIndex` above was updated but
    // no listener (namely the app's AppBar match counter) ever re-read it,
    // so e.g. `goToNextMatch()` could visibly move the viewer to the next
    // match while the "n/m" counter stayed stuck.
    notifyListeners();
  }

  /// Get the matches range for the given page number.
  ({int start, int end})? getMatchesRangeForPage(int pageNumber) {
    if (_matchesPageStartIndices.length < pageNumber) return null;
    final start = _matchesPageStartIndices[pageNumber - 1];
    final end = _matchesPageStartIndices.length > pageNumber ? _matchesPageStartIndices[pageNumber] : _matches.length;
    return (start: start, end: end);
  }

  /// Go to the match of the given index.
  Future<int> goToMatchOfIndex(int index) async {
    if (index < 0 || index >= _matches.length) return -1;
    _currentIndex = index;
    await goToMatch(_matches[index], index: index);
    return index;
  }

  /// Paint callback to highlight the matches.
  ///
  /// Use this with [PdfViewerParams.pagePaintCallbacks] to highlight the matches.
  ///
  /// This is a *synchronous* callback (painting can't await), so bounds can
  /// only be computed for a page whose [PdfPageText] is already in
  /// [_cachedText]. On a cache miss, an async [loadText] is scheduled (with
  /// an in-flight guard so a page isn't loaded twice) and this frame is
  /// skipped for that page; [controller]'s repaint on completion picks up
  /// the highlight once the text is available. Only pages actually on
  /// screen get loaded this way, so this stays viewport-scoped even for a
  /// document with matches on far more pages than are ever painted.
  void pageTextMatchPaintCallback(ui.Canvas canvas, Rect pageRect, PdfPage page) {
    final range = getMatchesRangeForPage(page.pageNumber);
    if (range == null || range.start >= range.end) return;

    final cachedPageText = _cachedText[page.pageNumber];
    if (cachedPageText == null) {
      _scheduleHighlightLoad(page.pageNumber);
      return;
    }

    final matchTextColor = controller?.params.matchTextColor ?? Colors.yellow.withAlpha(127);
    final activeMatchTextColor = controller?.params.activeMatchTextColor ?? Colors.orange.withAlpha(127);

    for (var i = range.start; i < range.end; i++) {
      final m = _matches[i];
      final bounds = cachedPageText.charRects.boundingRect(start: m.start, end: m.end);
      final rect = bounds.toRect(page: page, scaledPageSize: pageRect.size).translate(pageRect.left, pageRect.top);
      canvas.drawRect(rect, Paint()..color = m == _currentMatch ? activeMatchTextColor : matchTextColor);
    }
  }

  void _scheduleHighlightLoad(int pageNumber) {
    if (!_highlightLoadInFlight.add(pageNumber)) return;
    unawaited(
      loadText(pageNumber: pageNumber)
          .then((_) {
            _highlightLoadInFlight.remove(pageNumber);
            controller?.invalidate();
          })
          .catchError((_) {
            _highlightLoadInFlight.remove(pageNumber);
          }),
    );
  }

  @override
  VoidCallback addListener(VoidCallback listener) {
    _listeners.add(listener);
    return () => _listeners.remove(listener);
  }

  @override
  void removeListener(VoidCallback listener) => _listeners.remove(listener);
}

extension _PatternExts on Pattern {
  bool get isEmpty {
    switch (this) {
      case String s:
        return s.isEmpty;
      case RegExp r:
        return r.pattern.isEmpty;
      default:
        throw UnsupportedError('Pattern type not supported: $this');
    }
  }
}

class _SearchCondition {
  const _SearchCondition({required this.pattern, required this.caseInsensitive, required this.goToFirstMatch});
  final Pattern pattern;
  final bool caseInsensitive;
  final bool goToFirstMatch;
}

bool _isIdenticalPattern(Pattern? a, Pattern? b) {
  if (a is String && b is String) {
    return a == b;
  }
  if (a is RegExp && b is RegExp) {
    return a.pattern == b.pattern &&
        a.isCaseSensitive == b.isCaseSensitive &&
        a.isMultiLine == b.isMultiLine &&
        a.isUnicode == b.isUnicode &&
        a.isDotAll == b.isDotAll;
  }
  if (a == null && b == null) {
    return true;
  }
  return false;
}
