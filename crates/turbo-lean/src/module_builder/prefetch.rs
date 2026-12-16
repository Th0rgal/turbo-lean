//! Parallel prefetch of the import closure that the import refresh walks visit (#791).
//!
//! The walks (`ensure_project_imports_fresh` with its dependency Lake-trace walk, then
//! `ensure_imported_oleans_replayed`) visit the closure one module at a time, reading source
//! analyses and per-file artifact hashes through stat-keyed memos of the current memo window. This
//! fills those memos first, on worker threads, once the refresh's Lake input check has passed, for
//! the refreshes that ask for it (the check entries, see `lake_build::ImportPrefetch`) whose
//! targets import anything. It reads each file the way the walks read it, within the trust domain
//! of the call, and drops every result and error: an entry is used only while a fresh stat still
//! matches, so a rewritten file is read again, and an unreadable one is left to the walk, which
//! fails as it does today. Each entry is what the walk would compute from the same bytes, so no
//! freshness decision changes. Where the root package sits on a filesystem without subsecond
//! timestamps, from which the walks serve neither source analyses nor per-file entries, it reads
//! nothing.
//!
//! The `.olean` is read lock-free, as the walks read it for its imports. Its companions are read
//! only through the walks' own miss path (`resolve_artifact_bundle_hashes`, with its stamp check)
//! under the package's shared publication flock. Without the prefetch, a companion with no entry
//! sends the walk to that path under that flock; with it, every companion entry the walk finds was
//! read the same way. The prefetch adds no companion read the serial walk would not have made
//! under the flock, and no other consistency guarantee.
//!
//! Before that, a worker looks every companion up the way the walks' fast path does, lock-free: a
//! stat that follows no link, then the stat-keyed per-file entry. When each one has an entry for
//! its current stat, or is an optional companion that is absent, the miss path would read nothing,
//! so the worker takes no flock and reads no companion bytes, only those entries. Any other
//! answer, an error included, takes the flock. The lookup only decides whether to warm: were it
//! ever to disagree with the walks' own, the cost would be a flock taken for nothing, or a
//! companion left cold that the walk then reads under its own locks.
//!
//! An `.olean` written inside the stat trust window gets no entry, and neither does a companion
//! written with it, so a worker reads no companion of one: reading would store nothing, and the
//! walk reads them as it does without the prefetch. The `.olean` itself is still read, for its
//! imports.
//!
//! A worker that needs the flock takes it itself and hands it to the miss path, so the process-wide
//! publication mutex the walk takes there is never taken here. The flock alone keeps this
//! process's publishers out: each takes the package's exclusive flock on its own open of the
//! package directory before it writes, and `flock(2)` keeps separate opens apart even within one
//! process. An `.olean` outside a `.lake/build` tree has no package flock, so its companions are
//! left to the walk.
//!
//! A best-effort warmer must not hold up a publisher, so a worker never waits on the flock: it
//! tries it without blocking, and while a publisher holds the package's exclusive flock it leaves
//! the companions to the walk. And this process's workers hold a package's flock together only
//! within one short window: `flock(2)` grants a shared lock while a publisher waits for the
//! exclusive one, so shared holds that keep overlapping could keep a publisher out for a whole
//! prefetch. Workers join a package's holders only while [`FLOCK_WINDOW`] has not passed since the
//! first of them; after that, a worker waits until the last holder has read its module's companions
//! and let go, so this process's prefetch workers hold no shared lock on that package for a moment
//! at least once every window and one module's read, as the walk's own reads, one at a time under
//! the publication mutex, leave a moment at every module. Within a window the companion reads still
//! run in parallel. The windows count prefetch workers only: a walk's own miss path (another daemon
//! request's, say) takes the same shared flock without joining one, so a walk's hold can still fill
//! the moment between two windows. And none of it is a fairness guarantee: the kernel can grant a
//! new shared lock before the publisher it woke retries. A worker waiting for a window to drain
//! waits only on workers reading one module's companions each, and holds nothing anyone waits on.
//! Once it has joined a window it looks the companions up again, so it takes no flock for
//! companions a worker it waited for (another request's, say) has just read.
//!
//! A panic in one module is caught on its worker, and leaves no lock poisoned: the memo locks are
//! held only around map reads and writes, never while bytes are parsed, the visited record and the
//! window list shrug off poisoning, and the flock and the window are released when their guards
//! drop on the way out. The walk meets the same file through its own error path. Without the catch,
//! `par_map_indexed` would re-raise the panic in a check that might never have read that file. A
//! thread the OS will not create is no panic: `par_map_indexed` runs those items on the calling
//! thread, so nothing here depends on unwinding but the catch of a panic.

use super::*;
use crate::zygote::OleanFileStatSig;

mod memo;
use std::sync::atomic::AtomicUsize;
use std::sync::{Condvar, PoisonError};

/// What one prefetch did. `workers == 0` means it visited nothing.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ImportPrefetchReport {
    pub(crate) workers: usize,
    /// Distinct non-toolchain modules visited, leaving out those an earlier call read for the same
    /// root in the same memo window and whose `.olean` has not changed since.
    pub(crate) modules: usize,
    /// The largest level. Under two, every level ran on the calling thread.
    pub(crate) widest: usize,
}

/// Most prefetch workers per call (the external `.olean` digest pool uses the same).
const MAX_IMPORT_PREFETCH_WORKERS: usize = 8;

/// Memory per worker for the memory governor: a worker holds one artifact file at a time.
const IMPORT_PREFETCH_WORKER_MB: u64 = 512;

/// A module whose `.olean` a call read: that file, its stat, and the module's imports.
type ReadModule = (PathBuf, OleanFileStatSig, Vec<String>);

/// For a project root in a memo window, the modules whose `.olean` a call read.
type Visited = (u64, PathBuf, HashMap<String, ReadModule>);

/// What every prefetch read; only the current windows are kept.
static PREFETCHED: Mutex<Vec<Visited>> = Mutex::new(Vec::new());

/// Prefetch worker threads leased in this process (see [`lease_prefetch_workers`]).
static PREFETCH_WORKERS_LEASED: AtomicUsize = AtomicUsize::new(0);

/// How long after a package's first holder other prefetch workers may still join it (see
/// [`FlockHolder`]). A publisher that waits for the package's exclusive flock behind prefetch
/// workers alone waits about this long and one module's companion read, where overlapping holds
/// could keep it waiting for the whole prefetch; a walk's hold in the same process is not counted
/// (see the module doc).
const FLOCK_WINDOW: std::time::Duration = std::time::Duration::from_millis(25);

/// One package's current holders: prefetch workers of this process that hold its publication flock
/// or are about to try it.
struct FlockWindow {
    package: PackageId,
    holders: usize,
    opened: std::time::Instant,
}

/// The packages with holders (see [`FlockHolder`]).
static FLOCK_WINDOWS: Mutex<Vec<FlockWindow>> = Mutex::new(Vec::new());

/// Signalled whenever a package's last holder lets go.
static FLOCK_WINDOW_DRAINED: Condvar = Condvar::new();

/// When nonzero, the window in milliseconds instead of [`FLOCK_WINDOW`].
#[cfg(test)]
pub(crate) static FLOCK_WINDOW_TEST_MS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn flock_window() -> std::time::Duration {
    #[cfg(test)]
    {
        let ms = FLOCK_WINDOW_TEST_MS.load(std::sync::atomic::Ordering::SeqCst);
        if ms > 0 {
            return std::time::Duration::from_millis(ms);
        }
    }
    FLOCK_WINDOW
}

#[cfg(test)]
pub(crate) static PREFETCH_PANIC_AT: Mutex<Option<(PathBuf, String)>> = Mutex::new(None);

/// Every flock try a worker made: the package root and the module.
#[cfg(test)]
pub(crate) static PREFETCH_FLOCK_TRIES: Mutex<Vec<(PathBuf, String)>> = Mutex::new(Vec::new());

/// Called with the package root while a worker holds that package's flock, before the companions
/// are read.
#[cfg(test)]
pub(crate) type UnderFlockHook = std::sync::Arc<dyn Fn(&Path) + Send + Sync>;
#[cfg(test)]
pub(crate) static PREFETCH_UNDER_FLOCK: Mutex<Option<UnderFlockHook>> = Mutex::new(None);

/// The project roots of every refresh that started a prefetch.
#[cfg(test)]
pub(crate) static PREFETCH_REFRESHES: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

/// The package root each time a worker found that package's window closed and waited for its
/// holders to let go.
#[cfg(test)]
pub(crate) static PREFETCH_WINDOW_WAITS: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn host_cpus() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

/// `jobs` (`--jobs`), else `TURBO_LEAN_JOBS` (which `check --jobs` also exports), else what the
/// memory governor recommends; at most what the governor allows at 512 MiB per worker,
/// [`MAX_IMPORT_PREFETCH_WORKERS`] and the host's CPUs. `1` turns the prefetch off.
///
/// `TURBO_LEAN_IMPORT_PREFETCH` is the prefetch's own switch, over `--jobs` and `TURBO_LEAN_JOBS`,
/// which go on sizing the replay and audit pools as before. `0` or an off word (`off`, `false`,
/// `no`, `none`, `disable`, `disabled`) turns it off: no worker is sized or started, though a
/// refresh still puts the persisted pinned-dependency memo back; `1` or an on word (`on`, `true`,
/// `yes`) leaves it on, as unset does; a larger number caps it at that many workers.
/// Anything else changes nothing.
pub(crate) fn import_prefetch_workers(jobs: Option<usize>) -> usize {
    let own = std::env::var("TURBO_LEAN_IMPORT_PREFETCH").unwrap_or_default();
    let cap = match crate::shm_cache::parse_relaxed_bool(&own) {
        Some(false) => return 1,
        Some(true) => None,
        None => own.trim().parse::<usize>().ok(),
    };
    let env = std::env::var("TURBO_LEAN_JOBS").ok().and_then(|v| v.trim().parse::<usize>().ok());
    // A worker reads a whole artifact at a time, so `--jobs` and `TURBO_LEAN_JOBS` never take it
    // past what the memory governor allows.
    let governor =
        crate::shm_cache::MemoryBudgetGovernor::detect().recommended_parallel_workers(IMPORT_PREFETCH_WORKER_MB);
    let wanted = jobs.filter(|&n| n > 0).or(env.filter(|&n| n > 0)).map_or(governor, |n| n.min(governor));
    wanted.min(cap.unwrap_or(usize::MAX)).min(MAX_IMPORT_PREFETCH_WORKERS).min(host_cpus()).max(1)
}

/// Prefetch workers held by one call, returned on drop.
pub(crate) struct PrefetchWorkerLease<'a> {
    leased: &'a AtomicUsize,
    pub(crate) workers: usize,
}

impl Drop for PrefetchWorkerLease<'_> {
    fn drop(&mut self) {
        self.leased.fetch_sub(self.workers, Ordering::SeqCst);
    }
}

/// Up to `want` of the `cap` workers not yet leased in `leased`; none when fewer than two are free.
pub(super) fn lease_from(leased: &AtomicUsize, cap: usize, want: usize) -> PrefetchWorkerLease<'_> {
    // Take `want` first and give back what is over the budget: a concurrent caller then sees at
    // least the workers held, so together they never hold more than `cap`.
    let free = want.min(cap.saturating_sub(leased.fetch_add(want, Ordering::SeqCst)));
    let workers = if free < 2 { 0 } else { free };
    leased.fetch_sub(want - workers, Ordering::SeqCst);
    PrefetchWorkerLease { leased, workers }
}

/// Up to `want` prefetch workers from one budget per process, the host's CPUs. A daemon serves up
/// to 64 requests at once; drawing from one budget keeps their prefetches together at the host's
/// CPUs, and a request that finds fewer than two free runs its walk without one, as before #791.
///
/// Those requests share one memo window: it is a single process-wide counter, and the reset each
/// request starts with (`reset_lake_inputs_tag_memo`) clears the memos for every request. So a
/// request that starts while another one's prefetch or walk runs drops the entries that one has
/// stored so far, and its walk reads those files again. That costs reads, not correctness: every
/// entry is used only while its stat still matches.
pub(crate) fn lease_prefetch_workers(want: usize) -> PrefetchWorkerLease<'static> {
    lease_from(&PREFETCH_WORKERS_LEASED, host_cpus(), want)
}

/// The prefetch of an import refresh with `jobs` workers (see [`import_prefetch_workers`]), leased
/// from the process budget. Its time is the `import_prefetch` phase, and
/// `TURBO_LEAN_PROFILE_PHASES=1` prints its report. A thread the OS will not create (a pids or
/// `RLIMIT_NPROC` limit) costs only parallelism. A panic outside the per-module catch stops the
/// call, which then reports nothing, and the refresh goes on. The pinned-dependency memo (`memo`)
/// is put back first and what this call read is recorded after.
pub(crate) fn prefetch_import_closure_for_refresh(
    project_dir: &Path,
    targets: &[PathBuf],
    jobs: Option<usize>,
) -> ImportPrefetchReport {
    #[cfg(test)]
    PREFETCH_REFRESHES.lock().unwrap_or_else(PoisonError::into_inner).push(project_dir.to_path_buf());
    prefetch_with_memo(project_dir, targets, jobs, false)
}

/// For `impact` and `ci-verify`: put the memo back, and prefetch from every project source only
/// when the memo is cold (missing, discarded, or holding a changed `.olean`).
pub(crate) fn warm_import_closure_when_cold(project_dir: &Path) -> ImportPrefetchReport {
    let root = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let targets = crate::lake_build::collect_lean_files(&root);
    prefetch_with_memo(&root, &targets, None, true)
}

fn prefetch_with_memo(
    project_dir: &Path,
    targets: &[PathBuf],
    jobs: Option<usize>,
    only_cold: bool,
) -> ImportPrefetchReport {
    let started = Instant::now();
    let seeded = std::panic::catch_unwind(|| memo::seed(project_dir)).unwrap_or_default();
    let warm = seeded.seeded > 0 && seeded.stale == 0 && !seeded.invalidated;
    let report = if only_cold && warm {
        ImportPrefetchReport::default()
    } else {
        let lease = lease_prefetch_workers(import_prefetch_workers(jobs));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            prefetch_import_closure(project_dir, targets, lease.workers)
        }))
        .unwrap_or_default()
    };
    if report.workers > 0 {
        let _ =
            std::panic::catch_unwind(|| memo::save(project_dir, memo::read_for_root(project_dir)));
    }
    if report.workers > 0 || seeded.seeded > 0 {
        crate::phase_timing::record_active_span_since("import_prefetch", started);
        if std::env::var("TURBO_LEAN_PROFILE_PHASES").is_ok_and(|v| matches!(v.trim(), "1" | "true" | "yes")) {
            eprintln!("[turbo-lean][profile] import_prefetch: {report:?} memo={seeded:?} ms={}", started.elapsed().as_millis());
        }
    }
    report
}

/// Warm the memos for the import closure of `targets` in `project_dir` with `workers` threads,
/// level by level from the targets' header imports. Toolchain modules are not visited, nor modules
/// an earlier call read for the same root in the same memo window whose `.olean` is unchanged.
pub(crate) fn prefetch_import_closure(
    project_dir: &Path,
    targets: &[PathBuf],
    workers: usize,
) -> ImportPrefetchReport {
    if workers < 2 {
        return ImportPrefetchReport::default();
    }
    // Under untrusted verification the configuration and the search path follow the untrusted
    // rules (packages outside the checkout or a trusted packages dir rejected, no ambient
    // `LEAN_PATH`), and each worker re-enters the shm bypass.
    let untrusted = crate::shm_cache::is_untrusted_shm_bypass_active();
    let window = current_memo_window();
    let Ok(cfg) = resolve_project_config_with_trust(project_dir, untrusted) else {
        return ImportPrefetchReport::default();
    };
    // The lookups serve neither a source analysis nor a per-file entry from a filesystem without
    // subsecond timestamps, where a rewrite within the same second keeps its stat, so there the
    // prefetch would only warm the page cache, at a second read and hash of every artifact.
    let subsecond = fs::metadata(&cfg.root_pkg.pkg_root)
        .is_ok_and(|m| crate::zygote::dev_records_subsecond_timestamps(&OleanFileStatSig::from_meta(&m)));
    if !subsecond {
        return ImportPrefetchReport::default();
    }
    let dirs = olean_search_dirs(&build_lean_search_path(&cfg, untrusted).0, &cfg.toolchain_lib_lean);
    let scope = crate::shm_cache::ThreadShmScope::capture();
    let now = crate::zygote::wall_clock_ns();
    let firsts = on_workers(workers, scope, targets.len(), |i| target_imports(&targets[i], now));
    let mut frontier: Vec<String> = firsts.into_iter().flatten().flatten().collect();
    let (mut seen, mut modules, mut widest) = (HashSet::new(), 0, 0);
    loop {
        // A module an earlier call read is not read again, but what it imported is reached.
        let mut level = Vec::new();
        while !frontier.is_empty() {
            frontier.retain(|m| seen.insert(m.clone()));
            let through = drop_visited(window, project_dir, &mut frontier);
            level.append(&mut frontier);
            frontier = through;
        }
        if level.is_empty() {
            break;
        }
        widest = widest.max(level.len());
        let fetched = on_workers(workers, scope, level.len(), |i| prefetch_module(&cfg, &dirs, &level[i]));
        let mut read = Vec::new();
        for (module, got) in level.into_iter().zip(fetched) {
            // A panicked module counts as visited, and is not recorded: a later call tries again.
            let Some(got) = got else {
                modules += 1;
                continue;
            };
            modules += usize::from(!got.toolchain);
            if let Some((olean, sig)) = got.olean {
                read.push((module, (olean, sig, got.imports.clone())));
            }
            frontier.extend(got.imports);
        }
        record_visited(window, project_dir, read);
    }
    if modules == 0 {
        return ImportPrefetchReport::default();
    }
    ImportPrefetchReport { workers, modules, widest }
}

/// `f(0..len)` on up to `workers` threads, each inside the caller's shm scope (a spawned thread
/// starts outside it), with a panic in one item caught as `None`.
fn on_workers<T: Send>(
    workers: usize,
    scope: crate::shm_cache::ThreadShmScope,
    len: usize,
    f: impl Fn(usize) -> T + Sync,
) -> Vec<Option<T>> {
    lake_build::par_map_indexed(len, 2, workers, |i| {
        let _scope = scope.enter();
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(i))).ok()
    })
}

/// A target's header imports. A target edited inside the stat trust window would not be stored,
/// and the walk would analyze it again, so only its header is read then, through a stat-bound
/// `O_NOFOLLOW` read. A link, FIFO, device, directory or missing target is not read at all.
fn target_imports(target: &Path, now: i128) -> Vec<String> {
    match path_regular_stat_sig_nofollow(target) {
        Some(sig) if olean_stat_sig_trusted_at(&sig, now) => {
            load_source_analysis_cached(target).map(|a| a.header.imports.clone()).unwrap_or_default()
        }
        Some(_) => read_regular_file_bound_stat(target)
            .ok()
            .and_then(|(_, bytes, _)| String::from_utf8(bytes).ok())
            .map(|s| parse_header_imports(&s))
            .unwrap_or_default(),
        None => Vec::new(),
    }
}

/// The visited record of `root` in memo window `window` in `done`, created when missing. Records
/// of windows other than `window` and the current one are dropped first.
fn visited_of<'a>(done: &'a mut Vec<Visited>, window: u64, root: &Path) -> &'a mut HashMap<String, ReadModule> {
    let current = current_memo_window();
    done.retain(|(w, _, _)| *w == window || *w == current);
    let at = done.iter().position(|(w, r, _)| *w == window && r == root).unwrap_or_else(|| {
        done.push((window, root.to_path_buf(), HashMap::new()));
        done.len() - 1
    });
    &mut done[at].2
}

/// Drop from `modules` those an earlier call in `window` read for `root` whose `.olean` still has
/// the stat it had then (a rebuilt one is visited again), and return what they imported then, so
/// that a module below them that the earlier call could not read is still reached.
fn drop_visited(window: u64, root: &Path, modules: &mut Vec<String>) -> Vec<String> {
    // Never held while a file is read, so a panic cannot leave it poisoned mid-update.
    let read: Vec<_> = {
        let mut done = PREFETCHED.lock().unwrap_or_else(PoisonError::into_inner);
        let visited = visited_of(&mut done, window, root);
        modules.iter().map(|m| visited.get(m).cloned()).collect()
    };
    let (mut read, mut through) = (read.into_iter(), Vec::new());
    modules.retain(|_| match read.next().flatten() {
        Some((olean, sig, imports)) if path_regular_stat_sig_nofollow(&olean) == Some(sig) => {
            through.extend(imports);
            false
        }
        _ => true,
    });
    through
}

/// Record `read` (each module with the `.olean` read for it, that file's stat and the module's
/// imports) for `root` in `window`.
fn record_visited(window: u64, root: &Path, read: Vec<(String, ReadModule)>) {
    if !read.is_empty() {
        let mut done = PREFETCHED.lock().unwrap_or_else(PoisonError::into_inner);
        visited_of(&mut done, window, root).extend(read);
    }
}

/// What prefetching one module found.
struct Fetched {
    /// Its imports, for the next level.
    imports: Vec<String>,
    /// The `.olean` read for it (every companion read too, found with an entry, or left to the walk
    /// because the `.olean` is inside the stat trust window) and that file's stat. `None` when no
    /// `.olean` was found or one could not be read, or the companions were not read (a publisher
    /// held the flock, say), so a later call tries again.
    olean: Option<(PathBuf, OleanFileStatSig)>,
    /// It resolves as a toolchain module, which the walks skip too.
    toolchain: bool,
}

/// Warm what the walks read for `module`: its source analysis, its `.olean` with parsed imports,
/// and the companions beside it.
fn prefetch_module(cfg: &ProjectConfig, dirs: &[PathBuf], module: &str) -> Fetched {
    let mut fetched = Fetched { imports: Vec::new(), olean: None, toolchain: false };
    let spec = match resolve_module_in_package(&cfg.root_pkg, true, module) {
        Some(spec) => Some(spec),
        // A name in `Init`/`Std`/`Lean`/`Lake` is not reserved: the walks skip a module only once
        // it resolves as a toolchain module, and so does this.
        None => match resolve_import_site(cfg, module) {
            ImportSite::Toolchain => {
                fetched.toolchain = true;
                return fetched;
            }
            ImportSite::Module(spec) => Some(*spec),
            _ => None,
        },
    };
    if let Some(analysis) = spec.and_then(|s| load_source_analysis_cached(&s.src_path).ok()) {
        fetched.imports.extend(analysis.header.imports.iter().cloned());
    }
    let Some(olean) = resolve_olean_along_search_dirs(dirs, module) else {
        return fetched;
    };
    if is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &olean) {
        fetched.toolchain = true;
        return fetched;
    }
    let allow_shm = artifact_hash_shm_allowed();
    // Taken before the read, as `hash_single_artifact_file_cached` takes its store's trust time.
    let read_at = crate::zygote::wall_clock_ns();
    let Ok(entry) = hash_single_artifact_file_cached(&olean, true, allow_shm) else {
        return fetched;
    };
    let Some((imports, _)) = entry.olean_imports else {
        return fetched;
    };
    fetched.imports.extend(imports.into_iter().map(|i| i.module));
    // Inside the stat trust window nothing read for this `.olean` is stored, so the companions
    // are left to the walk (see the module doc). The module counts as read, as it did when its
    // companions were read for nothing.
    if !olean_stat_sig_trusted_at(&entry.stat, read_at) {
        fetched.olean = Some((olean, entry.stat));
        return fetched;
    }
    // The companions only through the walks' miss path, under the package's shared flock taken
    // here and not the process-wide mutex (see the module doc).
    let Some(pkg_root) = infer_pkg_root_from_artifact_path(&olean) else {
        return fetched;
    };
    let specs: Vec<_> = olean_artifact_paths(&olean).into_iter().map(|(tag, p)| (tag, p, tag == "olean")).collect();
    if companions_cached(&specs, allow_shm) {
        fetched.olean = Some((olean, entry.stat));
        return fetched;
    }
    // Dropped after the flock (declared before it), so a window drains only once its holders'
    // flocks are released.
    let Some(_holder) = FlockHolder::take(&pkg_root) else {
        return fetched;
    };
    // A worker this one waited for may have just read them (another request's prefetch of the
    // same closure, say): then this one takes no flock either.
    if companions_cached(&specs, allow_shm) {
        fetched.olean = Some((olean, entry.stat));
        return fetched;
    }
    #[cfg(test)]
    PREFETCH_FLOCK_TRIES.lock().unwrap_or_else(PoisonError::into_inner).push((pkg_root.clone(), module.to_string()));
    // Never waiting: while a publisher holds the flock, the companions are left to the walk.
    let Ok(Some(flock)) = crate::shm_cache::try_acquire_publish_flock(&pkg_root, false, true) else {
        return fetched;
    };
    #[cfg(test)]
    {
        let hook = PREFETCH_UNDER_FLOCK.lock().unwrap_or_else(PoisonError::into_inner).clone();
        if let Some(hook) = hook {
            hook(&pkg_root);
        }
        let at = PREFETCH_PANIC_AT.lock().unwrap_or_else(PoisonError::into_inner).clone();
        if at.is_some_and(|(root, m)| root == cfg.root_pkg.pkg_root && m == module) {
            panic!("injected prefetch panic at `{module}` under its package's flock");
        }
    }
    if resolve_artifact_bundle_hashes(&olean, &specs, false, false, true, Some(&flock), false, allow_shm).is_ok() {
        fetched.olean = Some((olean, entry.stat));
    }
    fetched
}

/// A worker's place among one package's holders: while any holder of a package remains, a worker
/// joins them only within [`FLOCK_WINDOW`] of the first. Given back on drop, a panic's unwind
/// included.
struct FlockHolder(PackageId);

/// The package directory the flock is taken on, as `(st_dev, st_ino)`, so that two spellings of
/// one directory (a `.lake/packages` link, say) share one window.
type PackageId = (u64, u64);

impl FlockHolder {
    /// Joins `pkg_root`'s holders while their window is open, opens a window when it has none, and
    /// otherwise waits until its last holder lets go. A holder lets go after one module's
    /// companions, and never waits while holding. `None` when the directory cannot be stat'ed, and
    /// then its flock could not be taken either.
    fn take(pkg_root: &Path) -> Option<Self> {
        let id = package_id(pkg_root)?;
        let mut windows = FLOCK_WINDOWS.lock().unwrap_or_else(PoisonError::into_inner);
        #[cfg(test)]
        let mut waited = false;
        loop {
            match windows.iter_mut().find(|w| w.package == id) {
                None => {
                    windows.push(FlockWindow { package: id, holders: 1, opened: std::time::Instant::now() });
                    break;
                }
                Some(w) if w.opened.elapsed() < flock_window() => {
                    w.holders += 1;
                    break;
                }
                Some(_) => {
                    #[cfg(test)]
                    if !std::mem::replace(&mut waited, true) {
                        PREFETCH_WINDOW_WAITS.lock().unwrap_or_else(PoisonError::into_inner).push(pkg_root.to_path_buf());
                    }
                    windows = FLOCK_WINDOW_DRAINED.wait(windows).unwrap_or_else(PoisonError::into_inner);
                }
            }
        }
        Some(FlockHolder(id))
    }
}

impl Drop for FlockHolder {
    fn drop(&mut self) {
        let mut windows = FLOCK_WINDOWS.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(at) = windows.iter().position(|w| w.package == self.0) else {
            return;
        };
        windows[at].holders -= 1;
        if windows[at].holders == 0 {
            windows.swap_remove(at);
            drop(windows);
            FLOCK_WINDOW_DRAINED.notify_all();
        }
    }
}

#[cfg(unix)]
fn package_id(pkg_root: &Path) -> Option<PackageId> {
    use std::os::unix::fs::MetadataExt;
    fs::metadata(pkg_root).ok().map(|m| (m.dev(), m.ino()))
}

/// No `flock` here, so one window for every package.
#[cfg(not(unix))]
fn package_id(_pkg_root: &Path) -> Option<PackageId> {
    Some((0, 0))
}

/// Whether every file of `specs` has a per-file hash entry for its current stat, looked up as the
/// walks' fast path looks it up, lock-free (an absent optional companion needs none). Any other
/// answer, a stat error or a file that is not regular included, is `false`, and the caller takes
/// the flock as before.
fn companions_cached(specs: &[(&'static str, PathBuf, bool)], allow_shm: bool) -> bool {
    specs.iter().all(|(_, path, required)| match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_file() => {
            lookup_cached_artifact_file_hash(path, OleanFileStatSig::from_meta(&meta), false, allow_shm).is_some()
        }
        Ok(_) => false,
        Err(e) => !*required && e.kind() == std::io::ErrorKind::NotFound,
    })
}
