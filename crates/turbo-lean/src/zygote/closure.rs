use crate::db::TurboStore;
use crate::pack::next_tmp_id;
use anyhow::Result;
use std::fs;
use std::path::{Path, PathBuf};

use super::*;

/// Test-only fault injection: named callbacks fired at race-sensitive points of the digest /
/// import pipeline, and a forced filesystem timestamp granularity. Thread-local, so parallel
/// tests never observe each other's hooks; compiled out of non-test builds.
#[cfg(test)]
pub(crate) mod digest_test_hooks {
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::sync::atomic::{AtomicI64, Ordering};
    type Hook = Box<dyn FnMut()>;
    static FORCED_TS_GRANULARITY_SHARED_NS: AtomicI64 = AtomicI64::new(0);
    thread_local! {
        static HOOKS: RefCell<HashMap<&'static str, Hook>> = RefCell::new(HashMap::new());
        static FORCED_TS_GRANULARITY_TLS_NS: Cell<Option<i128>> = const { Cell::new(None) };
    }
    pub(crate) fn set_forced_ts_granularity_ns(val: Option<i128>) {
        FORCED_TS_GRANULARITY_TLS_NS.with(|c| c.set(val));
    }
    pub(crate) fn set_forced_ts_granularity_shared_ns(val: Option<i64>) {
        FORCED_TS_GRANULARITY_SHARED_NS.store(val.unwrap_or(0), Ordering::SeqCst);
    }
    pub(crate) fn forced_ts_granularity_ns() -> Option<i128> {
        FORCED_TS_GRANULARITY_TLS_NS.with(|c| c.get()).or_else(|| {
            let v = FORCED_TS_GRANULARITY_SHARED_NS.load(Ordering::SeqCst);
            (v > 0).then_some(v as i128)
        })
    }
    pub(crate) fn set(name: &'static str, hook: impl FnMut() + 'static) {
        HOOKS.with(|h| h.borrow_mut().insert(name, Box::new(hook)));
    }
    pub(crate) fn clear() {
        HOOKS.with(|h| h.borrow_mut().clear());
        set_forced_ts_granularity_ns(None);
        set_forced_ts_granularity_shared_ns(None);
    }
    pub(crate) fn has_active_hooks() -> bool {
        HOOKS.with(|h| !h.borrow().is_empty()) || forced_ts_granularity_ns().is_some()
    }
    pub(super) fn run(name: &'static str) {
        let Some(mut hook) = HOOKS.with(|h| h.borrow_mut().remove(name)) else {
            return;
        };
        // Taken out while it runs, so a hook may itself hash (and fire hooks).
        hook();
        HOOKS.with(|h| {
            h.borrow_mut().entry(name).or_insert(hook);
        });
    }
}

#[inline(always)]
pub(super) fn has_active_digest_test_hook() -> bool {
    #[cfg(test)]
    {
        digest_test_hooks::has_active_hooks()
    }
    #[cfg(not(test))]
    {
        false
    }
}

#[inline(always)]
pub(crate) fn run_digest_test_hook(_name: &'static str) {
    #[cfg(test)]
    digest_test_hooks::run(_name);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub(crate) struct OleanFileStatSig {
    pub(crate) dev: u64,
    pub(crate) ino: u64,
    pub(crate) mtime_sec: i64,
    pub(crate) mtime_nsec: i64,
    pub(crate) ctime_sec: i64,
    pub(crate) ctime_nsec: i64,
    pub(crate) size: u64,
}

impl OleanFileStatSig {
    pub(crate) fn from_meta(meta: &fs::Metadata) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            #[allow(unused_mut)]
            let mut sig = Self {
                dev: meta.dev(),
                ino: meta.ino(),
                mtime_sec: meta.mtime(),
                mtime_nsec: meta.mtime_nsec(),
                ctime_sec: meta.ctime(),
                ctime_nsec: meta.ctime_nsec(),
                size: meta.len(),
            };
            // Emulate a filesystem that only stores timestamps at the forced granularity.
            #[cfg(test)]
            if let Some(g) = digest_test_hooks::forced_ts_granularity_ns() {
                let trunc = |sec: i64, nsec: i64| {
                    let ns = ((sec as i128) * 1_000_000_000 + nsec as i128).div_euclid(g) * g;
                    (
                        ns.div_euclid(1_000_000_000) as i64,
                        ns.rem_euclid(1_000_000_000) as i64,
                    )
                };
                (sig.mtime_sec, sig.mtime_nsec) = trunc(sig.mtime_sec, sig.mtime_nsec);
                (sig.ctime_sec, sig.ctime_nsec) = trunc(sig.ctime_sec, sig.ctime_nsec);
            }
            sig
        }
        #[cfg(not(unix))]
        {
            let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(meta);
            Self {
                dev: 0,
                ino: 0,
                mtime_sec: ms,
                mtime_nsec: mn,
                ctime_sec: 0,
                ctime_nsec: 0,
                size: sz as u64,
            }
        }
    }

    pub(crate) fn ctime_ns(&self) -> i128 {
        (self.ctime_sec as i128) * 1_000_000_000 + (self.ctime_nsec as i128)
    }
}

/// Stat-tuple trust rule for `FILE_DIGEST_MEMO`.
///
/// A memoized entry digest is reused on a matching `(dev, ino, mtime, ctime, size)` tuple only
/// if any later rewrite must change that tuple. Every write sets `ctime` to the kernel clock
/// truncated to the filesystem granularity `g`, so this holds when:
/// 1. `g` is proven sub-second for the file's device: a stored `ctime`/`mtime` with non-zero
///    nanoseconds was observed, or a probe file created next to it got one; and
/// 2. every `ctime` in the entry was more than `max(g, 2 s)` = `STAT_TRUST_WINDOW_NS` older
///    than the wall clock when hashing began. A write after that point gets a strictly newer
///    `ctime`, which also covers coarse-clock lag and modest client/server skew.
///
/// Everything else re-hashes the bytes and memoizes nothing: coarse or unproven granularity
/// (FAT, ext3, HFS+, some network/FUSE filesystems), recent `ctime`s, and non-Unix hosts.
///
/// Across restarts (the persistent `file_digest_index`, review C04-11) a stat match is still not
/// a proof of identical bytes. A row is served for a file only on the same canonical path and
/// opened `(dev, ino)`, the exact `(size, mtime, ctime)` of a fresh `fstat`, rule 1 proven again
/// in this process, a local filesystem by `fstatfs` of the opened descriptor, a MAC under the
/// store key, and rule 2 checked again against the wall clock at lookup: a row whose `ctime` is
/// in the future or within `STAT_TRUST_WINDOW_NS` of now is a miss, whatever it records. A row is
/// written only when rule 2 held as hashing began, so every honest row's `ctime` is more than the
/// window older than its write time (`seen_at`). What remains assumed, and is not checked:
/// - every write to the file updates `ctime` to the kernel clock, and nothing sets an old `ctime`
///   back: root or raw block-device writes, and restores of a filesystem image or snapshot that
///   keep inode numbers and timestamps, can change bytes under an equal tuple;
/// - the wall clock is not stepped back across a recorded `ctime` (a backward step can hand a
///   later write the same `ctime`), within one process or between restarts;
/// - a `dev` number is not reused, at the same canonical path, by another filesystem holding an
///   inode with an equal tuple (a remount on another device normally only causes misses);
/// - the store's HMAC key is private to the user (the replay-authority rows' assumption).
///
/// The in-process `FILE_DIGEST_MEMO` tier relies on rules 1 and 2 at insertion: its hit needs the
/// exact tuple, so the `ctime` stayed older than the window. It does not repeat the locality check:
/// "NFS/FUSE always miss" holds for the persistent tier only.
pub(crate) const STAT_TRUST_WINDOW_NS: i128 = 2_000_000_000;

static TS_SUBSECOND_BY_DEV: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<u64, bool>>,
> = std::sync::OnceLock::new();

/// Whether `sig.dev` is proven to store sub-second timestamps (rule 1 above).
pub(crate) fn dev_records_subsecond_timestamps(sig: &OleanFileStatSig) -> bool {
    #[cfg(test)]
    if digest_test_hooks::forced_ts_granularity_ns().is_some_and(|g| g >= 1_000_000_000) {
        return false;
    }
    if !cfg!(unix) {
        return false;
    }
    let cache =
        TS_SUBSECOND_BY_DEV.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
    // A stored non-zero nanosecond field is only possible on a sub-second filesystem.
    let sampled = sig.ctime_nsec != 0 || sig.mtime_nsec != 0;
    if !sampled {
        if let Some(&known) = cache
            .lock()
            .ok()
            .and_then(|g| g.get(&sig.dev).copied())
            .as_ref()
        {
            return known;
        }
    }
    let proven = sampled || probe_subsecond_ctime(sig.dev);
    if let Ok(mut g) = cache.lock() {
        if g.len() >= 1024 {
            g.clear();
        }
        g.insert(sig.dev, proven);
    }
    proven
}

/// Probe write: a fresh file on `dev` stored with non-zero `ctime` nanoseconds (three tries,
/// as a write can legitimately land on a whole second).
pub(super) fn probe_subsecond_ctime(dev: u64) -> bool {
    (0..3).any(|_| probe_ctime_fence(dev).is_some_and(|ns| ns.rem_euclid(1_000_000_000) != 0))
}

/// Create and remove a scratch file on `dev` and return its `ctime`: every later write to a
/// file on that filesystem gets a `ctime` >= this fence. The probe only goes to the temp dir,
/// never next to the `.olean`s: that would move `LEAN_PATH` directory mtimes, which
/// `compute_search_path_oleans_digest` hashes for package directories.
pub(super) fn probe_ctime_fence(dev: u64) -> Option<i128> {
    probe_ctime_in(&std::env::temp_dir()).filter(|_| {
        fs::metadata(std::env::temp_dir()).is_ok_and(|m| OleanFileStatSig::from_meta(&m).dev == dev)
    })
}

/// Create and remove a scratch file in `dir` and return its `ctime`.
pub(super) fn probe_ctime_in(dir: &Path) -> Option<i128> {
    if !cfg!(unix) {
        return None;
    }
    let probe = dir.join(format!(
        ".turbo-lean-ts-probe-{}-{}",
        std::process::id(),
        next_tmp_id()
    ));
    let file = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe)
        .ok()?;
    let meta = file.metadata();
    let _ = fs::remove_file(&probe);
    Some(OleanFileStatSig::from_meta(&meta.ok()?).ctime_ns())
}

/// A memoized file digest: valid only for the opened object `(canonical path, dev, ino)` it was
/// read through, and only while that object's `fstat` tuple is `sig`.
#[derive(Clone)]
pub(super) struct CachedFileDigest {
    pub(super) sig: OleanFileStatSig,
    /// Keep the binary BLAKE3 output in the memo: hexadecimal encoding is only needed by
    /// callers that incorporate the digest into a closure label.
    pub(super) hash: blake3::Hash,
    pub(super) deps: Option<Vec<String>>,
    pub(super) parsed_imports: Option<(Vec<crate::module_builder::ParsedImport>, bool)>,
}

pub(super) type FileDigestKey = (PathBuf, u64, u64);

pub(super) static FILE_DIGEST_MEMO: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<FileDigestKey, CachedFileDigest>>,
> = std::sync::OnceLock::new();

/// One file's content digest, read through a single open handle.
pub(super) struct FileRead {
    /// The canonical path that was opened.
    pub(super) canon: PathBuf,
    /// `fstat` of the opened object before reading.
    pub(super) sig: OleanFileStatSig,
    pub(super) hash: String,
    /// Direct imports parsed from the same bytes (`.olean` only; `None` if unparseable).
    pub(super) deps: Option<Vec<String>>,
    pub(super) parsed_imports: Option<(Vec<crate::module_builder::ParsedImport>, bool)>,
    /// `fstat` was identical before and after the read.
    pub(super) stable: bool,
    /// The opened object had no write permission bit.
    pub(super) readonly: bool,
}

/// Digest a file through one open handle: canonicalize, open once, `fstat`, read, `fstat`
/// again. Nothing ever follows the pathname a second time, so a symlink or directory switched
/// mid-read cannot pair one object's stat tuple with another object's bytes. The memo is keyed
/// by the canonical path plus the opened object's `(dev, ino)` and filled only when both
/// `fstat` tuples are identical and the trust rule (`STAT_TRUST_WINDOW_NS`) holds. Inside a
/// `DigestIndexSession`, a memo miss consults the persistent index under the same key, tuple and
/// trust rule, and every new memo entry is also persisted.
///
/// `Ok(None)`: no such file. `Err`: not a regular file, or unreadable.
pub(super) fn read_file_digest(path: &Path) -> Result<Option<FileRead>, ()> {
    read_file_digest_opts(path, true)
}

pub(super) fn read_file_digest_opts(path: &Path, need_olean_deps: bool) -> Result<Option<FileRead>, ()> {
    use std::io::Read;
    let not_found = |e: &std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
    let canon = match fs::canonicalize(path) {
        Ok(c) => c,
        Err(e) if not_found(&e) => return Ok(None),
        Err(_) => return Err(()),
    };
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    // `canon` has no symlink left; one swapped in after `canonicalize` fails the open (`ELOOP`).
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
    }
    let mut file = match opts.open(&canon) {
        Ok(f) => f,
        Err(e) if not_found(&e) => return Ok(None),
        Err(_) => return Err(()),
    };
    let pre_meta = file.metadata().map_err(drop)?;
    if !pre_meta.is_file() {
        return Err(());
    }
    let pre = OleanFileStatSig::from_meta(&pre_meta);
    run_digest_test_hook("file_digest_after_open");
    let is_olean = canon.extension().is_some_and(|e| e == "olean");
    let parse_deps = need_olean_deps && is_olean;
    let key = (canon.clone(), pre.dev, pre.ino);
    let trusted = dev_records_subsecond_timestamps(&pre);
    let memo = FILE_DIGEST_MEMO.get_or_init(Default::default);
    if trusted {
        let hit = memo
            .lock()
            .ok()
            .and_then(|g| g.get(&key).cloned())
            .filter(|hit| hit.sig == pre && (!parse_deps || hit.deps.is_some()))
            .or_else(|| {
                // Persistent index (H-C4b): same key and full `fstat` tuple, trust rule re-checked.
                let hit = persisted_digest_lookup(&key, &pre, parse_deps, &file)?;
                if let Ok(mut g) = memo.lock() {
                    if g.len() >= 65536 {
                        g.clear();
                    }
                    g.insert(key.clone(), hit.clone());
                }
                Some(hit)
            });
        if let Some(hit) = hit {
            return Ok(Some(FileRead {
                canon,
                sig: pre,
                hash: hit.hash.to_hex().to_string(),
                deps: hit.deps,
                parsed_imports: hit.parsed_imports,
                stable: true,
                readonly: pre_meta.permissions().readonly(),
            }));
        }
    }
    let read_started_ns = wall_clock_ns();
    run_digest_test_hook("file_digest_after_stat");
    let mut bytes = Vec::with_capacity(pre.size as usize);
    file.read_to_end(&mut bytes).map_err(drop)?;
    run_digest_test_hook("file_digest_after_read");
    let post = OleanFileStatSig::from_meta(&file.metadata().map_err(drop)?);
    let hash = blake3::hash(&bytes);
    let parsed_imports = parse_deps
        .then(|| crate::module_builder::parse_olean_binary_imports(&bytes))
        .flatten();
    let deps = parsed_imports
        .as_ref()
        .map(|(imps, _)| imps.iter().map(|i| i.module.clone()).collect::<Vec<String>>());
    let stable = post == pre;
    if stable
        && (!is_olean || deps.is_some())
        && trusted
        && read_started_ns > 0
        && pre.ctime_ns() < read_started_ns - STAT_TRUST_WINDOW_NS
    {
        let entry = CachedFileDigest {
            sig: pre,
            hash,
            deps: deps.clone(),
            parsed_imports: parsed_imports.clone(),
        };
        persisted_digest_record(&key, &entry, &file);
        if let Ok(mut g) = memo.lock() {
            if g.len() >= 65536 {
                g.clear();
            }
            g.insert(key, entry);
        }
    }
    Ok(Some(FileRead {
        canon,
        sig: pre,
        hash: hash.to_hex().to_string(),
        deps,
        parsed_imports,
        stable,
        readonly: pre_meta.permissions().readonly(),
    }))
}

/// The companions Lean may load next to `<mod>.olean`, as `(tag, path)`.
pub(super) fn olean_companion_paths(olean_path: &Path) -> [(&'static str, PathBuf); 5] {
    let suffixed = |p: &Path, sfx: &str| PathBuf::from(format!("{}{}", p.display(), sfx));
    let ir = olean_path.with_extension("ir");
    [
        ("srv", suffixed(olean_path, ".server")),
        ("priv", suffixed(olean_path, ".private")),
        ("ilean", olean_path.with_extension("ilean")),
        ("ir_sig", suffixed(&ir, ".sig")),
        ("ir", ir),
    ]
}

/// Canonical digest bytes of one `.olean` and its companions, the stat tuples they were read
/// under, and its parsed direct imports (`None` when unreadable, unparseable or modified while
/// read, so the closure cannot be proven complete).
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct OleanEntryDigest {
    pub(super) bytes: Vec<u8>,
    pub(super) stats: [Option<OleanFileStatSig>; 6],
    /// Per file (`.olean`, then `olean_companion_paths` order), the BLAKE3 of its bytes.
    pub(crate) hashes: [Option<String>; 6],
    pub(super) deps: Option<Vec<String>>,
    pub(super) parsed_imports: Option<(Vec<crate::module_builder::ParsedImport>, bool)>,
    pub(super) export_only: bool,
}

pub(super) fn digest_olean_path_entry(olean_path: &Path) -> OleanEntryDigest {
    digest_olean_path_entry_tiered(olean_path, false)
}

pub(super) fn digest_olean_path_entry_tiered(
    olean_path: &Path,
    request_export_only: bool,
) -> OleanEntryDigest {
    let mut bytes = Vec::with_capacity(512);
    bytes.extend_from_slice(olean_path.to_string_lossy().as_bytes());
    bytes.push(b':');
    let mut stats: [Option<OleanFileStatSig>; 6] = Default::default();
    let mut hashes: [Option<String>; 6] = Default::default();
    let Ok(Some(main)) = read_file_digest(olean_path) else {
        bytes.extend_from_slice(b"unreadable;");
        return OleanEntryDigest {
            bytes,
            stats,
            hashes,
            deps: None,
            parsed_imports: None,
            export_only: false,
        };
    };
    let dep_is_mod = main.parsed_imports.as_ref().is_some_and(|(_, m)| *m);
    let export_only = request_export_only && dep_is_mod;
    stats[0] = Some(main.sig);
    hashes[0] = Some(main.hash.clone());
    bytes.extend_from_slice(main.hash.as_bytes());
    let mut stable = main.stable;
    for (idx, (tag, comp)) in olean_companion_paths(olean_path).iter().enumerate() {
        bytes.push(b'|');
        bytes.extend_from_slice(tag.as_bytes());
        bytes.push(b':');
        if export_only && idx < 3 {
            // Export-only `module` import (`__MODULE__` without `import all`): `.olean.server`,
            // `.olean.private`, and `.ilean` are intentionally elided so private proof/body edits
            // never mutate closure digests or evict warm Zygote / CoW pool environments.
            bytes.extend_from_slice(b"elided");
            continue;
        }
        match read_file_digest(comp) {
            Ok(Some(r)) => {
                stats[idx + 1] = Some(r.sig);
                stable &= r.stable;
                bytes.extend_from_slice(r.hash.as_bytes());
                hashes[idx + 1] = Some(r.hash);
            }
            Ok(None) => bytes.push(b'0'),
            Err(()) => {
                stable = false;
                bytes.extend_from_slice(b"err");
            }
        }
    }
    bytes.push(b';');
    OleanEntryDigest {
        bytes,
        stats,
        hashes,
        deps: main.deps.filter(|_| stable),
        parsed_imports: main.parsed_imports.filter(|_| stable),
        export_only,
    }
}

/// Compute a deterministic 256-bit BLAKE3 digest over the full transitive closure of
/// resolved `.olean` files and their companions (`.olean.server`, `.olean.private`, `.ilean`,
/// `.ir`, `.ir.sig`) for `imports_csv` along `effective_lean_path`.
pub fn compute_imported_oleans_digest(imports_csv: &str, effective_lean_path: &str) -> String {
    ClosureSnapshot::take(imports_csv, effective_lean_path, None).digest
}

#[cfg(test)]
pub(super) fn compute_imported_oleans_digest_inner(
    imports_csv: &str,
    effective_lean_path: &str,
) -> (String, bool) {
    let snap = ClosureSnapshot::take(imports_csv, effective_lean_path, None);
    (snap.digest, snap.complete)
}

pub(super) fn is_toolchain_builtin_prefix(mod_name: &str) -> bool {
    mod_name == "Init"
        || mod_name.starts_with("Init.")
        || mod_name == "Std"
        || mod_name.starts_with("Std.")
        || mod_name == "Lean"
        || mod_name.starts_with("Lean.")
        || mod_name == "Lake"
        || mod_name.starts_with("Lake.")
}

pub(crate) fn is_sysroot_lib_lean_dir(dir: &Path) -> bool {
    let check = |p: &Path| {
        p.ends_with("lib/lean")
            && p.parent().and_then(|lib| lib.parent()).is_some_and(|tc| {
                tc.join("bin/lean").is_file() || tc.join("bin/lean.exe").is_file()
            })
    };
    check(dir) || fs::canonicalize(dir).ok().is_some_and(|c| check(&c))
}

pub(crate) fn is_toolchain_dir_match(dir: &Path, toolchain_lib: Option<&Path>) -> bool {
    match toolchain_lib.filter(|p| !p.as_os_str().is_empty()) {
        Some(tc) => {
            dir == tc
                || fs::canonicalize(dir).ok().is_some_and(|c| {
                    let canon_tc = fs::canonicalize(tc).unwrap_or_else(|_| tc.to_path_buf());
                    c == canon_tc || c.starts_with(&canon_tc)
                })
        }
        None => is_sysroot_lib_lean_dir(dir),
    }
}

pub(crate) fn is_resolved_toolchain_builtin_with_githash<P: AsRef<Path>>(
    search_dirs: &[P],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
    toolchain_githash: Option<&str>,
) -> bool {
    if !is_toolchain_builtin_prefix(mod_name) {
        return false;
    }
    if let Some(tc) = toolchain_lib.filter(|p| !p.as_os_str().is_empty()) {
        let owned_gh;
        let gh = match toolchain_githash.filter(|s| !s.trim().is_empty()) {
            Some(g) => Some(g),
            None => {
                owned_gh = crate::module_builder::lean_githash_for_sysroot_lib_lean(tc);
                owned_gh.as_deref()
            }
        };
        return crate::module_builder::is_builtin_toolchain_module(tc, gh, mod_name);
    }
    if !search_dirs.iter().map(AsRef::as_ref).any(is_sysroot_lib_lean_dir) {
        return true;
    }
    search_dirs
        .iter()
        .map(AsRef::as_ref)
        .filter(|d| is_sysroot_lib_lean_dir(d))
        .any(|d| {
            let owned_gh;
            let gh = match toolchain_githash.filter(|s| !s.trim().is_empty()) {
                Some(g) => Some(g),
                None => {
                    owned_gh = crate::module_builder::lean_githash_for_sysroot_lib_lean(d);
                    owned_gh.as_deref()
                }
            };
            crate::module_builder::is_builtin_toolchain_module(d, gh, mod_name)
        })
}

pub(crate) fn is_resolved_toolchain_builtin<P: AsRef<Path>>(
    search_dirs: &[P],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
) -> bool {
    is_resolved_toolchain_builtin_with_githash(search_dirs, mod_name, toolchain_lib, None)
}

/// Resolve `mod_name` along `search_dirs` the way Lean's `findOLean` (`findWithExt`) does:
/// the first directory holding the module's root package (`<pkg>/` or `<pkg>.olean`) decides,
/// so a closure snapshot with one search root resolves every module exactly as the live
/// search path did. `None` for a toolchain builtin no other directory shadows, or for a
/// missing module.
pub(crate) fn resolve_closure_module_with_githash<P: AsRef<Path>>(
    search_dirs: &[P],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
    toolchain_githash: Option<&str>,
) -> Option<PathBuf> {
    let resolved = crate::module_builder::resolve_olean_along_search_dirs(search_dirs, mod_name);
    let rel = crate::module_builder::module_name_to_rel_slash(mod_name);
    let pkg = rel.split('/').next().unwrap_or_default();
    let root = search_dirs
        .iter()
        .map(AsRef::as_ref)
        .find(|d| d.join(pkg).is_dir() || d.join(format!("{pkg}.olean")).exists());
    if is_resolved_toolchain_builtin_with_githash(
        search_dirs,
        mod_name,
        toolchain_lib,
        toolchain_githash,
    ) && root.is_none_or(|d| is_toolchain_dir_match(d, toolchain_lib))
    {
        return None;
    }
    resolved
}

pub(crate) fn resolve_closure_module<P: AsRef<Path>>(
    search_dirs: &[P],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
) -> Option<PathBuf> {
    resolve_closure_module_with_githash(search_dirs, mod_name, toolchain_lib, None)
}

pub(super) fn split_lean_path(lean_path: &str) -> Vec<PathBuf> {
    crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(lean_path)).collect()
}

/// The imported `.olean` closure of `imports_csv`: its digest, and per module the resolved
/// path with the entry bytes and stat tuples that produced it.
pub(crate) struct ClosureSnapshot {
    pub(super) lean_path: String,
    pub(super) toolchain_lib: Option<PathBuf>,
    pub(super) digest: String,
    /// Every module resolved, parsed, and read identically twice.
    pub(super) complete: bool,
    pub(crate) entries: std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    /// Wall clock before the first read.
    pub(super) taken_at_ns: i128,
    /// Per device, the `ctime` of a probe file created after the first read: any later write
    /// to a file on that device gets a `ctime` >= this fence.
    pub(super) fences: std::collections::HashMap<u64, i128>,
    /// The private, content-addressed copy of the closure the worker imports, once verified.
    pub(crate) materialized: Option<MaterializedClosure>,
    /// Materialization read other bytes than the scan hashed.
    pub(super) materialize_changed: bool,
    /// Materialization was refused before writing (low disk space): the actionable reason.
    pub(crate) materialize_error: Option<String>,
    /// Materialization failed with an I/O error (#711: reported, no longer swallowed).
    pub(super) materialize_io_error: Option<String>,
    /// Shared `lock_blob_links` lease, held from before the first read for as long as this
    /// snapshot lives when its live closure resolves to files that share an inode with blobs
    /// (a search path through another snapshot, e.g. the CoW pool's base): a link or unlink
    /// of such an inode would move the `ctime` that `rebind` checks. Never read.
    #[allow(dead_code)]
    pub(super) live_links_lease: Option<LinksLock>,
}

/// A verified, immutable copy of a closure's non-toolchain `.olean`s and companions.
pub(crate) struct MaterializedClosure {
    /// Digest of the snapshot's manifest: per module, every file's relative name and content
    /// hash (or absence). It labels every cache the worker's env feeds.
    pub(super) label: String,
    /// The worker's only non-toolchain search root.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) dir: PathBuf,
    /// Open `O_DIRECTORY | O_CLOEXEC` handle pinning `dir` by `(dev, ino)` so Linux workers
    /// import through `/proc/self/fd/<fd>` without re-traversing mutable ancestor pathnames.
    #[cfg(target_os = "linux")]
    pub(crate) dir_fd: std::os::unix::io::OwnedFd,
    #[cfg(target_os = "linux")]
    pub(super) dir_dev_ino: (u64, u64),
    #[cfg(target_os = "linux")]
    pub(super) toolchain_lib: Option<PathBuf>,
    /// The worker's canonical `LEAN_PATH`: `dir`, then the toolchain library.
    pub(super) search_path: String,
    /// Non-root ancestor directories above `dir` (`(path, dev, ino, ctime_ns, has_subsec, check_ctime)`),
    /// used to detect ancestor rename/symlink swaps across pathname resolution.
    #[cfg(unix)]
    pub(super) ancestors: Vec<SnapshotAncestorSig>,
    #[cfg(not(unix))]
    pub(super) ancestors: Vec<(PathBuf, u64, u64, i128, bool, bool)>,
    /// Wall clock before ancestor verification (`STAT_TRUST_WINDOW_NS` fallback).
    pub(super) taken_at_ns: i128,
    /// Every directory in the snapshot tree (`dir` and all subdirectories) and the `lstat`
    /// tuple it held after being sealed read-only (`0o500`). Any directory rename/swap or
    /// link/unlink inside the tree changes a directory inode or `mtime`/`ctime`.
    pub(super) dirs: Vec<(PathBuf, OleanFileStatSig)>,
    /// Every present snapshot file and the `fstat` tuple it was verified under. Hardlinked
    /// files share the source's inode, so they must still hold this tuple after the import.
    pub(super) files: Vec<(PathBuf, OleanFileStatSig)>,
    /// `ctime` of a probe created in the snapshot root after verification, strictly newer than
    /// every recorded directory and file `ctime` (`None`: unavailable, so nothing is proven).
    pub(super) fence: Option<i128>,
    /// Shared `flock` lease on `<snapshot root>/<label>.lock`, held for as long as this run
    /// uses the snapshot: `collect_closure_snapshots` takes a non-blocking exclusive lock on
    /// that file before evicting, so an open lease keeps an active run's snapshot in place.
    /// Released when the run ends and this handle (and the fd) is dropped; never read.
    #[cfg(unix)]
    #[allow(dead_code)]
    pub(super) lease_fd: Option<std::os::unix::io::OwnedFd>,
    /// Shared `lock_blob_links` lease, held while any snapshot file shares its inode with a
    /// blob (or another snapshot), so no link or unlink moves a verified `ctime`; never read.
    #[allow(dead_code)]
    pub(super) links_lease: Option<LinksLock>,
}

#[cfg(unix)]
pub(super) fn fstatat_dir_sig(
    dir_fd: std::os::unix::io::RawFd,
    rel: &Path,
) -> Option<(OleanFileStatSig, u32)> {
    use std::os::unix::ffi::OsStrExt;
    let c_rel = if rel.as_os_str().is_empty() {
        std::ffi::CString::new(".").ok()?
    } else {
        std::ffi::CString::new(rel.as_os_str().as_bytes()).ok()?
    };
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::fstatat(dir_fd, c_rel.as_ptr(), &mut st, libc::AT_SYMLINK_NOFOLLOW) };
    if rc != 0 {
        return None;
    }
    #[allow(unused_mut)]
    let mut sig = OleanFileStatSig {
        dev: st.st_dev as u64,
        ino: st.st_ino as u64,
        mtime_sec: st.st_mtime as i64,
        mtime_nsec: st.st_mtime_nsec as i64,
        ctime_sec: st.st_ctime as i64,
        ctime_nsec: st.st_ctime_nsec as i64,
        size: st.st_size as u64,
    };
    #[cfg(test)]
    if let Some(g) = digest_test_hooks::forced_ts_granularity_ns() {
        let trunc = |sec: i64, nsec: i64| {
            let ns = ((sec as i128) * 1_000_000_000 + nsec as i128).div_euclid(g) * g;
            (
                ns.div_euclid(1_000_000_000) as i64,
                ns.rem_euclid(1_000_000_000) as i64,
            )
        };
        (sig.mtime_sec, sig.mtime_nsec) = trunc(sig.mtime_sec, sig.mtime_nsec);
        (sig.ctime_sec, sig.ctime_nsec) = trunc(sig.ctime_sec, sig.ctime_nsec);
    }
    Some((sig, st.st_mode as u32))
}

impl MaterializedClosure {
    /// `Bound` iff no snapshot directory, file, or ancestor path was mutated or swapped since
    /// verification: every snapshot directory and file still matches its verified stat tuple and
    /// `0o500` mode (both by pathname and, on Linux, relative to the pinned `dir_fd`), and
    /// every verified `ctime` predates the fence.
    pub(super) fn binding(&self) -> ClosureBinding {
        let mut ordered = self.fence.is_some();
        #[cfg(unix)]
        for (anc, dev, ino, ctime_ns, has_subsec, check_ctime) in &self.ancestors {
            use std::os::unix::fs::MetadataExt;
            let Ok(meta) = fs::symlink_metadata(anc) else {
                return ClosureBinding::Changed;
            };
            if meta.file_type().is_symlink()
                || !meta.is_dir()
                || meta.dev() != *dev
                || meta.ino() != *ino
            {
                return ClosureBinding::Changed;
            }
            // `ancestors[0]` is `<closure_cache_base>/closure-snapshots` (whose `ctime` advances
            // when sibling snapshots publish), and ancestors strictly above `closure_cache_base()`
            // (such as `<cache_root>` / `TURBO_LEAN_HOME` or `/tmp`) legitimately record new store
            // keys (`fastcheck_bins`, `.verifier_replay_hmac_key`) or sibling temp directories.
            // Only `closure_cache_base()` itself (`check_ctime == true`), isolated in
            // `<cache_root>/closure-realm` (`0o700`), enforces `ctime` invariance to catch ABA
            // swaps of `closure-snapshots` within `closure_cache_base()`.
            if *check_ctime {
                let cur_ctime = OleanFileStatSig::from_meta(&meta).ctime_ns();
                if cur_ctime != *ctime_ns {
                    return ClosureBinding::Changed;
                }
                let anc_ordered = match self.fence {
                    Some(f) if meta.dev() == self.dirs.last().map_or(0, |(_, s)| s.dev) => {
                        *ctime_ns < f
                    }
                    _ => {
                        self.taken_at_ns > 0
                            && *ctime_ns < self.taken_at_ns - STAT_TRUST_WINDOW_NS
                            && *has_subsec
                    }
                };
                ordered &= anc_ordered;
            }
        }
        #[cfg(not(unix))]
        let _ = (&self.ancestors, self.taken_at_ns);

        for (path, sig) in &self.dirs {
            let Ok(meta) = fs::symlink_metadata(path) else {
                return ClosureBinding::Changed;
            };
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if !meta.is_dir() || (meta.permissions().mode() & 0o777) != 0o500 {
                    return ClosureBinding::Changed;
                }
            }
            if OleanFileStatSig::from_meta(&meta) != *sig {
                return ClosureBinding::Changed;
            }
            #[cfg(target_os = "linux")]
            {
                use std::os::unix::io::AsRawFd;
                let Ok(rel) = path.strip_prefix(&self.dir) else {
                    return ClosureBinding::Changed;
                };
                let Some((fd_sig, fd_mode)) = fstatat_dir_sig(self.dir_fd.as_raw_fd(), rel) else {
                    return ClosureBinding::Changed;
                };
                if (fd_mode & libc::S_IFMT) != libc::S_IFDIR
                    || (fd_mode & 0o777) != 0o500
                    || fd_sig != *sig
                {
                    return ClosureBinding::Changed;
                }
            }
            ordered &= self.fence.is_some_and(|f| sig.ctime_ns() < f);
        }
        for (path, sig) in &self.files {
            let now = fs::symlink_metadata(path).map(|m| OleanFileStatSig::from_meta(&m));
            if now.as_ref().ok() != Some(sig) {
                return ClosureBinding::Changed;
            }
            #[cfg(target_os = "linux")]
            {
                use std::os::unix::io::AsRawFd;
                let Ok(rel) = path.strip_prefix(&self.dir) else {
                    return ClosureBinding::Changed;
                };
                let Some((fd_sig, fd_mode)) = fstatat_dir_sig(self.dir_fd.as_raw_fd(), rel) else {
                    return ClosureBinding::Changed;
                };
                if (fd_mode & libc::S_IFMT) != libc::S_IFREG || fd_sig != *sig {
                    return ClosureBinding::Changed;
                }
            }
            ordered &= self.fence.is_some_and(|f| sig.ctime_ns() < f);
        }
        if ordered {
            ClosureBinding::Bound
        } else {
            ClosureBinding::Unproven
        }
    }

    #[cfg(target_os = "linux")]
    pub(super) fn worker_spawn_lean_path(&self, inherited_fd: std::os::unix::io::RawFd) -> String {
        match &self.toolchain_lib {
            Some(t) => format!("/proc/self/fd/{}:{}", inherited_fd, t.display()),
            None => format!("/proc/self/fd/{}", inherited_fd),
        }
    }
}

///Whether work done between `ClosureSnapshot::take` and `rebind` read the snapshot's bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClosureBinding {
    /// Provably unchanged: the snapshot may label caches.
    Bound,
    /// A change was observed: the work read other bytes than the snapshot's.
    Changed,
    /// No change observed, but none can be excluded either.
    Unproven,
}

pub(crate) fn wall_clock_ns() -> i128 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as i128)
        .unwrap_or(0)
}

/// Build-epoch-scoped memo for incremental audit closures.
///
/// Owned by a single build's audit worker thread and dropped when the build finishes.
/// Reused live module digests and content-addressed blobs are re-validated via `symlink_metadata`
/// (regular non-symlink file, exact stat tuple, `ctime_ns < epoch_fence`). Newly materialized
/// snapshots still get independent read-only inodes (`FICLONE` or single-pass copy+hash+`fstat`)
/// so sibling snapshots never perturb one another's `st_ctime` and `MaterializedClosure::binding()`
/// invariants remain intact.
#[derive(Default)]
pub(crate) struct EpochAuditClosure {
    verified_entries: std::collections::HashMap<(String, PathBuf, bool), (OleanEntryDigest, i128)>,
    verified_blobs: std::collections::HashMap<String, (PathBuf, OleanFileStatSig, i128)>,
    blob_dir_fence: Option<i128>,
}

fn stat_olean_entry_matches(olean_path: &Path, entry: &OleanEntryDigest, fence: i128) -> bool {
    let check_slot = |path: &Path, expected: Option<OleanFileStatSig>| -> bool {
        match expected {
            Some(sig) => {
                if sig.ctime_ns() >= fence {
                    return false;
                }
                match fs::symlink_metadata(path) {
                    Ok(meta) => {
                        !meta.file_type().is_symlink()
                            && meta.is_file()
                            && OleanFileStatSig::from_meta(&meta) == sig
                    }
                    Err(_) => false,
                }
            }
            None => match fs::symlink_metadata(path) {
                Err(e) => e.kind() == std::io::ErrorKind::NotFound,
                Ok(_) => false,
            },
        }
    };
    if !check_slot(olean_path, entry.stats[0]) {
        return false;
    }
    for (idx, (_, comp)) in olean_companion_paths(olean_path).iter().enumerate() {
        if entry.export_only && idx < 3 {
            continue;
        }
        if !check_slot(comp, entry.stats[idx + 1]) {
            return false;
        }
    }
    true
}

impl ClosureSnapshot {
    /// An empty, unbound snapshot for tests that only need a value.
    #[cfg(test)]
    pub(crate) fn empty_for_test() -> Self {
        Self {
            lean_path: String::new(),
            toolchain_lib: None,
            digest: String::new(),
            complete: true,
            entries: Default::default(),
            taken_at_ns: 0,
            fences: Default::default(),
            materialized: None,
            materialize_changed: false,
            materialize_error: None,
            materialize_io_error: None,
            live_links_lease: None,
        }
    }

    /// Single pass: each module's entry is read once, and those same bytes feed both import
    /// discovery and the digest. Every entry is then re-read; if any changed meanwhile the
    /// closure was not stable and `complete` is `false`.
    pub(super) fn take(imports_csv: &str, lean_path: &str, toolchain_lib: Option<&Path>) -> Self {
        Self::take_inner(imports_csv, lean_path, toolchain_lib, None)
    }

    /// Epoch-incremental variant of `ClosureSnapshot::take` for sequential build audit batches.
    /// Modules already verified in `epoch` whose live `.olean` + companion stat tuples are
    /// unchanged and strictly ordered before the epoch fence skip redundant pass-1/pass-2 reads.
    pub(super) fn take_with_epoch(
        imports_csv: &str,
        lean_path: &str,
        toolchain_lib: Option<&Path>,
        epoch: &mut EpochAuditClosure,
    ) -> Self {
        Self::take_inner(imports_csv, lean_path, toolchain_lib, Some(epoch))
    }

    fn take_inner(
        imports_csv: &str,
        lean_path: &str,
        toolchain_lib: Option<&Path>,
        mut epoch: Option<&mut EpochAuditClosure>,
    ) -> Self {
        let anchored_res: Result<Vec<PathBuf>> = (!lean_path.contains('\0'))
            .then(|| split_lean_path(lean_path).into_iter().map(crate::module_builder::anchor_lean_path_entry).collect())
            .unwrap_or_else(|| Err(anyhow::anyhow!("invalid LEAN_PATH")));
        let (lp_valid, search_dirs) = match anchored_res {
            Ok(v) => (true, v),
            Err(_) => (false, Vec::new()),
        };
        #[cfg_attr(not(unix), allow(unused_mut))]
        let mut live_links_lease = live_closure_links_lease(&search_dirs);
        let taken_at_ns = wall_clock_ns();
        let canon_tc = toolchain_lib.and_then(|p| fs::canonicalize(p).ok());
        let tc_ref = canon_tc.as_deref().or(toolchain_lib);
        let _digest_index = DigestIndexSession::begin(
            &search_dirs.iter().cloned().chain(tc_ref.map(Path::to_path_buf)).collect::<Vec<_>>(),
        );
        let use_epoch = epoch.is_some() && !has_active_digest_test_hook();
        let root_is_module = imports_csv.split(',').any(|m| m.trim() == "__MODULE__");
        let mut entries = std::collections::BTreeMap::new();
        let mut reused_mods: std::collections::HashMap<String, i128> =
            std::collections::HashMap::new();
        let mut complete = lp_valid;
        if lp_valid && !root_is_module {
            let mut worklist: Vec<String> = imports_csv
                .split(',')
                .filter_map(|m| parse_zygote_import_entry(m).map(|e| e.0))
                .collect();
            while let Some(mod_name) = worklist.pop() {
                if entries.contains_key(&mod_name) {
                    continue;
                }
                let entry =
                    resolve_closure_module(&search_dirs, &mod_name, tc_ref).map(|olean_path| {
                        let cached = if use_epoch {
                            epoch.as_deref().and_then(|ep| {
                                ep.verified_entries
                                    .get(&(mod_name.clone(), olean_path.clone(), false))
                                    .and_then(|(cached_entry, fence)| {
                                        (cached_entry.deps.is_some()
                                            && stat_olean_entry_matches(
                                                &olean_path,
                                                cached_entry,
                                                *fence,
                                            ))
                                        .then(|| (cached_entry.clone(), *fence))
                                    })
                            })
                        } else {
                            None
                        };
                        let e = match cached {
                            Some((cached_entry, fence)) => {
                                reused_mods.insert(mod_name.clone(), fence);
                                cached_entry
                            }
                            None => digest_olean_path_entry_tiered(&olean_path, false),
                        };
                        match &e.deps {
                            Some(sub) => worklist.extend(sub.iter().cloned()),
                            None => complete = false,
                        }
                        (olean_path, e)
                    });
                complete &= entry.is_some()
                    || is_resolved_toolchain_builtin(&search_dirs, &mod_name, tc_ref);
                entries.insert(mod_name, entry);
            }
        } else {
            let mut worklist: Vec<(String, bool, bool)> = imports_csv
                .split(',')
                .filter_map(|m| {
                    parse_zygote_import_entry(m)
                        .map(|(name, _, is_meta, imp_all)| (name, imp_all, is_meta))
                })
                .collect();
            let mut vis_state: std::collections::HashMap<String, (bool, bool)> =
                std::collections::HashMap::new();
            while let Some((mod_name, req_all, req_meta)) = worklist.pop() {
                let mut eff_all = req_all;
                let mut eff_meta = req_meta;
                if let Some(&(prev_all, prev_meta)) = vis_state.get(&mod_name) {
                    if (!eff_all || prev_all)
                        && (!eff_meta || prev_meta)
                        && entries.contains_key(&mod_name)
                    {
                        continue;
                    }
                    eff_all |= prev_all;
                    eff_meta |= prev_meta;
                }
                vis_state.insert(mod_name.clone(), (eff_all, eff_meta));
                reused_mods.remove(&mod_name);
                let want_export_only = !eff_all;
                let entry =
                    resolve_closure_module(&search_dirs, &mod_name, tc_ref).map(|olean_path| {
                        let cached = if use_epoch {
                            epoch.as_deref().and_then(|ep| {
                                ep.verified_entries
                                    .get(&(mod_name.clone(), olean_path.clone(), want_export_only))
                                    .and_then(|(cached_entry, fence)| {
                                        (cached_entry.deps.is_some()
                                            && stat_olean_entry_matches(
                                                &olean_path,
                                                cached_entry,
                                                *fence,
                                            ))
                                        .then(|| (cached_entry.clone(), *fence))
                                    })
                            })
                        } else {
                            None
                        };
                        let e = match cached {
                            Some((cached_entry, fence)) => {
                                reused_mods.insert(mod_name.clone(), fence);
                                cached_entry
                            }
                            None => digest_olean_path_entry_tiered(&olean_path, want_export_only),
                        };
                        match &e.parsed_imports {
                            Some((specs, _)) => {
                                if e.export_only {
                                    for sub in specs {
                                        if sub.module == mod_name {
                                            continue;
                                        }
                                        let reachable = sub.is_exported;
                                        let c_meta = eff_meta || (reachable && sub.is_meta);
                                        if reachable || c_meta {
                                            worklist.push((sub.module.clone(), false, c_meta));
                                        }
                                    }
                                } else {
                                    for sub in specs {
                                        if sub.module != mod_name {
                                            worklist.push((
                                                sub.module.clone(),
                                                sub.import_all,
                                                eff_meta || sub.is_meta,
                                            ));
                                        }
                                    }
                                }
                            }
                            None => complete = false,
                        }
                        (olean_path, e)
                    });
                complete &= entry.is_some()
                    || is_resolved_toolchain_builtin(&search_dirs, &mod_name, tc_ref);
                entries.insert(mod_name, entry);
            }
        }

        // Only a live file that shares its inode can have its `ctime` moved by a blob link.
        #[cfg(unix)]
        if live_links_lease.is_some() {
            use std::os::unix::fs::MetadataExt;
            let shared = entries
                .values()
                .flatten()
                .any(|(p, _)| fs::metadata(p).map_or(true, |m| m.nlink() > 1));
            if !shared {
                live_links_lease = None;
            }
        }

        // Per device, a fence strictly newer than every recorded `ctime`: `ctime` comes from a
        // coarse clock, so a file written just before the snapshot may share the probe's tick
        // (then a same-tick rewrite would keep its tuple); re-probe briefly until it does not.
        let mut newest: std::collections::HashMap<u64, i128> = std::collections::HashMap::new();
        for s in entries
            .values()
            .flatten()
            .flat_map(|(_, e)| e.stats.iter().flatten())
        {
            let n = newest.entry(s.dev).or_insert(i128::MIN);
            *n = (*n).max(s.ctime_ns());
        }
        let mut fences = std::collections::HashMap::new();
        for (dev, newest_ctime) in newest {
            let mut prev: Option<i128> = None;
            for _ in 0..80 {
                match probe_ctime_fence(dev) {
                    Some(f) if f > newest_ctime => {
                        fences.insert(dev, f);
                        break;
                    }
                    Some(f) => {
                        let wait_ms = if prev == Some(f) { 10 } else { 2 };
                        prev = Some(f);
                        std::thread::sleep(std::time::Duration::from_millis(wait_ms));
                    }
                    None => break,
                }
            }
        }

        run_digest_test_hook("closure_reread");
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"turbo-zygote-olean-digest:v5:");
        hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        hasher.update(b":");
        hasher.update(lean_path.as_bytes());
        hasher.update(b"|");
        hasher.update(imports_csv.as_bytes());
        hasher.update(b"|");
        for (mod_name, entry) in &entries {
            hasher.update(b"mod:");
            hasher.update(mod_name.as_bytes());
            hasher.update(b":");
            match entry {
                Some((olean_path, e)) => {
                    hasher.update(&e.bytes);
                    let still_same = if let Some(&cached_fence) = reused_mods.get(mod_name) {
                        stat_olean_entry_matches(olean_path, e, cached_fence)
                    } else {
                        digest_olean_path_entry_tiered(olean_path, e.export_only) == *e
                    };
                    complete &= still_same;
                }
                None if is_resolved_toolchain_builtin(&search_dirs, mod_name, tc_ref) => {
                    hasher.update(b"toolchain-builtin;");
                }
                None => {
                    hasher.update(b"missing;");
                }
            }
        }
        if complete && use_epoch {
            if let Some(ep) = epoch.as_deref_mut() {
                for (mod_name, entry) in &entries {
                    if reused_mods.contains_key(mod_name) {
                        continue;
                    }
                    if let Some((olean_path, e)) = entry {
                        if e.deps.is_none() {
                            continue;
                        }
                        let Some(main_sig) = e.stats[0] else {
                            continue;
                        };
                        let Some(&dev_fence) = fences.get(&main_sig.dev) else {
                            continue;
                        };
                        let all_ordered = e.stats.iter().flatten().all(|s| {
                            fences
                                .get(&s.dev)
                                .is_some_and(|&f| s.ctime_ns() < f)
                        });
                        if all_ordered {
                            let min_fence = e
                                .stats
                                .iter()
                                .flatten()
                                .filter_map(|s| fences.get(&s.dev).copied())
                                .min()
                                .unwrap_or(dev_fence);
                            ep.verified_entries.insert(
                                (mod_name.clone(), olean_path.clone(), e.export_only),
                                (e.clone(), min_fence),
                            );
                        }
                    }
                }
            }
        }
        Self {
            lean_path: lean_path.to_string(),
            toolchain_lib: tc_ref.map(Path::to_path_buf),
            digest: hasher.finalize().to_hex().to_string(),
            complete,
            entries,
            taken_at_ns,
            fences,
            materialized: None,
            materialize_changed: false,
            materialize_error: None,
            materialize_io_error: None,
            live_links_lease,
        }
    }

    /// Copy the closure into its private snapshot directory (fail closed: on any error the
    /// snapshot stays unmaterialized and nothing is labelled by it).
    pub(super) fn materialize(&mut self, toolchain_lib: Option<&Path>) {
        if !self.complete {
            return;
        }
        run_digest_test_hook("closure_materialize");
        match materialize_closure(&self.entries, toolchain_lib) {
            Ok(m) => self.materialized = Some(m),
            Err(SnapshotError::Changed) => self.materialize_changed = true,
            Err(SnapshotError::Io(e)) => {
                self.materialize_io_error = Some(e.unwrap_or_else(|| "unknown I/O error".into()))
            }
            Err(SnapshotError::LowDisk(msg)) => self.materialize_error = Some(msg),
        }
    }

    /// Epoch-incremental variant of `ClosureSnapshot::materialize`.
    pub(super) fn materialize_with_epoch(
        &mut self,
        toolchain_lib: Option<&Path>,
        epoch: &mut EpochAuditClosure,
    ) {
        if !self.complete {
            return;
        }
        run_digest_test_hook("closure_materialize");
        match materialize_closure_with_epoch(&self.entries, toolchain_lib, epoch) {
            Ok(m) => self.materialized = Some(m),
            Err(SnapshotError::Changed) => self.materialize_changed = true,
            Err(SnapshotError::Io(e)) => {
                self.materialize_io_error = Some(e.unwrap_or_else(|| "unknown I/O error".into()))
            }
            Err(SnapshotError::LowDisk(msg)) => self.materialize_error = Some(msg),
        }
    }

    /// Drop the shared `lock_blob_links` leases of a snapshot whose `binding` and `rebind` are
    /// never read again (a long-lived CoW base entry), so it does not keep later snapshots from
    /// linking blobs. Its bytes stay immutable: a link only moves an inode's `ctime`.
    pub(super) fn release_links_lease(&mut self) {
        self.live_links_lease = None;
        if let Some(m) = self.materialized.as_mut() {
            m.links_lease = None;
        }
    }

    /// The label of the bytes the worker imports, if they are a verified snapshot.
    pub(super) fn label(&self) -> Option<&str> {
        self.materialized.as_ref().map(|m| m.label.as_str())
    }

    /// The export-visibility label of a bound full snapshot for `imports_csv`.
    ///
    /// When `imports_csv` does not enable Lean 4 `module` export-only visibility (`__MODULE__`),
    /// this equals [`Self::label`]. When `__MODULE__` is active, it projects the already-bound
    /// snapshot entries through the exact `__MODULE__` export/meta/`import all` reachability walk
    /// (eliding `.olean.server`, `.olean.private`, and `.ilean` hashes for export-only `module`
    /// entries) with zero extra disk reads or second snapshot materializations, keeping CoW base
    /// labels invariant across private proof edits while full snapshots are still kernel-replayed.
    pub(super) fn export_view_label(
        &self,
        imports_csv: &str,
        toolchain_lib: Option<&Path>,
    ) -> Option<String> {
        let _ = self.materialized.as_ref()?;
        if !self.complete {
            return None;
        }
        if !imports_csv.split(',').any(|s| s.trim() == "__MODULE__") {
            return self.label().map(String::from);
        }
        let mut worklist: Vec<(String, bool, bool)> = imports_csv
            .split(',')
            .filter_map(|m| {
                parse_zygote_import_entry(m)
                    .map(|(name, _, is_meta, imp_all)| (name, imp_all, is_meta))
            })
            .filter(|(name, _, _)| name != "__MODULE__" && !name.is_empty())
            .collect();
        let mut vis_state: std::collections::HashMap<String, (bool, bool)> =
            std::collections::HashMap::new();
        while let Some((mod_name, req_all, req_meta)) = worklist.pop() {
            let mut eff_all = req_all;
            let mut eff_meta = req_meta;
            if let Some(&(prev_all, prev_meta)) = vis_state.get(&mod_name) {
                if (!eff_all || prev_all) && (!eff_meta || prev_meta) {
                    continue;
                }
                eff_all |= prev_all;
                eff_meta |= prev_meta;
            }
            vis_state.insert(mod_name.clone(), (eff_all, eff_meta));
            match self.entries.get(&mod_name) {
                Some(Some((_, e))) => {
                    let (specs, dep_is_mod) = e.parsed_imports.as_ref()?;
                    let is_export_only = !eff_all && *dep_is_mod;
                    if is_export_only {
                        for sub in specs {
                            if sub.module == mod_name {
                                continue;
                            }
                            let reachable = sub.is_exported;
                            let c_meta = eff_meta || (reachable && sub.is_meta);
                            if reachable || c_meta {
                                worklist.push((sub.module.clone(), false, c_meta));
                            }
                        }
                    } else {
                        for sub in specs {
                            if sub.module != mod_name {
                                worklist.push((
                                    sub.module.clone(),
                                    sub.import_all,
                                    eff_meta || sub.is_meta,
                                ));
                            }
                        }
                    }
                }
                Some(None) => {}
                None => return None,
            }
        }
        let tc_canon = toolchain_lib.and_then(|p| fs::canonicalize(p).ok());
        let mut label = blake3::Hasher::new();
        label.update(b"turbo-zygote-closure-snapshot:v3:");
        label.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        label.update(b":");
        for (mod_name, entry) in &self.entries {
            let Some(&(eff_all, _)) = vis_state.get(mod_name) else {
                continue;
            };
            label.update(b"mod:");
            label.update(mod_name.as_bytes());
            let Some((src, e)) = entry else {
                label.update(b"|toolchain-builtin;");
                continue;
            };
            let canon = fs::canonicalize(src).ok()?;
            let on_toolchain = tc_canon.as_ref().is_some_and(|t| canon.starts_with(t));
            label.update(if on_toolchain { b"|tc" } else { b"|sn" });
            let dep_is_mod = e.parsed_imports.as_ref().is_some_and(|(_, m)| *m);
            let elide_priv = !eff_all && dep_is_mod;
            let rel = PathBuf::from(format!(
                "{}.olean",
                crate::module_builder::module_name_to_rel_slash(mod_name)
            ));
            let rel_names =
                std::iter::once(rel.clone()).chain(olean_companion_paths(&rel).map(|(_, p)| p));
            for (idx, (rel_name, hash)) in rel_names.zip(&e.hashes).enumerate() {
                label.update(b"|");
                label.update(rel_name.to_string_lossy().as_bytes());
                label.update(b"=");
                let effective_hash = if elide_priv && (1..=3).contains(&idx) {
                    "-"
                } else {
                    hash.as_deref().unwrap_or("-")
                };
                label.update(effective_hash.as_bytes());
            }
            label.update(b";");
        }
        Some(label.finalize().to_hex().to_string())
    }

    /// The worker's `LEAN_PATH`: the snapshot alone, or (unlabelled) the live search path.
    pub(super) fn worker_lean_path(&self) -> String {
        match &self.materialized {
            Some(m) => m.search_path.clone(),
            None => self.lean_path.clone(),
        }
    }

    /// Whether the work just done imported exactly the labelled bytes. A worker on a
    /// snapshot read only the snapshot and the toolchain: `Bound` iff no snapshot directory or
    /// file was mutated since it was verified. Without a snapshot it read the live search path:
    /// never `Bound`, and `Changed` (retry) if a change was seen.
    pub(super) fn binding(&self) -> ClosureBinding {
        if let Some(m) = &self.materialized {
            return m.binding();
        }
        match self.rebind() {
            ClosureBinding::Changed => ClosureBinding::Changed,
            _ if self.materialize_changed => ClosureBinding::Changed,
            _ => ClosureBinding::Unproven,
        }
    }

    /// Why this snapshot did not bind (#711): the unresolved modules of an incomplete walk, the
    /// first module whose `.olean` now resolves or reads differently (expected vs actual path,
    /// stat and BLAKE3), or the materialization I/O error.
    pub(crate) fn bind_failure_detail(&self, binding: ClosureBinding) -> String {
        if !self.complete {
            let missing: Vec<&str> = self
                .entries
                .iter()
                .filter(|(_, e)| e.is_none())
                .map(|(m, _)| m.as_str())
                .collect();
            return match missing.is_empty() {
                true => "incomplete closure: a module's `.olean` read differently across the two scan passes".into(),
                false => format!("incomplete closure: no `.olean` found for {missing:?} on the search path"),
            };
        }
        if let Some(e) = &self.materialize_io_error {
            return format!("I/O error while materializing the closure snapshot: {e}");
        }
        let search_dirs = split_lean_path(&self.lean_path);
        for (mod_name, entry) in &self.entries {
            let Some((path, prev)) = entry else { continue };
            let now = resolve_closure_module(&search_dirs, mod_name, self.toolchain_lib.as_deref());
            let Some(now_path) = now.clone().filter(|p| p == path) else {
                return format!(
                    "module `{mod_name}`: `{}` now resolves to {now:?}",
                    path.display()
                );
            };
            let cur = digest_olean_path_entry_tiered(&now_path, prev.export_only);
            if let Some(i) = (0..prev.stats.len())
                .find(|&i| prev.stats[i] != cur.stats[i] || prev.hashes[i] != cur.hashes[i])
            {
                return format!(
                    "module `{mod_name}` changed at `{}` (file #{i}): expected stat {:?} blake3 {:?}, actual stat {:?} blake3 {:?}",
                    path.display(), prev.stats[i], prev.hashes[i], cur.stats[i], cur.hashes[i]
                );
            }
        }
        match (
            binding,
            self.materialized.is_some(),
            self.materialize_changed,
        ) {
            (_, false, true) => {
                "a source `.olean` changed while it was copied into the snapshot".into()
            }
            (ClosureBinding::Changed, true, _) => {
                "the materialized snapshot directory changed after verification".into()
            }
            (b, _, _) => format!(
                "binding {b:?}: no change observed but none can be excluded (no ctime fence)"
            ),
        }
    }

    /// Re-read the closure after the work the snapshot labels (one pass).
    ///
    /// `Changed` if any module now resolves elsewhere, reads differently, has another stat
    /// tuple, or has a `ctime` newer than its device's probe fence. `Bound` iff every module resolves to the same path with identical entry bytes and stat
    /// tuples, and each recorded `ctime` predates a write the snapshot can order against:
    /// - the device's probe fence (strictly older), so a write after the probe would have
    ///   changed the tuple: this needs no assumption about timestamp granularity; or
    /// - with no fence (temp dir on another filesystem), the `STAT_TRUST_WINDOW_NS` rule
    ///   against `taken_at_ns` on a device with proven sub-second timestamps.
    ///
    /// The work (an import) ran after the probe, so it read exactly the snapshot's bytes,
    /// even across an A -> B -> A rewrite that restores the content.
    pub(super) fn rebind(&self) -> ClosureBinding {
        let search_dirs = split_lean_path(&self.lean_path);
        for (mod_name, entry) in &self.entries {
            let want_export = entry.as_ref().is_some_and(|(_, prev)| prev.export_only);
            let now = resolve_closure_module(&search_dirs, mod_name, self.toolchain_lib.as_deref())
                .map(|p| {
                    let e = digest_olean_path_entry_tiered(&p, want_export);
                    (p, e)
                });
            if now != *entry {
                return ClosureBinding::Changed;
            }
        }
        let stats = || {
            self.entries
                .values()
                .flatten()
                .flat_map(|(_, e)| e.stats.iter().flatten())
        };
        // Written after the probe: whatever the work read, it may not be these bytes.
        if stats().any(|s| self.fences.get(&s.dev).is_some_and(|&f| s.ctime_ns() > f)) {
            return ClosureBinding::Changed;
        }
        let window_cutoff = self.taken_at_ns - STAT_TRUST_WINDOW_NS;
        let ordered = stats().all(|s| match self.fences.get(&s.dev) {
            Some(&fence) => s.ctime_ns() < fence,
            None => {
                self.taken_at_ns > 0
                    && s.ctime_ns() < window_cutoff
                    && dev_records_subsecond_timestamps(s)
            }
        });
        if self.complete && ordered {
            ClosureBinding::Bound
        } else {
            ClosureBinding::Unproven
        }
    }
}

#[derive(Debug)]
pub(super) enum SnapshotError {
    /// A source file no longer holds the bytes the scan hashed.
    Changed,
    /// An I/O error, with its text when one was available.
    Io(Option<String>),
    /// Refused before writing: too little free disk space (the actionable message).
    LowDisk(String),
}

/// An audit closure refused for low disk space: propagated, never retried module by module.
#[derive(Debug)]
pub(crate) struct ClosureLowDisk(pub(crate) String);

impl std::fmt::Display for ClosureLowDisk {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ClosureLowDisk {}

impl From<std::io::Error> for SnapshotError {
    fn from(e: std::io::Error) -> Self {
        SnapshotError::Io(Some(e.to_string()))
    }
}

/// Snapshots kept beyond the current one before the least recently used are collected (links
/// to shared blobs: each costs its directory entries, not its bytes).
pub(super) const CLOSURE_SNAPSHOT_KEEP: usize = 32;
/// Snapshots used within this window are never collected (a pooled worker may still use one).
pub(super) const CLOSURE_SNAPSHOT_MIN_IDLE: std::time::Duration = std::time::Duration::from_secs(600);
pub(super) const CLOSURE_SNAPSHOT_USAGE_DIR: &str = ".last-used";
/// Suffix of the `flock` lease file guarding each snapshot (`<label>.lock`).
pub(super) const LOCK_SUFFIX: &str = ".lock";

thread_local! {
    /// Per-test-thread override for `closure_snapshot_root()` so ancestor-rename tests do not
    /// interfere with parallel tests sharing `TURBO_LEAN_HOME/closure-snapshots`.
    #[cfg(test)]
    pub(super) static TEST_CLOSURE_SNAPSHOT_CACHE_BASE: std::cell::RefCell<Option<PathBuf>> =
        const { std::cell::RefCell::new(None) };
}

pub(super) fn closure_cache_base() -> PathBuf {
    #[cfg(test)]
    if let Some(p) = TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| c.borrow().clone()) {
        return p;
    }
    crate::shm_cache::cache_root().join("closure-realm")
}

pub(super) fn closure_snapshot_root() -> PathBuf {
    closure_cache_base().join("closure-snapshots")
}

/// Refresh the sibling last-used timestamp for snapshot `label` without touching the sealed
/// `0o500` snapshot directory tree itself.
pub(super) fn mark_closure_snapshot_used_in(root: &Path, label: &str) -> Result<(), SnapshotError> {
    if label.is_empty() {
        return Ok(());
    }
    let usage = ensure_private_dir(&root.join(CLOSURE_SNAPSHOT_USAGE_DIR))?;
    fs::write(usage.join(label), b"")?;
    Ok(())
}

pub(super) fn mark_closure_snapshot_used(label: &str) {
    if !label.is_empty() {
        if let Ok(root) = ensure_private_dir(&closure_snapshot_root()) {
            let _ = mark_closure_snapshot_used_in(&root, label);
        }
    }
}

/// The lease file guarding snapshot `label` in `root`: a sibling of the snapshot directory.
#[cfg(unix)]
pub(super) fn closure_snapshot_lease_path(root: &Path, label: &str) -> PathBuf {
    root.join(format!("{label}.lock"))
}

/// Verify that the open descriptor `file` (`fstat`) still refers to the exact regular file
/// currently linked at `path` (`lstat`, never following symlinks). Prevents TOCTOU lock splits
/// where a collector unlinks `<label>.lock` while an acquirer sits between `open` and `flock`.
#[cfg(unix)]
fn file_matches_lstat_inode(file: &fs::File, path: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(fd_meta) = file.metadata() else {
        return false;
    };
    let Ok(path_meta) = fs::symlink_metadata(path) else {
        return false;
    };
    !path_meta.file_type().is_symlink()
        && path_meta.file_type().is_file()
        && fd_meta.dev() == path_meta.dev()
        && fd_meta.ino() == path_meta.ino()
}

/// Exclusive eviction lock guard on `<root>/<label>.lock`.
///
/// Holds `LOCK_EX` across the entire purge-and-unlink sequence so no concurrent acquirer can
/// observe an unlocked pre-unlink window; `unlink_and_release` unlinks the lock file while still
/// holding `LOCK_EX`, then drops the fd to release the lock.
#[cfg(unix)]
struct SnapshotEvictionLock {
    lock_path: PathBuf,
    _file: fs::File,
}

#[cfg(unix)]
impl SnapshotEvictionLock {
    fn try_acquire(root: &Path, label: &str, create: bool) -> Option<Self> {
        use std::os::unix::fs::OpenOptionsExt;
        use std::os::unix::io::AsRawFd;
        if label.is_empty() || !label.bytes().all(|b| b.is_ascii_alphanumeric()) {
            return None;
        }
        let lock_path = closure_snapshot_lease_path(root, label);
        for _ in 0..8u8 {
            let mut opts = fs::OpenOptions::new();
            opts.read(true)
                .write(true)
                .create(create)
                .truncate(false)
                .mode(0o600)
                .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
            let file = opts.open(&lock_path).ok()?;
            if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
                return None;
            }
            if file_matches_lstat_inode(&file, &lock_path) {
                return Some(Self {
                    lock_path,
                    _file: file,
                });
            }
            // The lock file was unlinked or replaced between `open` and `flock`; retry against
            // the current directory entry.
            drop(file);
        }
        None
    }

    /// Unlink `<label>.lock` while still holding `LOCK_EX`, then release `LOCK_EX` on drop.
    fn unlink_and_release(self) {
        let _ = fs::remove_file(&self.lock_path);
        drop(self._file);
    }
}

/// Acquire a shared `flock` lease on snapshot `label` in `root`, held for the lifetime of the
/// returned fd: `collect_closure_snapshots` takes an exclusive `flock` across purge-and-unlink,
/// so an active run never loses its snapshot to a concurrent worker's collection pass.
///
/// After acquiring `LOCK_SH`, compares `fstat(fd)` `(dev, ino)` against `lstat(path)` and
/// retries if a racing collector unlinked or replaced `<label>.lock` between `open` and `flock`.
/// Best-effort by design: `None` (no lease) when the lock file cannot be created or is briefly
/// contended, and the run then relies on the `.last-used` idle window alone.
#[cfg(unix)]
pub(super) fn acquire_closure_snapshot_lease(
    root: &Path,
    label: &str,
) -> Option<std::os::unix::io::OwnedFd> {
    use std::os::unix::fs::OpenOptionsExt;
    use std::os::unix::io::AsRawFd;
    if label.is_empty() || !label.bytes().all(|b| b.is_ascii_alphanumeric()) {
        return None;
    }
    let lock_path = closure_snapshot_lease_path(root, label);
    for attempt in 0..16u32 {
        let file = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&lock_path)
            .ok()?;
        run_digest_test_hook("closure_lease_after_open");
        if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_SH | libc::LOCK_NB) } != 0 {
            return None;
        }
        run_digest_test_hook("closure_lease_after_flock");
        if file_matches_lstat_inode(&file, &lock_path) {
            return Some(std::os::unix::io::OwnedFd::from(file));
        }
        // `<label>.lock` was unlinked or replaced while we were acquiring the shared lock;
        // drop our fd on the stale inode and retry against the live path.
        drop(file);
        if attempt >= 4 {
            std::thread::yield_now();
        }
    }
    None
}

/// Whether snapshot `label` in `root` is currently leased by an active run: opens `<label>.lock`
/// without `O_CREAT` (never creating stray `.lock` files on a read-only probe) and checks
/// whether a non-blocking exclusive `flock` is contended on the currently linked inode.
#[cfg(all(unix, test))]
pub(super) fn closure_snapshot_lease_held(root: &Path, label: &str) -> bool {
    use std::os::unix::fs::OpenOptionsExt;
    use std::os::unix::io::AsRawFd;
    if label.is_empty() || !label.bytes().all(|b| b.is_ascii_alphanumeric()) {
        return false;
    }
    let lock_path = closure_snapshot_lease_path(root, label);
    for _ in 0..8u8 {
        let file = match fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&lock_path)
        {
            Ok(f) => f,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return false,
            Err(_) => return true,
        };
        if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } != 0 {
            return true;
        }
        if file_matches_lstat_inode(&file, &lock_path) {
            return false;
        }
        drop(file);
    }
    true
}

/// Create `dir` (and any missing parent components) with mode `0o700` from birth, require a
/// real directory owned by us, and enforce `0o700` on `dir` and our `cache_root()` hierarchy.
pub(super) fn ensure_private_dir(dir: &Path) -> Result<PathBuf, SnapshotError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
        let uid = unsafe { libc::geteuid() };
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(dir)?;
        let cache_base = closure_cache_base();
        let mut cur = Some(dir);
        while let Some(p) = cur {
            if p == dir || p == cache_base || p.starts_with(&cache_base) {
                let m = fs::symlink_metadata(p)?;
                if !m.is_dir() || m.uid() != uid {
                    return Err(SnapshotError::Io(None));
                }
                if m.mode() & 0o077 != 0 {
                    fs::set_permissions(p, fs::Permissions::from_mode(0o700))?;
                }
            }
            if p == cache_base {
                break;
            }
            cur = p.parent();
        }
        let canon = fs::canonicalize(dir)?;
        let meta = fs::symlink_metadata(&canon)?;
        if !meta.is_dir() || meta.uid() != uid {
            return Err(SnapshotError::Io(None));
        }
        if meta.mode() & 0o077 != 0 {
            fs::set_permissions(&canon, fs::Permissions::from_mode(0o700))?;
        }
        Ok(canon)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(SnapshotError::Io(None))
    }
}

#[cfg(unix)]
pub(super) type SnapshotAncestorSig = (PathBuf, u64, u64, i128, bool, bool);

/// Record every non-root ancestor directory above canonical `dir`
/// (`(path, dev, ino, ctime_ns, has_subsec, check_ctime)`), rejecting symlinks or non-directory
/// components. `check_ctime` is enabled for private snapshot-realm ancestors at or below
/// `canon_cache_base` above `closure-snapshots` (`depth > 0`), without pinning shared `<cache_root>`
/// or `/tmp` directory `ctime`s.
#[cfg(unix)]
pub(super) fn stat_snapshot_ancestors(
    dir: &Path,
    canon_cache_base: &Path,
) -> Result<Vec<SnapshotAncestorSig>, SnapshotError> {
    use std::os::unix::fs::MetadataExt;
    let mut out = Vec::new();
    let mut cur = dir.parent();
    let mut depth = 0usize;
    while let Some(p) = cur {
        if p == Path::new("/") || p.as_os_str().is_empty() {
            break;
        }
        let meta = fs::symlink_metadata(p)?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(SnapshotError::Changed);
        }
        let sig = OleanFileStatSig::from_meta(&meta);
        let subsec = dev_records_subsecond_timestamps(&sig);
        let check_ctime = depth > 0 && p.starts_with(canon_cache_base);
        out.push((
            p.to_path_buf(),
            meta.dev(),
            meta.ino(),
            sig.ctime_ns(),
            subsec,
            check_ctime,
        ));
        depth += 1;
        cur = p.parent();
    }
    Ok(out)
}

#[cfg(not(unix))]
pub(super) fn stat_snapshot_ancestors(
    dir: &Path,
    canon_cache_base: &Path,
) -> Result<Vec<(PathBuf, u64, u64, i128, bool, bool)>, SnapshotError> {
    let _ = (dir, canon_cache_base);
    Err(SnapshotError::Io(None))
}

#[cfg(target_os = "linux")]
pub(super) fn snapshot_ancestors_still_match(
    before: &[SnapshotAncestorSig],
    after: &[SnapshotAncestorSig],
) -> bool {
    before.len() == after.len()
        && before.iter().zip(after.iter()).all(|(b, a)| {
            b.0 == a.0 && b.1 == a.1 && b.2 == a.2 && b.5 == a.5 && (!b.5 || b.3 == a.3)
        })
}

#[cfg(target_os = "linux")]
pub(super) fn open_pinned_snapshot_dir(
    dir: &Path,
    expected_root_sig: &OleanFileStatSig,
) -> Result<(std::os::unix::io::OwnedFd, (u64, u64)), SnapshotError> {
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::io::FromRawFd;
    let c_dir =
        std::ffi::CString::new(dir.as_os_str().as_bytes()).map_err(|_| SnapshotError::Io(None))?;
    let raw = unsafe {
        libc::open(
            c_dir.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW,
        )
    };
    if raw < 0 {
        return Err(SnapshotError::Changed);
    }
    let fd = unsafe { std::os::unix::io::OwnedFd::from_raw_fd(raw) };
    let Some((fd_sig, fd_mode)) = fstatat_dir_sig(raw, Path::new("")) else {
        return Err(SnapshotError::Changed);
    };
    if (fd_mode & libc::S_IFMT) != libc::S_IFDIR
        || (fd_mode & 0o777) != 0o500
        || fd_sig != *expected_root_sig
    {
        return Err(SnapshotError::Changed);
    }
    Ok((fd, (fd_sig.dev, fd_sig.ino)))
}

/// Collect every directory in `dir` (post-order: children before parents, ending at `dir`),
/// rejecting symlinks or non-directory entries.
pub(super) fn collect_snapshot_dirs_postorder(
    dir: &Path,
    out: &mut Vec<PathBuf>,
) -> Result<(), SnapshotError> {
    let meta = fs::symlink_metadata(dir)?;
    if !meta.is_dir() {
        return Err(SnapshotError::Changed);
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let emeta = fs::symlink_metadata(&path)?;
        if emeta.file_type().is_symlink() {
            return Err(SnapshotError::Changed);
        }
        if emeta.is_dir() {
            collect_snapshot_dirs_postorder(&path, out)?;
        }
    }
    out.push(dir.to_path_buf());
    Ok(())
}

/// Seal every directory in `dir` to `0o500` (if not already `0o500`) and return their verified
/// `(path, OleanFileStatSig)` tuples. Avoiding redundant `chmod` on already-`0o500` directories
/// keeps `ctime` untouched across repeated snapshot hits.
pub(super) fn seal_and_stat_snapshot_dirs(
    dir: &Path,
) -> Result<Vec<(PathBuf, OleanFileStatSig)>, SnapshotError> {
    let mut dirs = Vec::new();
    collect_snapshot_dirs_postorder(dir, &mut dirs)?;
    let mut out = Vec::with_capacity(dirs.len());
    for d in dirs {
        let mut meta = fs::symlink_metadata(&d)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            if (meta.permissions().mode() & 0o777) != 0o500 {
                fs::set_permissions(&d, fs::Permissions::from_mode(0o500))?;
                meta = fs::symlink_metadata(&d)?;
            }
        }
        out.push((d, OleanFileStatSig::from_meta(&meta)));
    }
    Ok(out)
}

/// Restore owner write permissions (`0o700`) on a sealed snapshot tree before removing it.
pub(crate) fn purge_snapshot_dir(dir: &Path) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fn unseal_rec(p: &Path) {
            let Ok(meta) = fs::symlink_metadata(p) else {
                return;
            };
            if meta.is_dir() {
                let _ = fs::set_permissions(p, fs::Permissions::from_mode(0o700));
                if let Ok(rd) = fs::read_dir(p) {
                    for e in rd.flatten() {
                        unseal_rec(&e.path());
                    }
                }
            }
        }
        unseal_rec(dir);
    }
    let _ = fs::remove_dir_all(dir);
}

/// Materialize the non-toolchain part of a closure as `<root>/<label>/` and verify it.
///
/// Every file comes from a private content-addressed blob (`<root>/blobs/<blake3>`): a copy
/// of the resolved source (a reflink where the filesystem supports one), re-hashed through
/// its own handle before it is published read-only under its hash; snapshot files reflink
/// or (`place_snapshot_file`) hardlink it, so it is the only copy. Blobs are never hardlinked
/// to mutable sources: Lean `mmap`s `.olean`s, and an in-place rewrite of a shared inode
/// would reach a cached env's untouched pages. Whatever the source path does after the
/// copy (rewritten, renamed over, symlink retargeted, a shadow appearing earlier on the
/// search path) the worker only sees verified blobs. The tree is published by an atomic
/// `rename` and re-verified on every use (cheaply, through the `fstat`-keyed memo), including
/// the absence of every companion the source lacks; `MaterializedClosure::binding` re-proves
/// after the import that no snapshot file was written. Modules resolved inside
/// `toolchain_lib` stay on the toolchain's search path; their hashes are part of the label.
pub(super) fn materialize_closure(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
) -> Result<MaterializedClosure, SnapshotError> {
    materialize_closure_inner(entries, toolchain_lib, None)
}

pub(super) fn materialize_closure_with_epoch(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
    epoch: &mut EpochAuditClosure,
) -> Result<MaterializedClosure, SnapshotError> {
    materialize_closure_inner(entries, toolchain_lib, Some(epoch))
}

fn materialize_closure_inner(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
    mut epoch: Option<&mut EpochAuditClosure>,
) -> Result<MaterializedClosure, SnapshotError> {
    let toolchain_lib = toolchain_lib.and_then(|p| fs::canonicalize(p).ok());
    // (relative name, expected hash or absent, source path)
    let mut files: Vec<(PathBuf, Option<String>, PathBuf)> = Vec::new();
    let mut label = blake3::Hasher::new();
    label.update(b"turbo-zygote-closure-snapshot:v3:");
    label.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    label.update(b":");
    for (mod_name, entry) in entries {
        label.update(b"mod:");
        label.update(mod_name.as_bytes());
        let Some((src, e)) = entry else {
            label.update(b"|toolchain-builtin;");
            continue;
        };
        let canon = fs::canonicalize(src).map_err(|_| SnapshotError::Changed)?;
        let on_toolchain = toolchain_lib.as_ref().is_some_and(|t| canon.starts_with(t));
        label.update(if on_toolchain { b"|tc" } else { b"|sn" });
        let rel = PathBuf::from(format!(
            "{}.olean",
            crate::module_builder::module_name_to_rel_slash(mod_name)
        ));
        let rel_names =
            std::iter::once(rel.clone()).chain(olean_companion_paths(&rel).map(|(_, p)| p));
        let src_names =
            std::iter::once(src.clone()).chain(olean_companion_paths(src).map(|(_, p)| p));
        for ((rel_name, src_name), hash) in rel_names.zip(src_names).zip(&e.hashes) {
            label.update(b"|");
            label.update(rel_name.to_string_lossy().as_bytes());
            label.update(b"=");
            label.update(hash.as_deref().unwrap_or("-").as_bytes());
            if !on_toolchain {
                files.push((rel_name, hash.clone(), src_name));
            }
        }
        label.update(b";");
    }
    let label = label.finalize().to_hex().to_string();
    let root = ensure_private_dir(&closure_snapshot_root())?;
    let dir = root.join(&label);
    let search_path = match &toolchain_lib {
        Some(t) => format!("{}:{}", dir.display(), t.display()),
        None => dir.to_string_lossy().to_string(),
    };
    // Re-hash every snapshot file through its own handle; return the verified tuples.
    let verify = |dir: &Path| -> Result<Vec<(PathBuf, OleanFileStatSig)>, SnapshotError> {
        let verify_one = |(rel, hash, _): &(PathBuf, Option<String>, PathBuf)|
         -> Result<Option<(PathBuf, OleanFileStatSig)>, SnapshotError> {
            let path = dir.join(rel);
            match read_file_digest_opts(&path, false).map_err(|_| SnapshotError::Io(None))? {
                // Opened by its canonical path: a symlink inside the snapshot is not ours. A
                // writable file is not sealed: its inode may be shared with a blob.
                Some(r)
                    if Some(&r.hash) == hash.as_ref()
                        && r.stable
                        && r.canon == path
                        && r.readonly =>
                {
                    Ok(Some((path, r.sig)))
                }
                None if hash.is_none() => Ok(None),
                _ => Err(SnapshotError::Changed),
            }
        };
        let verified = par_try_map(files.len(), |idx| verify_one(&files[idx]))?;
        Ok(verified.into_iter().flatten().collect())
    };
    let finish = |verified_dirs: Vec<(PathBuf, OleanFileStatSig)>,
                  verified_files: Vec<(PathBuf, OleanFileStatSig)>,
                  links_lease: Option<LinksLock>|
     -> Result<MaterializedClosure, SnapshotError> {
        let _ = ensure_private_dir(&root.join(CLOSURE_BLOB_DIR))?;
        let fence_probe_dir = ensure_private_dir(&root.join(CLOSURE_SNAPSHOT_USAGE_DIR))?;
        let canon_cache_base = root.parent().unwrap_or(&root);
        let taken_at_ns = wall_clock_ns();
        let ancestors = stat_snapshot_ancestors(&dir, canon_cache_base)?;
        #[cfg(target_os = "linux")]
        let (dir_fd, dir_dev_ino) = {
            let (_, root_sig) = verified_dirs.last().ok_or(SnapshotError::Changed)?;
            let (fd, dev_ino) = open_pinned_snapshot_dir(&dir, root_sig)?;
            if !snapshot_ancestors_still_match(
                &ancestors,
                &stat_snapshot_ancestors(&dir, canon_cache_base)?,
            ) {
                return Err(SnapshotError::Changed);
            }
            (fd, dev_ino)
        };
        let mut newest = verified_dirs
            .iter()
            .chain(&verified_files)
            .map(|(_, s)| s.ctime_ns())
            .max()
            .unwrap_or(i128::MIN);
        let root_dev = verified_dirs.last().map_or(0, |(_, s)| s.dev);
        for (_, adev, _, actime, _, check_ctime) in &ancestors {
            if *check_ctime && *adev == root_dev {
                newest = newest.max(*actime);
            }
        }
        let fence = fence_after_in(&fence_probe_dir, newest);
        // Hold a shared lease on this snapshot for the lifetime of the returned handle: an
        // active run's snapshot must not be evicted by a concurrent worker's collection pass
        // merely because its `.last-used` marker went idle while the run still needs it.
        #[cfg(unix)]
        let lease_fd = acquire_closure_snapshot_lease(&root, &label);
        // The blob-link lease is needed only while a snapshot file shares its inode: a private
        // copy (one link) never gains another name, as nothing links to a snapshot file.
        #[cfg(unix)]
        let links_lease = links_lease.filter(|_| {
            use std::os::unix::fs::MetadataExt;
            verified_files
                .iter()
                .any(|(p, _)| fs::symlink_metadata(p).map_or(true, |m| m.nlink() > 1))
        });
        Ok(MaterializedClosure {
            fence,
            label: label.clone(),
            dir: dir.clone(),
            #[cfg(target_os = "linux")]
            dir_fd,
            #[cfg(target_os = "linux")]
            dir_dev_ino,
            #[cfg(target_os = "linux")]
            toolchain_lib: toolchain_lib.clone(),
            search_path: search_path.clone(),
            ancestors,
            taken_at_ns,
            dirs: verified_dirs,
            files: verified_files,
            #[cfg(unix)]
            lease_fd,
            links_lease,
        })
    };
    let blobs = ensure_private_dir(&root.join(CLOSURE_BLOB_DIR))?;
    if dir.is_dir() {
        // Verified under the shared `lock_blob_links` lease, kept while the handle lives.
        let links_lease = lock_blob_links(&blobs, false);
        if let Ok(verified_files) = verify(&dir) {
            if let Ok(verified_dirs) = seal_and_stat_snapshot_dirs(&dir) {
                mark_closure_snapshot_used_in(&root, &label)?;
                if let Ok(mat) = finish(verified_dirs, verified_files, links_lease) {
                    return Ok(mat);
                }
            }
        }
        // Not what its name says (tampered bytes or permissions, or partially collected):
        // move it aside (its files may share blob inodes) and rebuild it.
        retire_snapshot_dir(&root, &dir);
    }
    let use_epoch_fastpath = epoch.is_some() && !has_active_digest_test_hook();
    let tmp = root.join(format!(".tmp-{}-{}", std::process::id(), next_tmp_id()));
    let copy_jobs: Vec<CopyJob<'_>> = files
        .iter()
        .filter_map(|(rel, hash, src)| {
            let hash = hash.as_deref()?;
            let (len, dev) = fs::metadata(src)
                .map_or((0, 0), |m| (m.len(), OleanFileStatSig::from_meta(&m).dev));
            Some((rel.as_path(), hash, src.as_path(), tmp.join(rel), len, dev))
        })
        .collect();
    let closure_bytes: u64 = copy_jobs.iter().map(|j| j.4).sum();
    let mut need = missing_blob_bytes(&blobs, &copy_jobs, reflinks_into);
    if use_epoch_fastpath {
        need += closure_bytes;
    }
    check_closure_disk_space(&blobs, need)?;
    let mut preverified_sigs: Option<std::collections::HashMap<PathBuf, OleanFileStatSig>> = None;
    // `LOCK_EX` on the blob links while this run links blobs into `tmp`.
    let mut links: Option<LinksLock> = None;
    let built = (|| -> Result<(), SnapshotError> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&tmp)?;
        }
        #[cfg(not(unix))]
        fs::create_dir(&tmp)?;
        let parents: std::collections::BTreeSet<&Path> = copy_jobs
            .iter()
            .filter_map(|(_, _, _, dst, ..)| dst.parent().filter(|p| *p != tmp))
            .collect();
        for parent in parents {
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                fs::DirBuilder::new()
                    .recursive(true)
                    .mode(0o700)
                    .create(parent)?;
            }
            #[cfg(not(unix))]
            fs::create_dir_all(parent)?;
        }
        if use_epoch_fastpath {
            // Resolve/populate epoch-verified blobs first so the parallel copy+hash stage
            // never re-reads already-verified blobs or takes locks.
            let ep = epoch.as_deref_mut().expect("use_epoch_fastpath requires epoch");
            let mut resolved_blobs: Vec<(PathBuf, Option<OleanFileStatSig>)> =
                Vec::with_capacity(copy_jobs.len());
            let mut newly_verified: Vec<(String, PathBuf, OleanFileStatSig)> = Vec::new();
            for &(_, hash, src, ..) in &copy_jobs {
                let hit = ep.verified_blobs.get(hash).and_then(|(p, sig, fence)| {
                    if sig.ctime_ns() >= *fence {
                        return None;
                    }
                    let meta = fs::symlink_metadata(p).ok()?;
                    (!meta.file_type().is_symlink()
                        && meta.is_file()
                        && meta.permissions().readonly()
                        && OleanFileStatSig::from_meta(&meta) == *sig)
                    .then(|| (p.clone(), Some(*sig)))
                });
                if let Some(found) = hit {
                    resolved_blobs.push(found);
                } else {
                    let blob = ensure_closure_blob(&blobs, hash, src)?;
                    let sig_opt = fs::symlink_metadata(&blob).ok().and_then(|meta| {
                        (!meta.file_type().is_symlink()
                            && meta.is_file()
                            && meta.permissions().readonly())
                        .then(|| OleanFileStatSig::from_meta(&meta))
                    });
                    if let Some(sig) = sig_opt {
                        newly_verified.push((hash.to_string(), blob.clone(), sig));
                    }
                    resolved_blobs.push((blob, None));
                }
            }
            if !newly_verified.is_empty() {
                let newest_blob_ctime = newly_verified
                    .iter()
                    .map(|(_, _, s)| s.ctime_ns())
                    .max()
                    .unwrap_or(i128::MIN);
                let fence = match ep.blob_dir_fence {
                    Some(f) if f > newest_blob_ctime => Some(f),
                    _ => fence_after_in(&blobs, newest_blob_ctime),
                };
                if let Some(f) = fence {
                    ep.blob_dir_fence = Some(f);
                    for (h, p, s) in newly_verified {
                        if s.ctime_ns() < f {
                            ep.verified_blobs.insert(h, (p, s, f));
                        }
                    }
                }
            }
            // Private copies: the epoch memo keys on `ctime`, which linking blobs would move.
            let sigs = par_try_map(copy_jobs.len(), |idx| {
                let (_, hash, _, ref dst, ..) = copy_jobs[idx];
                let (ref blob, blob_sig) = resolved_blobs[idx];
                copy_and_verify_snapshot_blob(blob, blob_sig, hash, dst)
            })?;
            let rels = copy_jobs.iter().map(|(rel, ..)| rel.to_path_buf());
            let sig_map = rels.zip(sigs).collect();
            preverified_sigs = Some(sig_map);
            return Ok(());
        }
        // Phase 1, unlocked: even immutable sources need a sealed realm inode.
        // Linking a live source would change the ctime checked by rebind().
        let made = par_try_map(copy_jobs.len(), |idx| {
            let (_, hash, src, ..) = copy_jobs[idx];
            ensure_closure_blob(&blobs, hash, src)
        })?;
        // Phase 2: clone those bytes, or link them under `LOCK_EX`; copy them only while a
        // live closure holds that lock shared.
        links = lock_blob_links(&blobs, true);
        let first_blob = made.first();
        let reflinks = first_blob.is_some_and(|b| reflinks_into(b, &blobs));
        if links.is_none() && !reflinks {
            check_closure_disk_space(&blobs, closure_bytes)?;
        }
        let linked = links.is_some();
        par_try_map(copy_jobs.len(), |idx| {
            let (_, hash, src, ref dst, ..) = copy_jobs[idx];
            let blob = &made[idx];
            place_snapshot_file(&blobs, hash, src, blob, dst, linked, reflinks)
        })?;
        Ok(())
    })();
    if let Err(e) = built {
        purge_snapshot_dir(&tmp);
        return Err(e);
    }
    let verify_preverified = |dir: &Path,
                              sigs: &std::collections::HashMap<PathBuf, OleanFileStatSig>|
     -> Result<Vec<(PathBuf, OleanFileStatSig)>, SnapshotError> {
        let mut verified = Vec::with_capacity(files.len());
        for (rel, hash, _) in &files {
            let path = dir.join(rel);
            match hash {
                Some(_) => {
                    let Some(&expected_sig) = sigs.get(rel) else {
                        return Err(SnapshotError::Changed);
                    };
                    let meta = fs::symlink_metadata(&path).map_err(|_| SnapshotError::Changed)?;
                    if meta.file_type().is_symlink()
                        || !meta.is_file()
                        || !meta.permissions().readonly()
                        || OleanFileStatSig::from_meta(&meta) != expected_sig
                    {
                        return Err(SnapshotError::Changed);
                    }
                    verified.push((path, expected_sig));
                }
                None => match fs::symlink_metadata(&path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                    _ => return Err(SnapshotError::Changed),
                },
            }
        }
        Ok(verified)
    };
    let published = fs::rename(&tmp, &dir).is_ok();
    if !published {
        // Published concurrently by another request: use that one if it verifies.
        purge_snapshot_dir(&tmp);
    }
    // Release `LOCK_EX` (the collection retakes it), then verify under the shared lease.
    drop(links);
    mark_closure_snapshot_used_in(&root, &label)?;
    collect_closure_snapshots(&root, &label);
    let links_lease = lock_blob_links(&blobs, false);
    let verified = match (&preverified_sigs, published) {
        (Some(sigs), true) => seal_and_stat_snapshot_dirs(&dir)
            .and_then(|vd| verify_preverified(&dir, sigs).map(|vf| (vd, vf))),
        _ => verify(&dir).and_then(|vf| seal_and_stat_snapshot_dirs(&dir).map(|vd| (vd, vf))),
    };
    let (verified_dirs, verified_files) = match verified {
        Ok(pair) => pair,
        Err(e) => {
            retire_snapshot_dir(&root, &dir);
            return Err(e);
        }
    };
    finish(verified_dirs, verified_files, links_lease)
}

pub(super) const CLOSURE_BLOB_DIR: &str = "blobs";

/// Least headroom a materialization leaves free beyond the bytes it writes.
pub(super) const CLOSURE_MIN_HEADROOM: u64 = 512 << 20;

/// The refusal, if any, to write `need` bytes into `dir` with `avail` free: below
/// `need + max(need / 10, CLOSURE_MIN_HEADROOM)`; nothing to write is never refused.
pub(super) fn closure_disk_refusal(dir: &Path, avail: u64, need: u64) -> Option<String> {
    const MIB: u64 = 1 << 20;
    let headroom = (need / 10).max(CLOSURE_MIN_HEADROOM);
    (need > 0 && avail < need.saturating_add(headroom)).then(|| {
        format!(
            "not enough free disk space to snapshot the import closure: it needs {} MiB plus \
             {} MiB of headroom in {} but only {} MiB are free; free some space, or set \
             TURBO_LEAN_CACHE_DIR to a cache on a larger filesystem",
            need.div_ceil(MIB),
            headroom.div_ceil(MIB),
            dir.display(),
            avail / MIB
        )
    })
}

// Relative name, hash, source, destination, source length and device.
type CopyJob<'a> = (&'a Path, &'a str, &'a Path, PathBuf, u64, u64);

fn missing_blob_bytes(
    blobs: &Path,
    jobs: &[CopyJob<'_>],
    can_clone: impl Fn(&Path, &Path) -> bool,
) -> u64 {
    let mut clones = std::collections::HashMap::new();
    let mut need = 0;
    for &(_, hash, src, _, len, dev) in jobs {
        if fs::symlink_metadata(blobs.join(hash)).is_err()
            && !*clones.entry(dev).or_insert_with(|| can_clone(src, blobs))
        {
            need += len;
        }
    }
    need
}

/// `closure_disk_refusal` against the free space of `dir`'s filesystem.
fn check_closure_disk_space(dir: &Path, need: u64) -> Result<(), SnapshotError> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStrExt;
        let c_dir = std::ffi::CString::new(dir.as_os_str().as_bytes())
            .map_err(|_| SnapshotError::Io(None))?;
        let mut st = std::mem::MaybeUninit::<libc::statvfs>::uninit();
        if need > 0 && unsafe { libc::statvfs(c_dir.as_ptr(), st.as_mut_ptr()) } == 0 {
            let st = unsafe { st.assume_init() };
            let avail = (st.f_bavail as u64).saturating_mul(st.f_frsize as u64);
            if let Some(msg) = closure_disk_refusal(dir, avail, need) {
                return Err(SnapshotError::LowDisk(msg));
            }
        }
    }
    let _ = (dir, need);
    Ok(())
}

#[cfg(unix)]
pub(super) type LinksLock = std::os::unix::io::OwnedFd;
#[cfg(not(unix))]
pub(super) type LinksLock = ();

/// `flock` on the blob directory: linking or unlinking a blob inode moves the `ctime` that
/// `MaterializedClosure::binding` checks, so it takes `LOCK_EX` (`exclusive`, never waited
/// for) while a closure sharing an inode holds `LOCK_SH` from before it verifies until dropped.
pub(super) fn lock_blob_links(blobs: &Path, exclusive: bool) -> Option<LinksLock> {
    #[cfg(unix)]
    {
        use std::os::unix::{fs::OpenOptionsExt, io::AsRawFd};
        let dir = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_CLOEXEC)
            .open(blobs)
            .ok()?;
        let op = if exclusive {
            libc::LOCK_EX | libc::LOCK_NB
        } else {
            libc::LOCK_SH
        };
        loop {
            if unsafe { libc::flock(dir.as_raw_fd(), op) } == 0 {
                return Some(dir.into());
            }
            if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
                return None;
            }
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (blobs, exclusive);
        None
    }
}

/// The shared `lock_blob_links` lease for a closure about to be read through `search_dirs`, if
/// one of them lies in the snapshot realm (whose files may be links of blobs). Taken before
/// the first read, it keeps any run from linking a blob, so moving a `ctime` the closure
/// records, until it is dropped: such a run, the closure's own materialization included,
/// clones or copies instead.
fn live_closure_links_lease<P: AsRef<Path>>(search_dirs: &[P]) -> Option<LinksLock> {
    let root = closure_snapshot_root();
    let realm = fs::canonicalize(&root).ok()?;
    search_dirs
        .iter()
        .any(|d| fs::canonicalize(d.as_ref()).is_ok_and(|c| c.starts_with(&realm)))
        .then(|| lock_blob_links(&root.join(CLOSURE_BLOB_DIR), false))
        .flatten()
}

/// Move a snapshot that failed verification out of the way without unlinking anything (its
/// files may share blob inodes): the collector purges it under `LOCK_EX`.
fn retire_snapshot_dir(root: &Path, dir: &Path) {
    let aside = root.join(format!(
        ".tmp-retired-{}-{}",
        std::process::id(),
        next_tmp_id()
    ));
    let _ = fs::rename(dir, aside);
}

/// `job(i)` for every `i < n`, on up to 8 threads once `n >= 32` (serially while a digest test
/// hook is active), stopping at the first error.
fn par_try_map<T: Send>(
    n: usize,
    job: impl Fn(usize) -> Result<T, SnapshotError> + Sync,
) -> Result<Vec<T>, SnapshotError> {
    let par_workers = if n >= 32 && !has_active_digest_test_hook() {
        std::thread::available_parallelism()
            .map(|n| n.get().min(8))
            .unwrap_or(4)
            .min(n)
    } else {
        1
    };
    if par_workers <= 1 {
        return (0..n).map(job).collect();
    }
    let slots: Vec<std::sync::Mutex<Option<T>>> = (0..n).map(|_| Default::default()).collect();
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let first_err: std::sync::Mutex<Option<SnapshotError>> = std::sync::Mutex::new(None);
    std::thread::scope(|s| {
        for _ in 0..par_workers {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= n || first_err.lock().map_or(true, |g| g.is_some()) {
                    break;
                }
                match job(idx) {
                    Ok(v) => *slots[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(v),
                    Err(e) => {
                        if let Ok(mut g) = first_err.lock() {
                            g.get_or_insert(e);
                        }
                    }
                }
            });
        }
    });
    if let Some(e) = first_err
        .into_inner()
        .unwrap_or(Some(SnapshotError::Io(None)))
    {
        return Err(e);
    }
    slots
        .into_iter()
        .map(|slot| {
            slot.into_inner()
                .ok()
                .flatten()
                .ok_or(SnapshotError::Changed)
        })
        .collect()
}

/// Prefer a private reflink of the sealed blob, then a hardlink under LOCK_EX, then a copy.
pub(super) fn place_snapshot_file(
    blobs: &Path,
    hash: &str,
    src: &Path,
    blob: &Path,
    dst: &Path,
    linked: bool,
    reflinks: bool,
) -> Result<(), SnapshotError> {
    // A collector may have removed the blob between phases.
    let rebuilt;
    let blob = if fs::symlink_metadata(blob).is_ok() {
        blob
    } else {
        rebuilt = ensure_closure_blob_inner(blobs, hash, src, linked)?;
        &rebuilt
    };
    if !(reflinks && reflink_file(blob, dst).map_err(|_| SnapshotError::Changed)?) {
        if linked && link_unwritable(blob, dst, blobs) {
            return Ok(());
        }
        fs::copy(blob, dst).map_err(|_| SnapshotError::Changed)?;
    }
    let mut perms = fs::metadata(dst)?.permissions();
    perms.set_readonly(true);
    fs::set_permissions(dst, perms)?;
    Ok(())
}

/// Only link a sealed realm blob. Keep the link only if it reached the checked inode.
pub(super) fn link_unwritable(src: &Path, dst: &Path, blobs: &Path) -> bool {
    if src.parent() != Some(blobs) {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let Ok(file) = fs::File::open(src) else {
            return false;
        };
        let Ok(m) = file.metadata() else {
            return false;
        };
        let owned = m.uid() == unsafe { libc::geteuid() };
        let unwritable = m.is_file() && m.permissions().readonly() && owned;
        if !unwritable || fs::hard_link(src, dst).is_err() {
            return false;
        }
        let same =
            fs::symlink_metadata(dst).is_ok_and(|d| (d.dev(), d.ino()) == (m.dev(), m.ino()));
        if !same {
            let _ = fs::remove_file(dst);
        }
        same
    }
    #[cfg(not(unix))]
    {
        let _ = (src, dst);
        false
    }
}

/// The verified blob holding `hash`, copied from `src` if not yet present.
pub(super) fn ensure_closure_blob(
    blobs: &Path,
    hash: &str,
    src: &Path,
) -> Result<PathBuf, SnapshotError> {
    ensure_closure_blob_inner(blobs, hash, src, false)
}

fn ensure_closure_blob_inner(
    blobs: &Path,
    hash: &str,
    src: &Path,
    holds_exclusive: bool,
) -> Result<PathBuf, SnapshotError> {
    let blob = blobs.join(hash);
    // A concurrent hardlink advances ctime without changing bytes. Retry once
    // under LOCK_SH, unless rebuilding under our own LOCK_EX.
    let read_blob = || match read_file_digest_opts(&blob, false) {
        Ok(Some(r)) if !r.stable && !holds_exclusive => {
            let _sh = lock_blob_links(blobs, false);
            read_file_digest_opts(&blob, false)
        }
        result => result,
    };
    match read_blob() {
        Ok(Some(r)) if r.hash == hash && r.stable && r.readonly => return Ok(blob),
        Ok(None) => {}
        // Not what its name says, or no longer sealed: replace it. Unlocked, the unlink moves
        // the `ctime` of a closure linking it, which imported these bad bytes: unbound anyway.
        Ok(Some(r)) if r.stable => {
            let _ = fs::remove_file(&blob);
        }
        // Unreadable, or read while another run linked it: never unlink a possibly good blob.
        _ => return Err(SnapshotError::Io(None)),
    }
    let tmp = blobs.join(format!(".tmp-{}-{}", std::process::id(), next_tmp_id()));
    let res = (|| -> Result<(), SnapshotError> {
        run_digest_test_hook("closure_blob_copy");
        copy_file_reflink(src, &tmp).map_err(|_| SnapshotError::Changed)?;
        let mut perms = fs::metadata(&tmp)?.permissions();
        perms.set_readonly(true);
        fs::set_permissions(&tmp, perms)?;
        // The source may have changed since it was hashed: only its verified bytes count.
        match read_file_digest_opts(&tmp, false) {
            Ok(Some(r)) if r.hash == hash && r.stable => {}
            _ => return Err(SnapshotError::Changed),
        }
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let c_tmp = std::ffi::CString::new(tmp.as_os_str().as_bytes())
                .map_err(|_| SnapshotError::Io(None))?;
            let c_blob = std::ffi::CString::new(blob.as_os_str().as_bytes())
                .map_err(|_| SnapshotError::Io(None))?;
            // On Linux one no-replace rename publishes it: the blob never has a second name
            // whose later unlink would move its `ctime` once a snapshot links it.
            #[cfg(target_os = "linux")]
            if unsafe {
                libc::renameat2(
                    libc::AT_FDCWD,
                    c_tmp.as_ptr(),
                    libc::AT_FDCWD,
                    c_blob.as_ptr(),
                    libc::RENAME_NOREPLACE,
                )
            } == 0
            {
                return Ok(());
            }
            // Elsewhere, link then unlink the temp name. A snapshot linked to the blob in
            // between sees its `ctime` move: it fails closed as `Changed` and is rebuilt.
            if unsafe { libc::link(c_tmp.as_ptr(), c_blob.as_ptr()) } == 0 {
                let _ = fs::remove_file(&tmp);
                return Ok(());
            }
            if std::io::Error::last_os_error().kind() == std::io::ErrorKind::AlreadyExists {
                match read_blob() {
                    Ok(Some(r)) if r.hash == hash && r.stable && r.readonly => {
                        let _ = fs::remove_file(&tmp);
                        return Ok(());
                    }
                    Ok(Some(r)) if r.stable => {}
                    _ => return Err(SnapshotError::Io(None)),
                }
            }
        }
        fs::rename(&tmp, &blob)?;
        Ok(())
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res.map(|()| blob)
}

/// Single-pass copy+verify from a content-addressed `blob` into snapshot file `dst`.
///
/// On CoW Linux filesystems when `blob_epoch_sig` proves `blob` was already verified and sealed
/// in this epoch, uses `FICLONE` with pre/post `fstat` invariance (zero byte read/write).
/// Otherwise streams `blob` -> `dst` while computing BLAKE3 over the exact written bytes,
/// verifies `expected_hash`, seals `dst` read-only through its open fd, and returns `dst`'s
/// `fstat` tuple so post-rename verification only needs `lstat`.
fn copy_and_verify_snapshot_blob(
    blob: &Path,
    blob_epoch_sig: Option<OleanFileStatSig>,
    expected_hash: &str,
    dst: &Path,
) -> Result<OleanFileStatSig, SnapshotError> {
    use std::io::{Read, Write};
    let mut from = fs::File::open(blob).map_err(|_| SnapshotError::Changed)?;
    let from_pre_meta = from.metadata().map_err(|_| SnapshotError::Changed)?;
    if !from_pre_meta.is_file() {
        return Err(SnapshotError::Changed);
    }
    let from_pre = OleanFileStatSig::from_meta(&from_pre_meta);
    let mut to = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(dst)?;
    let mut cloned = false;
    #[cfg(target_os = "linux")]
    if blob_epoch_sig.is_some_and(|expected| expected == from_pre)
        && from_pre_meta.permissions().readonly()
    {
        use std::os::unix::io::AsRawFd;
        if unsafe { libc::ioctl(to.as_raw_fd(), libc::FICLONE, from.as_raw_fd()) } == 0 {
            let from_post_meta = from.metadata().map_err(|_| SnapshotError::Changed)?;
            if OleanFileStatSig::from_meta(&from_post_meta) == from_pre {
                cloned = true;
            } else {
                let _ = fs::remove_file(dst);
                return Err(SnapshotError::Changed);
            }
        }
    }
    if !cloned {
        let mut hasher = blake3::Hasher::new();
        let mut buf = [0u8; 64 * 1024];
        loop {
            let n = from.read(&mut buf).map_err(|_| SnapshotError::Changed)?;
            if n == 0 {
                break;
            }
            hasher.update(&buf[..n]);
            to.write_all(&buf[..n])?;
        }
        if hasher.finalize().to_hex().as_str() != expected_hash {
            drop(to);
            let _ = fs::remove_file(dst);
            return Err(SnapshotError::Changed);
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        to.set_permissions(fs::Permissions::from_mode(0o400))?;
    }
    #[cfg(not(unix))]
    {
        let mut perms = to.metadata()?.permissions();
        perms.set_readonly(true);
        to.set_permissions(perms)?;
    }
    let dst_sig = OleanFileStatSig::from_meta(&to.metadata()?);
    Ok(dst_sig)
}

/// Clone `src` into a new file `dst` (`FICLONE`, sharing its extents): `Ok(false)`, leaving
/// no `dst`, where the filesystem cannot.
pub(super) fn reflink_file(src: &Path, dst: &Path) -> std::io::Result<bool> {
    let from = fs::File::open(src)?;
    let to = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(dst)?;
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        if unsafe { libc::ioctl(to.as_raw_fd(), libc::FICLONE, from.as_raw_fd()) } == 0 {
            return Ok(true);
        }
    }
    drop(to);
    fs::remove_file(dst)?;
    Ok(false)
}

/// Whether `src` clones into `dir` without copying its bytes (a throwaway `FICLONE` probe).
fn reflinks_into(src: &Path, dir: &Path) -> bool {
    let probe = dir.join(format!(
        ".tmp-probe-{}-{}",
        std::process::id(),
        next_tmp_id()
    ));
    let cloned = reflink_file(src, &probe).unwrap_or(false);
    let _ = fs::remove_file(&probe);
    cloned
}

/// Copy `src` to a new file `dst`: a reflink (`FICLONE`) when the filesystem supports it,
/// otherwise a byte copy. Either way `dst` is an independent inode.
pub(crate) fn copy_file_reflink(src: &Path, dst: &Path) -> std::io::Result<()> {
    let from = fs::File::open(src)?;
    let mut to = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(dst)?;
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        if unsafe { libc::ioctl(to.as_raw_fd(), libc::FICLONE, from.as_raw_fd()) } == 0 {
            return Ok(());
        }
    }
    std::io::copy(&mut &from, &mut to)?;
    Ok(())
}

/// A probe `ctime` in `dir` strictly newer than `newest` (re-probed briefly, as `ctime` comes
/// from a coarse clock); see `ClosureSnapshot::take`.
pub(super) fn fence_after_in(dir: &Path, newest: i128) -> Option<i128> {
    let mut prev: Option<i128> = None;
    for _ in 0..80 {
        match probe_ctime_in(dir) {
            Some(f) if f > newest => return Some(f),
            Some(f) => {
                let wait_ms = if prev == Some(f) { 10 } else { 2 };
                prev = Some(f);
                std::thread::sleep(std::time::Duration::from_millis(wait_ms));
            }
            None => return None,
        }
    }
    None
}

/// Keep the `CLOSURE_SNAPSHOT_KEEP` most recently used snapshots (plus `keep`), never
/// removing one used within `CLOSURE_SNAPSHOT_MIN_IDLE`, and drop abandoned temp dirs.
///
/// A snapshot currently leased by an active run (shared `flock` on its sibling `<label>.lock`,
/// see `acquire_closure_snapshot_lease`) is never evicted, however idle its `.last-used`
/// marker: concurrent workers must not lose the snapshot they imported out from under their
/// run. Orphaned lease files whose snapshot is gone are collected again once uncontended.
///
/// Blobs, and dirs whose files share an inode, go only under `LOCK_EX` from `lock_blob_links`.
pub(super) fn collect_closure_snapshots(root: &Path, keep: &str) {
    let blobs = root.join(CLOSURE_BLOB_DIR);
    let links = lock_blob_links(&blobs, true);
    let exclusive = links.is_some() || fs::symlink_metadata(&blobs).is_err();
    let collectable = |dir: &Path| exclusive || shares_no_inode(dir);
    let Ok(rd) = fs::read_dir(root) else { return };
    let now = std::time::SystemTime::now();
    let idle = |p: &Path| {
        fs::metadata(p)
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| now.duration_since(t).ok())
            .unwrap_or_default()
    };
    let usage_dir = root.join(CLOSURE_SNAPSHOT_USAGE_DIR);
    let mut snaps = Vec::new();
    let mut orphan_locks = Vec::new();
    for e in rd.flatten() {
        let name = e.file_name().to_string_lossy().to_string();
        let path = e.path();
        if name.starts_with(".tmp-") {
            if idle(&path) > 6 * CLOSURE_SNAPSHOT_MIN_IDLE && collectable(&path) {
                purge_snapshot_dir(&path);
            }
        } else if name.ends_with(LOCK_SUFFIX) {
            if !path
                .with_file_name(name.trim_end_matches(LOCK_SUFFIX))
                .is_dir()
            {
                orphan_locks.push((name, path));
            }
        } else if name != keep && name != CLOSURE_BLOB_DIR && name != CLOSURE_SNAPSHOT_USAGE_DIR {
            let marker = usage_dir.join(&name);
            let age = if marker.exists() {
                idle(&marker)
            } else {
                idle(&path)
            };
            snaps.push((age, name, path));
        }
    }
    if snaps.len() > CLOSURE_SNAPSHOT_KEEP {
        snaps.sort_by_key(|(age, _, _)| std::cmp::Reverse(*age));
        let excess = snaps.len() - CLOSURE_SNAPSHOT_KEEP;
        let mut removed = 0usize;
        // Oldest first; a leased snapshot is skipped, spilling over to the next-oldest, so a
        // long-lived lease never wedges collection entirely. `LOCK_EX` is held across the entire
        // purge-and-unlink sequence so no concurrent acquirer can lock the snapshot mid-eviction.
        for (age, name, path) in &snaps {
            if removed >= excess {
                break;
            }
            if *age > CLOSURE_SNAPSHOT_MIN_IDLE && collectable(path) {
                #[cfg(unix)]
                let Some(eviction_lock) = SnapshotEvictionLock::try_acquire(root, name, true) else {
                    continue;
                };
                run_digest_test_hook("closure_eviction_during_purge");
                purge_snapshot_dir(path);
                let _ = fs::remove_file(usage_dir.join(name));
                #[cfg(unix)]
                eviction_lock.unlink_and_release();
                removed += 1;
            }
        }
    }
    // Blobs no snapshot links any more (link count 1), once idle.
    #[cfg(unix)]
    for e in fs::read_dir(root.join(CLOSURE_BLOB_DIR))
        .ok()
        .filter(|_| links.is_some())
        .into_iter()
        .flatten()
        .flatten()
    {
        use std::os::unix::fs::MetadataExt;
        let unreferenced = e.metadata().is_ok_and(|m| m.nlink() == 1);
        if unreferenced && idle(&e.path()) > CLOSURE_SNAPSHOT_MIN_IDLE {
            let _ = fs::remove_file(e.path());
        }
    }
    for (_, path) in orphan_locks {
        let label = path
            .file_name()
            .and_then(|n| n.to_str())
            .map(|n| n.trim_end_matches(LOCK_SUFFIX).to_string())
            .unwrap_or_default();
        #[cfg(unix)]
        if let Some(eviction_lock) = SnapshotEvictionLock::try_acquire(root, &label, false) {
            if !root.join(&label).is_dir() {
                eviction_lock.unlink_and_release();
            }
        }
        #[cfg(not(unix))]
        let _ = (label, fs::remove_file(path));
    }
}

/// Whether no file under `dir` shares its inode with another name (link count 1 throughout),
/// so removing it moves no `ctime` a live closure verified.
fn shares_no_inode(dir: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        fs::read_dir(dir).is_ok_and(|rd| {
            rd.flatten().all(|e| match e.file_type() {
                Ok(t) if t.is_dir() => shares_no_inode(&e.path()),
                _ => e.metadata().is_ok_and(|m| m.nlink() == 1),
            })
        })
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        true
    }
}

/// Deterministic stand-in tag for a workspace whose Lake inputs are unsupported or unresolvable.
///
/// `project_lake_inputs_tag`'s fallback emits a fresh PID/nanos nonce per call, which made two
/// resolutions of the *same* failure disagree: the daemon's pre-resolved `execution_identity`
/// never matched the identity it executed a moment later, and every `/eval` on such a workspace
/// failed with HTTP 409 `eval execution identity changed`. Hashing `(dir, err)` instead keeps
/// distinct failures distinct (no cross-workspace or cross-edit cache collision) while repeated
/// resolutions of one failure agree, and the `uncacheable` flag still keeps every SHM, pool, and
/// memo cache out of the picture.
pub(super) fn unresolved_lake_inputs_tag(dir: &Path, err: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-unresolved-lake-inputs-v2:");
    h.update(dir.to_string_lossy().as_bytes());
    h.update(b"|");
    h.update(err.as_bytes());
    format!("\u{0}lake-inputs-uncacheable:{}", h.finalize().to_hex())
}

/// Digest of the declarative Lake file inputs of the caller's project, when its build directory
/// is on the worker's search path.
///
/// A zygote worker is reused on the strength of `olean_digest` and the pool key: the toolchain, the
/// search path, and the content of the `.olean` files it imported. An `input_dir` file is none of
/// those -- it is read while a module elaborates and leaves every `.olean` byte untouched -- so a
/// warm worker, its replayed `warm_prefixes`, and the in-process verified-shard memo all survived
/// an input edit and answered from the old bytes. Folding this into `olean_digest` retires all
/// three at once: the memo key contains it, `warm_imports` is compared against it before a worker
/// is reused, and prefix reuse requires that same `warm_imports` match.
///
/// Only the caller's project root is resolved (`TURBO_LEAN_PROJECT_DIR`, else a `TURBO_LEAN_CALLER_CWD`
/// carrying a Lake config, walked up to its nearest Lake root): every daemon `/eval` names its
/// project that way, and re-resolving *every* dependency `LEAN_PATH` entry's own package root was
/// O(dependencies) per resolution and let one dependency's unparseable lakefile destabilize this
/// workspace's identity. Dependency inputs are compiled into their `.olean`s, which the search-path
/// digest already covers. Without a caller workspace -- a plain CLI eval on a raw `LEAN_PATH` --
/// each entry is walked up to the nearest ancestor that carries a Lake config instead of counting
/// a fixed four components, because `<pkg_root>/.lake/build/lib/lean` is only the *default*
/// layout: `buildDir` and `leanLibDir` are both Lake package fields, and a package whose `buildDir`
/// is custom would otherwise contribute no tag at all.
///
/// Empty -- and free, see `workspace_may_declare_lake_inputs` -- for every workspace that declares
/// no inputs, including every toolchain entry on the path, which carries no Lake config.
pub(super) fn compute_lean_path_lake_inputs_digest(
    effective_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
) -> (String, bool) {
    let project_root = env_vars
        .get("TURBO_LEAN_PROJECT_DIR")
        .filter(|s| !s.is_empty())
        .map(Path::new)
        .or_else(|| {
            env_vars
                .get("TURBO_LEAN_CALLER_CWD")
                .filter(|s| !s.is_empty())
                .map(Path::new)
                .filter(|p| crate::lake_build::has_lake_config(p))
        })
        .map(crate::lake_build::find_project_root)
        .filter(|root| crate::lake_build::has_lake_config(root));
    let mut tags: Vec<String> = Vec::new();
    let mut uncacheable = false;
    let mut record_workspace =
        |dir: &Path| match crate::module_builder::try_project_lake_inputs_tag(dir) {
            Ok(Some(tag)) => {
                if !tags.contains(&tag) {
                    tags.push(tag);
                }
            }
            Ok(None) => {}
            Err(e) => {
                uncacheable = true;
                let tag = unresolved_lake_inputs_tag(dir, &e.to_string());
                if !tags.contains(&tag) {
                    tags.push(tag);
                }
            }
        };
    match project_root {
        Some(root) => record_workspace(&root),
        None => {
            for part in split_lean_path(effective_lean_path) {
                // Walk every ancestor without an arbitrary depth cap so deeply nested custom
                // `buildDir` / `leanLibDir` layouts still resolve their enclosing package root.
                // Skip Lake-managed dependencies under `<workspace>/.lake/packages/<dep>` when
                // `<workspace>` itself has a Lake config: Lake builds dependencies under the
                // enclosing workspace's toolchain (and `resolve_project_config(<workspace>)`
                // already covers every `dep_pkg`), whereas treating `<dep>` as a standalone root
                // evaluates `<dep>`'s own potentially-older `lean-toolchain` and custom targets.
                for anc in part.ancestors() {
                    if !crate::lake_build::has_lake_config(anc) {
                        continue;
                    }
                    let is_managed_dep = anc
                        .parent()
                        .filter(|p| p.file_name().and_then(|s| s.to_str()) == Some("packages"))
                        .and_then(|p| p.parent())
                        .filter(|p| p.file_name().and_then(|s| s.to_str()) == Some(".lake"))
                        .and_then(|p| p.parent())
                        .is_some_and(crate::lake_build::has_lake_config);
                    if is_managed_dep {
                        continue;
                    }
                    record_workspace(anc);
                    break;
                }
            }
        }
    }
    tags.sort();
    (tags.join(","), uncacheable)
}

/// Compute a deterministic BLAKE3 digest over all `.olean` files inside non-toolchain,
/// non-external-package search-path directories of `effective_lean_path`. This ensures that:
/// 1. Different `import` sets on the same `LEAN_PATH` reuse the same warm `ZygoteWorkerProcess`
///    (which holds multiple `Environment`s in its in-memory `envCache`), and
/// 2. Any in-place modification or rebuild of any local `.olean` on `LEAN_PATH`
///    immediately changes `pool_key` and spawns a fresh worker, without scanning 5,400+
///    immutable `.lake/packages/*` `.olean` files on every cold CLI invocation.
pub fn compute_search_path_oleans_digest(effective_lean_path: &str) -> String {
    compute_search_path_oleans_digest_with_toolchain(effective_lean_path, None)
}

pub(super) fn compute_search_path_oleans_digest_with_toolchain(
    effective_lean_path: &str,
    toolchain_lib: Option<&Path>,
) -> String {
    fn collect_oleans_rec(dir: &Path, depth: usize, out: &mut Vec<PathBuf>, max_files: usize) {
        if depth > 12 || out.len() >= max_files {
            return;
        }
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            if out.len() >= max_files {
                break;
            }
            let p = entry.path();
            if p.is_dir() {
                collect_oleans_rec(&p, depth + 1, out, max_files);
            } else if p.extension().and_then(|e| e.to_str()) == Some("olean") {
                out.push(p);
            }
        }
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"turbo-zygote-search-path-oleans:v2:");
    let mut olean_files = Vec::new();
    if effective_lean_path.contains('\0') {
        hasher.update(b"\0invalid-lean-path:");
        hasher.update(effective_lean_path.as_bytes());
    }
    for dir_pb in split_lean_path(effective_lean_path) {
        let Ok((anchored, s)) = crate::module_builder::anchor_lean_path_entry(dir_pb.clone())
            .and_then(|a| crate::module_builder::path_to_utf8_lean_path_entry(&a).map(|s| (a, s)))
        else {
            hasher.update(b"\0non-utf8-dir:");
            hasher.update(dir_pb.as_os_str().as_encoded_bytes());
            continue;
        };
        let dir = anchored.as_path();
        if !dir.is_dir() || is_toolchain_dir_match(dir, toolchain_lib) {
            continue;
        }
        if s.contains("/.lake/packages/") || s.contains("\\.lake\\packages\\") {
            if let Ok(meta) = fs::metadata(dir) {
                let (mtime_sec, mtime_nsec, _) = TurboStore::extract_file_stat_tuple(&meta);
                hasher.update(s.as_bytes());
                hasher.update(&mtime_sec.to_le_bytes());
                hasher.update(&mtime_nsec.to_le_bytes());
            }
            continue;
        }
        collect_oleans_rec(dir, 0, &mut olean_files, 4096);
    }
    olean_files.sort();
    olean_files.dedup();

    for olean_path in olean_files {
        hasher.update(&digest_olean_path_entry(&olean_path).bytes);
    }
    hasher.finalize().to_hex().to_string()
}

pub(super) fn hex_encode_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = Vec::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize]);
        out.push(HEX[(b & 0x0f) as usize]);
    }
    // Safety: HEX contains only valid ASCII characters
    unsafe { String::from_utf8_unchecked(out) }
}


#[cfg(all(test, unix))]
mod snapshot_tests {
    use super::*;

    /// The disk guard refuses below `need + max(need / 10, 512 MiB)` free, never with nothing
    /// to write, and says what to do.
    #[test]
    fn closure_disk_refusal_follows_need_plus_headroom() {
        const MIB: u64 = 1 << 20;
        const GIB: u64 = 1 << 30;
        let dir = Path::new("/cache");
        for (avail, need, refused) in [
            (0, 0, false),
            (GIB + 512 * MIB, GIB, false),
            (GIB + 512 * MIB - 1, GIB, true),
            (11 * GIB, 10 * GIB, false),
            (11 * GIB - 1, 10 * GIB, true),
        ] {
            let got = closure_disk_refusal(dir, avail, need).is_some();
            assert_eq!(got, refused, "avail {avail}, need {need}");
        }
        let msg = closure_disk_refusal(dir, GIB, 3 * GIB).unwrap();
        assert!(
            msg.contains("3072 MiB plus 512 MiB") && msg.contains("only 1024 MiB"),
            "{msg}"
        );
        assert!(msg.contains("TURBO_LEAN_CACHE_DIR"), "{msg}");
    }

    fn blob_test_dir() -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "turbo_snap_blob_{}_{}",
            std::process::id(),
            next_tmp_id()
        ));
        ensure_private_dir(&dir).unwrap()
    }

    #[test]
    fn readonly_source_is_budgeted_and_sealed_before_linking() {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let dir = blob_test_dir();
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| c.replace(Some(dir.clone())));
        let blobs = ensure_private_dir(&closure_snapshot_root().join(CLOSURE_BLOB_DIR)).unwrap();
        let src = dir.join("Src.olean");
        fs::write(&src, b"external").unwrap();
        fs::set_permissions(&src, fs::Permissions::from_mode(0o444)).unwrap();
        let before = fs::metadata(&src).unwrap();
        let entry = digest_olean_path_entry(&src);
        let hash = entry.hashes[0].clone().unwrap();
        let blob = blobs.join(&hash);
        let jobs = [(
            Path::new("Src.olean"),
            hash.as_str(),
            src.as_path(),
            PathBuf::new(),
            before.len(),
            before.dev(),
        )];
        // Model a cross-mount source even on a reflink-capable test filesystem.
        assert_eq!(
            missing_blob_bytes(&blobs, &jobs, |_, _| false),
            before.len()
        );
        assert_eq!(missing_blob_bytes(&blobs, &jobs, |_, _| true), 0);
        let probe = blobs.clone();
        digest_test_hooks::set("closure_blob_copy", move || {
            assert!(
                lock_blob_links(&probe, true).is_some(),
                "copy under LOCK_EX"
            );
        });
        let entries = [("Src".to_owned(), Some((src.clone(), entry)))].into();
        let snapshot = materialize_closure(&entries, None).unwrap();
        digest_test_hooks::clear();
        TEST_CLOSURE_SNAPSHOT_CACHE_BASE.with(|c| c.replace(None));
        assert_eq!(missing_blob_bytes(&blobs, &jobs, |_, _| false), 0);
        for path in [blob, snapshot.dir.join("Src.olean")] {
            let m = fs::metadata(path).unwrap();
            assert!(m.permissions().readonly());
            assert_ne!(m.ino(), before.ino());
        }
        let after = fs::metadata(&src).unwrap();
        assert_eq!(before.nlink(), after.nlink());
        assert_eq!(
            OleanFileStatSig::from_meta(&before),
            OleanFileStatSig::from_meta(&after)
        );
        drop(snapshot);
        purge_snapshot_dir(&dir);
    }

    #[test]
    fn ensure_closure_blob_retries_concurrent_link_under_shared_lock() {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        for publish_race in [false, true] {
            let dir = blob_test_dir();
            let blobs = ensure_private_dir(&dir.join(CLOSURE_BLOB_DIR)).unwrap();
            let src = dir.join("Src.olean");
            fs::write(&src, b"bytes").unwrap();
            let hash = blake3::hash(b"bytes").to_hex().to_string();
            let blob = blobs.join(&hash);
            let winner = blob.clone();
            let publish = move || {
                fs::write(&winner, b"bytes").unwrap();
                fs::set_permissions(&winner, fs::Permissions::from_mode(0o444)).unwrap();
            };
            if publish_race {
                digest_test_hooks::set("closure_blob_copy", publish);
            } else {
                publish();
            }
            let (root, path, link) = (blobs.clone(), blob.clone(), dir.join("link"));
            let reads = std::rc::Rc::new(std::cell::Cell::new(0));
            let count = reads.clone();
            digest_test_hooks::set("file_digest_after_read", move || {
                let n = count.get();
                count.set(n + 1);
                // A losing publisher verifies its private temp file first.
                if n == usize::from(publish_race) {
                    std::thread::scope(|scope| {
                        scope.spawn(|| {
                            let _ex = lock_blob_links(&root, true).unwrap();
                            let sig = OleanFileStatSig::from_meta(&fs::metadata(&path).unwrap());
                            fence_after_in(&root, sig.ctime_ns()).unwrap();
                            fs::hard_link(&path, &link).unwrap();
                        });
                    });
                } else if n > usize::from(publish_race) {
                    assert!(
                        lock_blob_links(&root, true).is_none(),
                        "retry lacked LOCK_SH"
                    );
                }
            });
            let result = ensure_closure_blob(&blobs, &hash, &src);
            digest_test_hooks::clear();
            assert_eq!(result.unwrap(), blob);
            assert_eq!(reads.get(), 2 + usize::from(publish_race));
            assert_eq!(fs::metadata(blob).unwrap().nlink(), 2);
            purge_snapshot_dir(&dir);
        }
    }

    /// Every placed snapshot file is sealed, whichever branch placed it, and shares the blob
    /// inode only when linked (`LOCK_EX`) without a clone; a blob that lost its seal is never
    /// linked and is replaced, and one collected since phase 1 is made again.
    #[test]
    fn place_snapshot_file_seals_every_branch() {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let dir = std::env::temp_dir().join(format!(
            "turbo_snap_place_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let blobs = dir.join(CLOSURE_BLOB_DIR);
        fs::create_dir_all(&blobs).unwrap();
        let src = dir.join("Src.olean");
        fs::write(&src, b"sealed bytes").unwrap();
        let hash = blake3::hash(b"sealed bytes").to_hex().to_string();
        let blob = ensure_closure_blob(&blobs, &hash, &src).unwrap();
        let ino = |p: &Path| fs::metadata(p).unwrap().ino();
        assert_ne!(ino(&blob), ino(&src), "never the source inode");
        assert!(!link_unwritable(&src, &dir.join("src-link"), &blobs));
        let clones = reflinks_into(&blob, &blobs);
        let cases = [(true, true), (false, true), (true, false), (false, false)];
        for (i, (linked, reflink)) in cases.into_iter().enumerate() {
            if i == 3 {
                fs::remove_file(&blob).unwrap();
            }
            let dst = dir.join(format!("placed{i}"));
            place_snapshot_file(&blobs, &hash, &src, &blob, &dst, linked, reflink).unwrap();
            let sealed = fs::metadata(&dst).unwrap().permissions().readonly();
            assert!(sealed, "placed{i}");
            assert_eq!(fs::read(&dst).unwrap(), b"sealed bytes");
            let shared = linked && !(reflink && clones);
            assert_eq!(ino(&dst) == ino(&blob), shared, "placed{i}");
        }
        let (sealed, _pin) = (ino(&blob), fs::File::open(&blob).unwrap());
        fs::set_permissions(&blob, fs::Permissions::from_mode(0o600)).unwrap();
        assert!(!link_unwritable(&blob, &dir.join("unsealed"), &blobs));
        let again = ensure_closure_blob(&blobs, &hash, &src).unwrap();
        assert!(fs::metadata(&again).unwrap().permissions().readonly());
        assert_ne!(ino(&again), sealed, "unsealed: replaced, not reused");
        let _ = fs::remove_dir_all(&dir);
    }

    /// The stat-keyed memo must avoid the byte read on an unchanged file, then fail closed as
    /// soon as its timestamps (same-size, same-inode overwrite), length, or inode change.
    #[test]
    fn file_digest_memo_hits_and_invalidates_on_stat_change() {
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        };

        let dir = std::env::temp_dir().join(format!(
            "turbo_digest_memo_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let path = dir.join("memo.bin");
        fs::write(&path, b"first").unwrap();
        // Entries are only trusted after the conservative ctime window has elapsed.
        std::thread::sleep(std::time::Duration::from_millis(2_100));

        let reads = Arc::new(AtomicUsize::new(0));
        let reads_for_hook = Arc::clone(&reads);
        digest_test_hooks::set("file_digest_after_stat", move || {
            reads_for_hook.fetch_add(1, Ordering::SeqCst);
        });
        let first = read_file_digest_opts(&path, false).unwrap().unwrap();
        let hit = read_file_digest_opts(&path, false).unwrap().unwrap();
        assert_eq!(first.hash, hit.hash);
        assert_eq!(
            reads.load(Ordering::SeqCst),
            1,
            "unchanged stat tuple must return from the memo before reading bytes"
        );

        // Same-size, same-inode overwrite of the memoized entry: only `mtime`/`ctime` change,
        // so this isolates timestamp invalidation from the size and inode checks below.
        fs::write(&path, b"FIRST").unwrap();
        let rewritten = read_file_digest_opts(&path, false).unwrap().unwrap();
        assert_eq!(rewritten.sig.ino, first.sig.ino, "overwrite must keep the inode");
        assert_eq!(rewritten.sig.size, first.sig.size, "overwrite must keep the size");
        assert_ne!(first.hash, rewritten.hash);
        assert_eq!(
            reads.load(Ordering::SeqCst),
            2,
            "same-size same-inode overwrite must re-read via mtime/ctime"
        );

        fs::write(&path, b"first-but-larger").unwrap();
        // Let the new ctime age past the trust window so the next read memoizes.
        std::thread::sleep(std::time::Duration::from_millis(2_100));
        let resized = read_file_digest_opts(&path, false).unwrap().unwrap();
        assert_ne!(rewritten.hash, resized.hash);
        assert_eq!(reads.load(Ordering::SeqCst), 3, "size change must re-read");
        let resized_hit = read_file_digest_opts(&path, false).unwrap().unwrap();
        assert_eq!(resized.hash, resized_hit.hash);
        assert_eq!(
            reads.load(Ordering::SeqCst),
            3,
            "aged entry must return from the memo before the inode swap"
        );

        // Same-length replacement renamed over `path`: only the inode (and its timestamps) differ
        // from the memoized entry, never the size.
        let replacement = dir.join("replacement.bin");
        fs::write(&replacement, b"FIRST-BUT-LARGER").unwrap();
        fs::rename(&replacement, &path).unwrap();
        let replaced = read_file_digest_opts(&path, false).unwrap().unwrap();
        assert_ne!(replaced.sig.ino, resized.sig.ino, "rename must swap the inode");
        assert_eq!(replaced.sig.size, resized.sig.size, "replacement must keep the size");
        assert_ne!(resized.hash, replaced.hash);
        assert_eq!(reads.load(Ordering::SeqCst), 4, "inode change must re-read");
        digest_test_hooks::clear();
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn file_digest_memo_fails_closed_for_missing_or_non_regular_paths() {
        let dir = std::env::temp_dir().join(format!(
            "turbo_digest_missing_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        assert!(read_file_digest_opts(&dir.join("missing.olean"), false)
            .unwrap()
            .is_none());
        assert!(read_file_digest_opts(&dir, false).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    /// The unresolved-tag fallback must be deterministic: the daemon pre-resolves its execution
    /// identity and compares it against the identity executed a moment later, so a per-call
    /// nonce made every `/eval` on such a workspace fail with HTTP 409 `eval execution identity
    /// changed`. Distinct failures (other dir, other error) must still resolve distinct tags.
    #[test]
    fn unresolved_lake_inputs_tag_is_deterministic_and_framed() {
        let dir = std::env::temp_dir().join("turbo_unresolved_tag_dir");
        let tag = unresolved_lake_inputs_tag(&dir, "unsupported filter");
        assert_eq!(tag, unresolved_lake_inputs_tag(&dir, "unsupported filter"));
        assert_eq!(
            tag.len(),
            "\u{0}lake-inputs-uncacheable:".len() + 64,
            "unresolved tags keep the uncacheable sentinel shape: {tag}"
        );
        assert!(tag.starts_with("\u{0}lake-inputs-uncacheable:"));
        assert_ne!(tag, unresolved_lake_inputs_tag(&dir, "other error"));
        assert_ne!(
            tag,
            unresolved_lake_inputs_tag(&dir.join("other"), "unsupported filter")
        );
    }

    /// With the caller workspace named (`TURBO_LEAN_PROJECT_DIR`, or a `TURBO_LEAN_CALLER_CWD`
    /// carrying a Lake config), only the project root is resolved: dependency `LEAN_PATH`
    /// entries must not add tags, so one dependency's unresolvable lakefile cannot destabilize
    /// this workspace's identity and O(dependencies) resolution work disappears. Without a
    /// caller workspace the legacy per-entry ancestor walk still applies.
    #[test]
    fn lake_inputs_digest_resolves_only_caller_project_root_when_known() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let base = std::env::temp_dir().join(format!(
            "turbo_zcl_root_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let lakefile = "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[smokeSources]\n";
        for (name, sol) in [("proj", "contract A {}"), ("dep", "contract B {}")] {
            let dir = base.join(name);
            fs::create_dir_all(dir.join(".lake/build/lib/lean")).unwrap();
            fs::create_dir_all(dir.join("Data")).unwrap();
            fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
            fs::write(dir.join("lakefile.lean"), lakefile).unwrap();
            fs::write(dir.join("Data/a.sol"), sol).unwrap();
        }
        let proj = base.join("proj");
        let lp = format!(
            "{}:{}",
            proj.join(".lake/build/lib/lean").display(),
            base.join("dep/.lake/build/lib/lean").display()
        );
        let digest = |lp: &str, env: &std::collections::HashMap<String, String>| {
            crate::module_builder::reset_lake_inputs_tag_memo();
            compute_lean_path_lake_inputs_digest(lp, env)
        };
        let no_env = std::collections::HashMap::new();
        let (both, uncacheable) = digest(&lp, &no_env);
        assert!(!uncacheable, "supported inputs must stay cacheable");
        let tags: Vec<&str> = both.split(',').collect();
        assert_eq!(
            tags.len(),
            2,
            "no caller workspace: every entry's own package root contributes: {both}"
        );
        let mut env_proj = std::collections::HashMap::new();
        env_proj.insert(
            "TURBO_LEAN_PROJECT_DIR".to_string(),
            proj.to_string_lossy().to_string(),
        );
        let (proj_only, uncacheable) = digest(&lp, &env_proj);
        assert!(!uncacheable);
        assert_eq!(
            proj_only.split(',').count(),
            1,
            "dependency roots must be skipped once the caller project is known: {proj_only}"
        );
        assert!(
            tags.contains(&proj_only.as_str()),
            "project tag unchanged between modes: {both} vs {proj_only}"
        );
        let mut env_cwd = std::collections::HashMap::new();
        env_cwd.insert(
            "TURBO_LEAN_CALLER_CWD".to_string(),
            proj.to_string_lossy().to_string(),
        );
        let (cwd_only, _) = digest(&lp, &env_cwd);
        assert_eq!(cwd_only, proj_only, "caller cwd fallback matches project dir");
        let (empty_lp, _) = digest("", &env_proj);
        assert_eq!(empty_lp, proj_only, "empty LEAN_PATH still names the project inputs");
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn lake_inputs_digest_skips_dot_lake_packages_dep_as_standalone_root() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let base = std::env::temp_dir().join(format!(
            "turbo_zcl_managed_dep_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let root = base.join("root");
        let dep = root.join(".lake/packages/old-dep");
        fs::create_dir_all(root.join(".lake/build/lib/lean")).unwrap();
        fs::create_dir_all(dep.join(".lake/build/lib/lean")).unwrap();
        fs::create_dir_all(root.join("Data")).unwrap();
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            root.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\ninput_dir smokeSources where\n  path := \"Data\"\n  filter := .extension \"sol\"\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke]\n  needs := #[smokeSources]\n",
        )
        .unwrap();
        fs::write(root.join("Data/a.sol"), "contract Root {}").unwrap();
        // Dependency inside `.lake/packages/` has an older/missing toolchain and an unmaterialized
        // custom target that would fail closed if treated as a standalone root workspace.
        fs::write(dep.join("lean-toolchain"), "leanprover/lean4:v0.0.0-nonexistent\n").unwrap();
        fs::write(
            dep.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage olddep\ntarget shim_o pkg : System.FilePath := do\n  return pkg.buildDir / \"c\" / \"shim.o\"\n",
        )
        .unwrap();
        let lp = format!(
            "{}:{}",
            root.join(".lake/build/lib/lean").display(),
            dep.join(".lake/build/lib/lean").display()
        );
        crate::module_builder::reset_lake_inputs_tag_memo();
        let (combined, uncacheable) =
            compute_lean_path_lake_inputs_digest(&lp, &std::collections::HashMap::new());
        assert!(
            !uncacheable,
            "Lake-managed dep under `.lake/packages/` must resolve to enclosing root: {combined}"
        );
        assert_eq!(
            combined.split(',').filter(|s| !s.is_empty()).count(),
            1,
            "only enclosing root workspace tag should be recorded: {combined}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    /// An active run's snapshot (shared flock lease on `<label>.lock`) must survive a concurrent
    /// collection pass however idle its `.last-used` marker, becoming collectable again once
    /// the lease is released; uncontended orphan lease files are collected, held ones kept.
    /// A live closure's shared blob lock keeps only what shares a blob inode: the private
    /// snapshots and temp dirs still go, so the cache stays at its budget.
    #[test]
    fn collect_closure_snapshots_honors_flock_leases_and_orphan_locks() {
        let root = std::env::temp_dir().join(format!(
            "turbo_snap_collect_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(root.join(CLOSURE_SNAPSHOT_USAGE_DIR)).unwrap();
        let backdate = |path: &Path, secs: u64| {
            let t = std::time::SystemTime::now() - std::time::Duration::from_secs(secs);
            let f = fs::OpenOptions::new().append(true).open(path).unwrap();
            f.set_times(std::fs::FileTimes::new().set_modified(t).set_accessed(t))
                .unwrap();
        };
        let stage = |label: &str, age_secs: u64| {
            fs::create_dir_all(root.join(label)).unwrap();
            fs::write(root.join(label).join("P.olean"), b"x").unwrap();
            let marker = root.join(CLOSURE_SNAPSHOT_USAGE_DIR).join(label);
            fs::write(&marker, b"").unwrap();
            backdate(&marker, age_secs);
        };
        // 40 snapshots past the idle window; `leased` and `linked` are the OLDEST of them all.
        let mut labels: Vec<String> = (0..40).map(|i| format!("snap{i:03}")).collect();
        labels.push("leased".to_string());
        labels.push("linked".to_string());
        for label in &labels {
            let oldest = label == "leased" || label == "linked";
            stage(label, if oldest { 1900 } else { 900 });
        }
        let blobs = root.join(CLOSURE_BLOB_DIR);
        fs::create_dir_all(&blobs).unwrap();
        fs::hard_link(root.join("linked/P.olean"), blobs.join("b")).unwrap();
        fs::create_dir_all(root.join(".tmp-old")).unwrap();
        fs::write(root.join(".tmp-old/P.olean"), b"x").unwrap();
        let old = std::time::SystemTime::now() - 7 * CLOSURE_SNAPSHOT_MIN_IDLE;
        let tmp_old = fs::File::open(root.join(".tmp-old")).unwrap();
        tmp_old.set_modified(old).unwrap();
        let live = lock_blob_links(&blobs, false).expect("shared blob lock");
        let lease = acquire_closure_snapshot_lease(&root, "leased").expect("lease acquired");
        assert!(closure_snapshot_lease_held(&root, "leased"));
        fs::write(root.join("orph.lock"), b"").unwrap();
        fs::write(root.join("orph2.lock"), b"").unwrap();
        let held_orphan = acquire_closure_snapshot_lease(&root, "orph2").expect("orphan lease");
        collect_closure_snapshots(&root, "");
        assert!(
            root.join("leased").is_dir(),
            "a leased snapshot must survive collection even as the oldest candidate"
        );
        assert!(root.join("linked").is_dir() && blobs.join("b").exists());
        assert!(
            !root.join(".tmp-old").exists(),
            "a private temp dir goes under LOCK_SH"
        );
        drop(live);
        let remaining = fs::read_dir(&root)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| {
                let n = e.file_name().to_string_lossy().to_string();
                n != CLOSURE_SNAPSHOT_USAGE_DIR
                    && n != CLOSURE_BLOB_DIR
                    && !n.ends_with(LOCK_SUFFIX)
            })
            .count();
        assert_eq!(
            remaining, 32,
            "collection must stop once back at the keep budget, lease included: {remaining}"
        );
        assert!(
            !root.join("orph.lock").exists(),
            "uncontended orphan lease file must be collected"
        );
        assert!(
            root.join("orph2.lock").exists(),
            "held orphan lease file must be kept"
        );
        // Release the lease: the snapshot is now the oldest collectable candidate again.
        drop(lease);
        drop(held_orphan);
        for i in 40..49 {
            stage(&format!("snap{i:03}"), 0);
        }
        collect_closure_snapshots(&root, "");
        assert!(
            !root.join("leased").exists() && !root.join("linked").exists(),
            "a snapshot must be collectable once its lease is released"
        );
        assert!(
            !root.join("orph2.lock").exists(),
            "released orphan lease file must be collected"
        );
        let _ = fs::remove_dir_all(&root);
    }

    /// Two-run regression for `#439`: run 1 is a separate OS process holding the shared lease
    /// on its snapshot while its `.last-used` marker sits far past the idle window; run 2's
    /// collection pass under keep-budget pressure must see that lease across the process
    /// boundary and keep the snapshot, spilling eviction over to unleased ones. The child
    /// never drops its lease fd in-process (`mem::forget`), so the release observed afterwards
    /// is the one a crashed run gets: the kernel's, on process exit — after which the snapshot
    /// is collectable again.
    #[test]
    fn collect_closure_snapshots_two_run_lease_survives_until_holder_exit() {
        use crate::worktree_test_support::TestChild;
        let base = std::env::temp_dir().join(format!(
            "turbo_snap_tworun_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        // Signal files live in `base`, beside the snapshot root, so the collector never
        // mistakes one for a snapshot candidate.
        let root = base.join("snapshots");
        fs::create_dir_all(root.join(CLOSURE_SNAPSHOT_USAGE_DIR)).unwrap();
        let backdate = |path: &Path, secs: u64| {
            let t = std::time::SystemTime::now() - std::time::Duration::from_secs(secs);
            let f = fs::OpenOptions::new().append(true).open(path).unwrap();
            f.set_times(std::fs::FileTimes::new().set_modified(t).set_accessed(t))
                .unwrap();
        };
        let stage = |label: &str, age_secs: u64| {
            fs::create_dir_all(root.join(label)).unwrap();
            fs::write(root.join(label).join("P.olean"), b"x").unwrap();
            let marker = root.join(CLOSURE_SNAPSHOT_USAGE_DIR).join(label);
            fs::write(&marker, b"").unwrap();
            backdate(&marker, age_secs);
        };
        // 40 snapshots past the idle window; `leased` is the OLDEST of them all.
        let mut labels: Vec<String> = (0..40).map(|i| format!("snap{i:03}")).collect();
        labels.push("leased".to_string());
        for label in &labels {
            stage(label, if label == "leased" { 1900 } else { 900 });
        }
        // Run 1: a separate process acquires the shared lease and holds it.
        let mut command =
            TestChild::command("zygote::closure::snapshot_tests::two_run_lease_holder_child")
                .unwrap();
        command.env("TURBO_TEST_SNAPSHOT_LEASE_BASE", &base);
        let mut child = TestChild::spawn(&mut command).unwrap();
        child.wait_for(&base.join("leased-held")).unwrap();
        assert!(
            closure_snapshot_lease_held(&root, "leased"),
            "run 1's lease must be visible across the process boundary"
        );
        // Run 2 (this process): collection under keep-budget pressure.
        collect_closure_snapshots(&root, "");
        assert!(
            root.join("leased").is_dir(),
            "a snapshot leased by a concurrent run must survive another run's collection pass"
        );
        let remaining = fs::read_dir(&root)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| {
                let n = e.file_name().to_string_lossy().to_string();
                n != CLOSURE_SNAPSHOT_USAGE_DIR && !n.ends_with(LOCK_SUFFIX)
            })
            .count();
        assert_eq!(
            remaining, 32,
            "collection must still reach the keep budget by spilling past the leased snapshot: {remaining}"
        );
        // Let run 1 exit. `TestChild::finish` reaps the child, so once it returns the lease fd
        // is closed by process exit alone: the same release path a crashed run takes.
        fs::write(base.join("release"), b"").unwrap();
        child.finish(&base.join("done")).unwrap();
        assert!(
            !closure_snapshot_lease_held(&root, "leased"),
            "a lease must die with its process, as after a crash"
        );
        // Fresh pressure: the snapshot is now the oldest unleased candidate and is evicted.
        for i in 40..49 {
            stage(&format!("snap{i:03}"), 0);
        }
        collect_closure_snapshots(&root, "");
        assert!(
            !root.join("leased").exists(),
            "a snapshot must be collectable once its holder has exited"
        );
        let _ = fs::remove_dir_all(&base);
    }

    /// Run 1 of the two-run lease test: re-executed in a separate process by
    /// `collect_closure_snapshots_two_run_lease_survives_until_holder_exit`; a no-op in a
    /// normal test sweep. Acquires the shared lease, signals `leased-held`, waits for
    /// `release`, and exits WITHOUT dropping the lease fd (`mem::forget`), so the flock
    /// release under test is the kernel's on process exit.
    #[test]
    fn two_run_lease_holder_child() {
        let Some(base) = std::env::var_os("TURBO_TEST_SNAPSHOT_LEASE_BASE").map(PathBuf::from)
        else {
            return;
        };
        let root = base.join("snapshots");
        let lease = acquire_closure_snapshot_lease(&root, "leased").expect("child lease");
        fs::write(base.join("leased-held"), b"").unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        while !base.join("release").exists() {
            assert!(
                std::time::Instant::now() < deadline,
                "parent never wrote the release signal"
            );
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        std::mem::forget(lease);
        fs::write(base.join("done"), b"").unwrap();
    }

    /// `acquire_closure_snapshot_lease` must compare `fstat(fd)` `(dev, ino)` against `lstat(path)`
    /// after `flock(LOCK_SH)` and retry whenever a racing collector unlinked or replaced
    /// `<label>.lock` mid-acquisition; probing with `closure_snapshot_lease_held` must never
    /// create stray `.lock` files.
    #[test]
    fn acquire_closure_snapshot_lease_retries_on_unlinked_and_replaced_inode() {
        use std::os::unix::fs::MetadataExt;
        use std::os::unix::io::AsRawFd;
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        };

        let root = std::env::temp_dir().join(format!(
            "turbo_snap_lease_retry_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&root).unwrap();

        // Probing a non-existent lease must return false without creating a stray `.lock` file.
        assert!(!closure_snapshot_lease_held(&root, "missing"));
        assert!(
            !root.join("missing.lock").exists(),
            "probing an unleased snapshot must not create a stray .lock file"
        );

        let lock_path = closure_snapshot_lease_path(&root, "racy");
        // Keep the initial inode pinned via an extra hardlink so the filesystem cannot recycle
        // its inode number when the replacement file is created in the hook.
        fs::write(&lock_path, b"").unwrap();
        let pin_path = root.join(".inode-pin-1");
        fs::hard_link(&lock_path, &pin_path).unwrap();
        let orig_meta = fs::symlink_metadata(&lock_path).unwrap();
        let orig_dev_ino = (orig_meta.dev(), orig_meta.ino());

        // Case 1: collector unlinks `<label>.lock` between `open` and `flock` -> acquirer locks
        // unlinked inode, detects `fstat != lstat`, drops it, and retries onto a fresh inode.
        let hook_hits = Arc::new(AtomicUsize::new(0));
        let hook_hits_c = Arc::clone(&hook_hits);
        let lock_path_c = lock_path.clone();
        digest_test_hooks::set("closure_lease_after_open", move || {
            if hook_hits_c.fetch_add(1, Ordering::SeqCst) == 0 {
                let _ = fs::remove_file(&lock_path_c);
            }
        });
        let lease1 = acquire_closure_snapshot_lease(&root, "racy")
            .expect("acquirer must retry and succeed after racing unlink");
        digest_test_hooks::clear();
        assert_eq!(
            hook_hits.load(Ordering::SeqCst),
            2,
            "acquirer must have retried once after the unlinked-inode mismatch"
        );
        let mut st1: libc::stat = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::fstat(lease1.as_raw_fd(), &mut st1) }, 0);
        let live1 = fs::symlink_metadata(&lock_path).unwrap();
        assert_eq!(
            (st1.st_dev as u64, st1.st_ino as u64),
            (live1.dev(), live1.ino()),
            "acquired lease fd must match live lstat(path) dev/ino"
        );
        assert_ne!(
            (live1.dev(), live1.ino()),
            orig_dev_ino,
            "retried lease must be on a new inode, not the unlinked original"
        );
        assert!(closure_snapshot_lease_held(&root, "racy"));
        drop(lease1);
        assert!(!closure_snapshot_lease_held(&root, "racy"));

        // Case 2: `<label>.lock` is unlinked AND replaced with a brand-new inode after `flock`
        // -> acquirer detects the dev/ino mismatch against `lstat(path)` and retries onto the
        // replacement inode.
        let pin_path2 = root.join(".inode-pin-2");
        fs::hard_link(&lock_path, &pin_path2).unwrap();
        let pre_replace_ino = (live1.dev(), live1.ino());
        let hook_hits2 = Arc::new(AtomicUsize::new(0));
        let hook_hits2_c = Arc::clone(&hook_hits2);
        let lock_path_c2 = lock_path.clone();
        digest_test_hooks::set("closure_lease_after_flock", move || {
            if hook_hits2_c.fetch_add(1, Ordering::SeqCst) == 0 {
                let _ = fs::remove_file(&lock_path_c2);
                let _ = fs::write(&lock_path_c2, b"");
            }
        });
        let lease2 = acquire_closure_snapshot_lease(&root, "racy")
            .expect("acquirer must retry and succeed after racing unlink+recreate");
        digest_test_hooks::clear();
        assert_eq!(
            hook_hits2.load(Ordering::SeqCst),
            2,
            "acquirer must have retried once after the replaced-inode mismatch"
        );
        let mut st2: libc::stat = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::fstat(lease2.as_raw_fd(), &mut st2) }, 0);
        let live2 = fs::symlink_metadata(&lock_path).unwrap();
        assert_eq!(
            (st2.st_dev as u64, st2.st_ino as u64),
            (live2.dev(), live2.ino()),
            "acquired lease fd must match replacement lstat(path) dev/ino"
        );
        assert_ne!(
            (live2.dev(), live2.ino()),
            pre_replace_ino,
            "retried lease must lock the replacement inode, not the superseded one"
        );
        assert!(closure_snapshot_lease_held(&root, "racy"));
        drop(lease2);
        assert!(!closure_snapshot_lease_held(&root, "racy"));
        let _ = fs::remove_dir_all(&root);
    }

    /// `collect_closure_snapshots` must hold `LOCK_EX` across the entire purge-and-unlink
    /// sequence so no concurrent acquirer can take `LOCK_SH` mid-eviction, and must leave no
    /// stray `.lock` files behind for evicted snapshots.
    #[test]
    fn collect_closure_snapshots_holds_ex_lock_across_purge_and_unlink() {
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };

        let root = std::env::temp_dir().join(format!(
            "turbo_snap_collect_ex_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(root.join(CLOSURE_SNAPSHOT_USAGE_DIR)).unwrap();
        let backdate = |path: &Path, secs: u64| {
            let t = std::time::SystemTime::now() - std::time::Duration::from_secs(secs);
            let f = fs::OpenOptions::new().append(true).open(path).unwrap();
            f.set_times(std::fs::FileTimes::new().set_modified(t).set_accessed(t))
                .unwrap();
        };
        let stage = |label: &str, age_secs: u64| {
            fs::create_dir_all(root.join(label)).unwrap();
            fs::write(root.join(label).join("P.olean"), b"x").unwrap();
            let marker = root.join(CLOSURE_SNAPSHOT_USAGE_DIR).join(label);
            fs::write(&marker, b"").unwrap();
            backdate(&marker, age_secs);
        };
        for i in 0..CLOSURE_SNAPSHOT_KEEP {
            stage(&format!("keep{i:03}"), 0);
        }
        stage("victim", 1900);

        let saw_ex_lock = Arc::new(AtomicBool::new(false));
        let saw_ex_lock_c = Arc::clone(&saw_ex_lock);
        let root_c = root.clone();
        digest_test_hooks::set("closure_eviction_during_purge", move || {
            // While `collect_closure_snapshots` is about to purge `victim`, `LOCK_EX` must be
            // held on `victim.lock` (so a shared lease attempt fails immediately) and
            // `victim.lock` must still be linked until purge finishes.
            assert!(
                root_c.join("victim.lock").exists(),
                "lock file must stay linked while LOCK_EX guards purge"
            );
            assert!(
                acquire_closure_snapshot_lease(&root_c, "victim").is_none(),
                "concurrent LOCK_SH acquisition must be blocked while LOCK_EX guards purge"
            );
            saw_ex_lock_c.store(true, Ordering::SeqCst);
        });
        collect_closure_snapshots(&root, "");
        digest_test_hooks::clear();

        assert!(
            saw_ex_lock.load(Ordering::SeqCst),
            "eviction hook must have executed for victim"
        );
        assert!(!root.join("victim").exists(), "victim must be purged");
        assert!(
            !root.join("victim.lock").exists(),
            "evicted snapshot's lock file must be unlinked before LOCK_EX release"
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn snapshot_ancestors_still_match_honors_check_ctime_flag() {
        let base = vec![
            (PathBuf::from("/tmp/cache/closure-realm/closure-snapshots"), 1, 10, 1000, true, false),
            (PathBuf::from("/tmp/cache/closure-realm"), 1, 20, 2000, true, true),
            (PathBuf::from("/tmp"), 1, 30, 3000, false, false),
        ];
        // Sibling snapshot publish in `closure-snapshots` or temp churn in `/tmp` advances their
        // `ctime_ns` (and may toggle `has_subsec`) while keeping `(path, dev, ino)` intact.
        let mut benign = base.clone();
        benign[0].3 = 1500;
        benign[2].3 = 3500;
        benign[2].4 = true;
        assert!(snapshot_ancestors_still_match(&base, &benign));

        // Any `ctime_ns` advance on a `check_ctime == true` realm ancestor must still fail.
        let mut realm_mutated = base.clone();
        realm_mutated[1].3 = 2500;
        assert!(!snapshot_ancestors_still_match(&base, &realm_mutated));

        // Any inode swap on even a `check_ctime == false` ancestor must still fail.
        let mut ino_swapped = base.clone();
        ino_swapped[0].2 = 11;
        assert!(!snapshot_ancestors_still_match(&base, &ino_swapped));
    }
}
