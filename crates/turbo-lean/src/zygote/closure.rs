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
pub(super) fn run_digest_test_hook(_name: &'static str) {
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
    /// `fstat` was identical before and after the read.
    pub(super) stable: bool,
}

/// Digest a file through one open handle: canonicalize, open once, `fstat`, read, `fstat`
/// again. Nothing ever follows the pathname a second time, so a symlink or directory switched
/// mid-read cannot pair one object's stat tuple with another object's bytes. The memo is keyed
/// by the canonical path plus the opened object's `(dev, ino)` and filled only when both
/// `fstat` tuples are identical and the trust rule (`STAT_TRUST_WINDOW_NS`) holds.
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
    let mut file = match fs::File::open(&canon) {
        Ok(f) => f,
        Err(e) if not_found(&e) => return Ok(None),
        Err(_) => return Err(()),
    };
    let pre_meta = file.metadata().map_err(drop)?;
    if !pre_meta.is_file() {
        return Err(());
    }
    let pre = OleanFileStatSig::from_meta(&pre_meta);
    let is_olean = canon.extension().is_some_and(|e| e == "olean");
    let parse_deps = need_olean_deps && is_olean;
    let key = (canon.clone(), pre.dev, pre.ino);
    let trusted = dev_records_subsecond_timestamps(&pre);
    let memo = FILE_DIGEST_MEMO.get_or_init(Default::default);
    if trusted {
        if let Some(hit) = memo.lock().ok().and_then(|g| g.get(&key).cloned()) {
            if hit.sig == pre && (!parse_deps || hit.deps.is_some()) {
                return Ok(Some(FileRead {
                    canon,
                    sig: pre,
                    hash: hit.hash.to_hex().to_string(),
                    deps: hit.deps,
                    stable: true,
                }));
            }
        }
        if !has_active_digest_test_hook()
            && !crate::shm_cache::is_untrusted_shm_bypass_active()
            && crate::shm_cache::path_is_on_local_fs(&canon)
        {
            if let Some(shm_hit) = crate::module_builder::lookup_cached_artifact_file_hash(
                &canon,
                pre,
                parse_deps,
                true,
            ) {
                let hash = blake3::Hash::from(shm_hit.blake3);
                let deps = shm_hit
                    .olean_imports
                    .map(|(imps, _)| imps.into_iter().map(|i| i.module).collect::<Vec<String>>());
                if !parse_deps || deps.is_some() {
                    if let Ok(mut g) = memo.lock() {
                        if g.len() >= 524_288 {
                            g.clear();
                        }
                        g.insert(
                            key,
                            CachedFileDigest {
                                sig: pre,
                                hash,
                                deps: deps.clone(),
                            },
                        );
                    }
                    return Ok(Some(FileRead {
                        canon,
                        sig: pre,
                        hash: hash.to_hex().to_string(),
                        deps,
                        stable: true,
                    }));
                }
            }
        }
    }
    let read_started_ns = wall_clock_ns();
    run_digest_test_hook("file_digest_after_stat");
    let mut bytes = Vec::with_capacity(pre.size as usize);
    file.read_to_end(&mut bytes).map_err(drop)?;
    run_digest_test_hook("file_digest_after_read");
    let post = OleanFileStatSig::from_meta(&file.metadata().map_err(drop)?);
    let hash = blake3::hash(&bytes);
    let deps = parse_deps
        .then(|| crate::module_builder::parse_olean_binary_imports(&bytes))
        .flatten()
        .map(|(imps, _)| imps.into_iter().map(|i| i.module).collect::<Vec<String>>());
    let stable = post == pre;
    if stable
        && (!is_olean || deps.is_some())
        && trusted
        && read_started_ns > 0
        && pre.ctime_ns() < read_started_ns - STAT_TRUST_WINDOW_NS
    {
        if let Ok(mut g) = memo.lock() {
            if g.len() >= 524_288 {
                g.clear();
            }
            g.insert(
                key,
                CachedFileDigest {
                    sig: pre,
                    hash,
                    deps: deps.clone(),
                },
            );
        }
    }
    Ok(Some(FileRead {
        canon,
        sig: pre,
        hash: hash.to_hex().to_string(),
        deps,
        stable,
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
}

pub(super) fn digest_olean_path_entry(olean_path: &Path) -> OleanEntryDigest {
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
        };
    };
    stats[0] = Some(main.sig);
    hashes[0] = Some(main.hash.clone());
    bytes.extend_from_slice(main.hash.as_bytes());
    let mut stable = main.stable;
    for (idx, (tag, comp)) in olean_companion_paths(olean_path).iter().enumerate() {
        bytes.push(b'|');
        bytes.extend_from_slice(tag.as_bytes());
        bytes.push(b':');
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

pub(crate) fn is_resolved_toolchain_builtin_with_githash(
    search_dirs: &[&Path],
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
    if !search_dirs.iter().copied().any(is_sysroot_lib_lean_dir) {
        return true;
    }
    search_dirs
        .iter()
        .copied()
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

pub(crate) fn is_resolved_toolchain_builtin(
    search_dirs: &[&Path],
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
pub(crate) fn resolve_closure_module_with_githash(
    search_dirs: &[&Path],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
    toolchain_githash: Option<&str>,
) -> Option<PathBuf> {
    let resolved = crate::module_builder::resolve_olean_along_search_dirs(search_dirs, mod_name);
    let rel = crate::module_builder::module_name_to_rel_slash(mod_name);
    let pkg = rel.split('/').next().unwrap_or_default();
    let root = search_dirs
        .iter()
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

pub(crate) fn resolve_closure_module(
    search_dirs: &[&Path],
    mod_name: &str,
    toolchain_lib: Option<&Path>,
) -> Option<PathBuf> {
    resolve_closure_module_with_githash(search_dirs, mod_name, toolchain_lib, None)
}

pub(super) fn split_lean_path(lean_path: &str) -> Vec<&Path> {
    lean_path
        .split(':')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(Path::new)
        .collect()
}

/// Live verified stats + manifest digest for one module resolved inside a `TrustedPrebuiltDepRoot`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TrustedDepClosureEntry {
    pub(super) olean_path: PathBuf,
    pub(super) olean_artifact_digest: String,
    pub(super) stats: [Option<OleanFileStatSig>; 6],
}

/// Stat `.olean` and all 5 companion files (`.olean.server`, `.olean.private`, `.ilean`,
/// `.ir.sig`, `.ir`) without following symlinks. Returns `None` if the main `.olean` is missing
/// or if any present slot is a symlink or non-regular file.
pub(super) fn stat_olean_all_slots(olean_path: &Path) -> Option<[Option<OleanFileStatSig>; 6]> {
    let main = crate::module_builder::path_regular_stat_sig_nofollow(olean_path)?;
    let comps = olean_companion_paths(olean_path);
    let mut out = [Some(main), None, None, None, None, None];
    for (idx, (_, p)) in comps.iter().enumerate() {
        match fs::symlink_metadata(p) {
            Ok(m) if !m.file_type().is_symlink() && m.is_file() => {
                out[idx + 1] = Some(OleanFileStatSig::from_meta(&m));
            }
            Ok(_) => return None,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                out[idx + 1] = None;
            }
            Err(_) => return None,
        }
    }
    Some(out)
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
    /// Verified immutable `[prebuilt] trust_deps` roots skipped from snapshot copying (empty in
    /// untrusted mode and whenever `[prebuilt] trust_deps` is inactive).
    pub(super) trusted_dep_roots: Vec<crate::module_builder::TrustedPrebuiltDepRoot>,
    /// Modules resolved inside `trusted_dep_roots`, bound by live `.olean` + companion stat tuples.
    pub(super) trusted_dep_mods: std::collections::BTreeMap<String, TrustedDepClosureEntry>,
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
    /// Verified immutable `[prebuilt] trust_deps` roots appended to the worker's `LEAN_PATH`
    /// between the local snapshot dir and `toolchain_lib`, paired with their verified manifest
    /// stat so `binding()` catches any concurrent manifest/cache update.
    pub(super) trusted_dep_roots: Vec<(PathBuf, PathBuf, OleanFileStatSig)>,
    /// Every visited trusted-dep `.olean` and its 6-slot companion stat tuple verified at
    /// snapshot time so `binding()` catches any live `.olean`/companion rewrite even when the
    /// manifest file is untouched.
    pub(super) trusted_dep_files: Vec<(PathBuf, [Option<OleanFileStatSig>; 6])>,
    /// Per-device ctime fences covering `trusted_dep_roots` manifests and `trusted_dep_files`.
    pub(super) trusted_dep_fences: std::collections::HashMap<u64, i128>,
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
        let td_stat_ordered = |s: &OleanFileStatSig| -> bool {
            match self.trusted_dep_fences.get(&s.dev) {
                Some(&f) => s.ctime_ns() < f,
                None => {
                    self.taken_at_ns > 0
                        && s.ctime_ns() < self.taken_at_ns - STAT_TRUST_WINDOW_NS
                        && dev_records_subsecond_timestamps(s)
                }
            }
        };
        for (_, manifest_path, expected_stat) in &self.trusted_dep_roots {
            if crate::module_builder::path_regular_stat_sig_nofollow(manifest_path)
                != Some(*expected_stat)
            {
                return ClosureBinding::Changed;
            }
            ordered &= td_stat_ordered(expected_stat);
        }
        for (olean_path, expected_stats) in &self.trusted_dep_files {
            if stat_olean_all_slots(olean_path).as_ref() != Some(expected_stats) {
                return ClosureBinding::Changed;
            }
            for s in expected_stats.iter().flatten() {
                ordered &= td_stat_ordered(s);
            }
        }
        if ordered {
            ClosureBinding::Bound
        } else {
            ClosureBinding::Unproven
        }
    }

    #[cfg(target_os = "linux")]
    pub(super) fn worker_spawn_lean_path(&self, inherited_fd: std::os::unix::io::RawFd) -> String {
        let mut parts = Vec::with_capacity(2 + self.trusted_dep_roots.len());
        parts.push(format!("/proc/self/fd/{}", inherited_fd));
        for (dep_dir, _, _) in &self.trusted_dep_roots {
            parts.push(dep_dir.display().to_string());
        }
        if let Some(t) = &self.toolchain_lib {
            parts.push(t.display().to_string());
        }
        parts.join(":")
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
    verified_entries: std::collections::HashMap<(String, PathBuf), (OleanEntryDigest, i128)>,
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
        if !check_slot(comp, entry.stats[idx + 1]) {
            return false;
        }
    }
    true
}

impl ClosureSnapshot {
    /// Single pass: each module's entry is read once, and those same bytes feed both import
    /// discovery and the digest. Every entry is then re-read; if any changed meanwhile the
    /// closure was not stable and `complete` is `false`.
    pub(super) fn take(imports_csv: &str, lean_path: &str, toolchain_lib: Option<&Path>) -> Self {
        Self::take_inner(imports_csv, lean_path, toolchain_lib, None, Vec::new())
    }

    pub(super) fn take_with_trusted_deps(
        imports_csv: &str,
        lean_path: &str,
        toolchain_lib: Option<&Path>,
        trusted_dep_roots: Vec<crate::module_builder::TrustedPrebuiltDepRoot>,
    ) -> Self {
        Self::take_inner(imports_csv, lean_path, toolchain_lib, None, trusted_dep_roots)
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
        Self::take_inner(imports_csv, lean_path, toolchain_lib, Some(epoch), Vec::new())
    }

    fn take_inner(
        imports_csv: &str,
        lean_path: &str,
        toolchain_lib: Option<&Path>,
        mut epoch: Option<&mut EpochAuditClosure>,
        trusted_dep_roots: Vec<crate::module_builder::TrustedPrebuiltDepRoot>,
    ) -> Self {
        let taken_at_ns = wall_clock_ns();
        let canon_tc = toolchain_lib.and_then(|p| fs::canonicalize(p).ok());
        let tc_ref = canon_tc.as_deref().or(toolchain_lib);
        let search_dirs = split_lean_path(lean_path);
        let use_epoch = epoch.is_some() && !has_active_digest_test_hook();
        let mut worklist: Vec<String> = imports_csv
            .split(',')
            .filter_map(|m| parse_zygote_import_entry(m).map(|e| e.0))
            .collect();
        let mut entries = std::collections::BTreeMap::new();
        let mut reused_mods: std::collections::HashMap<String, i128> =
            std::collections::HashMap::new();
        let mut trusted_dep_mods: std::collections::BTreeMap<String, TrustedDepClosureEntry> =
            std::collections::BTreeMap::new();
        let mut complete = true;
        while let Some(mod_name) = worklist.pop() {
            if entries.contains_key(&mod_name) {
                continue;
            }
            let resolved_path = resolve_closure_module(&search_dirs, &mod_name, tc_ref);
            if let Some(ref olean_path) = resolved_path {
                if let Some(td) = crate::module_builder::match_trusted_dep_root_for_olean(
                    &trusted_dep_roots,
                    olean_path,
                ) {
                    if let (Some(verified_entry), Some(stats)) = (
                        td.verify_olean_entry(&mod_name, olean_path),
                        stat_olean_all_slots(olean_path),
                    ) {
                        worklist.extend(verified_entry.imports.iter().cloned());
                        trusted_dep_mods.insert(
                            mod_name.clone(),
                            TrustedDepClosureEntry {
                                olean_path: olean_path.clone(),
                                olean_artifact_digest: verified_entry.olean_artifact_digest.clone(),
                                stats,
                            },
                        );
                        entries.insert(mod_name, None);
                        continue;
                    }
                    // Untracked `.olean` or live stat differs from verified manifest: fall back
                    // to full content hashing and snapshot copying (fail-closed).
                }
            }
            let entry = resolved_path.map(|olean_path| {
                let cached = if use_epoch {
                    epoch.as_deref().and_then(|ep| {
                        ep.verified_entries
                            .get(&(mod_name.clone(), olean_path.clone()))
                            .and_then(|(cached_entry, fence)| {
                                (cached_entry.deps.is_some()
                                    && stat_olean_entry_matches(&olean_path, cached_entry, *fence))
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
                    None => digest_olean_path_entry(&olean_path),
                };
                match &e.deps {
                    Some(sub) => worklist.extend(sub.iter().cloned()),
                    None => complete = false,
                }
                (olean_path, e)
            });
            complete &=
                entry.is_some() || is_resolved_toolchain_builtin(&search_dirs, &mod_name, tc_ref);
            entries.insert(mod_name, entry);
        }

        // Per device, a fence strictly newer than every recorded `ctime`: `ctime` comes from a
        // coarse clock, so a file written just before the snapshot may share the probe's tick
        // (then a same-tick rewrite would keep its tuple); re-probe briefly until it does not.
        let mut newest: std::collections::HashMap<u64, i128> = std::collections::HashMap::new();
        for s in entries
            .values()
            .flatten()
            .flat_map(|(_, e)| e.stats.iter().flatten())
            .chain(trusted_dep_roots.iter().map(|r| &r.manifest_stat))
            .chain(trusted_dep_mods.values().flat_map(|e| e.stats.iter().flatten()))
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
        if !trusted_dep_roots.is_empty() {
            hasher.update(b"trusted-deps:");
            for r in &trusted_dep_roots {
                hasher.update(r.canon_lib_dir.as_os_str().as_encoded_bytes());
                hasher.update(b"=");
                hasher.update(r.stamp.as_bytes());
                hasher.update(b";");
            }
            hasher.update(b"|");
        }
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
                        digest_olean_path_entry(olean_path) == *e
                    };
                    complete &= still_same;
                }
                None if trusted_dep_mods.contains_key(mod_name) => {
                    if let Some(td_e) = trusted_dep_mods.get(mod_name) {
                        hasher.update(b"trusted-dep:");
                        hasher.update(td_e.olean_artifact_digest.as_bytes());
                        hasher.update(b";");
                        complete &= stat_olean_all_slots(&td_e.olean_path).as_ref()
                            == Some(&td_e.stats);
                    } else {
                        complete = false;
                        hasher.update(b"trusted-dep-missing;");
                    }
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
                                (mod_name.clone(), olean_path.clone()),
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
            trusted_dep_roots,
            trusted_dep_mods,
        }
    }

    /// Copy the closure into its private snapshot directory (fail closed: on any error the
    /// snapshot stays unmaterialized and nothing is labelled by it).
    pub(super) fn materialize(&mut self, toolchain_lib: Option<&Path>) {
        if !self.complete {
            return;
        }
        run_digest_test_hook("closure_materialize");
        match materialize_closure(
            &self.entries,
            toolchain_lib,
            &self.trusted_dep_roots,
            &self.trusted_dep_mods,
        ) {
            Ok(m) => self.materialized = Some(m),
            Err(SnapshotError::Changed) => self.materialize_changed = true,
            Err(SnapshotError::Io) => {}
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
        match materialize_closure_with_epoch(
            &self.entries,
            toolchain_lib,
            &self.trusted_dep_roots,
            &self.trusted_dep_mods,
            epoch,
        ) {
            Ok(m) => self.materialized = Some(m),
            Err(SnapshotError::Changed) => self.materialize_changed = true,
            Err(SnapshotError::Io) => {}
        }
    }

    /// The label of the bytes the worker imports, if they are a verified snapshot.
    pub(super) fn label(&self) -> Option<&str> {
        self.materialized.as_ref().map(|m| m.label.as_str())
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
        for r in &self.trusted_dep_roots {
            if crate::module_builder::path_regular_stat_sig_nofollow(&r.manifest_path)
                != Some(r.manifest_stat)
            {
                return ClosureBinding::Changed;
            }
        }
        let search_dirs = split_lean_path(&self.lean_path);
        for (mod_name, entry) in &self.entries {
            if let Some(td_e) = self.trusted_dep_mods.get(mod_name) {
                let still_trusted =
                    resolve_closure_module(&search_dirs, mod_name, self.toolchain_lib.as_deref())
                        .is_some_and(|p| {
                            p == td_e.olean_path
                                && stat_olean_all_slots(&p).as_ref() == Some(&td_e.stats)
                        });
                if !still_trusted {
                    return ClosureBinding::Changed;
                }
                continue;
            }
            let now = resolve_closure_module(&search_dirs, mod_name, self.toolchain_lib.as_deref())
                .map(|p| {
                    let e = digest_olean_path_entry(&p);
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
                .chain(self.trusted_dep_roots.iter().map(|r| &r.manifest_stat))
                .chain(
                    self.trusted_dep_mods
                        .values()
                        .flat_map(|e| e.stats.iter().flatten()),
                )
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
    Io,
}

impl From<std::io::Error> for SnapshotError {
    fn from(_: std::io::Error) -> Self {
        SnapshotError::Io
    }
}

/// Snapshots kept beyond the current one before the least recently used are collected.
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
                    return Err(SnapshotError::Io);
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
            return Err(SnapshotError::Io);
        }
        if meta.mode() & 0o077 != 0 {
            fs::set_permissions(&canon, fs::Permissions::from_mode(0o700))?;
        }
        Ok(canon)
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
        Err(SnapshotError::Io)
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
    Err(SnapshotError::Io)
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
        std::ffi::CString::new(dir.as_os_str().as_bytes()).map_err(|_| SnapshotError::Io)?;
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
/// its own handle before it is published read-only under its hash. The snapshot tree is made
/// of hardlinks to blobs, so an edit to one module copies only the changed files. Blobs are
/// never hardlinked to sources: Lean `mmap`s `.olean`s, and an in-place rewrite of a shared
/// inode would reach a cached env's untouched pages. Whatever the source path does after the
/// copy (rewritten, renamed over, symlink retargeted, a shadow appearing earlier on the
/// search path) the worker only sees verified blobs. The tree is published by an atomic
/// `rename` and re-verified on every use (cheaply, through the `fstat`-keyed memo), including
/// the absence of every companion the source lacks; `MaterializedClosure::binding` re-proves
/// after the import that no snapshot file was written. Modules resolved inside
/// `toolchain_lib` stay on the toolchain's search path; their hashes are part of the label.
pub(super) fn materialize_closure(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
    trusted_dep_roots: &[crate::module_builder::TrustedPrebuiltDepRoot],
    trusted_dep_mods: &std::collections::BTreeMap<String, TrustedDepClosureEntry>,
) -> Result<MaterializedClosure, SnapshotError> {
    materialize_closure_inner(entries, toolchain_lib, trusted_dep_roots, trusted_dep_mods, None)
}

pub(super) fn materialize_closure_with_epoch(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
    trusted_dep_roots: &[crate::module_builder::TrustedPrebuiltDepRoot],
    trusted_dep_mods: &std::collections::BTreeMap<String, TrustedDepClosureEntry>,
    epoch: &mut EpochAuditClosure,
) -> Result<MaterializedClosure, SnapshotError> {
    materialize_closure_inner(
        entries,
        toolchain_lib,
        trusted_dep_roots,
        trusted_dep_mods,
        Some(epoch),
    )
}

fn materialize_closure_inner(
    entries: &std::collections::BTreeMap<String, Option<(PathBuf, OleanEntryDigest)>>,
    toolchain_lib: Option<&Path>,
    trusted_dep_roots: &[crate::module_builder::TrustedPrebuiltDepRoot],
    trusted_dep_mods: &std::collections::BTreeMap<String, TrustedDepClosureEntry>,
    mut epoch: Option<&mut EpochAuditClosure>,
) -> Result<MaterializedClosure, SnapshotError> {
    let toolchain_lib = toolchain_lib.and_then(|p| fs::canonicalize(p).ok());
    // (relative name, expected hash or absent, source path)
    let mut files: Vec<(PathBuf, Option<String>, PathBuf)> = Vec::new();
    let mut label = blake3::Hasher::new();
    label.update(b"turbo-zygote-closure-snapshot:v2:");
    label.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    label.update(b":");
    if !trusted_dep_roots.is_empty() {
        label.update(b"trusted-deps:");
        for r in trusted_dep_roots {
            label.update(r.canon_lib_dir.as_os_str().as_encoded_bytes());
            label.update(b"=");
            label.update(r.stamp.as_bytes());
            label.update(b";");
        }
        label.update(b"|");
    }
    for (mod_name, entry) in entries {
        label.update(b"mod:");
        label.update(mod_name.as_bytes());
        let Some((src, e)) = entry else {
            if let Some(td_e) = trusted_dep_mods.get(mod_name) {
                label.update(b"|trusted-dep:");
                label.update(td_e.olean_artifact_digest.as_bytes());
                label.update(b";");
            } else {
                label.update(b"|toolchain-builtin;");
            }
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
    let mut sp_parts = Vec::with_capacity(2 + trusted_dep_roots.len());
    sp_parts.push(dir.display().to_string());
    for r in trusted_dep_roots {
        sp_parts.push(r.canon_lib_dir.display().to_string());
    }
    if let Some(t) = &toolchain_lib {
        sp_parts.push(t.display().to_string());
    }
    let search_path = sp_parts.join(":");
    let trusted_dep_bindings: Vec<(PathBuf, PathBuf, OleanFileStatSig)> = trusted_dep_roots
        .iter()
        .map(|r| {
            (
                r.canon_lib_dir.clone(),
                r.manifest_path.clone(),
                r.manifest_stat,
            )
        })
        .collect();
    let trusted_dep_files: Vec<(PathBuf, [Option<OleanFileStatSig>; 6])> = trusted_dep_mods
        .values()
        .map(|e| (e.olean_path.clone(), e.stats))
        .collect();
    // Re-hash every snapshot file through its own handle; return the verified tuples.
    let verify = |dir: &Path| -> Result<Vec<(PathBuf, OleanFileStatSig)>, SnapshotError> {
        let verify_one = |(rel, hash, _): &(PathBuf, Option<String>, PathBuf)|
         -> Result<Option<(PathBuf, OleanFileStatSig)>, SnapshotError> {
            let path = dir.join(rel);
            match read_file_digest_opts(&path, false).map_err(|_| SnapshotError::Io)? {
                // Opened by its canonical path: a symlink inside the snapshot is not ours.
                Some(r) if Some(&r.hash) == hash.as_ref() && r.stable && r.canon == path => {
                    Ok(Some((path, r.sig)))
                }
                None if hash.is_none() => Ok(None),
                _ => Err(SnapshotError::Changed),
            }
        };
        let par_workers = if files.len() >= 32 && !has_active_digest_test_hook() {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(4)
                .min(files.len())
        } else {
            1
        };
        if par_workers <= 1 {
            let mut verified = Vec::with_capacity(files.len());
            for item in &files {
                if let Some(v) = verify_one(item)? {
                    verified.push(v);
                }
            }
            return Ok(verified);
        }
        let next_idx = std::sync::atomic::AtomicUsize::new(0);
        let aborted = std::sync::atomic::AtomicBool::new(false);
        type VerifiedFile = Result<Option<(PathBuf, OleanFileStatSig)>, SnapshotError>;
        let slots: Vec<std::sync::Mutex<Option<VerifiedFile>>> =
            (0..files.len()).map(|_| std::sync::Mutex::new(None)).collect();
        std::thread::scope(|s| {
            for _ in 0..par_workers {
                s.spawn(|| loop {
                    if aborted.load(std::sync::atomic::Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= files.len() {
                        break;
                    }
                    let res = verify_one(&files[idx]);
                    if res.is_err() {
                        aborted.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                    if let Ok(mut g) = slots[idx].lock() {
                        *g = Some(res);
                    }
                });
            }
        });
        let mut verified = Vec::with_capacity(files.len());
        for slot in slots {
            match slot.into_inner().unwrap_or(None) {
                Some(Ok(Some(v))) => verified.push(v),
                Some(Ok(None)) => {}
                Some(Err(e)) => return Err(e),
                None => return Err(SnapshotError::Changed),
            }
        }
        Ok(verified)
    };
    let finish = |verified_dirs: Vec<(PathBuf, OleanFileStatSig)>,
                  verified_files: Vec<(PathBuf, OleanFileStatSig)>|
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
        let mut td_newest: std::collections::HashMap<u64, i128> = std::collections::HashMap::new();
        for (_, _, s) in &trusted_dep_bindings {
            let n = td_newest.entry(s.dev).or_insert(i128::MIN);
            *n = (*n).max(s.ctime_ns());
        }
        for (_, slots) in &trusted_dep_files {
            for s in slots.iter().flatten() {
                let n = td_newest.entry(s.dev).or_insert(i128::MIN);
                *n = (*n).max(s.ctime_ns());
            }
        }
        let mut trusted_dep_fences: std::collections::HashMap<u64, i128> =
            std::collections::HashMap::new();
        for (dev, td_ctime) in td_newest {
            if dev == root_dev {
                if let Some(f) = fence {
                    if f > td_ctime {
                        trusted_dep_fences.insert(dev, f);
                        continue;
                    }
                }
            }
            let mut prev: Option<i128> = None;
            for _ in 0..80 {
                match probe_ctime_fence(dev) {
                    Some(f) if f > td_ctime => {
                        trusted_dep_fences.insert(dev, f);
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
        // Hold a shared lease on this snapshot for the lifetime of the returned handle: an
        // active run's snapshot must not be evicted by a concurrent worker's collection pass
        // merely because its `.last-used` marker went idle while the run still needs it.
        #[cfg(unix)]
        let lease_fd = acquire_closure_snapshot_lease(&root, &label);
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
            trusted_dep_roots: trusted_dep_bindings.clone(),
            trusted_dep_files: trusted_dep_files.clone(),
            trusted_dep_fences,
        })
    };
    if dir.is_dir() {
        if let Ok(verified_files) = verify(&dir) {
            if let Ok(verified_dirs) = seal_and_stat_snapshot_dirs(&dir) {
                mark_closure_snapshot_used_in(&root, &label)?;
                if let Ok(mat) = finish(verified_dirs, verified_files) {
                    return Ok(mat);
                }
            }
        }
        // Not what its name says (a source rewritten in place through a hardlink, tampered
        // permissions, or partially collected): unseal and rebuild it.
        purge_snapshot_dir(&dir);
    }
    let blobs = ensure_private_dir(&root.join(CLOSURE_BLOB_DIR))?;
    let use_epoch_fastpath = epoch.is_some() && !has_active_digest_test_hook();
    let tmp = root.join(format!(".tmp-{}-{}", std::process::id(), next_tmp_id()));
    let mut preverified_sigs: Option<std::collections::HashMap<PathBuf, OleanFileStatSig>> = None;
    let built = (|| -> Result<(), SnapshotError> {
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(&tmp)?;
        }
        #[cfg(not(unix))]
        fs::create_dir(&tmp)?;
        let mut parents = std::collections::BTreeSet::new();
        let mut copy_jobs: Vec<(&Path, &str, &Path, PathBuf)> = Vec::with_capacity(files.len());
        for (rel, hash, src) in &files {
            let Some(hash) = hash.as_deref() else {
                continue;
            };
            let dst = tmp.join(rel);
            if let Some(parent) = dst.parent() {
                if parent != tmp {
                    parents.insert(parent.to_path_buf());
                }
            }
            copy_jobs.push((rel.as_path(), hash, src.as_path(), dst));
        }
        for parent in parents {
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                fs::DirBuilder::new()
                    .recursive(true)
                    .mode(0o700)
                    .create(&parent)?;
            }
            #[cfg(not(unix))]
            fs::create_dir_all(&parent)?;
        }
        if use_epoch_fastpath {
            // Resolve/populate epoch-verified blobs first so the parallel copy+hash stage
            // never re-reads already-verified blobs or takes locks.
            let ep = epoch.as_deref_mut().expect("use_epoch_fastpath requires epoch");
            let mut resolved_blobs: Vec<(PathBuf, Option<OleanFileStatSig>)> =
                Vec::with_capacity(copy_jobs.len());
            let mut newly_verified: Vec<(String, PathBuf, OleanFileStatSig)> = Vec::new();
            for &(_, hash, src, _) in &copy_jobs {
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
            let par_workers = if copy_jobs.len() >= 16 {
                std::thread::available_parallelism()
                    .map(|n| n.get().min(8))
                    .unwrap_or(4)
                    .min(copy_jobs.len())
            } else {
                1
            };
            let slots: Vec<std::sync::Mutex<Option<Result<OleanFileStatSig, SnapshotError>>>> =
                (0..copy_jobs.len())
                    .map(|_| std::sync::Mutex::new(None))
                    .collect();
            if par_workers <= 1 {
                for (idx, (_, hash, _, dst)) in copy_jobs.iter().enumerate() {
                    let (ref blob, blob_sig) = resolved_blobs[idx];
                    let res = copy_and_verify_snapshot_blob(blob, blob_sig, hash, dst);
                    if let Err(e) = res {
                        return Err(e);
                    }
                    if let Ok(mut g) = slots[idx].lock() {
                        *g = Some(res);
                    }
                }
            } else {
                let next_idx = std::sync::atomic::AtomicUsize::new(0);
                let aborted = std::sync::atomic::AtomicBool::new(false);
                std::thread::scope(|s| {
                    for _ in 0..par_workers {
                        s.spawn(|| loop {
                            if aborted.load(std::sync::atomic::Ordering::Relaxed) {
                                break;
                            }
                            let idx =
                                next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if idx >= copy_jobs.len() {
                                break;
                            }
                            let (_, hash, _, ref dst) = copy_jobs[idx];
                            let (ref blob, blob_sig) = resolved_blobs[idx];
                            let res = copy_and_verify_snapshot_blob(blob, blob_sig, hash, dst);
                            if res.is_err() {
                                aborted.store(true, std::sync::atomic::Ordering::Relaxed);
                            }
                            if let Ok(mut g) = slots[idx].lock() {
                                *g = Some(res);
                            }
                        });
                    }
                });
            }
            let mut sig_map = std::collections::HashMap::with_capacity(copy_jobs.len());
            for (idx, (rel, _, _, _)) in copy_jobs.iter().enumerate() {
                match slots[idx].lock().ok().and_then(|mut g| g.take()) {
                    Some(Ok(sig)) => {
                        sig_map.insert((*rel).to_path_buf(), sig);
                    }
                    Some(Err(e)) => return Err(e),
                    None => return Err(SnapshotError::Changed),
                }
            }
            preverified_sigs = Some(sig_map);
            return Ok(());
        }
        let par_workers = if copy_jobs.len() >= 32 && !has_active_digest_test_hook() {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(4)
                .min(copy_jobs.len())
        } else {
            1
        };
        if par_workers <= 1 {
            for (_, hash, src, dst) in &copy_jobs {
                copy_verified_snapshot_file(&blobs, hash, src, dst)?;
            }
        } else {
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let first_err: std::sync::Mutex<Option<SnapshotError>> = std::sync::Mutex::new(None);
            let aborted = std::sync::atomic::AtomicBool::new(false);
            std::thread::scope(|s| {
                for _ in 0..par_workers {
                    s.spawn(|| loop {
                        if aborted.load(std::sync::atomic::Ordering::Relaxed) {
                            break;
                        }
                        let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= copy_jobs.len() {
                            break;
                        }
                        let (_, hash, src, ref dst) = copy_jobs[idx];
                        if let Err(e) = copy_verified_snapshot_file(&blobs, hash, src, dst) {
                            aborted.store(true, std::sync::atomic::Ordering::Relaxed);
                            if let Ok(mut g) = first_err.lock() {
                                if g.is_none() {
                                    *g = Some(e);
                                }
                            }
                            break;
                        }
                    });
                }
            });
            if let Some(e) = first_err.into_inner().unwrap_or(None) {
                return Err(e);
            }
        }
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
    let (verified_dirs, verified_files) = match fs::rename(&tmp, &dir) {
        Ok(()) => {
            if let Some(ref sigs) = preverified_sigs {
                let res = seal_and_stat_snapshot_dirs(&dir)
                    .and_then(|vd| verify_preverified(&dir, sigs).map(|vf| (vd, vf)));
                match res {
                    Ok(pair) => pair,
                    Err(e) => {
                        purge_snapshot_dir(&dir);
                        return Err(e);
                    }
                }
            } else {
                match verify(&dir)
                    .and_then(|vf| seal_and_stat_snapshot_dirs(&dir).map(|vd| (vd, vf)))
                {
                    Ok(pair) => pair,
                    Err(e) => {
                        purge_snapshot_dir(&dir);
                        return Err(e);
                    }
                }
            }
        }
        Err(_) => {
            // Published concurrently by another request: use that one if it verifies.
            purge_snapshot_dir(&tmp);
            match verify(&dir)
                .and_then(|vf| seal_and_stat_snapshot_dirs(&dir).map(|vd| (vd, vf)))
            {
                Ok(pair) => pair,
                Err(e) => {
                    purge_snapshot_dir(&dir);
                    return Err(e);
                }
            }
        }
    };
    mark_closure_snapshot_used_in(&root, &label)?;
    collect_closure_snapshots(&root, &label);
    finish(verified_dirs, verified_files)
}

pub(super) const CLOSURE_BLOB_DIR: &str = "blobs";

/// Populate `dst` as a snapshot-private read-only inode holding `hash` (reflink/copy from the
/// verified blob cache, never a shared hardlink whose `ctime` would advance on sibling link/unlink).
pub(super) fn copy_verified_snapshot_file(
    blobs: &Path,
    hash: &str,
    src: &Path,
    dst: &Path,
) -> Result<(), SnapshotError> {
    if link_immutable_snapshot_file(src, dst, hash)? {
        return Ok(());
    }
    let blob = ensure_closure_blob(blobs, hash, src)?;
    copy_file_reflink(&blob, dst).map_err(|_| SnapshotError::Changed)?;
    let mut perms = fs::metadata(dst)?.permissions();
    perms.set_readonly(true);
    fs::set_permissions(dst, perms)?;
    Ok(())
}

pub(super) fn link_immutable_snapshot_file(src: &Path, dst: &Path, hash: &str) -> Result<bool, SnapshotError> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::{fs::MetadataExt, io::AsRawFd};
        let file = fs::File::open(src)?;
        let before = file.metadata()?;
        let mut flags: libc::c_long = 0;
        let verity = unsafe { libc::ioctl(file.as_raw_fd(), 0x80086601 as libc::c_ulong, &mut flags) } == 0 && flags & 0x00100000 != 0;
        let mut stat = std::mem::MaybeUninit::<libc::statvfs>::uninit();
        let readonly_fs = unsafe {
            libc::fstatvfs(file.as_raw_fd(), stat.as_mut_ptr()) == 0
                && stat.assume_init().f_flag & libc::ST_RDONLY != 0
        };
        if (!verity && !readonly_fs) || !before.permissions().readonly() {
            return Ok(false);
        }
        if fs::hard_link(src, dst).is_err() {
            return Ok(false);
        }
        let verified = read_file_digest_opts(dst, false)
            .ok()
            .flatten()
            .is_some_and(|r| {
                r.stable
                    && r.hash == hash
                    && r.sig.dev == before.dev()
                    && r.sig.ino == before.ino()
                    && fs::metadata(dst).is_ok_and(|after| {
                        after.len() == before.len()
                            && after.mtime() == before.mtime()
                            && after.mtime_nsec() == before.mtime_nsec()
                    })
            });
        if !verified {
            let _ = fs::remove_file(dst);
            return Err(SnapshotError::Changed);
        }
        Ok(true)
    }
    #[cfg(not(target_os = "linux"))]
    { let _ = (src, dst, hash); Ok(false) }
}

/// The verified blob holding `hash`, copied from `src` if not yet present.
pub(super) fn ensure_closure_blob(blobs: &Path, hash: &str, src: &Path) -> Result<PathBuf, SnapshotError> {
    let blob = blobs.join(hash);
    match read_file_digest_opts(&blob, false) {
        Ok(Some(r)) if r.hash == hash && r.stable => return Ok(blob),
        Ok(None) => {}
        // Not what its name says: replace it.
        _ => {
            let _ = fs::remove_file(&blob);
        }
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
                .map_err(|_| SnapshotError::Io)?;
            let c_blob = std::ffi::CString::new(blob.as_os_str().as_bytes())
                .map_err(|_| SnapshotError::Io)?;
            if unsafe { libc::link(c_tmp.as_ptr(), c_blob.as_ptr()) } == 0 {
                let _ = fs::remove_file(&tmp);
                return Ok(());
            }
            if std::io::Error::last_os_error().kind() == std::io::ErrorKind::AlreadyExists {
                if let Ok(Some(r)) = read_file_digest_opts(&blob, false) {
                    if r.hash == hash && r.stable {
                        let _ = fs::remove_file(&tmp);
                        return Ok(());
                    }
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
pub(super) fn collect_closure_snapshots(root: &Path, keep: &str) {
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
            if idle(&path) > 6 * CLOSURE_SNAPSHOT_MIN_IDLE {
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
            if *age > CLOSURE_SNAPSHOT_MIN_IDLE {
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
pub(super) fn discover_primary_workspace_root(
    effective_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
) -> Option<PathBuf> {
    if let Some(root) = env_vars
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
        .filter(|root| crate::lake_build::has_lake_config(root))
    {
        return Some(root);
    }
    for part in effective_lean_path.split(':').filter(|p| !p.is_empty()) {
        for anc in Path::new(part).ancestors() {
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
            return Some(anc.to_path_buf());
        }
    }
    None
}

/// Read `[prebuilt] trust_deps` from the enclosing workspace's `turbo-lean.toml`, if any.
/// Callers MUST only invoke this in trusted mode (`trust_domain == "trusted"`).
pub(crate) fn load_workspace_trusted_prebuilt_deps(
    effective_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
) -> Option<String> {
    if has_active_digest_test_hook() || crate::shm_cache::is_untrusted_shm_bypass_active() {
        return None;
    }
    let ws_root = discover_primary_workspace_root(effective_lean_path, env_vars)?;
    let cfg_path = ws_root.join("turbo-lean.toml");
    let raw = fs::read_to_string(&cfg_path).ok()?;
    let pats = crate::shm_cache::toml_string_array(&raw, "prebuilt", "trust_deps")?;
    let joined = pats
        .into_iter()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join(",");
    (!joined.is_empty()).then_some(joined)
}

/// Resolve verified clean git-pinned `[prebuilt] trust_deps` search roots for `resolve_zygote_context`.
/// Always returns empty in untrusted mode, under active digest test hooks, or when unset.
pub(super) fn resolve_trusted_dep_roots_for_zygote_env(
    effective_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    policy_digest: &str,
) -> Vec<crate::module_builder::TrustedPrebuiltDepRoot> {
    if has_active_digest_test_hook() || crate::shm_cache::is_untrusted_shm_bypass_active() {
        return Vec::new();
    }
    let pats: Vec<String> = match env_vars.get(crate::splitter::TRUSTED_PREBUILT_DEPS_ENV) {
        Some(raw) => raw
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .collect(),
        None => crate::splitter::active_prebuilt_deps_trust_patterns(),
    };
    if pats.is_empty() {
        return Vec::new();
    }
    let Some(ws_root) = discover_primary_workspace_root(effective_lean_path, env_vars) else {
        return Vec::new();
    };
    let Ok(cfg) = crate::module_builder::resolve_project_config(&ws_root) else {
        return Vec::new();
    };
    let search_dirs: Vec<PathBuf> = split_lean_path(effective_lean_path)
        .into_iter()
        .map(Path::to_path_buf)
        .collect();
    crate::module_builder::resolve_trusted_prebuilt_dep_roots_with_policy_digest(
        &cfg,
        &search_dirs,
        &pats,
        policy_digest,
    )
}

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
            for part in effective_lean_path.split(':').filter(|p| !p.is_empty()) {
                // Walk every ancestor without an arbitrary depth cap so deeply nested custom
                // `buildDir` / `leanLibDir` layouts still resolve their enclosing package root.
                // Skip Lake-managed dependencies under `<workspace>/.lake/packages/<dep>` when
                // `<workspace>` itself has a Lake config: Lake builds dependencies under the
                // enclosing workspace's toolchain (and `resolve_project_config(<workspace>)`
                // already covers every `dep_pkg`), whereas treating `<dep>` as a standalone root
                // evaluates `<dep>`'s own potentially-older `lean-toolchain` and custom targets.
                for anc in Path::new(part).ancestors() {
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
    for seg in effective_lean_path.split(':') {
        let s = seg.trim();
        if s.is_empty() {
            continue;
        }
        let dir = Path::new(s);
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
        // 40 snapshots past the idle window; `leased` is the OLDEST of them all.
        let mut labels: Vec<String> = (0..40).map(|i| format!("snap{i:03}")).collect();
        labels.push("leased".to_string());
        for label in &labels {
            stage(label, if label == "leased" { 1900 } else { 900 });
        }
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
            !root.join("leased").exists(),
            "a snapshot must be collectable once its lease is released"
        );
        assert!(
            !root.join("orph2.lock").exists(),
            "released orphan lease file must be collected"
        );
        let _ = fs::remove_dir_all(&root);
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
