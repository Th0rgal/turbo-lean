//! Unified `/dev/shm` Cache Management, Atomic Staging Writes, and LRU Quota Enforcement.
//!
//! Provides schema versioning (`SHM_CACHE_SCHEMA_VERSION`), race-free atomic write-then-rename
//! into `/dev/shm` (`atomic_write_shm`), opt-in diagnostic logging (`debug_log_cache_err`), and
//! bounded LRU quota eviction (`enforce_shm_quota_lru`).

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

/// Schema version for `/dev/shm` project stat summaries, split caches, and daemon state files.
pub const SHM_CACHE_SCHEMA_VERSION: u32 = 2;

/// Default `/dev/shm` cache quota in MiB when `TURBO_LEAN_MAX_SHM_MB` is unset.
pub const DEFAULT_MAX_SHM_MB: u64 = 512;

static SHM_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Emit a diagnostic warning to `stderr` when `TURBO_LEAN_DEBUG=1` is set in the environment.
pub fn debug_log_cache_err(context: &str, err: &dyn std::fmt::Display) {
    if std::env::var("TURBO_LEAN_DEBUG").as_deref() == Ok("1") {
        eprintln!("[turbo-lean:shm-debug] {}: {}", context, err);
    }
}

/// Resolve the per-user RAM staging directory (`/dev/shm/turbo-lean-staging-<uid>`, falling back
/// to `$TMPDIR/turbo-lean-staging-<uid>`), honoring `TURBO_LEAN_STAGING_DIR` when set.
pub fn staging_shm_dir() -> PathBuf {
    if let Ok(override_dir) = std::env::var("TURBO_LEAN_STAGING_DIR") {
        let t = override_dir.trim();
        if !t.is_empty() {
            return PathBuf::from(t);
        }
    }
    #[cfg(unix)]
    let uid = unsafe { libc::geteuid() };
    #[cfg(not(unix))]
    let uid = 0u32;
    let base = if Path::new("/dev/shm").is_dir() {
        PathBuf::from("/dev/shm")
    } else {
        std::env::temp_dir()
    };
    base.join(format!(
        "turbo-lean-staging-{}-{}",
        uid,
        crate::build_epoch_short()
    ))
}

pub fn configured_cache_root_env() -> Option<PathBuf> {
    let non_empty = |k: &str| {
        std::env::var(k)
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
    };
    non_empty("TURBO_LEAN_HOME")
        .or_else(|| non_empty("TURBO_LEAN_CACHE_DIR"))
        .map(PathBuf::from)
}

/// Persistent per-user cache root for the store.
pub fn cache_root() -> PathBuf {
    persistent_cache_root().unwrap_or_else(|| PathBuf::from("/tmp/.cache/turbo-lean"))
}

/// [`cache_root`] without its shared, un-UID-scoped `/tmp/.cache/turbo-lean` last resort:
/// `None` when `TURBO_LEAN_HOME`, `TURBO_LEAN_CACHE_DIR`, and `HOME` are all unset.
pub fn persistent_cache_root() -> Option<PathBuf> {
    persistent_cache_root_from(configured_cache_root_env(), std::env::var_os("HOME"))
}

fn persistent_cache_root_from(
    configured: Option<PathBuf>,
    home: Option<std::ffi::OsString>,
) -> Option<PathBuf> {
    configured.or_else(|| home.map(|h| PathBuf::from(h).join(".cache/turbo-lean")))
}

/// A directory another local user cannot rename or replace entries in: owned by root or
/// `geteuid()`, and group/other-writable only when sticky (like the default `/tmp`).
#[cfg(unix)]
fn trusted_dir_meta(meta: &fs::Metadata) -> bool {
    use std::os::unix::fs::MetadataExt;
    let euid = unsafe { libc::geteuid() };
    let writable_by_others = meta.mode() & 0o022 != 0 && meta.mode() & 0o1000 == 0;
    meta.is_dir() && (meta.uid() == 0 || meta.uid() == euid) && !writable_by_others
}

/// Every ancestor of the already-resolved `canonical` path (inclusive, up to `/`) is a
/// [`trusted_dir_meta`] directory.
#[cfg(unix)]
pub(crate) fn resolved_ancestors_trusted(canonical: &Path) -> bool {
    canonical
        .ancestors()
        .all(|anc| fs::metadata(anc).is_ok_and(|m| trusted_dir_meta(&m)))
}

#[cfg(unix)]
fn check_stopping_ancestor_is_dir(dir: &Path) -> std::io::Result<&Path> {
    let mut stop = None;
    for anc in dir.ancestors() {
        if anc.as_os_str().is_empty() { break; }
        match fs::symlink_metadata(anc) {
            Ok(m) if m.file_type().is_symlink() => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
            Ok(m) if m.file_type().is_dir() => if stop.is_none() { stop = Some(anc); },
            Ok(_) => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, format!("ancestor is not a directory: {}", anc.display()))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && stop.is_none() => {}
            Err(e) => return Err(e),
        }
    }
    Ok(stop.unwrap_or_else(|| Path::new(".")))
}

#[cfg(unix)]
fn create_private_dir_chain(dir: &Path) -> std::io::Result<()> {
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt, io::AsRawFd};
    let norm: PathBuf = dir.components().collect();
    if norm.as_os_str().is_empty() || norm == Path::new(".") { return Ok(()); }
    let stop = check_stopping_ancestor_is_dir(&norm)?;
    let rel = if stop == Path::new(".") { norm.as_path() } else {
        norm.strip_prefix(stop).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid dir prefix"))?
    };
    if rel.as_os_str().is_empty() { return Ok(()); }
    let mut cur = crate::db::open_dir_fd(stop, true)?;
    for comp in rel.components() {
        let std::path::Component::Normal(seg) = comp else {
            return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal component in private dir chain"));
        };
        let c = std::ffi::CString::new(seg.as_bytes()).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in dir"))?;
        let created = match unsafe { libc::mkdirat(cur.as_raw_fd(), c.as_ptr(), 0o700) } {
            0 => true,
            _ => {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::AlreadyExists { false } else { return Err(err); }
            }
        };
        let next = crate::db::child_directory(&cur, seg, false)?;
        if created { next.set_permissions(fs::Permissions::from_mode(0o700))?; }
        cur = next;
    }
    Ok(())
}

/// Verify (creating missing components `0o700`) that `root` is an absolute, `..`-free,
/// non-symlink [`trusted_dir_meta`] directory whose every lexical and resolved ancestor up to
/// `/` is trusted too, so no other local user can swap anything beneath it.
#[cfg(unix)]
fn ensure_trusted_cache_root(root: &Path) -> Option<()> {
    use std::os::unix::fs::MetadataExt;
    // Drop trailing slashes / `.` components: `lstat("link/")` follows the symlink.
    let root: PathBuf = root.components().collect();
    let root = root.as_path();
    if !root.is_absolute()
        || root
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return None;
    }
    let euid = unsafe { libc::geteuid() };
    for anc in root.ancestors() {
        match fs::symlink_metadata(anc) {
            // Intermediate symlinks are fine when nobody else could have planted them; their
            // targets are checked through the resolved chain below.
            Ok(m) if m.file_type().is_symlink() => {
                if anc == root || (m.uid() != 0 && m.uid() != euid) {
                    return None;
                }
            }
            Ok(m) if !trusted_dir_meta(&m) => return None,
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(_) => return None,
        }
    }
    let existing = root.ancestors().find(|a| fs::symlink_metadata(a).is_ok())?;
    if !resolved_ancestors_trusted(&fs::canonicalize(existing).ok()?) {
        return None;
    }
    create_private_dir_chain(root).ok()?;
    // Re-check the resolved chain: a sticky ancestor (like /tmp) leaves a window while the
    // missing components are created one by one.
    if !resolved_ancestors_trusted(&fs::canonicalize(root).ok()?) {
        return None;
    }
    let meta = fs::symlink_metadata(root).ok()?;
    (!meta.file_type().is_symlink() && trusted_dir_meta(&meta)).then_some(())
}

/// Package publication protocol (independent of HOME/TURBO_LEAN_HOME): every new reader
/// and publisher first locks the existing package directory, then the legacy
/// `.lake/build/.turbo_publish.lock`. Default users create that legacy lock as before,
/// preserving exclusion with old binaries. Opted-out users open it read-only WITHOUT
/// O_CREAT. When absent, readers must validate artifact and legacy-lock snapshots:
/// old publishers can create the legacy file without taking the directory lock.
/// Lock files must never be unlinked.
pub fn acquire_publish_flock(
    pkg_root: &Path,
    exclusive: bool,
    preserve_lake: bool,
) -> std::io::Result<PublishFlockGuard> {
    let mut d_opts = fs::OpenOptions::new();
    d_opts.read(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut d_opts, libc::O_DIRECTORY | libc::O_CLOEXEC);
    let directory = flock_file(d_opts.open(pkg_root)?, exclusive, false)?;
    let lock_path = pkg_root.join(".lake/build/.turbo_publish.lock");
    let legacy = if preserve_lake {
        let mut l_opts = fs::OpenOptions::new();
        l_opts.read(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::custom_flags(&mut l_opts, libc::O_NOFOLLOW | libc::O_CLOEXEC);
        match l_opts.open(&lock_path) {
            Ok(file) => flock_file(file, exclusive, false)?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(e),
        }
    } else {
        acquire_flock(&lock_path, exclusive, false)?
    };
    Ok(PublishFlockGuard {
        _legacy: legacy,
        _directory: directory,
        lock_path,
    })
}

/// Release the legacy lock before the package directory lock (field drop order).
pub struct PublishFlockGuard {
    _legacy: Option<FlockGuard>,
    _directory: Option<FlockGuard>,
    lock_path: PathBuf,
}

#[derive(PartialEq, Eq)]
struct ArtifactStamp {
    size: u64,
    modified: SystemTime,
    #[cfg(unix)]
    identity: (u64, u64, i64, i64),
}

impl ArtifactStamp {
    fn from_metadata(meta: fs::Metadata) -> std::io::Result<Self> {
        Ok(Self {
            size: meta.len(),
            modified: meta.modified()?,
            #[cfg(unix)]
            identity: {
                use std::os::unix::fs::MetadataExt;
                (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec())
            },
        })
    }

    fn at(path: &Path) -> std::io::Result<Option<Self>> {
        match fs::metadata(path) {
            Ok(meta) => Self::from_metadata(meta).map(Some),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }
}

impl PublishFlockGuard {
    /// Snapshot all candidates (including missing companions) before any read, then
    /// discard the entire result if an old publisher changed the set or lock inode.
    pub fn read_consistent<T>(
        &self,
        paths: &[PathBuf],
        read: impl FnOnce() -> anyhow::Result<T>,
    ) -> anyhow::Result<T> {
        let legacy = self
            ._legacy
            .as_ref()
            .map(|g| ArtifactStamp::from_metadata(g.0.metadata()?))
            .transpose()?;
        let stable_lock = || -> anyhow::Result<()> {
            anyhow::ensure!(
                ArtifactStamp::at(&self.lock_path)? == legacy,
                "Publication lock appeared or changed during artifact read: {}; retry the build",
                self.lock_path.display()
            );
            Ok(())
        };
        stable_lock()?;
        let before = paths
            .iter()
            .map(|p| ArtifactStamp::at(p))
            .collect::<std::io::Result<Vec<_>>>()?;
        let result = read();
        for (path, stamp) in paths.iter().zip(before) {
            anyhow::ensure!(
                ArtifactStamp::at(path)? == stamp,
                "Artifact changed during publication read: {}; retry the build",
                path.display()
            );
        }
        stable_lock()?;
        result
    }
}

/// RAII advisory `flock` guard that releases `LOCK_UN` on drop.
pub struct FlockGuard(pub fs::File);

impl Drop for FlockGuard {
    fn drop(&mut self) {
        #[cfg(unix)]
        unsafe {
            use std::os::unix::io::AsRawFd;
            let _ = libc::flock(self.0.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

static REGISTERED_STORE_ROOTS: std::sync::OnceLock<std::sync::RwLock<std::collections::BTreeSet<PathBuf>>> =
    std::sync::OnceLock::new();

pub(crate) fn register_store_root(root: &Path) {
    let norm: PathBuf = root.components().collect();
    if norm.as_os_str().is_empty() { return; }
    let set = REGISTERED_STORE_ROOTS.get_or_init(|| std::sync::RwLock::new(std::collections::BTreeSet::new()));
    if set.read().ok().is_some_and(|g| g.contains(&norm)) { return; }
    if let Ok(mut g) = set.write() { g.insert(norm); }
}

#[derive(Clone)]
enum StagingAnchor {
    ShmBase(PathBuf),
    StoreRoot(PathBuf),
}

fn staging_anchor(path: &Path) -> Option<StagingAnchor> {
    let norm: PathBuf = path.components().collect();
    if norm.as_os_str().is_empty() { return None; }
    let mut best: Option<(usize, StagingAnchor)> = None;
    let mut consider = |stage_root: PathBuf, kind: StagingAnchor| {
        if !stage_root.as_os_str().is_empty() && norm.starts_with(&stage_root) {
            let depth = stage_root.components().count();
            let replace = match &best {
                None => true,
                Some((d, prev)) => depth > *d || (depth == *d && matches!((prev, &kind), (StagingAnchor::ShmBase(_), StagingAnchor::StoreRoot(_)))),
            };
            if replace { best = Some((depth, kind)); }
        }
    };
    for shm in [staging_shm_dir(), crate::zygote::OneShotGuard::persistent_staging_dir()] {
        let b: PathBuf = shm.components().collect();
        consider(b.clone(), StagingAnchor::ShmBase(b));
    }
    for sr in [configured_cache_root_env(), persistent_cache_root(), Some(cache_root())].into_iter().flatten() {
        let r: PathBuf = sr.components().collect();
        if !r.as_os_str().is_empty() { consider(r.join("staging"), StagingAnchor::StoreRoot(r)); }
    }
    if let Some(lock) = REGISTERED_STORE_ROOTS.get() {
        if let Ok(set) = lock.read() {
            for r in set.iter() { consider(r.join("staging"), StagingAnchor::StoreRoot(r.clone())); }
        }
    }
    best.map(|(_, k)| k)
}

fn is_private_staging_parent(parent: &Path) -> bool { staging_anchor(parent).is_some() }

#[cfg(unix)]
fn step_private_dir_fd(parent_fd: &fs::File, seg: &std::ffi::OsStr, create: bool, mask: u32) -> std::io::Result<fs::File> {
    use std::os::unix::{ffi::OsStrExt, fs::{MetadataExt, PermissionsExt}, io::AsRawFd};
    let b = seg.as_bytes();
    if b.is_empty() || b == b"." || b == b".." || b.contains(&b'/') {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid staging segment"));
    }
    let c = std::ffi::CString::new(b).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in staging segment"))?;
    let mut created_now = false;
    let dir_f = match crate::db::child_directory(parent_fd, seg, false) {
        Ok(f) => f,
        Err(e) if create && e.kind() == std::io::ErrorKind::NotFound => {
            if unsafe { libc::mkdirat(parent_fd.as_raw_fd(), c.as_ptr(), 0o700) } == 0 { created_now = true; }
            else { let me = std::io::Error::last_os_error(); if me.kind() != std::io::ErrorKind::AlreadyExists { return Err(me); } }
            crate::db::child_directory(parent_fd, seg, false)?
        }
        Err(e) => return Err(e),
    };
    if created_now { dir_f.set_permissions(fs::Permissions::from_mode(0o700))?; }
    let meta = dir_f.metadata()?;
    let (_, _, key) = crate::db::stat_in_dir_nofollow(parent_fd, &c)?;
    if !meta.file_type().is_dir() || (meta.dev(), meta.ino()) != key {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "staging directory failed nofollow verification"));
    }
    if meta.uid() != unsafe { libc::geteuid() } || (meta.mode() & if created_now { 0o077 } else { mask }) != 0 {
        return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, "staging directory is not privately owned (0700) by current uid"));
    }
    Ok(dir_f)
}

#[cfg(unix)]
fn walk_staging_dir_fd(dir: &Path, require_700: bool, create: bool) -> std::io::Result<fs::File> {
    let norm: PathBuf = dir.components().collect();
    let eff = if norm.as_os_str().is_empty() { Path::new(".") } else { norm.as_path() };
    let step = |pfd: &fs::File, seg: &std::ffi::OsStr, mask: u32| {
        if require_700 { step_private_dir_fd(pfd, seg, create, mask) } else { crate::db::child_directory(pfd, seg, false) }
    };
    match staging_anchor(eff) {
        Some(StagingAnchor::ShmBase(base)) => {
            let anchor_parent = base.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
            let anchor_seg = base.file_name().ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "missing staging anchor"))?;
            if create && !anchor_parent.exists() {
                if fs::symlink_metadata(anchor_parent).is_ok_and(|m| m.file_type().is_symlink()) { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
                create_private_dir_chain(anchor_parent)?;
            }
            let anchor_mask = if create && eff != base { 0o022 } else { 0o077 };
            let mut cur = step(&crate::db::open_dir_fd(anchor_parent, false)?, anchor_seg, anchor_mask)?;
            for comp in eff.strip_prefix(&base).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "outside staging anchor"))?.components() {
                match comp {
                    std::path::Component::CurDir => {}
                    std::path::Component::Normal(seg) => cur = step(&cur, seg, 0o077)?,
                    _ => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal staging component")),
                }
            }
            return Ok(cur);
        }
        Some(StagingAnchor::StoreRoot(store_root)) => {
            if create && !store_root.exists() {
                if fs::symlink_metadata(&store_root).is_ok_and(|m| m.file_type().is_symlink()) { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
                create_private_dir_chain(&store_root)?;
            }
            let mut cur = step(&crate::db::open_dir_fd(&store_root, false)?, std::ffi::OsStr::new("staging"), 0o077)?;
            for comp in eff.strip_prefix(store_root.join("staging")).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "outside staging anchor"))?.components() {
                match comp {
                    std::path::Component::CurDir => {}
                    std::path::Component::Normal(seg) => cur = step(&cur, seg, 0o077)?,
                    _ => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal staging component")),
                }
            }
            return Ok(cur);
        }
        None => {}
    }
    if require_700 {
        check_stopping_ancestor_is_dir(eff)?;
        if create && fs::symlink_metadata(eff).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) { create_private_dir_chain(eff)?; }
        let parent = eff.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let seg = eff.file_name().ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "missing dir name"))?;
        return step_private_dir_fd(&crate::db::open_dir_fd(parent, true)?, seg, false, 0o077);
    }
    match crate::db::open_dir_fd(eff, true) {
        Ok(f) => Ok(f),
        Err(e) if e.raw_os_error() == Some(libc::ENOTDIR) && fs::symlink_metadata(eff).is_ok_and(|m| m.file_type().is_symlink()) => Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) => Err(e),
    }
}

pub(crate) fn open_staging_dir_nofollow(dir: &Path) -> std::io::Result<fs::File> { walk_staging_dir_fd(dir, false, false) }

fn open_staging_parent_and_leaf(path: &Path) -> std::io::Result<(fs::File, std::ffi::CString)> {
    let norm: PathBuf = path.components().collect();
    let leaf = norm.file_name().and_then(|s| s.to_str()).ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid staging leaf"))?;
    let parent = norm.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    Ok((open_staging_dir_nofollow(parent)?, crate::db::c_store_leaf(leaf)?))
}

fn open_staging_regular_nofollow(path: &Path) -> std::io::Result<(fs::File, fs::Metadata)> {
    use std::os::unix::io::AsRawFd;
    open_staging_parent_and_leaf(path).and_then(|(dfd, c)| crate::db::open_regular_at_nofollow(dfd.as_raw_fd(), &c))
}

pub(crate) fn read_staging_nofollow(path: &Path) -> Option<Vec<u8>> {
    use std::io::Read;
    let (mut f, meta) = open_staging_regular_nofollow(path).ok()?;
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    f.read_to_end(&mut buf).ok().map(|_| buf)
}

pub(crate) fn staging_exists_nofollow(path: &Path) -> bool { open_staging_regular_nofollow(path).is_ok() }

pub(crate) fn unlink_staging_nofollow(path: &Path) -> std::io::Result<()> {
    open_staging_parent_and_leaf(path).and_then(|(dfd, c)| crate::db::unlinkat_in_dir(&dfd, &c))
}

fn ensure_parent_dir_for_leaf_write(parent: &Path) -> std::io::Result<()> {
    if parent.as_os_str().is_empty() || parent == Path::new(".") {
        return Ok(());
    }
    if is_private_staging_parent(parent) {
        ensure_private_dir_all(parent)?;
        #[cfg(unix)]
        private_parent_chain_io(parent)?;
        return Ok(());
    }
    fs::create_dir_all(parent)?;
    if !fs::metadata(parent)?.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("parent directory is not a directory: {}", parent.display()),
        ));
    }
    Ok(())
}

pub(crate) fn ensure_private_dir_all(dir: &Path) -> std::io::Result<()> {
    let norm: PathBuf = dir.components().collect();
    if norm.as_os_str().is_empty() || norm == Path::new(".") { return Ok(()); }
    #[cfg(unix)] { walk_staging_dir_fd(&norm, true, true).map(drop) }
    #[cfg(not(unix))] { fs::create_dir_all(&norm) }
}

/// Acquire an advisory `flock` (`exclusive` => `LOCK_EX`, else `LOCK_SH`; `nonblocking` => `| LOCK_NB`).
/// Returns `Ok(None)` when `nonblocking` is true and another holder currently owns a conflicting lock.
pub fn acquire_flock(
    lock_path: &Path,
    exclusive: bool,
    nonblocking: bool,
) -> std::io::Result<Option<FlockGuard>> {
    if let Some(parent) = lock_path.parent() {
        ensure_parent_dir_for_leaf_write(parent)?;
    }
    let mut opts = fs::OpenOptions::new();
    opts.create(true).read(true).write(true).truncate(false);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::custom_flags(&mut opts, libc::O_NOFOLLOW | libc::O_CLOEXEC);
    flock_file(opts.open(lock_path)?, exclusive, nonblocking)
}

fn flock_file(
    f: fs::File,
    exclusive: bool,
    nonblocking: bool,
) -> std::io::Result<Option<FlockGuard>> {
    #[cfg(unix)]
    {
        use std::os::unix::io::AsRawFd;
        let fd = f.as_raw_fd();
        let fl = unsafe { libc::fcntl(fd, libc::F_GETFD) };
        if fl < 0 || ((fl & libc::FD_CLOEXEC) == 0 && unsafe { libc::fcntl(fd, libc::F_SETFD, fl | libc::FD_CLOEXEC) } < 0) {
            return Err(std::io::Error::last_os_error());
        }
        let mut op = if exclusive { libc::LOCK_EX } else { libc::LOCK_SH };
        if nonblocking { op |= libc::LOCK_NB; }
        if unsafe { libc::flock(fd, op) } != 0 {
            let err = std::io::Error::last_os_error();
            if nonblocking && err.kind() == std::io::ErrorKind::WouldBlock {
                return Ok(None);
            }
            return Err(err);
        }
    }
    #[cfg(not(unix))]
    let _ = (exclusive, nonblocking);
    Ok(Some(FlockGuard(f)))
}

/// Execute `f` while holding an advisory `flock` (`LOCK_EX` or `LOCK_EX | LOCK_NB`) on `lock_path`.
/// Returns `None` only when `nonblocking` is true and the lock is currently held by another process.
pub fn with_shm_flock<F, R>(lock_path: &Path, nonblocking: bool, f: F) -> Option<R>
where
    F: FnOnce() -> R,
{
    let _guard = match acquire_flock(lock_path, true, nonblocking) {
        Ok(Some(g)) => Some(g),
        Ok(None) => return None,
        Err(_) => None,
    };
    Some(f())
}

/// Atomically load, mutate, and persist a JSON state file guarded by `lock_path` + `atomic_write_shm`.
pub fn update_locked_shm_json<T, F, R>(json_path: &Path, lock_path: &Path, pretty: bool, f: F) -> R
where
    T: serde::de::DeserializeOwned + serde::Serialize + Default,
    F: FnOnce(&mut T) -> R,
{
    with_shm_flock(lock_path, false, || {
        let mut state: T = read_staging_nofollow(json_path)
            .and_then(|b| serde_json::from_slice(&b).ok())
            .unwrap_or_default();
        let out = f(&mut state);
        let encoded = if pretty {
            serde_json::to_vec_pretty(&state)
        } else {
            serde_json::to_vec(&state)
        };
        if let Ok(bytes) = encoded {
            let _ = atomic_write_shm(json_path, &bytes);
        }
        out
    })
    .expect("blocking with_shm_flock always returns Some")
}

/// One pass of the 5-state TOML 1.0 quote scanner (`"..."`, `"""..."""`, `'...'`,
/// `'''...'''`; backslash escapes in the basic forms) over `line`, from state `q` to the
/// line's end state. Returns the comment-cut prefix (text before an unquoted `#`) and its
/// unquoted `[` minus `]` delta, from one pass so the cut and the count agree on what is
/// quoted.
fn scan_toml_line<'a>(line: &'a str, q: &mut u8) -> (&'a str, i32) {
    let (cut, delta, _) = scan_toml_line_tracking(line, q);
    (cut, delta)
}

/// `scan_toml_line`, also answering whether the multi-line string open at the line's end
/// (state 2 or 4) opened on this line rather than carrying in from an earlier one. It is
/// the same pass, so the cut, the count and the string's start agree.
fn scan_toml_line_tracking<'a>(line: &'a str, q: &mut u8) -> (&'a str, i32, bool) {
    let (b, mut i, mut d, mut opened) = (line.as_bytes(), 0usize, 0i32, false);
    while i < b.len() {
        match *q {
            0 if b[i..].starts_with(b"\"\"\"") => { *q = 2; opened = true; i += 3; continue; }
            0 if b[i..].starts_with(b"'''") => { *q = 4; opened = true; i += 3; continue; }
            0 if b[i] == b'"' => *q = 1,
            0 if b[i] == b'\'' => *q = 3,
            0 if b[i] == b'#' => return (&line[..i], d, false),
            0 if b[i] == b'[' => d += 1,
            0 if b[i] == b']' => d -= 1,
            1 | 2 if b[i] == b'\\' => { i += if i + 1 < b.len() { 2 } else { 1 }; continue; }
            1 if b[i] == b'"' => *q = 0,
            3 if b[i] == b'\'' => *q = 0,
            2 | 4 if b[i] == (if *q == 2 { b'"' } else { b'\'' }) => {
                let qc = b[i];
                let k = b[i..].iter().take_while(|&&c| c == qc).count();
                if k >= 3 { *q = 0; opened = false; i += k.min(5); } else { i += k; }
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    (line, d, opened)
}

/// Strip `# ...` comments from a TOML line while tracking 5-state TOML 1.0 quotes (`"..."`, `"""..."""`, `'...'`, `'''...'''`).
pub fn strip_toml_comment_state<'a>(line: &'a str, q: &mut u8) -> &'a str {
    scan_toml_line(line, q).0
}

pub fn strip_toml_comment(line: &str) -> &str {
    strip_toml_comment_state(line, &mut 0)
}

/// Unquote a TOML/JSON scalar (`"..."` or `'...'`), falling back to trimmed text.
pub fn unquote_toml_scalar(s: &str) -> String {
    let t = s.trim();
    if (t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\'')) {
        t[1..t.len().saturating_sub(1)].to_string()
    } else {
        t.to_string()
    }
}

/// Parse a boolean-like scalar (`1`/`true`/`yes`/`on` vs `0`/`off`/`false`/`no`/`none`/`disable`/`disabled`).
pub fn parse_relaxed_bool(s: &str) -> Option<bool> {
    match unquote_toml_scalar(s).to_ascii_lowercase().as_str() {
        "1" | "true" | "yes" | "on" => Some(true),
        "0" | "off" | "false" | "no" | "none" | "disable" | "disabled" => Some(false),
        _ => None,
    }
}

/// Parse a relaxed TOML/JSON string array (`["a", "b"]`).
pub fn parse_relaxed_toml_string_array(s: &str) -> Vec<String> {
    let t = s.trim();
    if let Ok(v) = serde_json::from_str::<Vec<String>>(t) {
        return v;
    }
    t.strip_prefix('[')
        .and_then(|x| x.strip_suffix(']'))
        .unwrap_or(t)
        .split(',')
        .map(unquote_toml_scalar)
        .filter(|x| !x.is_empty())
        .collect()
}

/// A line that can only be a `[section]` / `[[section]]` header, never an array element:
/// bare or dotted-key grammar between the brackets (`bare_key_segments`, the grammar the
/// header match uses too), and not a shape that also reads as a
/// TOML literal. A bare word is no array element, so inside an open array such a line is
/// a header written after a lost `]`. Elements stay elements: a quoted string (`["b"]`),
/// anything with a comma or stray bracket (`[3, 4]]`), and the literal-shaped bare keys —
/// integers (`[3]`, `[1_000]`, `[0x1A]`), floats (`[1e3]`, `[inf]`, `[-nan]`), booleans
/// and local dates (`[1979-05-27]`).
fn is_unambiguous_section_header(line: &str) -> bool {
    let Some((_, _, inner)) = header_brackets(line) else {
        return false;
    };
    if bare_key_segments(inner).is_none() {
        return false;
    }
    let inner = inner.trim_matches(is_toml_whitespace);
    // The bare-key shapes that are ALSO valid TOML values. `f64::from_str` covers
    // decimal integers, floats, exponents and the inf/nan spellings (sign included —
    // `-` is a bare-key char); underscores are TOML's digit separators; the prefixed
    // integer bases and the dashed local date are checked by shape.
    let lowered = inner.to_ascii_lowercase();
    let is_literal = matches!(lowered.as_str(), "true" | "false")
        || inner.replace('_', "").parse::<f64>().is_ok()
        || (lowered.len() > 2
            && (lowered.starts_with("0x") || lowered.starts_with("0o") || lowered.starts_with("0b"))
            && lowered[2..].chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        || (inner.len() == 10
            && inner.bytes().enumerate().all(|(i, b)| match i {
                4 | 7 => b == b'-',
                _ => b.is_ascii_digit(),
            }));
    !is_literal
}

/// The quote state a line break settles: only the multi-line states (2 basic, 4 literal)
/// carry into the next line. A single-line string (1, 3) cannot span a newline, so an
/// unterminated `"` or `'` ends at its line. The settle runs at the next line's entry, so
/// the close test (`join_stays_open`) still sees the raw state: 2/4 holds a join open,
/// and 1/3 is the state its `"B]` exception reads.
fn settle_quote_state_at_break(q: u8) -> u8 {
    if q == 1 || q == 3 { 0 } else { q }
}

/// Whether an assignment's join is still open at the end of a line with unquoted bracket
/// depth `depth` and quote state `q`: a bracket is still open, or a multi-line string is
/// (states 2/4 span lines). A line that ends inside a single-line string (state 1/3,
/// invalid TOML) after its last bracket closed is a finished assignment, so the next line
/// is its own entry, a key as much as a header. One exception reads the line end: a line
/// ending in state 1/3 while closing with `]` lost its quote mid-element (`"B]`, its `]`
/// read as string content, so the depth still reads open), and it closes, so a lost quote
/// costs only that assignment. The opener and every continuation line ask this one
/// question. On valid TOML no line ends in state 1/3, so this reads `depth > 0 || q is 2/4`.
fn join_stays_open(depth: i32, q: u8, clean: &str) -> bool {
    (depth > 0 || matches!(q, 2 | 4)) && !(matches!(q, 1 | 3) && clean.ends_with(']'))
}

/// A `[name]` / `[[name]]` header with TOML's insignificant whitespace removed: spaces and
/// tabs around a bare dotted key and around its dots (`[ zygote ]`, `[zygote . pool]`,
/// `[[ zygote ]]`). TOML reads each of those as the same table as the tight spelling, so
/// the readers' `[name]` match sees them that way too. Only a bare dotted key is
/// rewritten, and only TOML's own whitespace (space, tab) is removed: a quoted segment
/// keeps its spelling (its dots and spaces belong to the key), and a header TOML refuses
/// (`[zy gote]`, a no-break space) is returned as written, so no spelling the full parser
/// rejects matches a reader's table.
fn normalize_section_header(l: &str) -> String {
    let Some((open, close, inner)) = header_brackets(l) else {
        return l.to_string();
    };
    match bare_key_segments(inner) {
        Some(segments) => format!("{open}{}{close}", segments.join(".")),
        None => l.to_string(),
    }
}

/// TOML's whitespace around keys: space and tab, nothing else.
fn is_toml_whitespace(c: char) -> bool {
    c == ' ' || c == '\t'
}

/// The bracket spelling and the text between the brackets of a `[name]` / `[[name]]` line.
fn header_brackets(line: &str) -> Option<(&'static str, &'static str, &str)> {
    match line.strip_prefix("[[").and_then(|s| s.strip_suffix("]]")) {
        Some(inner) => Some(("[[", "]]", inner)),
        None => line
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .map(|inner| ("[", "]", inner)),
    }
}

/// The segments of a bare dotted key (`zygote`, `zygote . pool`) with TOML whitespace
/// around each removed, or `None` when a segment is empty or holds a character outside
/// the bare-key set. The header rescue and the header match share this one grammar, so
/// a spelling TOML refuses is neither a header that ends a join nor one a reader matches.
fn bare_key_segments(inner: &str) -> Option<Vec<&str>> {
    let segments: Vec<&str> = inner
        .split('.')
        .map(|s| s.trim_matches(is_toml_whitespace))
        .collect();
    let bare = segments.iter().all(|seg| {
        !seg.is_empty()
            && seg
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    });
    bare.then_some(segments)
}

/// Visit `(section_header, key, raw_value)` entries across a relaxed TOML document, joining
/// multi-line `[...]` array assignments and stripping `#` comments outside quotes. The
/// quote state rides a join across its breaks (settled by `settle_quote_state_at_break`),
/// so a continuation line inside a multi-line string is read as string content, and a
/// line that opens one (an assignment or not) joins until it closes. Text inside a
/// multi-line string is never read as config. A string still open at EOF never closes
/// (invalid TOML), so its text is dropped: the join keeps what it held before the line
/// that opened that string, and nothing from that line on is read. Valid TOML closes
/// every string, so no valid document loses a line. Section headers are visited
/// normalized (`normalize_section_header`).
pub fn for_each_toml_entry<F>(text: &str, visit: F)
where
    F: FnMut(&str, &str, &str),
{
    walk_toml_entries(text, visit);
}

/// The walk behind `for_each_toml_entry`. Answers the 0-based line that opened a
/// multi-line string the document never closes, if it ends inside one.
fn walk_toml_entries<F>(text: &str, mut visit: F) -> Option<usize>
where
    F: FnMut(&str, &str, &str),
{
    /// A line (an assignment, or a bare multi-line string) still being joined.
    struct Join {
        /// The accumulated text, its unquoted open-bracket depth, and the quote state at
        /// the break.
        acc: String,
        depth: i32,
        q: u8,
        /// While a multi-line string is open: the line that opened it, and the length of
        /// `acc` before that line (`None` when it opened on the join's first line).
        string_start: Option<(usize, Option<usize>)>,
    }
    let mut joined: Vec<String> = Vec::new();
    let mut pending: Option<Join> = None;
    for (at, raw_line) in text.lines().enumerate() {
        if let Some(Join { mut acc, depth, q: carried_q, mut string_start }) = pending.take() {
            let mut q = settle_quote_state_at_break(carried_q);
            let in_string_at_break = q != 0;
            // `join_stays_open` ends a join the moment neither a bracket nor a
            // multi-line string holds it, so a carried join is always one or the other.
            debug_assert!(in_string_at_break || depth > 0);
            let (cut, delta, opened_here) = scan_toml_line_tracking(raw_line, &mut q);
            let clean = cut.trim();
            if clean.is_empty() {
                pending = Some(Join { acc, depth, q, string_start });
                continue;
            }
            let bracketed = !in_string_at_break
                && clean.starts_with('[')
                && clean.ends_with(']')
                && !clean.contains('=');
            if bracketed && is_unambiguous_section_header(clean) {
                // A bracketed line reaches here only with a bracket still open (the assert
                // above), so a pure `[section]` line sits inside an open array, and it ends
                // the join only when its grammar proves it a header. `["b"]` and `[3, 4]]`
                // are elements and join. A line that begins inside a multi-line string is
                // content, never a header.
                joined.push(acc);
                joined.push(clean.to_string());
            } else {
                let before = acc.len();
                acc.push(' ');
                acc.push_str(clean);
                let depth = depth + delta;
                if !matches!(q, 2 | 4) {
                    string_start = None;
                } else if opened_here {
                    string_start = Some((at, Some(before)));
                }
                // The join closes on depth and quote state (`join_stays_open`), not on how
                // the line ends (an inline table closes as `] }`).
                if join_stays_open(depth, q, clean) {
                    pending = Some(Join { acc, depth, q, string_start });
                } else {
                    joined.push(acc);
                }
            }
        } else {
            let mut q = 0u8;
            let (cut, delta, _) = scan_toml_line_tracking(raw_line, &mut q);
            let clean = cut.trim();
            if clean.is_empty() {
                continue;
            }
            // An assignment opens a join when `join_stays_open` holds for it: its
            // quote-aware delta leaves brackets open (a `[` inside a string opens nothing;
            // a `{` opener or a quoted key carrying `=` still opens; a balanced
            // `x = [ ] junk` is complete), or it opens a multi-line string (state 2 or 4).
            // A line that opens a multi-line string without being an assignment joins too,
            // so its string's lines are content, never config. A line ending in state 1/3
            // while closing with `]` (`x = ["A", "B]`) lost its quote mid-element and is
            // pushed complete.
            let opens_string = matches!(q, 2 | 4);
            if (clean.contains('=') || opens_string) && join_stays_open(delta, q, clean) {
                pending = Some(Join {
                    acc: clean.to_string(),
                    depth: delta,
                    q,
                    string_start: opens_string.then_some((at, None)),
                });
            } else {
                joined.push(clean.to_string());
            }
        }
    }
    // At EOF a join inside a multi-line string keeps only what it held before the line
    // that opened that string; an array still open with no string flushes whole.
    let mut unclosed = None;
    match pending {
        Some(Join { mut acc, q, string_start, .. }) if matches!(q, 2 | 4) => {
            debug_assert!(string_start.is_some());
            if let Some((line, kept)) = string_start {
                unclosed = Some(line);
                if let Some(len) = kept {
                    acc.truncate(len);
                    joined.push(acc);
                }
            }
        }
        Some(join) => joined.push(join.acc),
        None => {}
    }
    let mut section = String::new();
    for line in joined {
        let l = line.trim();
        if l.starts_with('[') && l.ends_with(']') {
            section = normalize_section_header(l);
            visit(&section, "", "");
        } else if let Some((k, v)) = l.split_once('=') {
            visit(&section, k.trim(), v.trim());
        }
    }
    unclosed
}

/// Upsert `[section_name]` in a TOML document with `kv_lines`, preserving all unrelated sections/comments.
pub fn upsert_toml_section(
    existing: &str,
    section_name: &str,
    kv_lines: &[(&str, String)],
) -> String {
    let header = format!("[{}]", section_name);
    let (mut out, mut in_sec, mut replaced) = (Vec::new(), false, false);
    let emit = |dst: &mut Vec<String>| {
        dst.push(header.clone());
        for (k, v) in kv_lines {
            dst.push(format!("{} = {}", k, v));
        }
    };
    for raw_line in existing.lines() {
        let stripped = strip_toml_comment(raw_line).trim();
        if stripped.starts_with('[') && stripped.ends_with(']') {
            in_sec = false;
            // The readers match the normalized header (`[ name ]` is `[name]`), so the
            // upsert replaces that section rather than appending a second one.
            if normalize_section_header(stripped) == header {
                if !replaced {
                    emit(&mut out);
                    replaced = true;
                }
                in_sec = true;
                continue;
            }
        }
        if !in_sec {
            out.push(raw_line.to_string());
        }
    }
    if !replaced {
        if out.last().map(|s| !s.is_empty()).unwrap_or(false) {
            out.push(String::new());
        }
        emit(&mut out);
    }
    let mut res = out.join("\n");
    if !res.ends_with('\n') {
        res.push('\n');
    }
    res
}

/// Resolve the user-level `turbo-lean` TOML config path (`TURBO_LEAN_USER_CONFIG`, `XDG_CONFIG_HOME`, or `~/.config/turbo-lean/config.toml`).
pub fn user_config_toml_path() -> PathBuf {
    for (k, suffix) in [
        ("TURBO_LEAN_USER_CONFIG", ""),
        ("XDG_CONFIG_HOME", "turbo-lean/config.toml"),
    ] {
        if let Ok(v) = std::env::var(k) {
            let t = v.trim();
            if !t.is_empty() {
                let p = PathBuf::from(t);
                return if suffix.is_empty() { p } else { p.join(suffix) };
            }
        }
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".to_string());
    PathBuf::from(home).join(".config/turbo-lean/config.toml")
}

/// Locate the nearest `turbo-lean.toml` or `.turbo-lean.toml` walking upward from `start_dir` (or CWD).
pub fn find_nearest_project_toml(start_dir: Option<&Path>) -> Option<PathBuf> {
    let dir = start_dir
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| {
            if p.is_dir() {
                p.to_path_buf()
            } else {
                p.parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or_else(|| Path::new("."))
                    .to_path_buf()
            }
        })
        .or_else(|| std::env::current_dir().ok())?;
    let canon = dir.canonicalize().unwrap_or(dir);
    for anc in canon.ancestors() {
        for name in ["turbo-lean.toml", ".turbo-lean.toml"] {
            let cand = anc.join(name);
            if cand.is_file() {
                return Some(cand);
            }
        }
    }
    None
}

/// Shared config loader checking an explicit path override, an inline-or-path env var, and
/// ancestor/project relative files (`turbo-lean.toml`, `.turbo-lean.toml`, etc.).
pub fn load_project_or_env_config<T, F>(
    explicit_path: Option<&Path>,
    env_key: &str,
    start_dir: Option<&Path>,
    extra_project_rels: &[&str],
    walk_ancestors: bool,
    parse: F,
) -> Option<T>
where
    F: Fn(&str) -> Option<T>,
{
    if let Some(p) = explicit_path {
        if let Ok(txt) = fs::read_to_string(p) {
            if let Some(cfg) = parse(&txt) {
                return Some(cfg);
            }
        }
    }
    if let Ok(ev) = std::env::var(env_key) {
        let t = ev.trim();
        if !t.is_empty() {
            if let Some(cfg) =
                parse(t).or_else(|| fs::read_to_string(t).ok().and_then(|s| parse(&s)))
            {
                return Some(cfg);
            }
        }
    }
    let dir = start_dir.map(|p| {
        if p.is_dir() {
            p.to_path_buf()
        } else if p.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            p.parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf()
        }
    })?;
    for rel in extra_project_rels {
        if let Some(cfg) = fs::read_to_string(dir.join(rel))
            .ok()
            .and_then(|s| parse(&s))
        {
            return Some(cfg);
        }
    }
    if walk_ancestors {
        let canon = dir.canonicalize().unwrap_or(dir);
        for anc in canon.ancestors() {
            for rel in ["turbo-lean.toml", ".turbo-lean.toml"] {
                if let Some(cfg) = fs::read_to_string(anc.join(rel))
                    .ok()
                    .and_then(|s| parse(&s))
                {
                    return Some(cfg);
                }
            }
        }
    }
    None
}

/// Resolve the configured maximum `/dev/shm` cache size in bytes from `TURBO_LEAN_MAX_SHM_MB`
/// (defaults to `512` MiB).
pub fn default_max_shm_bytes() -> u64 {
    std::env::var("TURBO_LEAN_MAX_SHM_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
        .unwrap_or(DEFAULT_MAX_SHM_MB)
        .saturating_mul(1024 * 1024)
}

/// Raw value of `key` (an array may span lines) in the `[section]` table of a simple TOML file.
pub(crate) fn toml_value(text: &str, section: &str, key: &str) -> Option<String> {
    let header = format!("[{}]", section);
    let mut found = None;
    for_each_toml_entry(text, |sec, k, v| {
        if found.is_none() && sec == header && k == key {
            found = Some(v.to_string());
        }
    });
    found
}

/// Top-level tables of `turbo-lean.toml` that some reader consumes.
const KNOWN_PROJECT_TOML_TABLES: &str = "accelerators audit-spec audit_spec axioms build cache \
     csimp ffi host_effects hygiene implemented_by kernel project telemetry unsafe verify worktree \
     zygote";

/// The known names whose readers are line-based (`toml_value` / `toml_string_array`, which
/// match a `[name]` header via `for_each_toml_entry`), read from the call sites.
/// Not here: the table-required names (next), `audit_spec` / `audit-spec` (exempt under
/// the rule on `unknown_project_toml_warning`), and `accelerators` / `telemetry`, left off
/// as unproven (the safe side is no warning).
const LINE_READ_PROJECT_TOML_TABLES: &str =
    "axioms build csimp ffi host_effects hygiene implemented_by kernel project unsafe \
     worktree zygote";

/// Known names whose full-parse reader requires a table: cache_sync fails closed on a
/// non-table spelling (`cache = true`, a `[[verify]]` array of tables). A `[name]` header,
/// dotted keys and an inline table all parse as a table and stay warning-free.
const TABLE_REQUIRED_PROJECT_TOML_TABLES: &str = "cache verify";

/// A warning naming the top-level tables (or keys) of a `turbo-lean.toml` that no reader
/// consumes, so they have no effect (#798 item 3, e.g. `[prebuilt]`). A table value is named
/// under `table(s)` and a scalar or array key under `key(s)`, both as bare names: a parsed
/// table can come from a `[t]` or `[[t]]` header, an inline table or dotted keys, so no one
/// bracket spelling would match what the file actually says.
///
/// One rule decides each known name: the doctor reports a shape only where its report
/// beats the reader's own. A line-read name (`LINE_READ_PROJECT_TOML_TABLES`) warns when
/// the readers' own walker never visits a `[name]` section for it (a scalar, an inline
/// table, dotted keys, a `[[name]]` header): its settings are never read and nothing else
/// says so. A table-required name (`TABLE_REQUIRED_PROJECT_TOML_TABLES`) warns on a
/// non-table value: the reader refuses it too, but only when the consuming step runs.
/// `audit_spec` / `audit-spec` are exempt: their serde parser already names the exact key,
/// as early. A file that does not parse gets no warning: its readers report it. The one
/// exception follows the same rule: a multi-line string that never closes makes the
/// line-based readers drop everything from its line on and report nothing, so the doctor
/// names that line.
pub(crate) fn unknown_project_toml_warning(text: &str) -> Option<String> {
    let known: Vec<&str> = KNOWN_PROJECT_TOML_TABLES.split_whitespace().collect();
    let line_read: Vec<&str> = LINE_READ_PROJECT_TOML_TABLES.split_whitespace().collect();
    let table_required: Vec<&str> = TABLE_REQUIRED_PROJECT_TOML_TABLES
        .split_whitespace()
        .collect();
    if let Some(line) = walk_toml_entries(text, |_, _, _| {}) {
        return Some(format!(
            "turbo-lean.toml: the multi-line string opened on line {} never closes, so the \
             line-based readers ignore every setting from that line on (the file does not \
             parse as TOML)",
            line + 1
        ));
    }
    let doc = text.parse::<toml::Table>().ok()?;
    // BTreeSet, not HashSet: the headerless hint below NAMES one sub-section it found,
    // and a file with two (`[k.a]`, `[k.b]`) must name the same one on every run.
    let mut seen_sections = std::collections::BTreeSet::new();
    for_each_toml_entry(text, |sec, _, _| {
        seen_sections.insert(sec.to_string());
    });
    let (mut tables, mut keys, mut headerless) = (Vec::new(), Vec::new(), Vec::new());
    let mut non_table = Vec::new();
    for (k, v) in doc.iter() {
        if known.contains(&k.as_str()) {
            if line_read.contains(&k.as_str()) && !seen_sections.contains(&format!("[{k}]")) {
                headerless.push(k.clone());
            }
            if table_required.contains(&k.as_str()) && !matches!(v, toml::Value::Table(_)) {
                non_table.push(k.clone());
            }
            continue;
        }
        let is_table = matches!(v, toml::Value::Table(_))
            || matches!(v, toml::Value::Array(a) if !a.is_empty() && a.iter().all(toml::Value::is_table));
        if is_table {
            tables.push(format!("`{k}`"));
        } else {
            keys.push(format!("`{k}`"));
        }
    }
    let unknown = [("table(s)", tables), ("key(s)", keys)]
        .into_iter()
        .filter(|(_, v)| !v.is_empty())
        .map(|(what, v)| format!("{what} {}", v.join(", ")))
        .collect::<Vec<_>>()
        .join(" and ");
    // `; `-joined clauses, each self-contained. A headerless known name gets its own hint
    // spelling the header the readers match; the known-name list rides only the unknown
    // clause, where it helps fix a typo'd name.
    let mut parts = Vec::new();
    if !unknown.is_empty() {
        parts.push(format!(
            "unknown top-level {unknown}; they are ignored (known: {})",
            known.join(", ")
        ));
    }
    for k in &headerless {
        let mut sub_clause = String::new();
        // Both sub-section spellings count: the walker records a `[[k.x]]` array-of-tables
        // header verbatim, so matching only `[k.` would miss it and drop the hint.
        let sub_dotted = format!("[{k}.");
        let sub_dotted_arr = format!("[[{k}.");
        if let Some(sub) = seen_sections
            .iter()
            .find(|s| s.starts_with(&sub_dotted) || s.starts_with(&sub_dotted_arr))
        {
            sub_clause = format!(
                "; `{sub}` was read, but a sub-section does not stand in for a `[{k}]` header"
            );
        }
        parts.push(format!(
            "no `[{k}]` table header was read by the line-based readers that consume \
             `{k}` (inline tables, dotted keys and `[[{k}]]` are not read, so these \
             settings are silently never read{sub_clause})"
        ));
    }
    for k in &non_table {
        parts.push(format!(
            "`{k}` must be a table — a `[{k}]` header or an inline `{k} = {{ .. }}` both \
             parse as one: its reader takes only a table value and refuses a non-table \
             spelling (`{k} = 1`, a `[[{k}]]` array) rather than reading defaults past it"
        ));
    }
    (!parts.is_empty()).then(|| format!("turbo-lean.toml: {}", parts.join("; ")))
}

pub(crate) fn toml_string_array(text: &str, section: &str, key: &str) -> Option<Vec<String>> {
    toml_value(text, section, key).map(|v| parse_relaxed_toml_string_array(&v))
}

pub fn is_excluded_core_constant(c: &str) -> bool {
    let t = c.trim();
    if t.is_empty() || t.starts_with('_') {
        return true;
    }
    if matches!(
        t,
        "Eq" | "Eq.refl"
            | "Eq.ndrec"
            | "Eq.rec"
            | "Eq.symm"
            | "Eq.trans"
            | "True"
            | "True.intro"
            | "False"
            | "False.elim"
            | "Nat"
            | "Bool"
            | "Bool.true"
            | "Bool.false"
            | "And"
            | "Or"
            | "Not"
            | "Iff"
            | "propext"
            | "Quot.sound"
            | "Quot.lift"
            | "Quot.mk"
            | "Classical.choice"
            | "congrArg"
            | "congrFun"
            | "congrFun'"
            | "congr"
            | " rfl"
            | "rfl"
            | "id"
            | "Function.comp"
            | "HAdd.hAdd"
            | "instHAdd"
            | "instAddNat"
            | "HMul.hMul"
            | "instHMul"
            | "instMulNat"
            | "OfNat.ofNat"
            | "instOfNatNat"
            | "of_eq_true"
            | "eq_self"
    ) {
        return true;
    }
    [
        ".rec",
        ".recOn",
        ".casesOn",
        ".ndrec",
        ".noConfusion",
        ".noConfusionType",
    ]
    .iter()
    .any(|sfx| t.ends_with(sfx))
}

fn normalize_stmt_for_distill(stmt_src: &str) -> String {
    let stripped = crate::splitter::strip_lean_comments(stmt_src);
    let collapsed = stripped.split_whitespace().collect::<Vec<_>>().join(" ");
    collapsed
        .strip_prefix(": ")
        .or_else(|| collapsed.strip_prefix(':'))
        .unwrap_or(&collapsed)
        .trim()
        .to_string()
}

fn distilled_hint_keys(decl_name: &str, stmt_src: &str) -> Vec<String> {
    let norm_decl = decl_name.trim();
    let norm_stmt = normalize_stmt_for_distill(stmt_src);
    let make_key = |d: &str| -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(d.as_bytes());
        hasher.update(norm_stmt.as_bytes());
        hasher.finalize().to_hex().to_string()
    };
    let mut keys = vec![make_key(norm_decl)];
    if let Some(short) = norm_decl.rsplit('.').next() {
        if short != norm_decl && !short.is_empty() {
            keys.push(make_key(short));
        }
    }
    keys
}

fn read_store_root_leaf_nofollow(store_root: &Path, leaf: &str) -> Option<Vec<u8>> {
    use std::io::Read;
    let (mut f, meta) = crate::db::open_store_regular_nofollow(store_root, &store_root.join(leaf)).ok()?;
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    f.read_to_end(&mut buf).ok().map(|_| buf)
}

fn record_distilled_map<V: serde::de::DeserializeOwned + serde::Serialize + Clone>(
    shm_path: PathBuf,
    disk_leaf: &str,
    keys: Vec<String>,
    val: V,
) {
    let (shm_ok, shm_bytes) = match open_staging_regular_nofollow(&shm_path) {
        Ok((mut f, meta)) => {
            use std::io::Read;
            let mut b = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
            (true, f.read_to_end(&mut b).ok().map(|_| b))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (true, None),
        Err(_) => (false, None),
    };
    let mut map: std::collections::BTreeMap<String, V> = shm_bytes
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or_default();
    if map.len() > 4096 { map.clear(); }
    for k in keys { map.insert(k, val.clone()); }
    if let Ok(bytes) = serde_json::to_vec(&map) {
        if shm_ok { let _ = atomic_write_shm(&shm_path, &bytes); }
        if let Some(root) = configured_cache_root_env() {
            let _ = crate::db::write_in_store_root_durable(&root, disk_leaf, 0o600, &bytes);
        }
    }
}

fn lookup_distilled_map<V: serde::de::DeserializeOwned + Clone>(
    shm_path: PathBuf,
    disk_leaf: &str,
    keys: &[String],
    valid: impl Fn(&V) -> bool,
) -> Option<V> {
    let disk = configured_cache_root_env().and_then(|r| read_store_root_leaf_nofollow(&r, disk_leaf));
    for raw in [read_staging_nofollow(&shm_path), disk].into_iter().flatten() {
        if let Ok(map) = serde_json::from_slice::<std::collections::BTreeMap<String, V>>(&raw) {
            for k in keys {
                if let Some(v) = map.get(k).filter(|v| valid(v)) { return Some(v.clone()); }
            }
        }
    }
    None
}

pub fn record_distilled_constants(decl_name: &str, stmt_src: &str, used_constants: &[String]) {
    let mut cleaned: Vec<String> = Vec::new();
    for raw in used_constants {
        let c = raw.trim();
        if !c.is_empty() && !cleaned.iter().any(|existing| existing == c) { cleaned.push(c.to_string()); }
    }
    if cleaned.is_empty() || decl_name.trim().is_empty() { return; }
    record_distilled_map(staging_shm_dir().join("distilled_hints.json"), "distilled_hints.json", distilled_hint_keys(decl_name, stmt_src), cleaned);
}

pub fn lookup_distilled_constants(decl_name: &str, stmt_src: &str) -> Vec<String> {
    if decl_name.trim().is_empty() { return Vec::new(); }
    let keys = distilled_hint_keys(decl_name, stmt_src);
    lookup_distilled_map(staging_shm_dir().join("distilled_hints.json"), "distilled_hints.json", &keys, |v: &Vec<String>| !v.is_empty()).unwrap_or_default()
}

pub fn record_distilled_proof_term_nodes(
    project_dir: &Path,
    decl_name: &str,
    stmt_src: &str,
    proof_term_nodes: u64,
) {
    if proof_term_nodes == 0 || decl_name.trim().is_empty() || !crate::mcp::resolve_telemetry_policy(Some(project_dir)).enabled {
        return;
    }
    let shm_path = crate::zygote::OneShotGuard::persistent_staging_dir().join("distilled_proof_nodes.json");
    record_distilled_map(shm_path, "distilled_proof_nodes.json", distilled_hint_keys(decl_name, stmt_src), proof_term_nodes);
}

pub fn lookup_distilled_proof_term_nodes(decl_name: &str, stmt_src: &str) -> Option<u64> {
    if decl_name.trim().is_empty() { return None; }
    let shm_path = crate::zygote::OneShotGuard::persistent_staging_dir().join("distilled_proof_nodes.json");
    lookup_distilled_map(shm_path, "distilled_proof_nodes.json", &distilled_hint_keys(decl_name, stmt_src), |&v: &u64| v > 0)
}

fn stage_unique_tmp_path_ext(target: &Path, ext: &str) -> std::io::Result<PathBuf> {
    let parent = target.parent().unwrap_or_else(|| Path::new("."));
    ensure_parent_dir_for_leaf_write(parent)?;
    let file_name = target.file_name().map(|n| n.to_string_lossy()).unwrap_or_else(|| std::borrow::Cow::Borrowed("shm_entry"));
    let (seq, nanos) = (SHM_TMP_SEQ.fetch_add(1, Ordering::Relaxed), SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos());
    Ok(parent.join(format!(".{}.{}.{}.{}.{}", file_name, std::process::id(), seq, nanos, ext)))
}

/// Atomically write `bytes` to `target` by staging into a process+sequence-unique temporary file
/// in `target.parent()` and invoking `fs::rename` over `target`.
pub fn atomic_write_shm(target: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let parent = target.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    #[cfg(unix)]
    let private = is_private_staging_parent(parent);
    #[cfg(unix)]
    let (pinned_dir, pinned_key) = match ensure_parent_dir_for_leaf_write(parent).and_then(|()| open_dir_pinned(parent, private)) {
        Ok(pinned) => pinned,
        Err(e) => { debug_log_cache_err("atomic_write_shm(pin)", &e); return Err(e); }
    };
    let (mut tmp_f, tmp_path) = match open_unique_exclusive_tmp(target, 0o600) {
        Ok(pair) => pair,
        Err(e) => { debug_log_cache_err("atomic_write_shm(open)", &e); return Err(e); }
    };
    let fail = |stage: &str, e: std::io::Error| -> std::io::Result<()> {
        #[cfg(unix)]
        let removed = unlinkat_in(&pinned_dir, &tmp_path).is_ok();
        #[cfg(not(unix))]
        let removed = false;
        if !removed { let _ = fs::remove_file(&tmp_path); }
        debug_log_cache_err(stage, &e);
        Err(e)
    };
    if let Err(e) = tmp_f.write_all(bytes) { drop(tmp_f); return fail("atomic_write_shm(write)", e); }
    drop(tmp_f);
    #[cfg(test)]
    if let Some(hook) = BEFORE_ATOMIC_RENAME_HOOK.with(|h| h.borrow().clone()) { hook(target); }
    #[cfg(unix)]
    {
        let reverify = (|| {
            if private { private_parent_chain_io(parent)?; }
            if open_dir_pinned(parent, private)?.1 != pinned_key {
                return Err(std::io::Error::new(std::io::ErrorKind::PermissionDenied, format!("parent directory inode changed: {}", parent.display())));
            }
            Ok(())
        })();
        if let Err(e) = reverify { return fail("atomic_write_shm(reverify)", e); }
        if let Err(e) = renameat_in(&pinned_dir, &tmp_path, target) { return fail("atomic_write_shm(rename)", e); }
    }
    #[cfg(not(unix))]
    { let _ = parent; if let Err(e) = fs::rename(&tmp_path, target) { return fail("atomic_write_shm(rename)", e); } }
    Ok(())
}

/// Open `dir` with `O_DIRECTORY` (plus `O_NOFOLLOW` when `nofollow`) and `fstat` its
/// `(st_dev, st_ino)`.
#[cfg(unix)]
fn open_dir_pinned(dir: &Path, nofollow: bool) -> std::io::Result<(fs::File, (u64, u64))> {
    let f = if nofollow { walk_staging_dir_fd(dir, true, false)? } else { crate::db::open_dir_fd(dir, false)? };
    file_inode_key(&f).ok_or_else(|| std::io::Error::other("fstat failed")).map(|k| (f, k))
}

#[cfg(unix)]
fn leaf_cstr(p: &Path) -> std::io::Result<std::ffi::CString> {
    use std::os::unix::ffi::OsStrExt;
    p.file_name().and_then(|n| std::ffi::CString::new(n.as_bytes()).ok())
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, format!("no file name: {}", p.display())))
}

/// `renameat(dir, from.file_name(), dir, to.file_name())`.
#[cfg(unix)]
fn renameat_in(dir: &fs::File, from: &Path, to: &Path) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let (from, to) = (leaf_cstr(from)?, leaf_cstr(to)?);
    if unsafe { libc::renameat(dir.as_raw_fd(), from.as_ptr(), dir.as_raw_fd(), to.as_ptr()) } != 0 { return Err(std::io::Error::last_os_error()); }
    Ok(())
}

/// `unlinkat(dir, path.file_name(), 0)`.
#[cfg(unix)]
fn unlinkat_in(dir: &fs::File, path: &Path) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let name = leaf_cstr(path)?;
    if unsafe { libc::unlinkat(dir.as_raw_fd(), name.as_ptr(), 0) } != 0 { return Err(std::io::Error::last_os_error()); }
    Ok(())
}

fn is_safe_single_shm_segment(seg: &str) -> bool {
    !seg.is_empty() && seg != "." && seg != ".." && !seg.contains('/') && !seg.contains('\\') && !seg.contains('\0')
}

#[cfg(unix)]
fn verify_or_create_private_dir_one(dir: &Path, create_if_missing: bool) -> Option<()> {
    walk_staging_dir_fd(dir, true, create_if_missing).ok().map(drop)
}

/// Ensure `staging_shm_dir()` (and optional single-segment `subdir`) exists as a non-symlink
/// directory owned by `geteuid()` with private `0o700` permissions (`(mode & 0o077) == 0`).
pub fn ensure_verified_private_staging_dir(subdir: Option<&str>) -> Option<PathBuf> {
    let base = staging_shm_dir();
    #[cfg(unix)]
    verify_or_create_private_dir_one(&base, true)?;
    #[cfg(not(unix))]
    fs::create_dir_all(&base).ok()?;

    let Some(sub) = subdir else {
        return Some(base);
    };
    if !is_safe_single_shm_segment(sub) {
        return None;
    }
    let sub_path = base.join(sub);
    #[cfg(unix)]
    verify_or_create_private_dir_one(&sub_path, true)?;
    #[cfg(not(unix))]
    fs::create_dir_all(&sub_path).ok()?;
    Some(sub_path)
}

/// Verified-private directory for the cross-invocation declaration-identity probe caches
/// (`decl_identities/`): the shm staging namespace when the staging root is usable, else
/// `<persistent_cache_root>/staging/decl_identities` (the `TurboStore::fast_staging_dir`
/// fallback layout, recognized by `is_private_staging_parent`), so launchers that hand us a
/// non-private `TURBO_LEAN_STAGING_DIR` keep both identity caches. Fail-closed (`None`) unless
/// the cache root is a trusted non-symlink directory with trusted ancestors up to `/` and both
/// `staging` and `decl_identities` are `0o700` `euid`-owned non-symlink directories. There is
/// no shared `/tmp` fallback when no cache root is configured.
pub(crate) fn identity_cache_dir() -> Option<PathBuf> {
    if let Some(dir) = ensure_verified_private_staging_dir(Some("decl_identities")) {
        return Some(dir);
    }
    let root = persistent_cache_root()?;
    let staging = root.join("staging");
    let fallback = staging.join("decl_identities");
    #[cfg(unix)]
    {
        ensure_trusted_cache_root(&root)?;
        verify_or_create_private_dir_one(&staging, true)?;
        verify_or_create_private_dir_one(&fallback, true)?;
    }
    #[cfg(not(unix))]
    fs::create_dir_all(&fallback).ok()?;
    Some(fallback)
}

/// Verified private persistent subdirectory directly under `persistent_cache_root()`
/// (e.g. `lean_githash_v1`, `lake_mat_v1`), NEVER under a project directory or `.lake/`.
/// When `create` is true, creates missing leaf with `0o700`; when false, never mutates permissions.
pub(crate) fn persistent_store_private_subdir(subdir: &str, create: bool) -> Option<PathBuf> {
    if !is_safe_single_shm_segment(subdir) {
        return None;
    }
    let root = persistent_cache_root()?;
    let dir = root.join(subdir);
    #[cfg(unix)]
    {
        ensure_trusted_cache_root(&root)?;
        verify_or_create_private_dir_one(&dir, create)?;
    }
    #[cfg(not(unix))]
    {
        if create {
            fs::create_dir_all(&dir).ok()?;
        } else if !dir.is_dir() {
            return None;
        }
    }
    Some(dir)
}

/// Read `<persistent_cache_root>/<subdir>/<file_name>` fail-closed WITHOUT mutating permissions:
/// returns `None` if root/subdir/file is missing, symlinked, foreign-owned, group/other readable,
/// or multiply linked (`nlink != 1`).
pub(crate) fn read_verified_private_store_file(subdir: &str, file_name: &str) -> Option<Vec<u8>> {
    if !is_safe_single_shm_segment(subdir) || !is_safe_single_shm_segment(file_name) {
        return None;
    }
    let dir = persistent_store_private_subdir(subdir, false)?;
    let file_path = dir.join(file_name);
    #[cfg(unix)]
    {
        use std::io::Read;
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

        let sym_meta = fs::symlink_metadata(&file_path).ok()?;
        if sym_meta.file_type().is_symlink() || !sym_meta.file_type().is_file() {
            return None;
        }
        let mut opts = fs::OpenOptions::new();
        opts.read(true).custom_flags(libc::O_NOFOLLOW);
        let mut f = opts.open(&file_path).ok()?;
        let meta = f.metadata().ok()?;
        let euid = unsafe { libc::geteuid() };
        // Reject hardlinks (`nlink > 1`); allow `nlink == 0` when a concurrent atomic `rename`
        // replaces the entry while our `O_NOFOLLOW` descriptor is open on the previous valid file.
        if !meta.file_type().is_file()
            || meta.nlink() > 1
            || meta.uid() != euid
            || (meta.mode() & 0o077) != 0
        {
            return None;
        }
        let mut buf = Vec::with_capacity(meta.len() as usize);
        f.read_to_end(&mut buf).ok()?;
        Some(buf)
    }
    #[cfg(not(unix))]
    {
        fs::read(&file_path).ok()
    }
}

/// Atomically write `bytes` to `<persistent_cache_root>/<subdir>/<file_name>` with `0o600`
/// permissions inside a verified `0o700` `euid`-owned directory using unique temp + `rename`,
/// refusing non-regular/symlink targets. The store is an ephemeral advisory cache: `rename`
/// already prevents torn reads, so the write is not `fsync`ed.
pub(crate) fn write_verified_private_store_file(
    subdir: &str,
    file_name: &str,
    bytes: &[u8],
) -> std::io::Result<()> {
    if !is_safe_single_shm_segment(subdir) || !is_safe_single_shm_segment(file_name) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "invalid persistent store segment",
        ));
    }
    let dir = persistent_store_private_subdir(subdir, true).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "untrusted or unowned persistent_cache_root",
        )
    })?;
    let target = dir.join(file_name);
    match fs::symlink_metadata(&target) {
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!(
                    "refusing non-regular persistent cache target {}",
                    target.display()
                ),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let (mut tmp_f, tmp_path) = open_unique_exclusive_tmp(&target, 0o600)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Err(e) = tmp_f.set_permissions(fs::Permissions::from_mode(0o600)) {
            drop(tmp_f);
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
    }
    if let Err(e) = tmp_f.write_all(bytes) {
        drop(tmp_f);
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    drop(tmp_f);
    match fs::symlink_metadata(&target) {
        Ok(meta) if !meta.file_type().is_file() => {
            let _ = fs::remove_file(&tmp_path);
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!(
                    "refusing non-regular persistent cache target {}",
                    target.display()
                ),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
    }
    if let Err(e) = fs::rename(&tmp_path, &target) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    Ok(())
}

thread_local! {
    static UNTRUSTED_SHM_BYPASS_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    #[cfg(test)]
    static FORCE_NON_LOCAL_FS_FOR_TEST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// RAII guard that disables reading or writing new/widened shm digest caches while untrusted
/// verification is active on this thread (P4-H3 C9 / M14).
pub(crate) struct UntrustedShmBypassGuard;

impl Drop for UntrustedShmBypassGuard {
    fn drop(&mut self) {
        UNTRUSTED_SHM_BYPASS_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

pub(crate) fn enter_untrusted_shm_bypass() -> UntrustedShmBypassGuard {
    UNTRUSTED_SHM_BYPASS_DEPTH.with(|d| d.set(d.get().saturating_add(1)));
    UntrustedShmBypassGuard
}

#[inline]
pub(crate) fn is_untrusted_shm_bypass_active() -> bool {
    UNTRUSTED_SHM_BYPASS_DEPTH.with(|d| d.get() > 0)
}

/// The thread-local shm policy of the calling thread, captured to re-enter on a worker thread that
/// reads or stores the caches on its behalf (a spawned thread starts outside it). A new
/// thread-local that changes what the caches read or store belongs here too.
#[derive(Clone, Copy)]
pub(crate) struct ThreadShmScope {
    untrusted_bypass: bool,
    #[cfg(test)]
    non_local_fs: bool,
}

/// The scope a worker thread entered; leaving it restores the thread's own.
pub(crate) struct ThreadShmScopeGuard {
    _bypass: Option<UntrustedShmBypassGuard>,
    #[cfg(test)]
    _non_local_fs: Option<ForceNonLocalFsGuard>,
}

impl ThreadShmScope {
    pub(crate) fn capture() -> Self {
        Self {
            untrusted_bypass: is_untrusted_shm_bypass_active(),
            #[cfg(test)]
            non_local_fs: FORCE_NON_LOCAL_FS_FOR_TEST.with(|f| f.get()),
        }
    }

    pub(crate) fn enter(self) -> ThreadShmScopeGuard {
        ThreadShmScopeGuard {
            _bypass: self.untrusted_bypass.then(enter_untrusted_shm_bypass),
            #[cfg(test)]
            _non_local_fs: self.non_local_fs.then(force_non_local_fs_for_test),
        }
    }
}

#[cfg(test)]
pub(crate) struct ForceNonLocalFsGuard(bool);

#[cfg(test)]
impl Drop for ForceNonLocalFsGuard {
    fn drop(&mut self) {
        FORCE_NON_LOCAL_FS_FOR_TEST.with(|f| f.set(self.0));
    }
}

#[cfg(test)]
pub(crate) fn force_non_local_fs_for_test() -> ForceNonLocalFsGuard {
    let prev = FORCE_NON_LOCAL_FS_FOR_TEST.with(|f| {
        let old = f.get();
        f.set(true);
        old
    });
    ForceNonLocalFsGuard(prev)
}

static LOCAL_FS_DEV_CACHE: std::sync::OnceLock<std::sync::Mutex<std::collections::HashMap<u64, bool>>> =
    std::sync::OnceLock::new();

/// Bytes of a verified private file, keyed by `(parent_dev, parent_ino, filename)`. A changed
/// inode, size, mode, mtime, or ctime misses and re-reads. Writes into a namespace drop every
/// entry whose filename lives under that namespace's directory inode.
static VERIFIED_SHM_FILE_CACHE: std::sync::OnceLock<
    std::sync::Mutex<
        std::collections::HashMap<
            (u64, u64, String),
            (u64, u64, u64, u32, i64, i64, i64, i64, Vec<u8>),
        >,
    >,
> = std::sync::OnceLock::new();

#[cfg(unix)]
fn drop_verified_shm_namespace(subdir: &str) {
    use std::os::unix::fs::MetadataExt;
    let Some(cache) = VERIFIED_SHM_FILE_CACHE.get() else {
        return;
    };
    let parent = staging_shm_dir().join(subdir);
    let Ok(meta) = fs::symlink_metadata(&parent) else {
        if let Ok(mut g) = cache.lock() {
            g.clear();
        }
        return;
    };
    let (dev, ino) = (meta.dev(), meta.ino());
    if let Ok(mut g) = cache.lock() {
        g.retain(|(d, i, _), _| !(*d == dev && *i == ino));
    }
}

/// Local-filesystem allowlist for cross-process shm persistence (P4-H3 C12): returns `true` only
/// when `statfs` confirms a local kernel filesystem (ext2/3/4, XFS, Btrfs, tmpfs, overlayfs, ZFS
/// on Linux; `MNT_LOCAL` on macOS). Network / FUSE mounts (NFS, CIFS, SMB, FUSE, 9P) return
/// `false` so callers restrict themselves to in-process memos only.
pub(crate) fn path_is_on_local_fs(path: &Path) -> bool {
    #[cfg(test)]
    if FORCE_NON_LOCAL_FS_FOR_TEST.with(|f| f.get()) {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::MetadataExt;
        let Ok(meta) = fs::symlink_metadata(path) else {
            return false;
        };
        let dev = meta.dev();
        let cache = LOCAL_FS_DEV_CACHE
            .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
        if let Ok(g) = cache.lock() {
            if let Some(&is_local) = g.get(&dev) {
                return is_local;
            }
        }
        let Ok(cpath) = CString::new(path.as_os_str().as_bytes()) else {
            return false;
        };
        let mut st: libc::statfs = unsafe { std::mem::zeroed() };
        let rc = unsafe { libc::statfs(cpath.as_ptr(), &mut st) };
        if rc != 0 {
            return false;
        }
        let ftype = st.f_type as u64;
        let is_local = matches!(
            ftype,
            0xEF53       // EXT2/EXT3/EXT4_SUPER_MAGIC
                | 0x58465342 // XFS_SUPER_MAGIC
                | 0x9123683E // BTRFS_SUPER_MAGIC
                | 0x01021994 // TMPFS_MAGIC
                | 0x794C7630 // OVERLAYFS_SUPER_MAGIC
                | 0x2FC12FC1 // ZFS_SUPER_MAGIC
        );
        if let Ok(mut g) = cache.lock() {
            if g.len() >= 256 {
                g.clear();
            }
            g.insert(dev, is_local);
        }
        is_local
    }
    #[cfg(target_os = "macos")]
    {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::MetadataExt;
        let Ok(meta) = fs::symlink_metadata(path) else {
            return false;
        };
        let dev = meta.dev();
        let cache = LOCAL_FS_DEV_CACHE
            .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
        if let Ok(g) = cache.lock() {
            if let Some(&is_local) = g.get(&dev) {
                return is_local;
            }
        }
        let Ok(cpath) = CString::new(path.as_os_str().as_bytes()) else {
            return false;
        };
        let mut st: libc::statfs = unsafe { std::mem::zeroed() };
        let rc = unsafe { libc::statfs(cpath.as_ptr(), &mut st) };
        if rc != 0 {
            return false;
        }
        let is_local = (st.f_flags & (libc::MNT_LOCAL as u32)) != 0;
        if let Ok(mut g) = cache.lock() {
            if g.len() >= 256 {
                g.clear();
            }
            g.insert(dev, is_local);
        }
        is_local
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let _ = path;
        false
    }
}

/// Re-verify (without creating) the private directory chain a staging cache file lives in:
/// `sub_path` itself, plus `staging_shm_dir()` when `sub_path` is inside it or the
/// `<root>/staging` parent otherwise. Shared by the fail-closed reader and writer.
#[cfg(unix)]
fn verify_private_parent_chain_fd(sub_path: &Path) -> Option<fs::File> {
    walk_staging_dir_fd(sub_path, true, false).ok()
}

#[cfg(unix)]
fn verify_private_parent_chain(sub_path: &Path) -> Option<()> {
    verify_private_parent_chain_fd(sub_path).map(drop)
}

#[cfg(unix)]
fn private_parent_chain_io(sub_path: &Path) -> std::io::Result<()> {
    verify_private_parent_chain(sub_path).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "staging directory chain is not private (0700, euid-owned, non-symlink): {}",
                sub_path.display()
            ),
        )
    })
}

/// Read a private cache file at `file_path` fail-closed WITHOUT mutating permissions:
/// verifies `file_path.parent()` (and its parent when under `staging_shm_dir()` or `<root>/staging`)
/// is a non-symlink directory owned by `geteuid()` with `0o700` permissions, and opens `file_path`
/// with `O_NOFOLLOW` verifying regular file, `nlink == 1`, `uid == geteuid()`, and `(mode & 0o077) == 0`.
pub(crate) fn read_verified_private_file_at(file_path: &Path) -> Option<Vec<u8>> {
    let sub_path = file_path.parent()?;
    if sub_path.as_os_str().is_empty() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::{io::Read, os::unix::{fs::MetadataExt, io::AsRawFd}};

        let sub_fd = verify_private_parent_chain_fd(sub_path)?;
        let parent_meta = sub_fd.metadata().ok()?;
        let file_name = file_path.file_name()?.to_str()?.to_string();
        let leaf_c = crate::db::c_store_leaf(&file_name).ok()?;
        let cache_key = (parent_meta.dev(), parent_meta.ino(), file_name);

        let sym_meta = fs::symlink_metadata(file_path).ok()?;
        let euid = unsafe { libc::geteuid() };
        if sym_meta.file_type().is_symlink() || !sym_meta.file_type().is_file() || sym_meta.nlink() != 1 || sym_meta.uid() != euid || (sym_meta.mode() & 0o077) != 0 {
            return None;
        }
        let (mtime, mtime_nsec, ctime, ctime_nsec) = (sym_meta.mtime(), sym_meta.mtime_nsec(), sym_meta.ctime(), sym_meta.ctime_nsec());
        {
            let cache = VERIFIED_SHM_FILE_CACHE.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
            if let Ok(g) = cache.lock() {
                if let Some((dev, ino, size, mode, mt, mtn, ct, ctn, bytes)) = g.get(&cache_key) {
                    if (*dev, *ino, *size, *mode, *mt, *mtn, *ct, *ctn) == (sym_meta.dev(), sym_meta.ino(), sym_meta.len(), sym_meta.mode() & 0o777, mtime, mtime_nsec, ctime, ctime_nsec) {
                        return Some(bytes.clone());
                    }
                }
            }
        }
        let (mut f, meta) = crate::db::open_regular_at_nofollow(sub_fd.as_raw_fd(), &leaf_c).ok()?;
        if !meta.file_type().is_file() || meta.nlink() != 1 || meta.uid() != euid || (meta.mode() & 0o077) != 0
            || (meta.dev(), meta.ino(), meta.mtime(), meta.mtime_nsec(), meta.ctime(), meta.ctime_nsec()) != (sym_meta.dev(), sym_meta.ino(), mtime, mtime_nsec, ctime, ctime_nsec)
            || !inode_matches_nofollow(&f, file_path)
        {
            return None;
        }
        let mut buf = Vec::with_capacity(meta.len() as usize);
        f.read_to_end(&mut buf).ok()?;
        let cache = VERIFIED_SHM_FILE_CACHE.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
        if let Ok(mut g) = cache.lock() {
            if g.len() >= 8192 { g.clear(); }
            g.insert(cache_key, (meta.dev(), meta.ino(), meta.len(), meta.mode() & 0o777, meta.mtime(), meta.mtime_nsec(), meta.ctime(), meta.ctime_nsec(), buf.clone()));
        }
        Some(buf)
    }
    #[cfg(not(unix))]
    {
        fs::read(file_path).ok()
    }
}

/// Read `staging_shm_dir()/<subdir>/<file_name>` fail-closed WITHOUT mutating permissions:
/// returns `None` if `base`, `subdir`, or `file_name` is a symlink, multiply linked (`nlink != 1`),
/// not owned by `geteuid()`, or has any group/other permission bits (`(mode & 0o077) != 0`).
pub fn read_verified_private_shm_file(subdir: &str, file_name: &str) -> Option<Vec<u8>> {
    if !is_safe_single_shm_segment(subdir) || !is_safe_single_shm_segment(file_name) {
        return None;
    }
    read_verified_private_file_at(&staging_shm_dir().join(subdir).join(file_name))
}

/// Atomically write `bytes` to `staging_shm_dir()/<subdir>/<file_name>` with `0o600` permissions
/// inside verified `0o700` `euid`-owned directories, refusing symlink targets.
pub fn write_verified_private_shm_file(
    subdir: &str,
    file_name: &str,
    bytes: &[u8],
) -> std::io::Result<()> {
    if !is_safe_single_shm_segment(subdir) || !is_safe_single_shm_segment(file_name) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "invalid private shm cache segment",
        ));
    }
    let sub_path = ensure_verified_private_staging_dir(Some(subdir)).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "untrusted or unowned staging_shm_dir",
        )
    })?;
    let target = sub_path.join(file_name);
    match fs::symlink_metadata(&target) {
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("refusing non-regular shm cache target {}", target.display()),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let (mut tmp_f, tmp_path) = open_unique_exclusive_tmp(&target, 0o600)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Err(e) = tmp_f.set_permissions(fs::Permissions::from_mode(0o600)) {
            drop(tmp_f);
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
    }
    if let Err(e) = tmp_f.write_all(bytes) {
        drop(tmp_f);
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    drop(tmp_f);
    match fs::symlink_metadata(&target) {
        Ok(meta) if !meta.file_type().is_file() => {
            let _ = fs::remove_file(&tmp_path);
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("refusing non-regular shm cache target {}", target.display()),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
    }
    if let Err(e) = fs::rename(&tmp_path, &target) {
        let _ = fs::remove_file(&tmp_path);
        return Err(e);
    }
    drop_verified_shm_namespace(subdir);
    Ok(())
}

pub(crate) struct StagingLeaseGuard {
    lock_path: PathBuf,
    _lease: Option<FlockGuard>,
}

fn ensure_lease_or_staging_parent_dir(parent: &Path) -> std::io::Result<()> {
    ensure_parent_dir_for_leaf_write(parent)
}

impl StagingLeaseGuard {
    pub(crate) fn acquire_for_target(target: &Path) -> std::io::Result<Self> {
        if let Some(parent) = target.parent() {
            if is_private_staging_parent(parent) || parent.file_name().and_then(|s| s.to_str()) == Some("staging") {
                ensure_private_dir_all(parent)?;
            } else {
                ensure_lease_or_staging_parent_dir(parent)?;
            }
        }
        #[cfg(unix)]
        let mut dir_lease = lock_staging_parent_dir(target, false, false)?;
        let lock_path = staging_lease_lock_path(target);
        let lease = match acquire_staging_lease(&lock_path) {
            Ok(l) => l,
            Err(e) => {
                #[cfg(unix)]
                drop(dir_lease);
                return Err(e);
            }
        };
        #[cfg(unix)]
        drop(dir_lease.take());
        Ok(Self {
            lock_path,
            _lease: lease,
        })
    }
}

impl Drop for StagingLeaseGuard {
    fn drop(&mut self) {
        let _ = self._lease.take();
        let _ = reap_stale_lock_if_unheld(&self.lock_path);
    }
}

pub fn is_staging_lease_held_on_self_or_ancestor(target: &Path, root: &Path) -> bool {
    let mut cur = target;
    loop {
        if is_staging_lease_held(cur) {
            return true;
        }
        let Some(parent) = cur.parent() else {
            break;
        };
        if parent == cur || parent == root {
            break;
        }
        cur = parent;
    }
    false
}

pub struct StagedTempFile {
    path: PathBuf,
    _lease: Option<FlockGuard>,
}

impl StagedTempFile {
    pub fn write(path: PathBuf, bytes: impl AsRef<[u8]>) -> std::io::Result<Self> {
        Self::stage_with_lease(path, bytes.as_ref())
    }

    pub fn reserve(path: PathBuf) -> std::io::Result<Self> {
        Self::stage_with_lease(path, &[])
    }

    fn stage_with_lease(path: PathBuf, bytes: &[u8]) -> std::io::Result<Self> {
        if let Some(parent) = path.parent() {
            ensure_lease_or_staging_parent_dir(parent)?;
        }
        #[cfg(unix)]
        let mut dir_lease = lock_staging_parent_dir(&path, false, false)?;
        let lock_path = staging_lease_lock_path(&path);
        let lease = match acquire_staging_lease(&lock_path) {
            Ok(l) => l,
            Err(e) => {
                #[cfg(unix)]
                drop(dir_lease);
                return Err(e);
            }
        };
        #[cfg(unix)]
        drop(dir_lease.take());
        if let Err(e) = replace_staged_payload_nofollow(&path, bytes) {
            drop(lease);
            let _ = reap_stale_lock_if_unheld(&lock_path);
            return Err(e);
        }
        Ok(Self {
            path,
            _lease: lease,
        })
    }

    pub fn overwrite(&self, bytes: &[u8]) -> std::io::Result<()> {
        replace_staged_payload_nofollow(&self.path, bytes)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

fn replace_staged_payload_nofollow(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    match fs::symlink_metadata(path) {
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("refusing non-regular staged target path {}", path.display()),
            ));
        }
        Ok(_) => {}
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e),
    }
    let (mut tmp_f, tmp_path) = open_unique_exclusive_tmp_ext(path, 0o600, "stgtmp")?;
    let res = (|| -> std::io::Result<()> {
        if !bytes.is_empty() {
            tmp_f.write_all(bytes)?;
        }
        match fs::symlink_metadata(path) {
            Ok(meta) if !meta.file_type().is_file() => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("refusing non-regular staged target path {}", path.display()),
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
        fs::rename(&tmp_path, path)?;
        #[cfg(unix)]
        if !inode_matches_nofollow(&tmp_f, path) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!(
                    "staged target path {} changed during atomic replacement",
                    path.display()
                ),
            ));
        }
        Ok(())
    })();
    drop(tmp_f);
    let _ = fs::remove_file(&tmp_path);
    res
}

fn open_unique_exclusive_tmp(target: &Path, mode: u32) -> std::io::Result<(fs::File, PathBuf)> {
    open_unique_exclusive_tmp_ext(target, mode, "tmp")
}

fn open_unique_exclusive_tmp_ext(
    target: &Path,
    mode: u32,
    ext: &str,
) -> std::io::Result<(fs::File, PathBuf)> {
    for _ in 0..16 {
        let tmp_path = stage_unique_tmp_path_ext(target, ext)?;
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(mode).custom_flags(libc::O_NOFOLLOW);
        }
        match opts.open(&tmp_path) {
            Ok(f) => {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    if let Err(e) = f.set_permissions(fs::Permissions::from_mode(mode)) {
                        drop(f);
                        let _ = fs::remove_file(&tmp_path);
                        return Err(e);
                    }
                }
                return Ok((f, tmp_path));
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        format!(
            "could not allocate unique exclusive staging file for {}",
            target.display()
        ),
    ))
}

impl std::ops::Deref for StagedTempFile {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.path
    }
}

impl AsRef<Path> for StagedTempFile {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

impl AsRef<std::ffi::OsStr> for StagedTempFile {
    fn as_ref(&self) -> &std::ffi::OsStr {
        self.path.as_os_str()
    }
}

impl Drop for StagedTempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
        // Drop our `LOCK_SH` fd before attempting best-effort `LOCK_EX | LOCK_NB` sidecar cleanup.
        let _ = self._lease.take();
        let _ = reap_stale_lock_if_unheld(&staging_lease_lock_path(&self.path));
    }
}

fn staging_lease_lock_path(target: &Path) -> PathBuf {
    let parent = target.parent().unwrap_or_else(|| Path::new("."));
    let fname = target
        .file_name()
        .map(|n| n.to_string_lossy())
        .unwrap_or_else(|| std::borrow::Cow::Borrowed("staged"));
    parent.join(format!(".{}.lease.lock", fname))
}

#[cfg(unix)]
fn lock_staging_parent_dir(
    child_path: &Path,
    exclusive: bool,
    nonblocking: bool,
) -> std::io::Result<Option<FlockGuard>> {
    let parent = match child_path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let dir_f = open_staging_dir_nofollow(parent)?;
    flock_file(dir_f, exclusive, nonblocking)
}

#[cfg(unix)]
fn file_inode_key(f: &fs::File) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    f.metadata().ok().map(|m| (m.dev(), m.ino()))
}

#[cfg(unix)]
fn path_nofollow_inode_key(path: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    fs::symlink_metadata(path).ok().map(|m| (m.dev(), m.ino()))
}

#[cfg(unix)]
fn inode_matches_nofollow(f: &fs::File, path: &Path) -> bool {
    matches!(
        (file_inode_key(f), path_nofollow_inode_key(path)),
        (Some(a), Some(b)) if a == b
    )
}

#[cfg(test)]
type AfterSidecarOpenHook = std::rc::Rc<dyn Fn(&Path)>;

#[cfg(test)]
thread_local! {
    static AFTER_SIDECAR_OPEN_HOOK: std::cell::RefCell<Option<AfterSidecarOpenHook>> =
        const { std::cell::RefCell::new(None) };
    static BEFORE_ATOMIC_RENAME_HOOK: std::cell::RefCell<Option<AfterSidecarOpenHook>> =
        const { std::cell::RefCell::new(None) };
    static AFTER_SPILL_SCAN_HOOK: std::cell::RefCell<Option<AfterSidecarOpenHook>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
pub(crate) fn set_after_spill_scan_hook(hook: Option<AfterSidecarOpenHook>) {
    AFTER_SPILL_SCAN_HOOK.with(|h| *h.borrow_mut() = hook);
}

fn acquire_staging_lease(lock_path: &Path) -> std::io::Result<Option<FlockGuard>> {
    for attempt in 0..4096u32 {
        if let Some(parent) = lock_path.parent() {
            ensure_lease_or_staging_parent_dir(parent)?;
        }
        let mut opts = fs::OpenOptions::new();
        opts.create(true).read(true).write(true).truncate(false);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::custom_flags(&mut opts, libc::O_NOFOLLOW | libc::O_CLOEXEC);
        let f = opts.open(lock_path)?;
        #[cfg(test)]
        if let Some(hook) = AFTER_SIDECAR_OPEN_HOOK.with(|h| h.borrow().clone()) {
            hook(lock_path);
        }
        let Some(guard) = flock_file(f, false, false)? else {
            continue;
        };
        #[cfg(unix)]
        if !inode_matches_nofollow(&guard.0, lock_path) {
            drop(guard);
            if attempt >= 4 {
                std::thread::yield_now();
            }
            continue;
        }
        #[cfg(not(unix))]
        let _ = attempt;
        return Ok(Some(guard));
    }
    Err(std::io::Error::new(
        std::io::ErrorKind::TimedOut,
        "staging lease sidecar contended during acquisition",
    ))
}

fn try_lock_sidecar(lock_path: &Path, create: bool) -> Option<FlockGuard> {
    for _ in 0..16u8 {
        let mut opts = fs::OpenOptions::new();
        opts.read(true).write(true).create(create).truncate(false);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::custom_flags(&mut opts, libc::O_NOFOLLOW | libc::O_CLOEXEC);
        let f = opts.open(lock_path).ok()?;
        let guard = flock_file(f, true, true).ok()??;
        #[cfg(unix)]
        if !inode_matches_nofollow(&guard.0, lock_path) {
            drop(guard);
            if create {
                continue;
            }
            return None;
        }
        return Some(guard);
    }
    None
}

fn try_lock_unheld_sidecar(lock_path: &Path) -> Option<FlockGuard> {
    try_lock_sidecar(lock_path, false)
}

pub fn try_remove_unleased_staged_file(target: &Path) -> bool {
    if fs::symlink_metadata(target).is_err() {
        return false;
    }
    #[cfg(unix)]
    let dir_guard = match lock_staging_parent_dir(target, true, true) {
        Ok(Some(g)) => g,
        _ => return false,
    };
    let lock_path = staging_lease_lock_path(target);
    let Some(guard) = try_lock_sidecar(&lock_path, true) else {
        return false;
    };
    #[cfg(unix)]
    let removed = unlinkat_in(&dir_guard.0, target).is_ok();
    #[cfg(not(unix))]
    let removed = fs::remove_file(target).is_ok();
    if fs::symlink_metadata(target).is_err() {
        #[cfg(unix)]
        let _ = unlinkat_in(&dir_guard.0, &lock_path);
        #[cfg(not(unix))]
        let _ = fs::remove_file(&lock_path);
    }
    drop(guard);
    removed
}

pub fn try_remove_unleased_staged_dir(target: &Path) -> bool {
    if !fs::symlink_metadata(target).is_ok_and(|m| m.file_type().is_dir()) {
        return false;
    }
    #[cfg(unix)]
    let _dir_guard = match lock_staging_parent_dir(target, true, true) {
        Ok(Some(g)) => Some(g),
        _ => return false,
    };
    let lock_path = staging_lease_lock_path(target);
    let Some(guard) = try_lock_sidecar(&lock_path, true) else {
        return false;
    };
    crate::check::thaw_private_dir_tree(target);
    let removed = fs::remove_dir_all(target).is_ok();
    if fs::symlink_metadata(target).is_err() {
        let _ = fs::remove_file(&lock_path);
    }
    drop(guard);
    removed
}

pub fn reap_stale_lock_if_unheld(lock_path: &Path) -> bool {
    #[cfg(unix)]
    let dir_guard = match lock_staging_parent_dir(lock_path, true, true) {
        Ok(Some(g)) => g,
        _ => return false,
    };
    let Some(guard) = try_lock_unheld_sidecar(lock_path) else {
        return false;
    };
    if let Some(fname) = lock_path.file_name().and_then(|n| n.to_str()) {
        if let Some(orig) = fname.strip_prefix('.').and_then(|s| s.strip_suffix(".lease.lock")) {
            if fs::symlink_metadata(lock_path.parent().unwrap_or_else(|| Path::new(".")).join(orig)).is_ok() {
                return false;
            }
        }
    }
    #[cfg(unix)]
    let ok = unlinkat_in(&dir_guard.0, lock_path).is_ok();
    #[cfg(not(unix))]
    let ok = fs::remove_file(lock_path).is_ok();
    drop(guard);
    ok
}

pub fn is_staging_lease_held(target: &Path) -> bool {
    let lock_path = staging_lease_lock_path(target);
    #[cfg(unix)]
    let exists = path_nofollow_inode_key(&lock_path).is_some();
    #[cfg(not(unix))]
    let exists = lock_path.exists();
    exists && try_lock_unheld_sidecar(&lock_path).is_none()
}

fn scan_evictable_shm_files(
    shm_dir: &Path,
    reap_stale_locks: bool,
) -> (u64, Vec<(SystemTime, PathBuf, u64)>) {
    let mut files = Vec::new();
    let mut total_size = 0u64;
    for entry in walkdir::WalkDir::new(shm_dir).into_iter().flatten() {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) == Some("lock") {
            if reap_stale_locks
                && entry
                    .metadata()
                    .ok()
                    .and_then(|m| m.modified().ok())
                    .and_then(|m| SystemTime::now().duration_since(m).ok())
                    .is_some_and(|d| d.as_secs() > 600)
            {
                let _ = reap_stale_lock_if_unheld(path);
            }
            continue;
        }
        if is_staging_lease_held_on_self_or_ancestor(path, shm_dir) {
            continue;
        }
        let fname = path
            .file_name()
            .map(|n| n.to_string_lossy())
            .unwrap_or_default();
        if (fname.starts_with('.') && (fname.ends_with(".tmp") || fname.ends_with(".stgtmp")))
            || fname == "zygote_daemon.json"
            || fname == "zygote_lru_registry.json"
            || path.to_string_lossy().contains("zygote_daemon_cas_")
            || path.to_string_lossy().contains("fastcheck_shared_bins")
        {
            continue;
        }
        if let Ok(meta) = entry.metadata() {
            let sz = meta.len();
            total_size = total_size.saturating_add(sz);
            files.push((
                meta.modified().unwrap_or(UNIX_EPOCH),
                path.to_path_buf(),
                sz,
            ));
        }
    }
    (total_size, files)
}

/// Enforce an upper bound on total regular file bytes inside `shm_dir`.
pub fn enforce_shm_quota_lru(shm_dir: &Path, max_bytes: u64) -> std::io::Result<(usize, u64)> {
    if let Err(e) = open_staging_dir_nofollow(shm_dir) {
        return if e.raw_os_error() == Some(libc::ELOOP) { Err(e) } else { Ok((0, 0)) };
    }
    let effective_max = if max_bytes == 0 {
        default_max_shm_bytes()
    } else {
        max_bytes
    };
    let (mut total_size, mut files) = scan_evictable_shm_files(shm_dir, true);
    if total_size <= effective_max {
        return Ok((0, 0));
    }
    let target_bytes = effective_max.saturating_mul(8) / 10;
    files.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let (mut evicted_files, mut freed_bytes) = (0usize, 0u64);
    for (_, path, sz) in files {
        if total_size <= target_bytes {
            break;
        }
        if try_remove_unleased_staged_file(&path) {
            total_size = total_size.saturating_sub(sz);
            evicted_files += 1;
            freed_bytes = freed_bytes.saturating_add(sz);
        }
    }
    Ok((evicted_files, freed_bytes))
}

/// Hardware-adaptive and parametrically configurable memory budget governor.
///
/// Supports arbitrary memory caps via `TURBO_LEAN_MAX_MEMORY_MB` (e.g. `256`, `512`, `2048`, `16384`)
/// or live OS telemetry (`/proc/meminfo` on Linux, `vm_stat` / `sysctl` on macOS).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MemoryBudgetGovernor {
    pub budget_mb: u64,
}

impl Default for MemoryBudgetGovernor {
    fn default() -> Self {
        Self::detect()
    }
}

impl MemoryBudgetGovernor {
    /// Construct a `MemoryBudgetGovernor` with an explicit budget in MiB.
    pub fn new(budget_mb: u64) -> Self {
        Self {
            budget_mb: budget_mb.max(1),
        }
    }

    /// Construct a `MemoryBudgetGovernor` from `TURBO_LEAN_MAX_MEMORY_MB` if set,
    /// otherwise probing live available system memory.
    pub fn detect() -> Self {
        if let Some(env_mb) = std::env::var("TURBO_LEAN_MAX_MEMORY_MB")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|&mb| mb > 0)
        {
            return Self::new(env_mb);
        }
        Self::new(probe_system_budget_mb())
    }

    /// True when `TURBO_LEAN_LOW_MEMORY == "1"` or `self.budget_mb <= 4096`.
    pub fn is_low_memory_mode(&self) -> bool {
        std::env::var("TURBO_LEAN_LOW_MEMORY").as_deref() == Ok("1") || self.budget_mb <= 4096
    }

    /// Clamp `self.budget_mb / est_worker_rss_mb.max(256)` into `1..=available_parallelism`.
    pub fn recommended_parallel_workers(&self, est_worker_rss_mb: u64) -> usize {
        let max_cpus = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .max(1);
        let per_worker = est_worker_rss_mb.max(256);
        let raw_workers = (self.budget_mb / per_worker) as usize;
        raw_workers.clamp(1, max_cpus)
    }

    /// Recommended `/dev/shm` quota in bytes for this memory budget:
    /// - `budget_mb <= 1024`: `0` bytes (100% out-of-core spill to disk SSD)
    /// - `budget_mb <= 4096`: `(budget_mb / 16) * 1024 * 1024` bytes
    /// - `budget_mb > 4096`: `512 * 1024 * 1024` bytes
    pub fn recommended_shm_quota_bytes(&self) -> u64 {
        if self.budget_mb <= 1024 {
            0
        } else if self.budget_mb <= 4096 {
            (self.budget_mb / 16).saturating_mul(1024 * 1024)
        } else {
            512 * 1024 * 1024
        }
    }

    /// Per-worker RSS recycling watermark in MiB (`(budget_mb * 3 / 4).max(512)`).
    pub fn worker_rss_limit_mb(&self) -> u64 {
        (self.budget_mb.saturating_mul(3) / 4).max(512)
    }
}

pub(crate) fn parse_proc_meminfo_budget_mb(meminfo: &str) -> Option<u64> {
    let mut mem_avail_kb: Option<u64> = None;
    let mut mem_total_kb: Option<u64> = None;
    for line in meminfo.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("MemAvailable:") {
            mem_avail_kb = rest
                .split_whitespace()
                .next()
                .and_then(|tok| tok.parse::<u64>().ok());
            if mem_avail_kb.is_some() {
                break;
            }
        } else if let Some(rest) = trimmed.strip_prefix("MemTotal:") {
            mem_total_kb = rest
                .split_whitespace()
                .next()
                .and_then(|tok| tok.parse::<u64>().ok());
        }
    }
    let kb = mem_avail_kb.or(mem_total_kb)?;
    let avail_mb = kb / 1024;
    Some((avail_mb.saturating_mul(3) / 4).max(1))
}

pub(crate) fn parse_macos_vm_stat_budget_mb(vm_stat_out: &str) -> Option<u64> {
    let mut page_size: u64 = 4096;
    let mut free_pages: u64 = 0;
    let mut found_any = false;

    for line in vm_stat_out.lines() {
        if let Some(idx) = line.find("page size of ") {
            let after = &line[idx + "page size of ".len()..];
            if let Some(ps) = after
                .split_whitespace()
                .next()
                .and_then(|tok| tok.parse::<u64>().ok())
                .filter(|&ps| ps > 0)
            {
                page_size = ps;
            }
        }
        for key in ["Pages free:", "Pages inactive:", "Pages speculative:"] {
            if let Some(rest) = line.trim().strip_prefix(key) {
                if let Ok(pages) = rest.trim().trim_end_matches('.').parse::<u64>() {
                    free_pages = free_pages.saturating_add(pages);
                    found_any = true;
                }
            }
        }
    }

    if !found_any || free_pages == 0 {
        return None;
    }
    let avail_mb = free_pages.saturating_mul(page_size) / (1024 * 1024);
    Some((avail_mb.saturating_mul(7) / 10).max(1))
}

/// Default cgroup v2 unified hierarchy mount point.
pub const CGROUP_V2_ROOT: &str = "/sys/fs/cgroup";

/// Extract the cgroup v2 relative path (`0::<rel>`) from `/proc/self/cgroup` contents.
pub fn parse_proc_self_cgroup_v2_path(text: &str) -> Option<String> {
    let rel = text
        .lines()
        .find_map(|line| line.trim_end().strip_prefix("0::"))?
        .trim();
    if !rel.starts_with('/') || rel.split('/').any(|seg| seg == ".." || seg == ".") {
        return None;
    }
    Some(rel.to_string())
}

/// Extract the cgroup v1 `memory` controller relative path (e.g. `12:memory:/foo` or
/// `4:cpu,memory:/foo`) from `/proc/self/cgroup` contents.
pub fn parse_proc_self_cgroup_v1_memory_path(text: &str) -> Option<String> {
    let rel = text.lines().find_map(|line| {
        let mut parts = line.trim_end().splitn(3, ':');
        let _id = parts.next()?;
        let controllers = parts.next()?;
        let path = parts.next()?.trim();
        controllers
            .split(',')
            .any(|ctrl| ctrl == "memory")
            .then_some(path)
    })?;
    if !rel.starts_with('/') || rel.split('/').any(|seg| seg == ".." || seg == ".") {
        return None;
    }
    Some(rel.to_string())
}

/// Parse a cgroup `memory.max` / `memory.limit_in_bytes` value: `max` (or absurd sentinel
/// values) means unlimited (`None`); otherwise a positive byte count.
pub fn parse_cgroup_memory_max_bytes(raw: &str) -> Option<u64> {
    let trimmed = raw.trim();
    if trimmed == "max" {
        return None;
    }
    trimmed
        .parse::<u64>()
        .ok()
        .filter(|&bytes| bytes > 0 && bytes < (1u64 << 50))
}

/// Ancestor cgroup directories of `rel` under `cgroup_root`, leaf first, mount root last.
fn cgroup_v2_ancestor_dirs(cgroup_root: &Path, rel: &str) -> Vec<PathBuf> {
    let segs: Vec<&str> = rel
        .split('/')
        .filter(|seg| !seg.is_empty() && *seg != "." && *seg != "..")
        .collect();
    (0..=segs.len())
        .rev()
        .map(|n| {
            segs[..n]
                .iter()
                .fold(cgroup_root.to_path_buf(), |p, s| p.join(s))
        })
        .collect()
}

/// Cgroup v2 hard limit file (the OOM-kill threshold).
const CGROUP_V2_HARD_LIMIT: &[&str] = &["memory.max"];
/// Cgroup v2 files bounding a memory *budget*: `memory.high` throttles and reclaims (page-cache
/// thrash) well before `memory.max` OOM-kills, so budgets size from the tighter of the two (D1).
const CGROUP_V2_BUDGET_LIMITS: &[&str] = &["memory.high", "memory.max"];

/// Probe each of `files` in `<root><rel>` up through every ancestor to `<root>`, returning
/// `(saw_any_v2_file, min_numeric_limit)`; `max`, unreadable and missing files impose nothing.
fn resolve_cgroup_v2_memory_max_probe(
    cgroup_root: &Path,
    rel: &str,
    files: &[&str],
) -> (bool, Option<u64>) {
    let mut saw_v2_file = false;
    let mut min_limit: Option<u64> = None;
    for dir in cgroup_v2_ancestor_dirs(cgroup_root, rel) {
        for file in files {
            if let Ok(raw) = fs::read_to_string(dir.join(file)) {
                saw_v2_file = true;
                if let Some(limit) = parse_cgroup_memory_max_bytes(&raw) {
                    min_limit = Some(min_limit.map_or(limit, |cur| cur.min(limit)));
                }
            }
        }
    }
    (saw_v2_file, min_limit)
}

/// Walk `<root><rel>/memory.max` up through every ancestor to `<root>/memory.max`, returning the
/// tightest (minimum) numeric limit, or `None` when every level is `max` / unreadable.
pub fn resolve_cgroup_v2_memory_max_bytes_at(cgroup_root: &Path, rel: &str) -> Option<u64> {
    resolve_cgroup_v2_memory_max_probe(cgroup_root, rel, CGROUP_V2_HARD_LIMIT).1
}

/// Walk `<root>/memory<rel>/memory.limit_in_bytes` up through every ancestor to
/// `<root>/memory/memory.limit_in_bytes`, returning the tightest numeric limit.
pub fn resolve_cgroup_v1_memory_limit_bytes_at(cgroup_root: &Path, rel: &str) -> Option<u64> {
    let v1_mem_root = cgroup_root.join("memory");
    cgroup_v2_ancestor_dirs(&v1_mem_root, rel)
        .into_iter()
        .filter_map(|dir| fs::read_to_string(dir.join("memory.limit_in_bytes")).ok())
        .filter_map(|raw| parse_cgroup_memory_max_bytes(&raw))
        .min()
}

/// Resolve the effective cgroup memory limit under `cgroup_root` using `/proc/self/cgroup`
/// contents.
///
/// When cgroup v2 is active (any readable `memory.max` along the v2 ancestor chain, or a unified
/// v2 mount with `cgroup.controllers`), v2 is authoritative: an explicit `max` returns `None` and
/// never falls through to cgroup v1 `memory.limit_in_bytes`. Otherwise, falls back to the cgroup
/// v1 `memory` controller hierarchy.
pub fn resolve_effective_cgroup_memory_max_bytes_at(
    cgroup_root: &Path,
    proc_self_cgroup: Option<&str>,
) -> Option<u64> {
    resolve_effective_cgroup_limit_bytes_at(cgroup_root, proc_self_cgroup, CGROUP_V2_HARD_LIMIT)
}

/// Like [`resolve_effective_cgroup_memory_max_bytes_at`], but the cgroup v2 walk also takes every
/// ancestor's `memory.high`: the tightest limit a memory budget must fit under (D1).
pub fn resolve_effective_cgroup_memory_budget_bytes_at(
    cgroup_root: &Path,
    proc_self_cgroup: Option<&str>,
) -> Option<u64> {
    resolve_effective_cgroup_limit_bytes_at(cgroup_root, proc_self_cgroup, CGROUP_V2_BUDGET_LIMITS)
}

fn resolve_effective_cgroup_limit_bytes_at(
    cgroup_root: &Path,
    proc_self_cgroup: Option<&str>,
    v2_files: &[&str],
) -> Option<u64> {
    let is_unified_v2_mount = cgroup_root.join("cgroup.controllers").is_file();
    if let Some(v2_rel) = proc_self_cgroup.and_then(parse_proc_self_cgroup_v2_path) {
        let (saw_v2_file, v2_limit) =
            resolve_cgroup_v2_memory_max_probe(cgroup_root, &v2_rel, v2_files);
        if saw_v2_file || is_unified_v2_mount {
            return v2_limit;
        }
    } else if proc_self_cgroup.is_none() {
        let (saw_v2_file, v2_limit) =
            resolve_cgroup_v2_memory_max_probe(cgroup_root, "/", v2_files);
        if saw_v2_file || is_unified_v2_mount {
            return v2_limit;
        }
    }
    let v1_rel = proc_self_cgroup.and_then(parse_proc_self_cgroup_v1_memory_path);
    resolve_cgroup_v1_memory_limit_bytes_at(cgroup_root, v1_rel.as_deref().unwrap_or("/"))
}

fn current_cgroup_v2_rel_path() -> Option<String> {
    parse_proc_self_cgroup_v2_path(&fs::read_to_string("/proc/self/cgroup").ok()?)
}

/// Effective cgroup memory limit in bytes for this process (cgroup v2 ancestor walk; falls back
/// to cgroup v1 `memory.limit_in_bytes` only when cgroup v2 is not active).
pub fn effective_cgroup_memory_max_bytes() -> Option<u64> {
    let proc_cgroup = fs::read_to_string("/proc/self/cgroup").ok();
    resolve_effective_cgroup_memory_max_bytes_at(
        Path::new(CGROUP_V2_ROOT),
        proc_cgroup.as_deref(),
    )
}

/// Compute the cgroup `oom_kill` counter delta across a run.
/// If the counter was absent before the run (`before == None`) and appears mid-run
/// (`after == Some(n)`), treat the missing baseline as `0` rather than masking the OOM event.
pub fn cgroup_oom_kill_delta(before: Option<u64>, after: Option<u64>) -> Option<u64> {
    after.map(|a| a.saturating_sub(before.unwrap_or(0)))
}

/// Parse the `oom_kill` counter from a cgroup v2 `memory.events` file.
pub fn parse_cgroup_memory_events_oom_kill(text: &str) -> Option<u64> {
    text.lines().find_map(|line| {
        let mut fields = line.split_whitespace();
        (fields.next()? == "oom_kill")
            .then(|| fields.next()?.parse::<u64>().ok())
            .flatten()
    })
}

/// Read `<root><rel>/memory.events` `oom_kill` count.
pub fn read_cgroup_oom_kill_count_at(cgroup_root: &Path, rel: &str) -> Option<u64> {
    let dir = cgroup_v2_ancestor_dirs(cgroup_root, rel)
        .into_iter()
        .next()?;
    parse_cgroup_memory_events_oom_kill(&fs::read_to_string(dir.join("memory.events")).ok()?)
}

/// `oom_kill` count of this process' own cgroup v2 (`None` when unavailable).
pub fn current_cgroup_oom_kill_count() -> Option<u64> {
    read_cgroup_oom_kill_count_at(Path::new(CGROUP_V2_ROOT), &current_cgroup_v2_rel_path()?)
}

/// Pre-flight memory guard: fail fast with an actionable diagnostic when the recorded historical
/// peak RSS (`historical_peak_rss_mb`) or the requested `--max-memory-mb` budget cannot fit under
/// the effective cgroup `memory.max` (`cgroup_max_bytes`). Unknown inputs pass.
pub fn preflight_memory_guard(
    what: &str,
    historical_peak_rss_mb: Option<u64>,
    max_memory_mb: Option<u64>,
    cgroup_max_bytes: Option<u64>,
) -> anyhow::Result<()> {
    let Some(limit_bytes) = cgroup_max_bytes else {
        return Ok(());
    };
    let limit_mb = limit_bytes / (1024 * 1024);
    if let Some(peak_mb) = historical_peak_rss_mb.filter(|&mb| mb > limit_mb) {
        anyhow::bail!(
            "[turbo-lean] pre-flight memory guard: `{what}` previously peaked at {peak_mb} MiB RSS but the effective cgroup `memory.max` is only {limit_mb} MiB; it would be OOM-killed. Run it under a larger cgroup (e.g. `systemd-run --user -p MemoryMax={}M`) or a bigger machine, reduce parallelism (`--jobs 1`), or set `TURBO_LEAN_SKIP_MEMORY_PREFLIGHT=1` to bypass (`--max-memory-mb` cannot raise a cgroup limit)",
            peak_mb.saturating_add(peak_mb / 4)
        );
    }
    if let Some(budget_mb) = max_memory_mb.filter(|&mb| mb > limit_mb) {
        anyhow::bail!(
            "[turbo-lean] pre-flight memory guard: `--max-memory-mb {budget_mb}` (`TURBO_LEAN_MAX_MEMORY_MB`) for `{what}` exceeds the effective cgroup `memory.max` of {limit_mb} MiB; the kernel would OOM-kill before the budget is reached. Pass `--max-memory-mb {}` or less, or raise the cgroup `MemoryMax`",
            (limit_mb.saturating_mul(9) / 10).max(1)
        );
    }
    Ok(())
}

/// Read an explicit historical peak RSS override in MiB from `TURBO_LEAN_HISTORICAL_PEAK_RSS_MB`.
pub fn historical_peak_rss_mb_from_env() -> Option<u64> {
    std::env::var("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
}

/// Read `peak_rss_kib` (converted to MiB) from an existing JSON `BuildReceipt` file, if present.
pub fn read_receipt_peak_rss_mb(receipt_path: &Path) -> Option<u64> {
    let raw = fs::read(receipt_path).ok()?;
    let receipt: BuildReceipt = serde_json::from_slice(&raw).ok()?;
    receipt
        .peak_rss_kib
        .map(|kib| kib / 1024)
        .filter(|&mb| mb > 0)
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
struct PersistedPeakRss {
    peak_rss_kib: u64,
}

fn project_peak_rss_cache_leaf(project_dir: &Path) -> String {
    let canonical = fs::canonicalize(project_dir).unwrap_or_else(|_| project_dir.to_path_buf());
    let key = &blake3::hash(canonical.to_string_lossy().as_bytes()).to_hex().to_string()[..28];
    format!("{key}.json")
}

/// Read the cached historical peak RSS in MiB for `project_dir`, if previously recorded.
pub fn read_project_peak_rss_mb(project_dir: &Path) -> Option<u64> {
    let (raw, _) = crate::db::read_in_store_subdir(&cache_root(), "peak_rss", &project_peak_rss_cache_leaf(project_dir)).ok()??;
    let rec: PersistedPeakRss = serde_json::from_slice(&raw).ok()?;
    let mb = rec.peak_rss_kib / 1024;
    (mb > 0).then_some(mb)
}

/// Best-effort atomic persistence of the high-water peak RSS (KiB) for `project_dir` under
/// `cache_root()`: a smaller (e.g. cache-hit) run never lowers a previously recorded peak.
pub fn record_project_peak_rss_kib(project_dir: &Path, peak_rss_kib: u64) {
    let (root, leaf) = (cache_root(), project_peak_rss_cache_leaf(project_dir));
    let existing = match crate::db::read_in_store_subdir(&root, "peak_rss", &leaf) {
        Ok(Some((raw, _))) => serde_json::from_slice::<PersistedPeakRss>(&raw).map_or(0, |r| r.peak_rss_kib),
        Ok(None) => 0,
        Err(_) => return,
    };
    if peak_rss_kib <= existing { return; }
    if let Ok(bytes) = serde_json::to_vec(&PersistedPeakRss { peak_rss_kib }) {
        let _ = crate::db::write_in_store_subdir_durable(&root, "peak_rss", &leaf, 0o644, &bytes);
    }
}

/// Resolve the live historical peak RSS in MiB for pre-flight checking: the explicit
/// `TURBO_LEAN_HISTORICAL_PEAK_RSS_MB` override, else the larger of the prior JSON receipt at
/// `receipt_path` (rewritten every run, so it may hold a small cache-hit peak) and the persisted
/// per-project high-water mark under `cache_root()/peak_rss/`.
pub fn resolve_historical_peak_rss_mb(
    project_dir: Option<&Path>,
    receipt_path: Option<&Path>,
) -> Option<u64> {
    historical_peak_rss_mb_from_env().or_else(|| {
        receipt_path
            .and_then(read_receipt_peak_rss_mb)
            .max(project_dir.and_then(read_project_peak_rss_mb))
    })
}

/// Live pre-flight guard: `TURBO_LEAN_MAX_MEMORY_MB` (`--max-memory-mb`) and the optional
/// historical peak (falling back to `TURBO_LEAN_HISTORICAL_PEAK_RSS_MB`) against this process'
/// effective cgroup `memory.max`. Disabled by `TURBO_LEAN_SKIP_MEMORY_PREFLIGHT=1`.
pub fn preflight_memory_guard_live(
    what: &str,
    historical_peak_rss_mb: Option<u64>,
) -> anyhow::Result<()> {
    if std::env::var("TURBO_LEAN_SKIP_MEMORY_PREFLIGHT").as_deref() == Ok("1") {
        return Ok(());
    }
    let max_memory_mb = std::env::var("TURBO_LEAN_MAX_MEMORY_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0);
    let effective_peak_mb = historical_peak_rss_mb.or_else(historical_peak_rss_mb_from_env);
    preflight_memory_guard(
        what,
        effective_peak_mb,
        max_memory_mb,
        effective_cgroup_memory_max_bytes(),
    )
}

/// Outstanding (not yet recovered) failed child `ExitStatus`es of this invocation.
static FAILED_CHILD_STATUSES: std::sync::Mutex<Vec<std::process::ExitStatus>> =
    std::sync::Mutex::new(Vec::new());

fn failed_child_statuses() -> std::sync::MutexGuard<'static, Vec<std::process::ExitStatus>> {
    FAILED_CHILD_STATUSES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

fn child_status_severity(status: &std::process::ExitStatus) -> u8 {
    if status.success() {
        return 0;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if status.signal() == Some(libc::SIGKILL) || status.code() == Some(128 + libc::SIGKILL) {
            return 3;
        }
        if status.signal().is_some() {
            return 2;
        }
    }
    #[cfg(not(unix))]
    if status.code() == Some(137) {
        return 3;
    }
    1
}

/// Record a failed child's `ExitStatus` for parent invocation receipt emission.
pub fn record_child_exit_status(status: std::process::ExitStatus) {
    if child_status_severity(&status) > 0 {
        failed_child_statuses().push(status);
    }
}

/// Withdraw one recorded failure equal to `status` once the caller has recovered from it (worker
/// respawn + replay, closure-to-single-module fallback, audit bisection), so a recovered
/// `SIGKILL` never bleeds into the receipt or exit code of an unrelated later failure.
pub fn forgive_child_exit_status(status: &std::process::ExitStatus) {
    let mut guard = failed_child_statuses();
    if let Some(i) = guard.iter().rposition(|s| s == status) {
        guard.remove(i);
    }
}

/// Take the highest-severity outstanding failed child `ExitStatus` (`SIGKILL` / exit `137`, then
/// other signals, then non-zero exits; latest wins ties) and clear the ledger.
pub fn take_recorded_child_exit_status() -> Option<std::process::ExitStatus> {
    std::mem::take(&mut *failed_child_statuses())
        .into_iter()
        .max_by_key(child_status_severity)
}

/// Clear any recorded child `ExitStatus` (called at invocation startup and in tests).
pub fn reset_recorded_child_exit_status() {
    failed_child_statuses().clear();
}

/// Structured JSON build / OOM receipt, emitted for every child invocation including children
/// killed by `SIGKILL` (cgroup OOM killer) or aborted with `SIGABRT`.
#[derive(Debug, Clone, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct BuildReceipt {
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub peak_rss_kib: Option<u64>,
    pub cgroup_oom_kill: Option<u64>,
    pub elapsed_s: f64,
    pub olean_sha256: Option<String>,
    /// `true` when the child was `SIGKILL`ed (or exited `137`) or the cgroup `oom_kill` counter advanced.
    pub oom_suspected: bool,
}

impl BuildReceipt {
    /// Build a receipt from a finished child's `ExitStatus`. `cgroup_oom_kill` is the delta of the
    /// cgroup `oom_kill` counter across the run (when known); `olean` is hashed when it exists.
    pub fn from_exit_status(
        status: &std::process::ExitStatus,
        elapsed: std::time::Duration,
        peak_rss_kib: Option<u64>,
        cgroup_oom_kill: Option<u64>,
        olean: Option<&Path>,
    ) -> Self {
        #[cfg(unix)]
        let signal = {
            use std::os::unix::process::ExitStatusExt;
            status.signal()
        };
        #[cfg(not(unix))]
        let signal: Option<i32> = None;
        let exit_code = status.code();
        #[cfg(unix)]
        let killed = signal == Some(libc::SIGKILL) || exit_code == Some(128 + libc::SIGKILL);
        #[cfg(not(unix))]
        let killed = exit_code == Some(137);
        Self {
            exit_code,
            signal,
            peak_rss_kib,
            cgroup_oom_kill,
            elapsed_s: elapsed.as_secs_f64(),
            olean_sha256: olean
                .filter(|p| p.is_file())
                .and_then(|p| sha256_file_hex(p).ok()),
            oom_suspected: killed || cgroup_oom_kill.is_some_and(|n| n > 0),
        }
    }

    /// Build a parent-invocation receipt, preferring a real child `ExitStatus` (explicit or
    /// recorded on failure) so `SIGKILL` / exit `137` and signal terminations are faithfully
    /// reported instead of collapsed to a generic `exit_code: 1, signal: None`.
    #[allow(clippy::too_many_arguments)]
    pub fn for_invocation(
        ok: bool,
        explicit_status: Option<&std::process::ExitStatus>,
        recorded_child_status: Option<&std::process::ExitStatus>,
        fallback_exit_code: Option<i32>,
        elapsed: std::time::Duration,
        peak_rss_kib: Option<u64>,
        cgroup_oom_kill: Option<u64>,
        olean: Option<&Path>,
    ) -> Self {
        if let Some(status) = explicit_status {
            return Self::from_exit_status(status, elapsed, peak_rss_kib, cgroup_oom_kill, olean);
        }
        if !ok {
            if let Some(status) = recorded_child_status {
                return Self::from_exit_status(
                    status,
                    elapsed,
                    peak_rss_kib,
                    cgroup_oom_kill,
                    olean,
                );
            }
        }
        let exit_code = Some(if ok {
            0
        } else {
            fallback_exit_code.unwrap_or(1)
        });
        Self {
            exit_code,
            signal: None,
            peak_rss_kib,
            cgroup_oom_kill,
            elapsed_s: elapsed.as_secs_f64(),
            olean_sha256: olean
                .filter(|p| p.is_file())
                .and_then(|p| sha256_file_hex(p).ok()),
            oom_suspected: exit_code == Some(137) || cgroup_oom_kill.is_some_and(|n| n > 0),
        }
    }
}

/// Lowercase hex SHA-256 of the file at `path`.
pub fn sha256_file_hex(path: &Path) -> std::io::Result<String> {
    use sha2::Digest;
    let mut hasher = sha2::Sha256::new();
    std::io::copy(&mut fs::File::open(path)?, &mut hasher)?;
    Ok(hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

#[cfg(unix)]
fn getrusage_maxrss_kib(who: libc::c_int) -> Option<u64> {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    if unsafe { libc::getrusage(who, &mut usage) } != 0 {
        return None;
    }
    let raw = u64::try_from(usage.ru_maxrss).ok()?;
    // macOS reports bytes, Linux KiB.
    Some(if cfg!(target_os = "macos") {
        raw / 1024
    } else {
        raw
    })
}

/// Peak RSS in KiB over all waited-for children of this process (`getrusage(RUSAGE_CHILDREN)`).
pub fn children_peak_rss_kib() -> Option<u64> {
    #[cfg(unix)]
    {
        getrusage_maxrss_kib(libc::RUSAGE_CHILDREN)
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// Peak RSS in KiB of this process itself (`getrusage(RUSAGE_SELF)`).
pub fn self_peak_rss_kib() -> Option<u64> {
    #[cfg(unix)]
    {
        getrusage_maxrss_kib(libc::RUSAGE_SELF)
    }
    #[cfg(not(unix))]
    {
        None
    }
}

/// Atomically (write-then-rename) persist `receipt` as pretty JSON at `path`.
pub fn write_build_receipt_atomic(path: &Path, receipt: &BuildReceipt) -> std::io::Result<()> {
    let bytes = serde_json::to_vec_pretty(receipt).map_err(std::io::Error::other)?;
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)?;
    }
    atomic_write_shm(path, &bytes)
}

/// Spawn `cmd`, wait for it (whatever signal kills it), and atomically emit a `BuildReceipt` at
/// `receipt_path` before returning the captured output.
pub fn run_command_with_receipt(
    cmd: &mut std::process::Command,
    receipt_path: &Path,
    olean: Option<&Path>,
) -> std::io::Result<(std::process::Output, BuildReceipt)> {
    let oom_before = current_cgroup_oom_kill_count();
    let started = std::time::Instant::now();
    let output = cmd.output()?;
    if !output.status.success() {
        record_child_exit_status(output.status);
    }
    let elapsed = started.elapsed();
    let cgroup_oom_kill = cgroup_oom_kill_delta(oom_before, current_cgroup_oom_kill_count());
    let receipt = BuildReceipt::from_exit_status(
        &output.status,
        elapsed,
        children_peak_rss_kib(),
        cgroup_oom_kill,
        olean,
    );
    write_build_receipt_atomic(receipt_path, &receipt)?;
    Ok((output, receipt))
}

/// Memory budget (MiB) under a cgroup limit of `bytes`, with the host path's 3/4 headroom rule.
pub(crate) fn cgroup_budget_mb_from_limit_bytes(bytes: u64) -> Option<u64> {
    let mb = bytes / (1024 * 1024);
    (mb > 0).then(|| (mb.saturating_mul(3) / 4).max(1))
}

fn parse_cgroup_memory_limit_mb() -> Option<u64> {
    let proc_cgroup = fs::read_to_string("/proc/self/cgroup").ok();
    cgroup_budget_mb_from_limit_bytes(resolve_effective_cgroup_memory_budget_bytes_at(
        Path::new(CGROUP_V2_ROOT),
        proc_cgroup.as_deref(),
    )?)
}

#[cfg(test)]
thread_local! {
    /// Test-only stand-in for the live cgroup budget probe (`Some(None)` = no cgroup limit), so
    /// budget tests do not depend on the cgroup the test host runs in.
    pub(crate) static CGROUP_BUDGET_MB_OVERRIDE: std::cell::Cell<Option<Option<u64>>> =
        const { std::cell::Cell::new(None) };
}

/// Detected budget (MiB) when this process runs under a cgroup memory limit: min(host-derived
/// budget, cgroup-derived budget), both with the same headroom. `None` without a cgroup limit,
/// so callers that are unbounded by default stay unbounded on unconstrained hosts (D1).
pub(crate) fn cgroup_capped_budget_mb() -> Option<u64> {
    #[cfg(test)]
    if let Some(forced) = CGROUP_BUDGET_MB_OVERRIDE.with(|c| c.get()) {
        return forced;
    }
    let cgroup_mb = parse_cgroup_memory_limit_mb()?;
    Some(probe_system_budget_mb_with(Some(cgroup_mb)))
}

fn probe_system_budget_mb() -> u64 {
    probe_system_budget_mb_with(parse_cgroup_memory_limit_mb())
}

fn probe_system_budget_mb_with(cgroup_mb: Option<u64>) -> u64 {
    if let Ok(meminfo) = fs::read_to_string("/proc/meminfo") {
        if let Some(budget_mb) = parse_proc_meminfo_budget_mb(&meminfo) {
            return match cgroup_mb {
                Some(cg) => budget_mb.min(cg),
                None => budget_mb,
            };
        }
    }
    if let Some(cg) = cgroup_mb {
        return cg;
    }

    if let Ok(out) = crate::trusted_tools::system_command("vm_stat")
        .and_then(|mut command| command.output().map_err(Into::into))
    {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout);
            if let Some(budget_mb) = parse_macos_vm_stat_budget_mb(&text) {
                return budget_mb;
            }
        }
    }
    if let Ok(out) = crate::trusted_tools::system_command("sysctl").and_then(|mut command| {
        command
            .args(["-n", "hw.memsize"])
            .output()
            .map_err(Into::into)
    }) {
        if out.status.success() {
            if let Ok(bytes) = String::from_utf8_lossy(&out.stdout).trim().parse::<u64>() {
                let total_mb = bytes / (1024 * 1024);
                if total_mb > 0 {
                    return (total_mb.saturating_mul(7) / 10).max(1);
                }
            }
        }
    }

    8192
}

fn split_spill_dir(disk_spill_dir: &Path) -> std::io::Result<(&Path, &str)> {
    let sub = disk_spill_dir.file_name().and_then(|s| s.to_str()).filter(|s| !s.is_empty() && *s != "." && *s != "..")
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid disk_spill_dir"))?;
    let root = disk_spill_dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    Ok((root, sub))
}

fn open_spilled_shm_file_nofollow(shm_dir: &Path, path: &Path) -> std::io::Result<(fs::File, fs::Metadata)> {
    if staging_anchor(path).is_none() {
        let rel = path.strip_prefix(shm_dir).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "outside shm_dir"))?;
        let mut cur = open_staging_dir_nofollow(shm_dir)?;
        if let Some(rel_p) = rel.parent() {
            for comp in rel_p.components() {
                match comp {
                    std::path::Component::CurDir => {}
                    std::path::Component::Normal(seg) => cur = crate::db::child_directory(&cur, seg, false)?,
                    _ => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal shm component")),
                }
            }
        }
    }
    open_staging_regular_nofollow(path)
}

/// Out-of-Core Disk Spill: moves oldest `/dev/shm` cache entries into `disk_spill_dir` until
/// `shm_dir` usage is at or below `max_shm_bytes * 8 / 10` (or `0` when `max_shm_bytes == 0`).
pub fn spill_shm_to_disk_dir(
    shm_dir: &Path,
    disk_spill_dir: &Path,
    max_shm_bytes: u64,
) -> std::io::Result<(usize, u64)> {
    let (store_root, spill_sub) = split_spill_dir(disk_spill_dir)?;
    register_store_root(store_root);
    if let Err(e) = crate::db::open_store_subdir_fd(store_root, spill_sub, false) {
        if e.kind() != std::io::ErrorKind::NotFound { return Err(e); }
    }
    if let Err(e) = open_staging_dir_nofollow(shm_dir) {
        return if e.raw_os_error() == Some(libc::ELOOP) { Err(e) } else { Ok((0, 0)) };
    }
    let (mut total_size, mut files) = scan_evictable_shm_files(shm_dir, false);
    #[cfg(test)]
    if let Some(hook) = AFTER_SPILL_SCAN_HOOK.with(|h| h.borrow().clone()) { hook(shm_dir); }
    if total_size <= max_shm_bytes {
        return Ok((0, 0));
    }
    let spill_fd = crate::db::open_store_subdir_fd(store_root, spill_sub, true)?;
    for (fname, dt) in crate::db::list_dir_entries_fd(&spill_fd)? {
        let is_lnk = dt == libc::DT_LNK || (dt == libc::DT_UNKNOWN && fname.to_str()
            .and_then(|s| crate::db::c_store_leaf(s).ok())
            .and_then(|c| crate::db::stat_in_dir_nofollow(&spill_fd, &c).ok())
            .is_some_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFLNK));
        if is_lnk { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
    }
    drop(spill_fd);
    let target_bytes = max_shm_bytes.saturating_mul(8) / 10;
    files.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let (mut spilled_files, mut spilled_bytes) = (0usize, 0u64);
    for (_, path, sz) in files {
        if max_shm_bytes > 0 && total_size <= target_bytes {
            break;
        }
        if is_staging_lease_held_on_self_or_ancestor(&path, shm_dir) {
            continue;
        }
        let Some(leaf) = path.file_name().and_then(|s| s.to_str()) else { continue; };
        let move_res = open_spilled_shm_file_nofollow(shm_dir, &path)
            .and_then(|(mut sf, sm)| {
                use std::io::Read;
                let mut buf = Vec::with_capacity(sm.len().min(64 * 1024 * 1024) as usize);
                sf.read_to_end(&mut buf)?;
                crate::db::write_in_store_subdir_durable(store_root, spill_sub, leaf, 0o644, &buf)
                    .map_err(|e| e.downcast::<std::io::Error>().unwrap_or_else(std::io::Error::other))
            })
            .and_then(|_| {
                if try_remove_unleased_staged_file(&path) {
                    Ok(())
                } else {
                    let _ = crate::db::unlink_in_store_subdir(store_root, spill_sub, leaf, false);
                    Err(std::io::Error::new(std::io::ErrorKind::WouldBlock, "staging file leased during spill"))
                }
            });
        match move_res {
            Ok(()) => {
                total_size = total_size.saturating_sub(sz);
                spilled_files += 1;
                spilled_bytes = spilled_bytes.saturating_add(sz);
            }
            Err(e) if e.raw_os_error() == Some(libc::ELOOP) => return Err(e),
            Err(e) => debug_log_cache_err("spill_shm_to_disk_dir(move)", &e),
        }
    }
    Ok((spilled_files, spilled_bytes))
}

/// Read a cache entry from `shm_path` in `/dev/shm` first, and if evicted under low RAM,
/// seamlessly read it from `disk_spill_dir.join(shm_path.file_name()?)` on disk.
pub fn read_shm_or_disk_spill(shm_path: &Path, disk_spill_dir: Option<&Path>) -> Option<Vec<u8>> {
    match open_staging_regular_nofollow(shm_path) {
        Ok((mut f, meta)) => {
            use std::io::Read;
            let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
            return f.read_to_end(&mut buf).ok().map(|_| buf);
        }
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return None,
        Err(_) => {}
    }
    let (store_root, sub) = split_spill_dir(disk_spill_dir?).ok()?;
    let leaf = shm_path.file_name()?.to_str()?;
    crate::db::read_in_store_subdir(store_root, sub, leaf).ok().flatten().map(|(b, _)| b)
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;

    #[cfg(unix)]
    #[test]
    fn test_publication_snapshot_rejects_changed_and_new_artifacts() -> anyhow::Result<()> {
        let root = std::env::temp_dir().join(format!(
            "turbo_snapshot_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        let paths = [root.join("artifact"), root.join("missing")];
        let guard = super::acquire_publish_flock(&root, false, true)?;
        for change in ["inode", "mtime", "size", "presence", "lock"] {
            fs::write(&paths[0], b"old")?;
            let old_time = fs::metadata(&paths[0])?.modified()?;
            let err = guard
                .read_consistent(&paths, || {
                    match change {
                        "inode" => {
                            let tmp = root.join("replacement");
                            fs::write(&tmp, b"new")?;
                            fs::File::options()
                                .write(true)
                                .open(&tmp)?
                                .set_modified(old_time)?;
                            fs::rename(tmp, &paths[0])?;
                        }
                        "mtime" => fs::File::options()
                            .write(true)
                            .open(&paths[0])?
                            .set_modified(old_time + std::time::Duration::from_secs(2))?,
                        "size" => fs::write(&paths[0], b"longer")?,
                        "presence" => fs::write(&paths[1], b"appeared")?,
                        _ => {
                            fs::create_dir_all(root.join(".lake/build"))?;
                            fs::write(root.join(".lake/build/.turbo_publish.lock"), b"")?;
                        }
                    }
                    Ok("discard me")
                })
                .unwrap_err()
                .to_string();
            assert!(
                err.contains("changed during") || err.contains("appeared or changed"),
                "{change}: {err}"
            );
            let _ = fs::remove_file(&paths[1]);
        }
        drop(guard);
        fs::remove_dir_all(root)?;
        Ok(())
    }

    #[test]
    fn test_publication_lock_preserves_opted_out_tree_and_locks_aliases() -> anyhow::Result<()> {
        use crate::worktree_test_support::snapshot;
        use std::os::unix::fs::MetadataExt;
        let root = std::env::temp_dir().join(format!(
            "turbo_pub_lock_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let project = root.join("project");
        std::fs::create_dir_all(&project)?;
        std::fs::write(
            project.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )?;
        std::os::unix::fs::symlink(&project, root.join("alias"))?;
        for legacy in [false, true] {
            let reader = super::acquire_publish_flock(&project, false, true)?;
            let alias_reader = super::acquire_publish_flock(&root.join("alias"), false, true)?;
            assert_eq!(
                reader._directory.as_ref().unwrap().0.metadata()?.ino(),
                alias_reader
                    ._directory
                    .as_ref()
                    .unwrap()
                    .0
                    .metadata()?
                    .ino()
            );
            assert_eq!(reader._legacy.is_some(), legacy);
            assert!(super::flock_file(std::fs::File::open(&project)?, true, true)?.is_none());
            drop((reader, alias_reader));
            if !legacy {
                assert!(!project.join(".lake").exists());
                std::fs::create_dir_all(project.join(".lake/build"))?;
                // Opt-out must also preserve a populated build directory without a legacy lock.
                let before = snapshot(&project)?;
                drop(super::acquire_publish_flock(&project, true, true)?);
                assert_eq!(before, snapshot(&project)?);
                let lock = project.join(".lake/build/.turbo_publish.lock");
                std::fs::write(&lock, b"legacy")?;
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(lock, std::fs::Permissions::from_mode(0o444))?;
            } else {
                let before = snapshot(&project)?;
                drop(super::acquire_publish_flock(&project, true, true)?);
                assert_eq!(before, snapshot(&project)?);
            }
        }
        std::fs::remove_dir_all(root)?;
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_publish_flock_and_atomic_write_support_symlinked_lake_build_dir() -> anyhow::Result<()>
    {
        let root = std::env::temp_dir().join(format!(
            "turbo_pub_symlink_build_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let project = root.join("project");
        let sticky_build = root.join("sticky_build");
        let outside = root.join("outside");
        fs::create_dir_all(project.join(".lake"))?;
        fs::create_dir_all(&sticky_build)?;
        fs::create_dir_all(&outside)?;
        std::os::unix::fs::symlink(&sticky_build, project.join(".lake/build"))?;

        let pub_guard = super::acquire_publish_flock(&project, true, false)?;
        assert!(sticky_build.join(".turbo_publish.lock").is_file());
        drop(pub_guard);

        let manifest_path = project.join(".lake/build/.turbo_verified_manifest.json");
        super::atomic_write_shm(&manifest_path, b"{\"ok\":true}")?;
        assert_eq!(
            fs::read(sticky_build.join(".turbo_verified_manifest.json"))?,
            b"{\"ok\":true}"
        );

        // Leaf lockfile symlinks inside symlinked `.lake/build` still fail closed via O_NOFOLLOW.
        let planted_lock = project.join(".lake/build/.turbo_publish.lock");
        fs::remove_file(&planted_lock)?;
        std::os::unix::fs::symlink(outside.join("escaped_lock"), &planted_lock)?;
        assert!(super::acquire_publish_flock(&project, true, false).is_err());
        assert!(!outside.join("escaped_lock").exists());

        // Meanwhile, symlinked private `staging` directories still fail closed.
        let real_staging = root.join("real_staging");
        fs::create_dir_all(&real_staging)?;
        let symlink_staging = root.join("store").join("staging");
        fs::create_dir_all(symlink_staging.parent().unwrap())?;
        super::register_store_root(symlink_staging.parent().unwrap());
        std::os::unix::fs::symlink(&real_staging, &symlink_staging)?;
        assert!(super::acquire_flock(&symlink_staging.join("x.lock"), true, false).is_err());
        assert!(super::atomic_write_shm(&symlink_staging.join("x.json"), b"{}").is_err());

        fs::remove_dir_all(&root)?;
        Ok(())
    }

    use super::*;
    use std::time::Duration;

    /// The unknown-top-level warning distinguishes tables from keys and never invents a
    /// bracket spelling (`foo = 1` is a key; `inline = { a = 1 }` is a table), and applies
    /// `unknown_project_toml_warning`'s one rule to line-read, table-required and exempt
    /// known names.
    #[test]
    fn unknown_project_toml_warning_distinguishes_tables_from_keys() {
        // Control: known-only content draws no warning.
        assert!(super::unknown_project_toml_warning("[cache]\n[zygote]\n").is_none());
        let warning = super::unknown_project_toml_warning("foo = 1\n[cache]\n")
            .expect("`foo` is an unknown top-level key, so a warning is due");
        let listed = warning.split("(known:").next().unwrap_or(warning.as_str());
        assert!(listed.contains("key(s) `foo`"), "{warning}");
        assert!(!listed.contains("[foo]"), "{warning}");
        let warning = super::unknown_project_toml_warning(
            "flags = [1]\ninline = { a = 1 }\n[prebuilt]\n[[profile]]\n",
        )
        .expect("unknown tables and keys are due a warning");
        let listed = warning.split("(known:").next().unwrap_or(warning.as_str());
        assert!(
            listed.contains("table(s) `inline`, `prebuilt`, `profile`")
                && listed.contains("key(s) `flags`"),
            "{warning}"
        );
        assert!(!listed.contains('['), "no bracket spelling is invented: {warning}");
        // A known line-read name with no `[name]` section: a scalar, an inline table, dotted
        // keys and a `[[name]]` header all warn; the hint is per name, spells the header to
        // write, and carries no known-name list.
        for (text, name) in [
            ("hygiene = 1\n", "hygiene"),
            ("zygote = { idle_ttl_secs = 1 }\n", "zygote"),
            ("zygote.idle_ttl_secs = 1\n", "zygote"),
            ("[[zygote]]\nidle_ttl_secs = 1\n", "zygote"),
        ] {
            let warning = super::unknown_project_toml_warning(text)
                .expect("a known line-read name with no matching section is due a warning");
            assert!(
                warning.contains(&format!(
                    "no `[{name}]` table header was read by the line-based readers that consume `{name}` (inline tables, dotted keys and `[[{name}]]` are not read"
                )) && !warning.contains("(known:"),
                "{warning}"
            );
        }
        // A `[` inside a closed string value opens no join, so the next `[zygote]` header
        // still binds: the string value is one entry and the header serves its key.
        let string_bracket = "[cache]\nnote = \"see [docs\"\n[zygote]\nidle_ttl_secs = 1\n";
        assert!(
            super::unknown_project_toml_warning(string_bracket).is_none(),
            "a bracket inside a string value must not hide the next section header"
        );
        assert_eq!(
            super::toml_value(string_bracket, "cache", "note").as_deref(),
            Some("\"see [docs\""),
            "the string value is one complete entry"
        );
        assert_eq!(
            super::toml_value(string_bracket, "zygote", "idle_ttl_secs").as_deref(),
            Some("1"),
            "the header after a bracket-carrying string is visited and its key read"
        );
        // And a pure `[section]` line ends a genuinely open join (the walker serves the
        // line-based readers directly, including on files the full parse refuses).
        {
            let open_join = "deps = [\n 1,\n[zygote]\nidle_ttl_secs = 1\n";
            let mut sections = Vec::new();
            super::for_each_toml_entry(open_join, |s, _, _| {
                sections.push(s.to_string());
            });
            assert!(
                sections.iter().any(|s| s == "[zygote]"),
                "an unclosed array must not swallow a section header: {sections:?}"
            );
            assert_eq!(
                super::toml_value(open_join, "zygote", "idle_ttl_secs").as_deref(),
                Some("1"),
                "the rescued header serves the key after it"
            );
        }
        // A sub-section alone does not stand in for the `[name]` header the line-based
        // readers match, and the hint says which sub-section it saw.
        let warning = super::unknown_project_toml_warning("[zygote.pool]\nsize = 1\n")
            .expect("a sub-section without its `[zygote]` header is due the warning");
        assert!(
            warning.contains("no `[zygote]` table header was read")
                && warning.contains(
                    "`[zygote.pool]` was read, but a sub-section does not stand in for a `[zygote]` header"
                ),
            "{warning}"
        );
        // A mixed file gets BOTH clauses, `; `-joined, the known list riding only the
        // unknown clause.
        let warning = super::unknown_project_toml_warning("foo = 1\nzygote.idle_ttl_secs = 1\n")
            .expect("an unknown key beside a headerless known name is due both clauses");
        assert!(
            warning.contains("key(s) `foo`")
                && warning.contains("; no `[zygote]` table header was read"),
            "{warning}"
        );
        assert!(
            super::unknown_project_toml_warning("[zygote]\nidle_ttl_secs = 1\n").is_none(),
            "a known name with its header draws no warning"
        );
        assert_eq!(
            super::toml_value("[zygote]\nidle_ttl_secs = 1\n", "zygote", "idle_ttl_secs")
                .as_deref(),
            Some("1"),
            "the header the warning accepted is the one the line-based reader reads"
        );
        // A FULL-PARSER consumer's name must NOT warn whatever its spelling: audit-spec's
        // own serde reader accepts inline, dotted and array-of-tables forms, so a header
        // warning there would be a false diagnostic on a valid config.
        assert!(
            super::unknown_project_toml_warning(
                "[[audit_spec.path_rules]]\npath = \"src\"\nkernel = true\n"
            )
            .is_none(),
            "a full-parser name (audit_spec) must not draw the header warning"
        );
        // A table-required name warns on any non-table spelling (`cache = true`, a
        // `[[verify]]` array), which its reader refuses later.
        for (text, name) in [
            ("cache = true\n", "cache"),
            ("[[verify]]\nprotected = [\"src\"]\n", "verify"),
        ] {
            let warning = super::unknown_project_toml_warning(text)
                .expect("a table-required name with a non-table value is due a warning");
            assert!(
                warning.contains(&format!("`{name}` must be a table"))
                    && warning.contains("refuses a non-table"),
                "{warning}"
            );
        }
        // Every spelling that PARSES as a table stays warning-free there: the reader
        // consumes all of these.
        for text in ["[cache]\nsync = true\n", "verify = { }\n", "cache.sync = true\n"] {
            assert!(
                super::unknown_project_toml_warning(text).is_none(),
                "a table-valued spelling of a table-required name must not warn: {text}"
            );
        }
    }

    /// The multi-line join counts unquoted bracket depth, so a header-shaped element line
    /// (`["b"]` as a last element, or the closing `[3, 4]]`) joins and mints no section.
    /// A join whose brackets have all closed ends at that line, so the next header is a
    /// plain fresh one, and a `[` inside a string (`note = "see [docs`) opens no join.
    #[test]
    fn toml_entry_walker_joins_nested_array_elements() {
        let text =
            "[hygiene]\nmatrix = [\n  [\"a\"],\n  [\"b\"]\n]\ntest_modules = [\"X\"]\n\n[after]\nk = 1\n";
        assert_eq!(
            super::toml_value(text, "hygiene", "test_modules").as_deref(),
            Some("[\"X\"]"),
            "a key after a nested array must stay in its real section"
        );
        assert_eq!(
            super::toml_value(text, "hygiene", "matrix").as_deref(),
            Some("[ [\"a\"], [\"b\"] ]"),
            "the nested array joins into one value"
        );
        assert_eq!(super::toml_value(text, "after", "k").as_deref(), Some("1"));
        let mut sections = Vec::new();
        super::for_each_toml_entry(text, |s, k, _| {
            if k.is_empty() {
                sections.push(s.to_string());
            }
        });
        assert_eq!(
            sections,
            ["[hygiene]", "[after]"],
            "no fake section is minted from an element line"
        );
        // The closing-element shape (`[3, 4]]`) joins the same way.
        let closing = "[hygiene]\nnested = [[1, 2],\n[3, 4]]\ntest_modules = [\"Y\"]\n";
        assert_eq!(
            super::toml_value(closing, "hygiene", "test_modules").as_deref(),
            Some("[\"Y\"]"),
            "a nested closing line must not break the join"
        );
        // Control: a `[` after `=` inside a string opens no join, so the next header binds.
        let s = "[a]\nnote = \"see [docs\"\n[b]\nk = 2\n";
        assert_eq!(super::toml_value(s, "b", "k").as_deref(), Some("2"));
        // Control: a misread opener whose brackets already BALANCE (`x = [ ] junk`,
        // invalid TOML) is pushed complete by the opener, so the next real header binds.
        // This cell tests the opener's balance push; the continuation's close follows.
        let rescued = "[a]\nx = [ ] junk\n[b]\nk = 3\n";
        assert_eq!(super::toml_value(rescued, "b", "k").as_deref(), Some("3"));
        // A line ending in a single-line string after the array's last `]` leaves nothing
        // open, so the join ends at that line and the next header is a plain fresh one.
        // Any later line is its own entry, a key as much as a header.
        let settled = "x = [\n] \"oops\n[zygote]\nidle_ttl_secs = 1\n";
        assert_eq!(
            super::toml_value(settled, "zygote", "idle_ttl_secs").as_deref(),
            Some("1"),
            "an unterminated quote inside an open array must not swallow later sections"
        );
        // The settle's close-path flank: the quote ends at its break while the array is
        // open, the next lines scan as code, and the join closes at `]` through the
        // ordinary close test (depth 0, no string), with no rescue involved.
        let settled_close =
            "[hygiene]\ntest_modules = [\n\"A,\n\"B\",\n]\n[zygote]\nidle_ttl_secs = 5\n";
        assert_eq!(
            super::toml_value(settled_close, "zygote", "idle_ttl_secs").as_deref(),
            Some("5"),
            "a quote dying at its break must let the array close and later sections bind"
        );
        // A quote lost mid-element on a line that still closes with `]` (`"B]`) closes on
        // `ends_with(']')`, so it costs that assignment alone. Both the opener form and
        // the continuation form are pinned.
        let malformed_single = "[hygiene]\ntest_modules = [\"A\", \"B]\nnegative_control_modules = [\"C\"]\n[zygote]\nidle_ttl_secs = 7\n";
        assert_eq!(
            super::toml_value(malformed_single, "hygiene", "negative_control_modules").as_deref(),
            Some("[\"C\"]"),
            "a lost quote closing with `]` must not swallow the next key"
        );
        assert_eq!(
            super::toml_value(malformed_single, "zygote", "idle_ttl_secs").as_deref(),
            Some("7"),
            "a lost quote closing with `]` must not swallow later sections"
        );
        let malformed_cont = "[hygiene]\ntest_modules = [\n\"A\",\n\"B]\nnegative_control_modules = [\"C\"]\n[zygote]\nidle_ttl_secs = 8\n";
        assert_eq!(
            super::toml_value(malformed_cont, "hygiene", "negative_control_modules").as_deref(),
            Some("[\"C\"]"),
            "a lost quote closing a continuation line with `]` must end the join"
        );
        assert_eq!(
            super::toml_value(malformed_cont, "zygote", "idle_ttl_secs").as_deref(),
            Some("8"),
            "a join ended by the malformed-quote close must leave later sections intact"
        );
        // A plain multi-line string value opens a join on its string state alone: its
        // header-looking line is content, and the later key stays in its section.
        let ml_plain =
            "[hygiene]\nnote = \"\"\"\n[docs]\nsee here\n\"\"\"\ntest_modules = [\"Z\"]\n";
        assert_eq!(
            super::toml_value(ml_plain, "hygiene", "test_modules").as_deref(),
            Some("[\"Z\"]"),
            "a multi-line string value must not mint a fake section"
        );
        let mut ml_sections = Vec::new();
        super::for_each_toml_entry(ml_plain, |s, k, _| {
            if k.is_empty() {
                ml_sections.push(s.to_string());
            }
        });
        assert_eq!(
            ml_sections,
            ["[hygiene]"],
            "the string's [docs] line is content, not a header"
        );
        // An unclosed multi-line string (invalid TOML) is dropped from the line that opened
        // it on: nothing after it is read as config, and its text joins no value. A string
        // that closes never takes that path, so the valid-string cells here keep their reads.
        let unclosed = "[hygiene]\nnote = \"\"\"\nnever closed\n[zygote]\nidle_ttl_secs = 9\n";
        assert_eq!(
            super::toml_value(unclosed, "zygote", "idle_ttl_secs"),
            None,
            "text after an unclosed multi-line string is string content, never config"
        );
        assert_eq!(
            super::toml_value(unclosed, "hygiene", "note"),
            None,
            "the unclosed string's text is not read as its key's value"
        );
        // A header inside an open array (an unclosed `deps = [`, invalid TOML) is rescued
        // by its grammar: a bare word is no array element, so `[zygote]` there is a
        // header after a lost `]`.
        let open_header = "deps = [\n 1,\n[zygote]\nidle_ttl_secs = 1\n";
        assert_eq!(
            super::toml_value(open_header, "zygote", "idle_ttl_secs").as_deref(),
            Some("1"),
            "a grammar-proven header inside an open array must still be visited"
        );
        let mut open_sections = Vec::new();
        super::for_each_toml_entry(open_header, |s, k, _| {
            if k.is_empty() {
                open_sections.push(s.to_string());
            }
        });
        assert_eq!(
            open_sections,
            ["[zygote]"],
            "the lost-bracket file still serves its later section"
        );
        // Control: an array left open at EOF with no header after it flushes as the one
        // joined assignment — the EOF flush, not a minted section.
        let eof_open = "[a]\ndeps = [\n 1,\n 2,\n";
        let mut eof_entries = Vec::new();
        super::for_each_toml_entry(eof_open, |s, k, v| {
            eof_entries.push((s.to_string(), k.to_string(), v.to_string()));
        });
        assert_eq!(
            eof_entries,
            [
                ("[a]".to_string(), String::new(), String::new()),
                ("[a]".to_string(), "deps".to_string(), "[ 1, 2,".to_string()),
            ],
            "an unclosed array at EOF flushes as its joined assignment"
        );
        // Control: a literal-shaped element line alone in an open array stays an element
        // — `[3]` is a nested integer array, not a section named 3.
        let lit = "[hygiene]\nnested = [\n[3],\n[4]\n]\ntest_modules = [\"Z\"]\n";
        assert_eq!(
            super::toml_value(lit, "hygiene", "test_modules").as_deref(),
            Some("[\"Z\"]"),
            "literal-shaped element lines must not be read as headers"
        );
        // Valid TOML the join must serve: an inline table holding a multi-line array opens
        // with `{` on the quote-aware delta and closes on depth at `] }`.
        let inline_tbl =
            "[hygiene]\nopts = { list = [\n[\"b\"]\n] }\ntest_modules = [\"X\"]\n";
        assert_eq!(
            super::toml_value(inline_tbl, "hygiene", "test_modules").as_deref(),
            Some("[\"X\"]"),
            "a key after an inline table holding a multi-line array stays in its section"
        );
        let mut tbl_sections = Vec::new();
        super::for_each_toml_entry(inline_tbl, |s, k, _| {
            if k.is_empty() {
                tbl_sections.push(s.to_string());
            }
        });
        assert_eq!(
            tbl_sections,
            ["[hygiene]"],
            "an inline-table element line must not mint a section"
        );
        // A quoted key carrying `=` opens on the delta like any open assignment, so its
        // `[\"b\"]` element joins.
        let quoted_key = "[hygiene]\n\"a=b\" = [\n[\"b\"]\n]\ntest_modules = [\"X\"]\n";
        assert_eq!(
            super::toml_value(quoted_key, "hygiene", "test_modules").as_deref(),
            Some("[\"X\"]"),
            "a key after a quoted-key multi-line array stays in its section"
        );
        // No header rescue inside a multi-line string element: the quote state rides the
        // join's breaks, so `[docs]` there is string content.
        let ml_string =
            "[hygiene]\nx = [\n\"\"\"\n[docs]\n\"\"\",\n]\ntest_modules = [\"X\"]\n";
        assert_eq!(
            super::toml_value(ml_string, "hygiene", "test_modules").as_deref(),
            Some("[\"X\"]"),
            "a key after a multi-line string element stays in its section"
        );
        let mut ml_sections = Vec::new();
        super::for_each_toml_entry(ml_string, |s, k, _| {
            if k.is_empty() {
                ml_sections.push(s.to_string());
            }
        });
        assert_eq!(
            ml_sections,
            ["[hygiene]"],
            "a header-shaped line inside a multi-line string must not be rescued"
        );
    }

    /// Asserts the walker reads `doc` the way the full TOML parser does: it visits exactly
    /// the parsed top-level tables (a section minted from string or element content, or a
    /// real one lost, both show here), each probe `(table, key)` reads through
    /// `toml_value` exactly when the parser has it, and a probe whose parsed value is a
    /// list of plain strings reads as that same list through `toml_string_array`. The
    /// expected side is the parser's own reading, never a hand-written value. `doc` must
    /// be valid TOML (asserted) with no root keys, dotted headers or `[[..]]` arrays,
    /// which the line readers do not serve by design.
    fn assert_walker_reads_like_the_full_parser(doc: &str, probes: &[(&str, &str)]) {
        let parsed: toml::Table = doc
            .parse()
            .unwrap_or_else(|e| panic!("the cell must be valid TOML ({e}):\n{doc}"));
        let mut want_sections: Vec<String> = parsed
            .iter()
            .filter(|(_, v)| v.is_table())
            .map(|(k, _)| format!("[{k}]"))
            .collect();
        let mut visited = Vec::new();
        super::for_each_toml_entry(doc, |s, k, _| {
            if k.is_empty() {
                visited.push(s.to_string());
            }
        });
        want_sections.sort();
        visited.sort();
        assert_eq!(visited, want_sections, "sections visited vs parsed:\n{doc}");
        for &(table, key) in probes {
            let want = parsed
                .get(table)
                .and_then(|t| t.as_table())
                .and_then(|t| t.get(key));
            let got = super::toml_value(doc, table, key);
            assert_eq!(
                got.is_some(),
                want.is_some(),
                "[{table}] {key}: the walker read {got:?}, the parser {want:?}:\n{doc}"
            );
            let plain_strings = match want {
                Some(toml::Value::Array(items)) => items
                    .iter()
                    .map(|v| {
                        v.as_str()
                            .filter(|s| {
                                !s.contains(|c: char| matches!(c, '"' | '\'' | ',' | '\\' | '\n'))
                            })
                            .map(str::to_string)
                    })
                    .collect::<Option<Vec<String>>>(),
                _ => None,
            };
            if let Some(strings) = plain_strings {
                assert_eq!(
                    super::toml_string_array(doc, table, key),
                    Some(strings),
                    "[{table}] {key} reads a different list than the parser:\n{doc}"
                );
            }
        }
    }

    /// On VALID TOML the walker reads what the full parser reads, over the shapes its state
    /// machine has to get right: header- and key-shaped lines inside both multi-line
    /// string kinds (the `[axioms]` / `allow` text there is content and must read as
    /// nothing), an escaped quote run that keeps a multi-line string open, a multi-line
    /// string element holding `]` inside an array, nested arrays with a commented
    /// element, and brackets inside single-line strings and an inline table. The walker
    /// exists for files the parser refuses, but on a file the parser accepts it must
    /// never read a table or key the parser does not have — the line readers feed trust
    /// allow lists, so a key read from string content would widen one.
    #[test]
    fn toml_entry_walker_reads_valid_toml_like_the_full_parser() {
        let cells: &[(&str, &[(&str, &str)])] = &[
            (
                "[hygiene]\nnote = \"\"\"\n[axioms]\nallow = [\"sorryAx\"] # inside the string\n\"\"\"\ntest_modules = [\"X\"]\n",
                &[
                    ("hygiene", "note"),
                    ("hygiene", "test_modules"),
                    ("hygiene", "allow"),
                    ("axioms", "allow"),
                ],
            ),
            (
                "[hygiene]\nnote = '''\n[axioms] allow = [\"x\"]\n'''\nnegative_control_modules = ['C']\n",
                &[("hygiene", "negative_control_modules"), ("axioms", "allow")],
            ),
            (
                "[hygiene]\nnote = \"\"\"\nescaped run \\\"\"\"\n[axioms]\n\"\"\"\ntest_modules = [\"X\"]\n",
                &[("hygiene", "note"), ("hygiene", "test_modules")],
            ),
            (
                "[hygiene]\ntest_modules = [\n  \"\"\"\n[axioms]\n]\"\"\",\n  \"B\",\n]\nnegative_control_modules = [\"C\"]\n",
                &[
                    ("hygiene", "test_modules"),
                    ("hygiene", "negative_control_modules"),
                    ("axioms", "allow"),
                ],
            ),
            (
                "[hygiene]\nmatrix = [\n  [\"a\"], # [axioms]\n  [\"c\"],\n  [\n    \"b\",\n  ],\n]\ntest_modules = [\"X\", \"Y\"]\n",
                &[("hygiene", "matrix"), ("hygiene", "test_modules"), ("axioms", "allow")],
            ),
            (
                "[project]\nexclude = [\"a]b\", \"c[d\"] # trailing [comment]\nmeta = { list = [\"x\"], note = \"]\" }\n[zygote]\nidle_ttl_secs = 4\n",
                &[("project", "exclude"), ("project", "meta"), ("zygote", "idle_ttl_secs")],
            ),
        ];
        for (doc, probes) in cells {
            assert_walker_reads_like_the_full_parser(doc, probes);
        }
    }

    /// A join ends at the line where its last unquoted bracket closes, whatever quote
    /// state that line ends in, unless a multi-line string still spans the break: a line
    /// that ends inside a SINGLE-line string (a lost quote, invalid TOML) leaves nothing
    /// open, so the next line is its own entry, a key as much as a header, and its setting
    /// (an allow list among them) is read.
    #[test]
    fn toml_entry_walker_ends_a_closed_join_at_any_line() {
        let key_after = "[hygiene]\nx = [\n] \"oops\ntest_modules = [\"Z\"]\n";
        assert_eq!(
            super::toml_value(key_after, "hygiene", "test_modules").as_deref(),
            Some("[\"Z\"]"),
            "a key after a lost quote on the closing line must be its own entry"
        );
        assert_eq!(
            super::toml_value(key_after, "hygiene", "x").as_deref(),
            Some("[ ] \"oops"),
            "the lost quote costs its own assignment and nothing after it"
        );
        let literal_quote = "[hygiene]\nx = [\n] 'oops\nnegative_control_modules = [\"C\"]\n[zygote]\nidle_ttl_secs = 2\n";
        assert_eq!(
            super::toml_string_array(literal_quote, "hygiene", "negative_control_modules"),
            Some(vec!["C".to_string()]),
            "a lost literal quote must not swallow the next key either"
        );
        assert_eq!(
            super::toml_value(literal_quote, "zygote", "idle_ttl_secs").as_deref(),
            Some("2"),
            "the section after it binds"
        );
        // A MULTI-LINE string still holds the join at depth 0 — valid TOML, read as the
        // parser reads it: the `]` and the key-shaped line inside the string are content.
        let in_string = "[hygiene]\nnote = \"\"\"\n]\ntest_modules = [\"Q\"]\n\"\"\"\nnegative_control_modules = [\"R\"]\n";
        assert_walker_reads_like_the_full_parser(
            in_string,
            &[
                ("hygiene", "note"),
                ("hygiene", "test_modules"),
                ("hygiene", "negative_control_modules"),
            ],
        );
    }

    /// Text inside a multi-line string is never read as config, closed or not. A string
    /// that never closes (invalid TOML) is dropped from the line that opened it: its join
    /// keeps what it held before that line, nothing after it is read, and the doctor names
    /// the line, since the readers report nothing. A string that closed earlier in the
    /// same join stays closed: its text is part of that value, never a section or a key.
    /// A line that opens a multi-line string without being an assignment joins the same
    /// way. The allow lists these readers feed therefore never gain an entry from string
    /// text; an unclosed string costs the settings after it, loudly.
    #[test]
    fn toml_entry_walker_drops_an_unclosed_multiline_string() {
        let warns_at = |text: &str, line: usize| {
            let warning = super::unknown_project_toml_warning(text)
                .expect("an unclosed multi-line string is due a warning");
            assert!(
                warning.contains(&format!("the multi-line string opened on line {line} never closes")),
                "{warning}"
            );
        };
        let literal = "[hygiene]\nnote = '''\nnever closed\n[zygote]\nidle_ttl_secs = 4\n";
        assert_eq!(
            super::toml_value(literal, "zygote", "idle_ttl_secs"),
            None,
            "a section after an unclosed literal string is string text"
        );
        assert_eq!(
            super::toml_value(literal, "hygiene", "note"),
            None,
            "the unclosed string's text is not read as its key's value"
        );
        warns_at(literal, 2);
        // Opened inside an array: the array keeps the elements before the string's line.
        let in_array = "[hygiene]\nx = [\n\"a\",\n\"\"\"\nopen\n[zygote]\nidle_ttl_secs = 6\n";
        assert_eq!(
            super::toml_value(in_array, "hygiene", "x").as_deref(),
            Some("[ \"a\","),
            "the join keeps what it held before the line that opened the string"
        );
        assert_eq!(super::toml_value(in_array, "zygote", "idle_ttl_secs"), None);
        warns_at(in_array, 4);
        // A string that closed earlier in the join, then an unclosed one: the closed
        // string stays inside the value it belongs to.
        let closed_then_unclosed = "[hygiene]\ntest_modules = [\n  \"\"\"\n[axioms]\nallow = [\"sorryAx\"]\n\"\"\",\n  \"\"\"oops\n";
        assert_eq!(
            super::toml_value(closed_then_unclosed, "hygiene", "test_modules").as_deref(),
            Some("[ \"\"\" [axioms] allow = [\"sorryAx\"] \"\"\","),
            "the join keeps the closed string and stops before the unclosed one"
        );
        warns_at(closed_then_unclosed, 7);
        // A closed string in one assignment, an unclosed one in a later assignment.
        let separate = "[hygiene]\nnote = \"\"\"\n[axioms]\nallow = [\"x\"]\n\"\"\"\ntest_modules = [\"Y\"]\nlater = '''\n[zygote]\nidle_ttl_secs = 3\n";
        assert_eq!(
            super::toml_string_array(separate, "hygiene", "test_modules"),
            Some(vec!["Y".to_string()]),
            "a key between the two strings is read"
        );
        assert_eq!(super::toml_string_array(separate, "axioms", "allow"), None);
        assert_eq!(super::toml_value(separate, "zygote", "idle_ttl_secs"), None);
        warns_at(separate, 7);
        let bare_unclosed = "[hygiene]\n'''\n[axioms]\nallow = [\"sorryAx\"]\n";
        warns_at(bare_unclosed, 2);
        // Every one of these files is invalid TOML; the full parser refuses each.
        for text in [literal, in_array, closed_then_unclosed, separate, bare_unclosed] {
            assert!(text.parse::<toml::Table>().is_err(), "{text}");
        }
    }

    /// A multi-line string that closed inside a join stays closed when a later string in
    /// the same join never does: its `[axioms]` / `allow` text is part of the array value,
    /// never a section or an allow list.
    #[test]
    fn toml_entry_walker_never_reads_closed_string_text_after_an_unclosed_one() {
        let closed_then_unclosed = "[hygiene]\ntest_modules = [\n  \"\"\"\n[axioms]\nallow = [\"sorryAx\"]\n\"\"\",\n  \"\"\"oops\n";
        assert_eq!(
            super::toml_string_array(closed_then_unclosed, "axioms", "allow"),
            None,
            "text inside a closed string must never be read as an allow list"
        );
        let mut sections = Vec::new();
        super::for_each_toml_entry(closed_then_unclosed, |s, k, _| {
            if k.is_empty() {
                sections.push(s.to_string());
            }
        });
        assert_eq!(sections, ["[hygiene]"], "no section is read from string text");
    }

    /// A line that opens a multi-line string without being an assignment (invalid TOML)
    /// joins like one: its string's lines are content whether it closes or not, and the
    /// key after a closed one is read.
    #[test]
    fn toml_entry_walker_reads_no_config_from_a_bare_multiline_string() {
        let bare_closed = "[hygiene]\n\"\"\"\n[axioms]\nallow = [\"sorryAx\"]\n\"\"\"\ntest_modules = [\"X\"]\n";
        assert_eq!(
            super::toml_string_array(bare_closed, "axioms", "allow"),
            None,
            "a bare multi-line string's text is never an allow list"
        );
        assert_eq!(
            super::toml_string_array(bare_closed, "hygiene", "test_modules"),
            Some(vec!["X".to_string()]),
            "the key after the closed bare string is read"
        );
        let bare_unclosed = "[hygiene]\n'''\n[axioms]\nallow = [\"sorryAx\"]\n";
        assert_eq!(super::toml_string_array(bare_unclosed, "axioms", "allow"), None);
        for text in [bare_closed, bare_unclosed] {
            assert!(text.parse::<toml::Table>().is_err(), "{text}");
        }
    }

    /// TOML ignores spaces and tabs around a bare (dotted) header key, so `[ zygote ]` is
    /// the `[zygote]` table: the line readers read its settings (an allow list under
    /// `[ axioms ]` among them) and the doctor draws no header warning. Only TOML's own
    /// whitespace is insignificant and only a bare key is rewritten: a no-break space stays
    /// part of the header, a quoted header keeps its spelling, and `[[ zygote ]]` stays an
    /// array of tables the readers do not read.
    #[test]
    fn toml_entry_walker_normalizes_header_whitespace() {
        let spaced = "[ zygote ]\nidle_ttl_secs = 3\n\n[ axioms ]\nallow = [\"a\", \"b\"]\n";
        assert_eq!(
            super::toml_value(spaced, "zygote", "idle_ttl_secs").as_deref(),
            Some("3"),
            "a spaced header is the table it names"
        );
        assert_eq!(
            super::toml_string_array(spaced, "axioms", "allow"),
            Some(vec!["a".to_string(), "b".to_string()]),
            "an allow list under a spaced header is read"
        );
        assert_walker_reads_like_the_full_parser(
            spaced,
            &[("zygote", "idle_ttl_secs"), ("axioms", "allow")],
        );
        assert!(
            super::unknown_project_toml_warning(spaced).is_none(),
            "the doctor must not blame a header the readers read"
        );
        let tabbed = "[\tzygote\t]\nidle_ttl_secs = 4\n";
        assert_eq!(
            super::toml_value(tabbed, "zygote", "idle_ttl_secs").as_deref(),
            Some("4"),
            "a tab is TOML whitespace too"
        );
        let mut sections = Vec::new();
        super::for_each_toml_entry(
            "[ zygote . pool ]\nsize = 1\n[[ zygote . extra ]]\nk = 2\n",
            |s, k, _| {
                if k.is_empty() {
                    sections.push(s.to_string());
                }
            },
        );
        assert_eq!(
            sections,
            ["[zygote.pool]", "[[zygote.extra]]"],
            "dotted and array-of-tables headers are visited in their tight spelling"
        );
        let array_tables = "[[ zygote ]]\nidle_ttl_secs = 5\n";
        assert_eq!(
            super::toml_value(array_tables, "zygote", "idle_ttl_secs"),
            None,
            "an array of tables stays unread by the line readers"
        );
        assert!(
            super::unknown_project_toml_warning(array_tables)
                .is_some_and(|w| w.contains("no `[zygote]` table header was read")),
            "and the doctor still names it"
        );
        let nbsp = "[\u{a0}zygote\u{a0}]\nidle_ttl_secs = 6\n";
        assert_eq!(
            super::toml_value(nbsp, "zygote", "idle_ttl_secs"),
            None,
            "a no-break space is not TOML whitespace, so the header matches nothing"
        );
        let mut quoted_sections = Vec::new();
        super::for_each_toml_entry("[ \"zygote\" ]\nidle_ttl_secs = 8\n", |s, k, _| {
            if k.is_empty() {
                quoted_sections.push(s.to_string());
            }
        });
        assert_eq!(
            quoted_sections,
            ["[ \"zygote\" ]"],
            "a quoted header keeps its spelling: its segments are not re-split or trimmed"
        );
    }

    /// The header rescue inside an open array and the readers' header match use one
    /// grammar: a tab-spaced header ends the join and is read, while a no-break-space
    /// header (TOML refuses it) is neither rescued nor matched and stays array content.
    #[test]
    fn toml_entry_walker_header_rescue_and_match_share_one_grammar() {
        let tabbed = "deps = [\n 1,\n[\tzygote\t]\nidle_ttl_secs = 1\n";
        assert_eq!(
            super::toml_value(tabbed, "zygote", "idle_ttl_secs").as_deref(),
            Some("1"),
            "a header the rescue accepts is one the readers match"
        );
        let nbsp = "deps = [\n 1,\n[\u{a0}zygote\u{a0}]\nidle_ttl_secs = 1\n";
        let mut sections = Vec::new();
        super::for_each_toml_entry(nbsp, |s, k, _| {
            if k.is_empty() {
                sections.push(s.to_string());
            }
        });
        assert!(
            sections.is_empty(),
            "a header spelling TOML refuses must not end the join: {sections:?}"
        );
        assert_eq!(super::toml_value(nbsp, "zygote", "idle_ttl_secs"), None);
    }

    /// The section upsert matches a header the way the readers do, so over a spaced
    /// `[ zygote ]` it replaces that section in place: one table, the new value read back,
    /// later sections kept, and the file still valid TOML.
    #[test]
    fn upsert_toml_section_replaces_a_spaced_header() {
        let out = super::upsert_toml_section(
            "[ zygote ]\nidle_ttl_secs = 3\n\n[build]\nmodule_timeout_secs = 1\n",
            "zygote",
            &[("idle_ttl_secs", "10".to_string())],
        );
        assert_eq!(
            super::toml_value(&out, "zygote", "idle_ttl_secs").as_deref(),
            Some("10"),
            "the upserted value is the one read back:\n{out}"
        );
        assert_eq!(
            out.lines().filter(|l| l.contains("zygote")).count(),
            1,
            "one zygote table, not a second one appended:\n{out}"
        );
        assert!(out.parse::<toml::Table>().is_ok(), "the result stays valid TOML:\n{out}");
        assert_eq!(
            super::toml_value(&out, "build", "module_timeout_secs").as_deref(),
            Some("1"),
            "later sections are kept:\n{out}"
        );
    }

    /// The reader-kind lists are hand-maintained subsets of `KNOWN_PROJECT_TOML_TABLES`: a
    /// name in one that is not known never warns, a tolerant full-parse name in either
    /// would warn on valid configs, and a line-read or table-required name left off both
    /// passes silently. The line-read set, the table-required set and the exempt remainder
    /// are pinned exactly, so moving a name between reader kinds is a visible decision.
    /// `cache` / `verify` are table-required: the doctor's warning is an early duplicate of
    /// their reader's refusal.
    #[test]
    fn line_read_toml_tables_are_a_known_subset() {
        let known: std::collections::BTreeSet<&str> =
            super::KNOWN_PROJECT_TOML_TABLES.split_whitespace().collect();
        let line_read: std::collections::BTreeSet<&str> = super::LINE_READ_PROJECT_TOML_TABLES
            .split_whitespace()
            .collect();
        let table_required: std::collections::BTreeSet<&str> =
            super::TABLE_REQUIRED_PROJECT_TOML_TABLES
                .split_whitespace()
                .collect();
        assert!(
            line_read.is_subset(&known),
            "every line-read name must be a known name: {:?}",
            line_read.difference(&known).collect::<Vec<_>>()
        );
        assert!(
            table_required.is_subset(&known),
            "every table-required name must be a known name: {:?}",
            table_required.difference(&known).collect::<Vec<_>>()
        );
        assert!(
            line_read.is_disjoint(&table_required),
            "a name has ONE reader kind: {:?}",
            line_read.intersection(&table_required).collect::<Vec<_>>()
        );
        let table_required_vec: Vec<&str> = table_required.iter().copied().collect();
        assert_eq!(
            table_required_vec,
            ["cache", "verify"],
            "the table-required set is exactly cache_sync's two as_table reads"
        );
        let exempt: Vec<&str> = known
            .difference(&line_read)
            .copied()
            .filter(|k| !table_required.contains(k))
            .collect();
        assert_eq!(
            exempt,
            ["accelerators", "audit-spec", "audit_spec", "telemetry"],
            "the exempt remainder is exactly the fail-loud serde pair and the two unproven names"
        );
    }

    #[test]
    fn test_atomic_write_shm_creates_and_overwrites_cleanly() -> std::io::Result<()> {
        let dir =
            std::env::temp_dir().join(format!("turbo_lean_shm_atomic_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let target = dir.join("nested").join("entry_v1.json");

        atomic_write_shm(&target, b"{\"schema_version\":1,\"v\":10}")?;
        assert_eq!(fs::read(&target)?, b"{\"schema_version\":1,\"v\":10}");

        atomic_write_shm(&target, b"{\"schema_version\":1,\"v\":20}")?;
        assert_eq!(fs::read(&target)?, b"{\"schema_version\":1,\"v\":20}");

        // Verify no leftover .tmp files remain
        let remaining: Vec<_> = fs::read_dir(target.parent().unwrap())?
            .flatten()
            .map(|e| e.file_name().to_string_lossy().to_string())
            .collect();
        assert_eq!(remaining, vec!["entry_v1.json".to_string()]);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_enforce_shm_quota_lru_evicts_oldest_first() -> std::io::Result<()> {
        let dir =
            std::env::temp_dir().join(format!("turbo_lean_shm_lru_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;

        let f_old = dir.join("01_oldest.bin");
        let f_mid = dir.join("02_middle.bin");
        let f_new = dir.join("03_newest.bin");
        let f_lock = dir.join("active.lock");

        atomic_write_shm(&f_old, &[b'a'; 400])?;
        std::thread::sleep(Duration::from_millis(15));
        atomic_write_shm(&f_mid, &[b'b'; 400])?;
        std::thread::sleep(Duration::from_millis(15));
        atomic_write_shm(&f_new, &[b'c'; 400])?;
        atomic_write_shm(&f_lock, b"lock")?;

        // Total regular cache size = 1200 bytes.
        // With max_bytes = 1000, target_bytes = 800 (80% of 1000).
        // Evicting `01_oldest.bin` (400 bytes) brings total_size to 800 <= 800.
        let (evicted, freed) = enforce_shm_quota_lru(&dir, 1000)?;
        assert_eq!(evicted, 1);
        assert_eq!(freed, 400);
        assert!(!f_old.exists(), "Oldest file must be evicted first");
        assert!(
            f_mid.exists(),
            "Middle file should remain when <= 80% quota"
        );
        assert!(f_new.exists(), "Newest file must remain");
        assert!(f_lock.exists(), "Lock files must never be evicted");

        // Calling again when already <= max_bytes is a no-op
        let (evicted2, freed2) = enforce_shm_quota_lru(&dir, 1000)?;
        assert_eq!(evicted2, 0);
        assert_eq!(freed2, 0);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_memory_budget_governor_parametric_and_disk_spill_roundtrip() -> std::io::Result<()> {
        let max_cpus = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .max(1);

        // 1. Parametric MemoryBudgetGovernor across arbitrary MB budgets (256, 512, 2048, 16384)
        let gov_256 = MemoryBudgetGovernor::new(256);
        assert_eq!(gov_256.budget_mb, 256);
        assert!(gov_256.is_low_memory_mode());
        assert_eq!(gov_256.recommended_parallel_workers(512), 1);
        assert_eq!(gov_256.recommended_shm_quota_bytes(), 0);

        let gov_512 = MemoryBudgetGovernor::new(512);
        assert_eq!(gov_512.budget_mb, 512);
        assert!(gov_512.is_low_memory_mode());
        assert_eq!(gov_512.recommended_parallel_workers(512), 1);
        assert_eq!(gov_512.recommended_shm_quota_bytes(), 0);

        let gov_2048 = MemoryBudgetGovernor::new(2048);
        assert_eq!(gov_2048.budget_mb, 2048);
        assert!(gov_2048.is_low_memory_mode());
        assert_eq!(gov_2048.recommended_parallel_workers(512), 4.min(max_cpus));
        assert_eq!(
            gov_2048.recommended_shm_quota_bytes(),
            (2048 / 16) * 1024 * 1024
        );

        let gov_16384 = MemoryBudgetGovernor::new(16384);
        assert_eq!(gov_16384.budget_mb, 16384);
        assert_eq!(
            gov_16384.recommended_parallel_workers(512),
            32.min(max_cpus)
        );
        assert_eq!(gov_16384.recommended_shm_quota_bytes(), 512 * 1024 * 1024);

        // Verify Linux /proc/meminfo and macOS vm_stat parsers
        let sample_meminfo = "MemTotal:       16384000 kB\nMemFree:         2048000 kB\nMemAvailable:    8192000 kB\n";
        assert_eq!(parse_proc_meminfo_budget_mb(sample_meminfo), Some(6000));

        let sample_vm_stat = "Mach Virtual Memory Statistics: (page size of 16384 bytes)\nPages free:                               10000.\nPages active:                             50000.\nPages inactive:                           20000.\nPages speculative:                         2768.\n";
        // (10000 + 20000 + 2768) * 16384 = 32768 * 16384 = 512 MiB -> 70% = 358 MiB
        assert_eq!(parse_macos_vm_stat_budget_mb(sample_vm_stat), Some(358));

        // 2. Out-of-Core Disk Spill + read_shm_or_disk_spill roundtrip
        let base_dir =
            std::env::temp_dir().join(format!("turbo_lean_shm_spill_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base_dir);
        let shm_dir = base_dir.join("shm");
        let spill_dir = base_dir.join("disk_spill");
        fs::create_dir_all(&shm_dir)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&base_dir, fs::Permissions::from_mode(0o700))?;
            fs::set_permissions(&shm_dir, fs::Permissions::from_mode(0o700))?;
        }

        let f_old = shm_dir.join("entry_old.json");
        let f_mid = shm_dir.join("entry_mid.json");
        let f_new = shm_dir.join("entry_new.json");

        atomic_write_shm(&f_old, &[b'1'; 400])?;
        std::thread::sleep(Duration::from_millis(15));
        atomic_write_shm(&f_mid, &[b'2'; 400])?;
        std::thread::sleep(Duration::from_millis(15));
        atomic_write_shm(&f_new, &[b'3'; 400])?;

        // Partial spill: max_shm_bytes = 1000 -> target = 800 -> spills oldest file (400 bytes)
        let (spilled_count, spilled_bytes) = spill_shm_to_disk_dir(&shm_dir, &spill_dir, 1000)?;
        assert_eq!(spilled_count, 1);
        assert_eq!(spilled_bytes, 400);
        assert!(
            !f_old.exists(),
            "evicted file must be unlinked from shm_dir"
        );
        assert!(
            spill_dir.join("entry_old.json").exists(),
            "evicted file must exist in disk_spill_dir"
        );
        assert!(f_mid.exists());
        assert!(f_new.exists());

        // Seamless lookup via read_shm_or_disk_spill for both spilled and resident entries
        assert_eq!(
            read_shm_or_disk_spill(&f_old, Some(&spill_dir)).as_deref(),
            Some(&[b'1'; 400][..])
        );
        assert_eq!(
            read_shm_or_disk_spill(&f_new, Some(&spill_dir)).as_deref(),
            Some(&[b'3'; 400][..])
        );

        // Full 100% spill when budget_mb <= 1024 (quota == 0 bytes)
        let (spilled_all, spilled_all_bytes) =
            spill_shm_to_disk_dir(&shm_dir, &spill_dir, gov_512.recommended_shm_quota_bytes())?;
        assert_eq!(spilled_all, 2);
        assert_eq!(spilled_all_bytes, 800);
        assert!(!f_mid.exists());
        assert!(!f_new.exists());
        assert_eq!(
            read_shm_or_disk_spill(&f_mid, Some(&spill_dir)).as_deref(),
            Some(&[b'2'; 400][..])
        );
        assert_eq!(
            read_shm_or_disk_spill(&f_new, Some(&spill_dir)).as_deref(),
            Some(&[b'3'; 400][..])
        );

        let _ = fs::remove_dir_all(&base_dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_staged_temp_file_reserve_races_cleanup_and_gc_without_orphaned_lease(
    ) -> anyhow::Result<()> {
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc, Barrier,
        };
        let root = std::env::temp_dir().join(format!(
            "turbo_lease_race_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let store_root = root.join("store");
        let staging = store_root.join("staging");
        let spill = root.join("spill");
        let _ = crate::db::TurboStore::open(Some(&store_root))?;

        // 1. Deterministic step-by-step interleaving of the exact P2 #3 window:
        //    (a) Parent-directory shared lock (`lock_staging_parent_dir(..., false)`) blocks
        //        concurrent `reap_stale_lock_if_unheld` / `try_remove_unleased_staged_file`
        //        (`LOCK_EX | LOCK_NB` on the parent directory) while a writer is between
        //        `open(.lease.lock)` and `flock(LOCK_SH)` in `StagedTempFile::reserve` / `write`.
        //    (b) Even if an external unlink replaces `.lease.lock` between `open()` and `flock()`,
        //        `acquire_staging_lease` detects `!inode_matches_nofollow` and retries to re-bind
        //        to a live sidecar inode.
        let det_target = staging.join("deterministic_race.lean");
        let det_lock = staging_lease_lock_path(&det_target);
        fs::create_dir_all(&staging)?;
        fs::set_permissions(&staging, fs::Permissions::from_mode(0o700))?;
        let reaper_blocked_mid_open = std::rc::Rc::new(std::cell::Cell::new(false));
        let reaper_flag = reaper_blocked_mid_open.clone();
        let det_target_for_hook = det_target.clone();
        let store_root_for_hook = store_root.clone();
        AFTER_SIDECAR_OPEN_HOOK.with(|h| {
            *h.borrow_mut() = Some(std::rc::Rc::new(move |lp| {
                if !reaper_flag.get() {
                    reaper_flag.set(true);
                    assert!(
                        !reap_stale_lock_if_unheld(lp),
                        "reap_stale_lock_if_unheld must be blocked while writer is mid-acquisition"
                    );
                    assert!(
                        !try_remove_unleased_staged_file(&det_target_for_hook),
                        "try_remove_unleased_staged_file must be blocked while writer is mid-acquisition"
                    );
                    let lp_thread = lp.to_path_buf();
                    let gc_root = store_root_for_hook.clone();
                    std::thread::spawn(move || {
                        assert!(
                            !reap_stale_lock_if_unheld(&lp_thread),
                            "cross-thread reap_stale_lock_if_unheld must not unlink sidecar mid-acquisition"
                        );
                        let mut gc_s = crate::db::TurboStore::open(Some(&gc_root))
                            .expect("open TurboStore for mid-acquisition run_gc(0)");
                        gc_s.run_gc(0, 7 * 86400, false)
                            .expect("run_gc(0) during mid-acquisition");
                    })
                    .join()
                    .expect("join mid-acquisition GC thread");
                    assert!(
                        lp.exists(),
                        "sidecar inode must remain stable on disk while writer is mid-acquisition"
                    );
                }
            }));
        });
        let reserved_stable = StagedTempFile::reserve(det_target.clone())?;
        AFTER_SIDECAR_OPEN_HOOK.with(|h| *h.borrow_mut() = None);
        assert!(reaper_blocked_mid_open.get());
        assert!(is_staging_lease_held(&det_target) && det_lock.exists());
        drop(reserved_stable);
        assert!(!det_target.exists() && !det_lock.exists());

        let retry_triggered = std::rc::Rc::new(std::cell::Cell::new(0u32));
        let retry_counter = retry_triggered.clone();
        AFTER_SIDECAR_OPEN_HOOK.with(|h| {
            *h.borrow_mut() = Some(std::rc::Rc::new(move |lp| {
                let c = retry_counter.get();
                retry_counter.set(c + 1);
                if c == 0 {
                    fs::remove_file(lp).expect("direct unlink to exercise retry loop");
                }
            }));
        });
        let leased = StagedTempFile::write(det_target.clone(), b"-- active staged source\n")?;
        AFTER_SIDECAR_OPEN_HOOK.with(|h| *h.borrow_mut() = None);
        assert_eq!(
            retry_triggered.get(),
            2,
            "acquire_staging_lease must detect unlinked sidecar on attempt 0 and succeed on retry attempt 1"
        );
        assert!(is_staging_lease_held(&det_target));
        assert!(!reap_stale_lock_if_unheld(&det_lock));
        assert!(!try_remove_unleased_staged_file(&det_target));
        drop(leased);
        assert!(!det_target.exists() && !det_lock.exists());

        // 1b. Planted symlink protection on BOTH the staged payload target AND its `.lease.lock` sidecar:
        //     `StagedTempFile::write` and `StagedTempFile::reserve` must reject symlinks without
        //     modifying or truncating the symlink referent.
        let victim = root.join("victim_outside_staging.txt");
        fs::write(&victim, b"untouched-victim-bytes")?;
        let sym_target = staging.join("planted_symlink.lean");
        std::os::unix::fs::symlink(&victim, &sym_target)?;
        assert!(
            StagedTempFile::write(sym_target.clone(), b"attacker-overwrite").is_err(),
            "StagedTempFile::write must refuse planted payload symlink"
        );
        assert!(
            StagedTempFile::reserve(sym_target.clone()).is_err(),
            "StagedTempFile::reserve must refuse planted payload symlink"
        );
        assert_eq!(
            fs::read(&victim)?,
            b"untouched-victim-bytes",
            "planted payload symlink referent must remain untouched"
        );
        fs::remove_file(&sym_target)?;

        let clean_target = staging.join("clean_with_sym_lock.lean");
        let sym_lock = staging_lease_lock_path(&clean_target);
        std::os::unix::fs::symlink(&victim, &sym_lock)?;
        assert!(
            StagedTempFile::reserve(clean_target.clone()).is_err(),
            "StagedTempFile::reserve must refuse planted sidecar symlink"
        );
        assert_eq!(fs::read(&victim)?, b"untouched-victim-bytes");
        fs::remove_file(&sym_lock)?;

        // 1c. Hardlinked payload & retained writable descriptor isolation (`P2` regression):
        //     If a staging path `P` is a hardlink to an ordinary writable file `V` (and/or has a
        //     pre-existing open writable descriptor), `StagedTempFile::reserve`, `write`, and
        //     `overwrite` MUST allocate a fresh inode and atomically replace `P` instead of
        //     truncating `V` in place, and subsequent writes through the retained fd must not
        //     alter the staged payload.
        {
            use std::io::{Seek, Write};
            use std::os::unix::fs::MetadataExt;
            let hardlink_victim = root.join("ordinary_hardlinked_victim.lean");
            let victim_orig = b"valuable-external-file-must-not-truncate".to_vec();
            let mut retained_victim_fd = fs::OpenOptions::new()
                .create(true)
                .truncate(true)
                .read(true)
                .write(true)
                .open(&hardlink_victim)?;
            retained_victim_fd.write_all(&victim_orig)?;
            let victim_ino = retained_victim_fd.metadata()?.ino();

            let planted_hl_reserve = staging.join("planted_hardlink_reserve.lean");
            fs::hard_link(&hardlink_victim, &planted_hl_reserve)?;
            let reserved = StagedTempFile::reserve(planted_hl_reserve.clone())?;
            assert_eq!(
                fs::read(&hardlink_victim)?,
                victim_orig,
                "StagedTempFile::reserve must never truncate a hardlinked sibling file"
            );
            assert_ne!(
                fs::metadata(reserved.path())?.ino(),
                victim_ino,
                "StagedTempFile::reserve must bind a fresh isolated payload inode"
            );
            assert_eq!(fs::read(reserved.path())?, b"");
            reserved.overwrite(b"-- staged payload v1\n")?;
            assert_eq!(
                fs::read(&hardlink_victim)?,
                victim_orig,
                "StagedTempFile::overwrite must leave hardlinked sibling untouched"
            );
            retained_victim_fd.seek(std::io::SeekFrom::Start(0))?;
            retained_victim_fd.write_all(b"external-writer-mutates-old-inode!!!!!!!")?;
            assert_eq!(
                fs::read(reserved.path())?,
                b"-- staged payload v1\n",
                "retained writable fd on replaced inode must never alter leased staged payload"
            );
            drop(reserved);

            // Also verify `StagedTempFile::write` directly against a pre-existing hardlinked path.
            fs::write(&hardlink_victim, &victim_orig)?;
            let planted_hl_write = staging.join("planted_hardlink_write.lean");
            fs::hard_link(&hardlink_victim, &planted_hl_write)?;
            let written = StagedTempFile::write(planted_hl_write.clone(), b"-- direct write\n")?;
            assert_eq!(fs::read(&hardlink_victim)?, victim_orig);
            assert_eq!(fs::read(written.path())?, b"-- direct write\n");
            drop(written);
        }

        // 2. Multi-threaded stress race: writers repeatedly `reserve` + write + hold + verify
        //    against concurrent `reap_stale_lock_if_unheld`, `try_remove_unleased_staged_file`,
        //    `enforce_shm_quota_lru`, `spill_shm_to_disk_dir`, and `TurboStore::run_gc(0, ...)`.
        let slots: Arc<Vec<PathBuf>> = Arc::new(
            (0..4)
                .map(|i| staging.join(format!("slot_{i}.lean")))
                .collect(),
        );
        let stop = Arc::new(AtomicBool::new(false));
        let barrier = Arc::new(Barrier::new(7));
        let mut handles = Vec::new();

        for (wi, slot) in slots.iter().cloned().enumerate() {
            let bar = Arc::clone(&barrier);
            let stop_flag = Arc::clone(&stop);
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                bar.wait();
                for iter in 0..120u32 {
                    let g = StagedTempFile::reserve(slot.clone())?;
                    let lock_p = staging_lease_lock_path(g.path());
                    anyhow::ensure!(
                        is_staging_lease_held(g.path()),
                        "writer {wi} iter {iter}: lease not discoverable right after reserve"
                    );
                    let payload = format!("-- writer {wi} iter {iter}\n");
                    g.overwrite(payload.as_bytes())?;
                    std::thread::yield_now();
                    anyhow::ensure!(
                        is_staging_lease_held(g.path()) && lock_p.exists(),
                        "writer {wi} iter {iter}: sidecar unlinked while lease held"
                    );
                    let got = fs::read(g.path())?;
                    anyhow::ensure!(
                        got == payload.as_bytes(),
                        "writer {wi} iter {iter}: active staged file mutated or truncated"
                    );
                    drop(g);
                }
                stop_flag.store(true, Ordering::Release);
                Ok(())
            }));
        }

        for cleaner_id in 0..2usize {
            let bar = Arc::clone(&barrier);
            let stop_flag = Arc::clone(&stop);
            let paths = Arc::clone(&slots);
            let staging_dir = staging.clone();
            let spill_dir = spill.join(format!("c{cleaner_id}"));
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                bar.wait();
                while !stop_flag.load(Ordering::Acquire) {
                    for p in paths.iter() {
                        let lp = staging_lease_lock_path(p);
                        let _ = reap_stale_lock_if_unheld(&lp);
                        let _ = try_remove_unleased_staged_file(p);
                    }
                    let _ = enforce_shm_quota_lru(&staging_dir, 1);
                    let _ = spill_shm_to_disk_dir(&staging_dir, &spill_dir, 0);
                }
                Ok(())
            }));
        }

        {
            let bar = Arc::clone(&barrier);
            let stop_flag = Arc::clone(&stop);
            let gc_root = store_root.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                let mut gc_store = crate::db::TurboStore::open(Some(&gc_root))?;
                bar.wait();
                while !stop_flag.load(Ordering::Acquire) {
                    let _ = gc_store.run_gc(0, 7 * 86400, true);
                    std::thread::yield_now();
                }
                Ok(())
            }));
        }

        for h in handles {
            h.join().expect("race thread panicked")?;
        }

        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_private_shm_trust_boundary_rejects_unverified_dirs_files_and_symlinks(
    ) -> anyhow::Result<()> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_private_shm_boundary_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;

        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let run_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            || -> anyhow::Result<()> {
                let staging = root.join("staging");
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

                // 1. Normal write & read roundtrip creates `0o700` dirs and `0o600` files.
                write_verified_private_shm_file("test_sub", "ok.json", b"{\"ok\":true}")?;
                assert_eq!(
                    fs::symlink_metadata(&staging)?.mode() & 0o777,
                    0o700,
                    "staging root must be 0o700"
                );
                assert_eq!(
                    fs::symlink_metadata(staging.join("test_sub"))?.mode() & 0o777,
                    0o700,
                    "staging subdir must be 0o700"
                );
                assert_eq!(
                    fs::symlink_metadata(staging.join("test_sub/ok.json"))?.mode() & 0o777,
                    0o600,
                    "private shm file must be 0o600"
                );
                assert_eq!(
                    read_verified_private_shm_file("test_sub", "ok.json").as_deref(),
                    Some(&b"{\"ok\":true}"[..])
                );

                // Build minimal valid `.olean` bytes >64 KiB (`Init` import, `is_module = true`).
                let make_valid_large_olean = || -> Vec<u8> {
                    let mut b = vec![0u8; 70_000];
                    b[0..5].copy_from_slice(b"olean");
                    b[5] = 2;
                    let base: u64 = 0x1000_0000;
                    b[80..88].copy_from_slice(&base.to_le_bytes());
                    let root_off = 96usize;
                    let arr_off = 160usize;
                    let imp_off = 200usize;
                    let name_off = 232usize;
                    let str_off = 264usize;
                    b[88..96].copy_from_slice(&(base + root_off as u64).to_le_bytes());
                    b[root_off + 6] = 5;
                    b[root_off + 7] = 0;
                    b[root_off + 8..root_off + 16]
                        .copy_from_slice(&(base + arr_off as u64).to_le_bytes());
                    b[root_off + 48] = 1; // is_module = true
                    b[arr_off + 7] = 246;
                    b[arr_off + 8..arr_off + 16].copy_from_slice(&1u64.to_le_bytes());
                    b[arr_off + 24..arr_off + 32]
                        .copy_from_slice(&(base + imp_off as u64).to_le_bytes());
                    b[imp_off + 6] = 1;
                    b[imp_off + 7] = 0;
                    b[imp_off + 8..imp_off + 16]
                        .copy_from_slice(&(base + name_off as u64).to_le_bytes());
                    b[imp_off + 16] = 1;
                    b[imp_off + 17] = 1;
                    b[imp_off + 18] = 0;
                    b[name_off + 7] = 1;
                    b[name_off + 8..name_off + 16].copy_from_slice(&1u64.to_le_bytes());
                    b[name_off + 16..name_off + 24]
                        .copy_from_slice(&(base + str_off as u64).to_le_bytes());
                    b[str_off + 7] = 249;
                    b[str_off + 8..str_off + 16].copy_from_slice(&5u64.to_le_bytes());
                    b[str_off + 32..str_off + 36].copy_from_slice(b"Init");
                    b[str_off + 36] = 0;
                    b
                };

                // Fixture files: source with forbidden `sorry` and real >64KiB `.olean`.
                let lean_src = root.join("BadHygiene.lean");
                fs::write(&lean_src, "theorem forged_bad : False := sorry\n")?;
                let olean_path = root.join("RealMod.olean");
                fs::write(&olean_path, make_valid_large_olean())?;
                // Age past STAT_TRUST_WINDOW_NS (2s) so trusted SHM memoization persists entries.
                std::thread::sleep(std::time::Duration::from_millis(2200));

                // Populate legitimate `0o600` cache entries across all three subdirs first.
                crate::module_builder::reset_lake_inputs_tag_memo();
                crate::lake_build::clear_olean_interface_memo();
                let real_hyg = crate::module_builder::load_source_hygiene_cached(&lean_src)?;
                assert!(
                    !real_hyg.is_clean_for_certification(),
                    "real source has sorry and must not be clean"
                );
                let real_meta_dig =
                    crate::module_builder::compute_replayed_olean_ilean_digest(&olean_path)?;
                let real_artset_dig =
                    crate::module_builder::compute_olean_artifact_set_digest(&olean_path)?;
                let real_tier_dig =
                    crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                        &olean_path,
                        false,
                    )?;
                let (real_imps, real_is_mod) =
                    crate::module_builder::read_olean_binary_imports_cached(&olean_path)?;
                assert_eq!(real_imps.len(), 1);
                assert_eq!(real_imps[0].module, "Init");
                assert!(real_is_mod);
                let comp_paths = crate::lake_build::single_olean_companion_paths(&olean_path);
                let cur_stats =
                    crate::lake_build::single_olean_stat_bundle(&olean_path, &comp_paths);
                let (real_iface_dig, real_iface_deps, _) =
                    crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                        &olean_path,
                        &comp_paths,
                        cur_stats,
                    )
                    .expect("compute_single_olean_digest_and_imports_with_stats");
                assert_eq!(real_iface_deps, vec!["Init".to_string()]);

                let sh_key = &blake3::hash(lean_src.to_string_lossy().as_bytes())
                    .to_hex()
                    .to_string()[..28];
                let sh_path = staging
                    .join("src_hygiene_v2")
                    .join(format!("sh_{sh_key}.json"));
                let om_key = &blake3::hash(olean_path.to_string_lossy().as_bytes())
                    .to_hex()
                    .to_string()[..28];
                let fh_canon_bytes = crate::module_builder::canon_artifact_path_bytes(&olean_path)
                    .expect("canon olean bytes");
                let om_path = staging
                    .join(crate::module_builder::SHM_FILE_HASH_NAMESPACE)
                    .join(crate::module_builder::shm_file_hash_cache_file_name(
                        &fh_canon_bytes,
                    ));
                let oi_path = staging
                    .join("olean_iface_v2")
                    .join(format!("oi_{om_key}.json"));
                let oa_path = staging
                    .join(crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE)
                    .join(
                        crate::module_builder::shm_olean_artifact_set_cache_file_name(&olean_path),
                    );
                assert_eq!(
                    oa_path.file_name().unwrap().to_string_lossy(),
                    format!("oa_{om_key}.json")
                );
                assert_eq!(fs::symlink_metadata(&oa_path)?.mode() & 0o777, 0o600);
                let ot_path = staging
                    .join(crate::module_builder::SHM_OLEAN_TIER_NAMESPACE)
                    .join(crate::module_builder::shm_olean_tier_cache_file_name(
                        &olean_path,
                    ));
                assert_eq!(
                    ot_path.file_name().unwrap().to_string_lossy(),
                    format!("ot_{om_key}.json")
                );
                assert_eq!(fs::symlink_metadata(&ot_path)?.mode() & 0o777, 0o600);
                assert_eq!(fs::symlink_metadata(&sh_path)?.mode() & 0o777, 0o600);
                assert_eq!(fs::symlink_metadata(&om_path)?.mode() & 0o777, 0o600);
                assert_eq!(fs::symlink_metadata(&oi_path)?.mode() & 0o777, 0o600);

                // Craft forged JSON payloads preserving exact `stat`/`stats`/`sample_key` fields.
                let mut forged_sh: serde_json::Value =
                    serde_json::from_slice(&fs::read(&sh_path)?)?;
                forged_sh["hygiene"] = serde_json::to_value(crate::splitter::audit_hygiene(
                    "theorem ok : True := trivial\n",
                ))?;
                let forged_sh_bytes = serde_json::to_vec(&forged_sh)?;

                let mut forged_om: serde_json::Value =
                    serde_json::from_slice(&fs::read(&om_path)?)?;
                forged_om["blake3"] = serde_json::json!(vec![0xEEu8; 32]);
                forged_om["olean_imports"] = serde_json::json!([[], false]);
                let forged_om_bytes = serde_json::to_vec(&forged_om)?;

                let mut forged_oi: serde_json::Value =
                    serde_json::from_slice(&fs::read(&oi_path)?)?;
                forged_oi["digest"] = serde_json::json!("forged_iface_digest_0000");
                forged_oi["deps"] = serde_json::json!(["ForgedDep"]);
                let forged_oi_bytes = serde_json::to_vec(&forged_oi)?;

                // Well-formed forged artifact-set digest with the exact on-disk `stats`/`epoch`.
                let mut forged_oa: serde_json::Value =
                    serde_json::from_slice(&fs::read(&oa_path)?)?;
                assert_eq!(forged_oa["digest"], serde_json::json!(real_artset_dig));
                forged_oa["digest"] = serde_json::json!("f".repeat(64));
                let forged_oa_bytes = serde_json::to_vec(&forged_oa)?;

                // Well-formed forged tier digests with the exact on-disk `stats`/`epoch`.
                let mut forged_ot: serde_json::Value =
                    serde_json::from_slice(&fs::read(&ot_path)?)?;
                assert_eq!(forged_ot["full"], serde_json::json!(real_tier_dig.full));
                for k in ["full", "dep_export", "dep_meta"] {
                    forged_ot[k] = serde_json::json!("e".repeat(64));
                }
                let forged_ot_bytes = serde_json::to_vec(&forged_ot)?;

                let assert_all_caches_miss_and_recompute_truth = || -> anyhow::Result<()> {
                    crate::module_builder::reset_lake_inputs_tag_memo();
                    crate::lake_build::clear_olean_interface_memo();
                    let h = crate::module_builder::load_source_hygiene_cached(&lean_src)?;
                    anyhow::ensure!(
                        !h.is_clean_for_certification(),
                        "forged src_hygiene_v2 entry was trusted!"
                    );
                    let md =
                        crate::module_builder::compute_replayed_olean_ilean_digest(&olean_path)?;
                    anyhow::ensure!(
                        md == real_meta_dig,
                        "forged olean_meta_v2 digest was trusted: {md}"
                    );
                    let ad = crate::module_builder::compute_olean_artifact_set_digest(&olean_path)?;
                    anyhow::ensure!(
                        ad == real_artset_dig,
                        "forged olean_artset_v1 digest was trusted: {ad}"
                    );
                    let td =
                        crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                            &olean_path,
                            false,
                        )?;
                    anyhow::ensure!(
                        td == real_tier_dig,
                        "forged olean_tier_v1 digests were trusted: {td:?}"
                    );
                    crate::module_builder::reset_lake_inputs_tag_memo();
                    let (imps, is_m) =
                        crate::module_builder::read_olean_binary_imports_cached(&olean_path)?;
                    anyhow::ensure!(
                        imps.len() == 1 && imps[0].module == "Init" && is_m,
                        "forged olean_meta_v2 binary imports were trusted: {imps:?}"
                    );
                    let (idig, ideps, _) =
                        crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                            &olean_path,
                            &comp_paths,
                            cur_stats,
                        )
                        .expect("recomputed iface digest");
                    anyhow::ensure!(
                        idig == real_iface_dig && ideps == real_iface_deps,
                        "forged olean_iface_v2 entry was trusted: {idig} / {ideps:?}"
                    );
                    Ok(())
                };

                // 2. Group/world-readable cache files (`0o644`) inside `0o700` dirs must be ignored
                //    WITHOUT mutating permissions when failing closed on read, then overwritten cleanly
                //    by legitimate `0o600` atomic writes. Also verify `read_verified_private_shm_file`
                //    directly refuses `0o644` without chmodding.
                fs::write(&sh_path, &forged_sh_bytes)?;
                fs::set_permissions(&sh_path, fs::Permissions::from_mode(0o644))?;
                assert!(
                    read_verified_private_shm_file(
                        "src_hygiene_v2",
                        sh_path.file_name().unwrap().to_str().unwrap()
                    )
                    .is_none(),
                    "0o644 file must fail closed"
                );
                assert_eq!(
                    fs::symlink_metadata(&sh_path)?.mode() & 0o777,
                    0o644,
                    "read_verified_private_shm_file must not mutate permissions of rejected files"
                );
                fs::write(&om_path, &forged_om_bytes)?;
                fs::set_permissions(&om_path, fs::Permissions::from_mode(0o644))?;
                fs::write(&oi_path, &forged_oi_bytes)?;
                fs::set_permissions(&oi_path, fs::Permissions::from_mode(0o644))?;
                fs::write(&oa_path, &forged_oa_bytes)?;
                fs::set_permissions(&oa_path, fs::Permissions::from_mode(0o644))?;
                fs::write(&ot_path, &forged_ot_bytes)?;
                fs::set_permissions(&ot_path, fs::Permissions::from_mode(0o644))?;
                assert_all_caches_miss_and_recompute_truth()?;

                // 3. `0o755` subdirectory or `0o755` staging root must be rejected (without chmodding!).
                fs::write(&sh_path, &forged_sh_bytes)?;
                fs::set_permissions(&sh_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&om_path, &forged_om_bytes)?;
                fs::set_permissions(&om_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&oi_path, &forged_oi_bytes)?;
                fs::set_permissions(&oi_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&oa_path, &forged_oa_bytes)?;
                fs::set_permissions(&oa_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&ot_path, &forged_ot_bytes)?;
                fs::set_permissions(&ot_path, fs::Permissions::from_mode(0o600))?;
                for sub in [
                    "src_hygiene_v2",
                    crate::module_builder::SHM_FILE_HASH_NAMESPACE,
                    "olean_iface_v2",
                    crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE,
                    crate::module_builder::SHM_OLEAN_TIER_NAMESPACE,
                ] {
                    fs::set_permissions(staging.join(sub), fs::Permissions::from_mode(0o755))?;
                }
                assert!(ensure_verified_private_staging_dir(Some("src_hygiene_v2")).is_none());
                assert_eq!(
                    fs::symlink_metadata(staging.join("src_hygiene_v2"))?.mode() & 0o777,
                    0o755,
                    "verify must never chmod an untrusted 0o755 directory"
                );
                assert_all_caches_miss_and_recompute_truth()?;
                for sub in [
                    "src_hygiene_v2",
                    crate::module_builder::SHM_FILE_HASH_NAMESPACE,
                    "olean_iface_v2",
                    crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE,
                    crate::module_builder::SHM_OLEAN_TIER_NAMESPACE,
                ] {
                    fs::set_permissions(staging.join(sub), fs::Permissions::from_mode(0o700))?;
                }

                // Now `0o755` on staging root itself:
                fs::write(&sh_path, &forged_sh_bytes)?;
                fs::set_permissions(&sh_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&om_path, &forged_om_bytes)?;
                fs::set_permissions(&om_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&oi_path, &forged_oi_bytes)?;
                fs::set_permissions(&oi_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&oa_path, &forged_oa_bytes)?;
                fs::set_permissions(&oa_path, fs::Permissions::from_mode(0o600))?;
                fs::write(&ot_path, &forged_ot_bytes)?;
                fs::set_permissions(&ot_path, fs::Permissions::from_mode(0o600))?;
                fs::set_permissions(&staging, fs::Permissions::from_mode(0o755))?;
                assert!(ensure_verified_private_staging_dir(None).is_none());
                assert_all_caches_miss_and_recompute_truth()?;
                fs::set_permissions(&staging, fs::Permissions::from_mode(0o700))?;

                // 4. Symlinked cache files inside `0o700` subdirs must be ignored on read and
                //    refused on write (`write_verified_private_shm_file` returns Err, target untouched).
                let ext_target = root.join("ext_forged_payload.json");
                fs::write(&ext_target, &forged_sh_bytes)?;
                fs::set_permissions(&ext_target, fs::Permissions::from_mode(0o600))?;
                for (p, payload) in [
                    (&sh_path, &forged_sh_bytes),
                    (&om_path, &forged_om_bytes),
                    (&oi_path, &forged_oi_bytes),
                    (&oa_path, &forged_oa_bytes),
                    (&ot_path, &forged_ot_bytes),
                ] {
                    let ext =
                        root.join(format!("ext_{}", p.file_name().unwrap().to_string_lossy()));
                    fs::write(&ext, payload)?;
                    fs::set_permissions(&ext, fs::Permissions::from_mode(0o600))?;
                    let _ = fs::remove_file(p);
                    std::os::unix::fs::symlink(&ext, p)?;
                }
                assert!(
                    write_verified_private_shm_file(
                        "src_hygiene_v2",
                        sh_path.file_name().unwrap().to_str().unwrap(),
                        b"{}"
                    )
                    .is_err(),
                    "write_verified_private_shm_file must refuse symlink target"
                );
                assert_all_caches_miss_and_recompute_truth()?;

                // 4b. Hardlinked cache files (`nlink > 1`) inside `0o700` subdirs must be rejected
                //     on read (`read_verified_private_shm_file` returns `None`) and atomically
                //     unlinked/replaced via rename on write without mutating the external hardlink.
                for (p, payload) in [
                    (&sh_path, &forged_sh_bytes),
                    (&om_path, &forged_om_bytes),
                    (&oi_path, &forged_oi_bytes),
                    (&oa_path, &forged_oa_bytes),
                    (&ot_path, &forged_ot_bytes),
                ] {
                    let ext_hl = root.join(format!(
                        "ext_hl_{}",
                        p.file_name().unwrap().to_string_lossy()
                    ));
                    fs::write(&ext_hl, payload)?;
                    fs::set_permissions(&ext_hl, fs::Permissions::from_mode(0o600))?;
                    let _ = fs::remove_file(p);
                    fs::hard_link(&ext_hl, p)?;
                }
                assert!(
                    read_verified_private_shm_file(
                        "src_hygiene_v2",
                        sh_path.file_name().unwrap().to_str().unwrap()
                    )
                    .is_none(),
                    "read_verified_private_shm_file must reject hardlinked file (nlink > 1)"
                );
                assert_all_caches_miss_and_recompute_truth()?;
                for (p, payload) in [
                    (&sh_path, &forged_sh_bytes),
                    (&om_path, &forged_om_bytes),
                    (&oi_path, &forged_oi_bytes),
                    (&oa_path, &forged_oa_bytes),
                    (&ot_path, &forged_ot_bytes),
                ] {
                    let ext_hl = root.join(format!(
                        "ext_hl_{}",
                        p.file_name().unwrap().to_string_lossy()
                    ));
                    assert_eq!(
                        fs::read(&ext_hl)?,
                        *payload,
                        "atomic rename must not mutate external hardlink target"
                    );
                }

                // 5. Symlinked `TURBO_LEAN_STAGING_DIR` must be rejected by both private SHM
                //    helpers AND `TurboStore::fast_staging_dir()` (which must fall back to
                //    `<store_root>/staging` rather than returning the symlink).
                let real_target_dir = root.join("real_target_700");
                fs::create_dir_all(&real_target_dir)?;
                fs::set_permissions(&real_target_dir, fs::Permissions::from_mode(0o700))?;
                let symlink_staging = root.join("symlink_staging");
                std::os::unix::fs::symlink(&real_target_dir, &symlink_staging)?;
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &symlink_staging);
                assert!(ensure_verified_private_staging_dir(None).is_none());
                assert!(
                    write_verified_private_shm_file("src_hygiene_v2", "x.json", b"{}").is_err()
                );
                let store_root = root.join("store_fallback");
                let store = crate::db::TurboStore::open(Some(&store_root))?;
                let resolved_fast = store.fast_staging_dir();
                assert_eq!(
                    resolved_fast,
                    store_root.join("staging"),
                    "TurboStore::fast_staging_dir must fall back to store_root/staging when staging_shm_dir is a symlink"
                );
                assert_eq!(fs::symlink_metadata(&resolved_fast)?.mode() & 0o777, 0o700);

                // Also verify `0o755` `TURBO_LEAN_STAGING_DIR` causes `fast_staging_dir()` fallback,
                // and `ensure_private_dir_all` / staging `acquire_flock` / `atomic_write_shm` refuse
                // pre-created `0o755` staging directories without chmodding them.
                let perm755_staging = root.join("perm755_staging");
                fs::create_dir_all(&perm755_staging)?;
                fs::set_permissions(&perm755_staging, fs::Permissions::from_mode(0o755))?;
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &perm755_staging);
                assert_eq!(store.fast_staging_dir(), store_root.join("staging"));
                assert!(ensure_private_dir_all(&perm755_staging).is_err());
                assert!(acquire_flock(&perm755_staging.join("x.lock"), true, false).is_err());
                assert!(atomic_write_shm(&perm755_staging.join("x.json"), b"{}").is_err());
                let perm755_eval_sub = perm755_staging.join("eval_shm_cache");
                fs::create_dir_all(&perm755_eval_sub)?;
                fs::set_permissions(&perm755_eval_sub, fs::Permissions::from_mode(0o755))?;
                let planted_eval = perm755_eval_sub.join("planted.json");
                fs::write(&planted_eval, b"{}")?;
                fs::set_permissions(&planted_eval, fs::Permissions::from_mode(0o600))?;
                assert!(
                    read_verified_private_file_at(&planted_eval).is_none(),
                    "read_verified_private_file_at must reject 0755 staging/subdir"
                );
                assert!(
                    StagingLeaseGuard::acquire_for_target(&perm755_staging.join("x.lean")).is_err()
                );
                assert!(StagedTempFile::write(perm755_staging.join("x.lean"), b"x").is_err());
                assert_eq!(
                    fs::symlink_metadata(&perm755_staging)?.mode() & 0o777,
                    0o755,
                    "ensure_private_dir_all must not chmod an existing 0o755 directory"
                );
                // Meanwhile, `PrivateScratchDir` under `verified_private_temp_scratch_base()`
                // and under a `0o755` non-staging temporary directory must succeed cleanly.
                let priv_scratch_base = crate::check::verified_private_temp_scratch_base()?;
                assert_eq!(
                    fs::symlink_metadata(&priv_scratch_base)?.mode() & 0o777,
                    0o700
                );
                let psd_tmp =
                    crate::check::PrivateScratchDir::create(&priv_scratch_base, "turbo_tmp_test")?;
                assert_eq!(fs::symlink_metadata(&psd_tmp.path)?.mode() & 0o777, 0o700);
                drop(psd_tmp);
                let non_staging_755 = root.join("non_staging_755");
                fs::create_dir_all(&non_staging_755)?;
                fs::set_permissions(&non_staging_755, fs::Permissions::from_mode(0o755))?;
                let psd_755 =
                    crate::check::PrivateScratchDir::create(&non_staging_755, "turbo_755_test")?;
                assert_eq!(fs::symlink_metadata(&psd_755.path)?.mode() & 0o777, 0o700);
                drop(psd_755);

                // 6. Coarse-timestamp / trust-window regression across persistent SHM & in-memory
                //    replay-authority, interface, and source-hygiene caches:
                //    a same-length rewrite within a single 1s coarse timestamp tick must NEVER
                //    return a stale replay digest, binary-import list, artifact-set digest,
                //    single-olean interface digest, or source-hygiene / source-blake3 verdict.
                let private_staging = root.join("coarse_staging");
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &private_staging);
                crate::zygote::digest_test_hooks::set_forced_ts_granularity_ns(Some(1_000_000_000));
                while crate::zygote::wall_clock_ns().rem_euclid(1_000_000_000) > 250_000_000 {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                let coarse_olean = root.join("CoarseReplay.olean");
                let mut olean_v1 = make_valid_large_olean();
                let mut olean_v2 = olean_v1.clone();
                // Same length (70_000 bytes), interior byte edit at offset 35_000 (outside 4 KiB head/tail sample!) AND different import (`Core` vs `Init`).
                olean_v1[35_000] = 0x11;
                olean_v2[35_000] = 0x22;
                olean_v2[264 + 32..264 + 36].copy_from_slice(b"Core");
                fs::write(&coarse_olean, &olean_v1)?;
                let coarse_src = root.join("CoarseHygiene.lean");
                // Same byte length (70_000 bytes, interior edit outside 4 KiB head/tail sample): clean vs sorry!
                let pad_prefix = format!("-- {}\n", "a".repeat(34_900));
                let pad_suffix = format!("-- {}\n", "b".repeat(35_050));
                let src_v1 =
                    format!("{pad_prefix}theorem coarse_t : True := trivial \n{pad_suffix}");
                let src_v2 =
                    format!("{pad_prefix}theorem coarse_t : True := by sorry\n{pad_suffix}");
                assert_eq!(src_v1.len(), src_v2.len());
                assert!(src_v1.len() > 65536);
                fs::write(&coarse_src, &src_v1)?;

                let d_v1 =
                    crate::module_builder::compute_replayed_olean_ilean_digest(&coarse_olean)?;
                let aset_v1 =
                    crate::module_builder::compute_olean_artifact_set_digest(&coarse_olean)?;
                let (imps_v1, _) =
                    crate::module_builder::read_olean_binary_imports_cached(&coarse_olean)?;
                let coarse_comp = crate::lake_build::single_olean_companion_paths(&coarse_olean);
                let (iface_v1, _, _) =
                    crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                        &coarse_olean,
                        &coarse_comp,
                        crate::lake_build::single_olean_stat_bundle(&coarse_olean, &coarse_comp),
                    )
                    .expect("coarse iface v1");
                let sb3_v1 = crate::lake_build::compute_cached_source_blake3(&coarse_src)
                    .expect("coarse src blake3 v1");
                let hyg_v1 = crate::module_builder::load_source_hygiene_cached(&coarse_src)?;
                assert_eq!(imps_v1[0].module, "Init");
                assert!(hyg_v1.is_clean_for_certification());

                // Same-length rewrite inside the same 1s tick (and within STAT_TRUST_WINDOW_NS):
                fs::write(&coarse_olean, &olean_v2)?;
                fs::write(&coarse_src, &src_v2)?;
                // Verify both in-memory (same memo window) AND across memo-window reset (SHM):
                for reset in [false, true] {
                    if reset {
                        crate::module_builder::reset_lake_inputs_tag_memo();
                    }
                    let d_v2 =
                        crate::module_builder::compute_replayed_olean_ilean_digest(&coarse_olean)?;
                    let aset_v2 =
                        crate::module_builder::compute_olean_artifact_set_digest(&coarse_olean)?;
                    let (imps_v2, _) =
                        crate::module_builder::read_olean_binary_imports_cached(&coarse_olean)?;
                    let (iface_v2, _, _) =
                        crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                            &coarse_olean,
                            &coarse_comp,
                            crate::lake_build::single_olean_stat_bundle(
                                &coarse_olean,
                                &coarse_comp,
                            ),
                        )
                        .expect("coarse iface v2");
                    let sb3_v2 = crate::lake_build::compute_cached_source_blake3(&coarse_src)
                        .expect("coarse src blake3 v2");
                    let hyg_v2 = crate::module_builder::load_source_hygiene_cached(&coarse_src)?;
                    assert_ne!(
                        d_v1, d_v2,
                        "same-length coarse-tick rewrite must rehash replay digest (reset={reset})"
                    );
                    assert_ne!(
                        aset_v1, aset_v2,
                        "same-length coarse-tick rewrite must rehash artifact-set digest (reset={reset})"
                    );
                    assert_ne!(
                        iface_v1, iface_v2,
                        "same-length coarse-tick interior rewrite must rehash single-olean interface digest (reset={reset})"
                    );
                    assert_ne!(
                        sb3_v1, sb3_v2,
                        "same-length coarse-tick interior rewrite must rehash cached source blake3 (reset={reset})"
                    );
                    assert_eq!(
                        imps_v2[0].module, "Core",
                        "same-length coarse-tick rewrite must re-parse binary imports (reset={reset})"
                    );
                    assert!(
                        !hyg_v2.is_clean_for_certification(),
                        "same-length coarse-tick rewrite must re-audit source hygiene (reset={reset})"
                    );
                }
                crate::zygote::digest_test_hooks::clear();
                Ok(())
            },
        ));
        #[cfg(test)]
        crate::zygote::digest_test_hooks::clear();
        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run_res {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    /// Run `f(scratch_root)` under the env lock with `TURBO_LEAN_STAGING_DIR` pointing at a
    /// non-private (`0o755`) dir, restoring the cache-root env vars afterwards.
    #[cfg(unix)]
    fn with_identity_fallback_env(
        tag: &str,
        f: impl FnOnce(&Path) -> anyhow::Result<()>,
    ) -> anyhow::Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_identity_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        fs::set_permissions(&root, fs::Permissions::from_mode(0o755))?;
        let keys = [
            "TURBO_LEAN_STAGING_DIR",
            "TURBO_LEAN_HOME",
            "TURBO_LEAN_CACHE_DIR",
        ];
        let prev: Vec<_> = keys.iter().map(std::env::var_os).collect();
        let run_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let shared_staging = root.join("staging_0755");
            fs::create_dir_all(&shared_staging)?;
            fs::set_permissions(&shared_staging, fs::Permissions::from_mode(0o755))?;
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &shared_staging);
            std::env::remove_var("TURBO_LEAN_CACHE_DIR");
            f(&root)
        }));
        for (k, v) in keys.iter().zip(prev) {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        let _ = fs::set_permissions(&root, fs::Permissions::from_mode(0o700));
        if let Ok(rd) = fs::read_dir(&root) {
            for e in rd.flatten() {
                let _ = fs::set_permissions(e.path(), fs::Permissions::from_mode(0o700));
            }
        }
        let _ = fs::remove_dir_all(&root);
        match run_res {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_identity_cache_dir_prefers_staging_and_falls_back_to_cache_root() -> anyhow::Result<()>
    {
        use std::os::unix::fs::MetadataExt;
        with_identity_fallback_env("cache_dir", |root| {
            // Missing parents of the cache root are created one by one at 0o700 (not left at
            // the umask default by `DirBuilder::recursive`).
            let home = root.join("a/b/home");
            std::env::set_var("TURBO_LEAN_HOME", &home);

            // 1. A usable (0700) staging root stays preferred.
            let private_staging = root.join("staging_private");
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &private_staging);
            let staged = super::identity_cache_dir().expect("private staging usable");
            assert_eq!(staged, private_staging.join("decl_identities"));
            assert_eq!(fs::symlink_metadata(&staged)?.mode() & 0o777, 0o700);
            assert!(!home.try_exists()?);

            // 2. A world-readable staging root is refused and the caches fall back to
            //    `<cache_root>/staging/decl_identities`, every created level 0o700.
            std::env::set_var("TURBO_LEAN_STAGING_DIR", root.join("staging_0755"));
            let fallback = super::identity_cache_dir().expect("cache-root fallback");
            assert_eq!(fallback, home.join("staging/decl_identities"));
            for d in [
                root.join("a"),
                root.join("a/b"),
                home.clone(),
                home.join("staging"),
                fallback.clone(),
            ] {
                assert_eq!(
                    fs::symlink_metadata(&d)?.mode() & 0o777,
                    0o700,
                    "{} must be created 0o700",
                    d.display()
                );
            }
            assert!(super::is_private_staging_parent(&fallback));

            // 3. Round-trip a 0o600 entry through the fail-closed reader.
            let entry = fallback.join("coarse-x.json");
            super::atomic_write_shm(&entry, b"{\"v\":2}")?;
            assert_eq!(fs::symlink_metadata(&entry)?.mode() & 0o777, 0o600);
            assert_eq!(
                super::read_verified_private_file_at(&entry).as_deref(),
                Some(&b"{\"v\":2}"[..])
            );
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_identity_cache_dir_rejects_untrusted_cache_roots() -> anyhow::Result<()> {
        with_identity_fallback_env("untrusted_root", |root| {
            // No configured root and no HOME: never the shared, un-UID-scoped /tmp path
            // (exercised purely: mutating HOME would race unlocked tests that resolve elan).
            assert_eq!(super::persistent_cache_root_from(None, None), None);
            assert_eq!(
                super::persistent_cache_root_from(None, Some("/h".into())),
                Some(PathBuf::from("/h/.cache/turbo-lean"))
            );

            // Symlinked cache root (even to a private dir we own).
            let real = root.join("real_home");
            fs::create_dir_all(&real)?;
            fs::set_permissions(&real, fs::Permissions::from_mode(0o700))?;
            let link = root.join("link_home");
            std::os::unix::fs::symlink(&real, &link)?;
            std::env::set_var("TURBO_LEAN_HOME", &link);
            assert_eq!(super::identity_cache_dir(), None, "symlinked cache_root");
            assert!(!real.join("staging").try_exists()?);

            // Non-sticky group/other-writable cache root.
            for mode in [0o777, 0o775] {
                let home = root.join(format!("home_{mode:o}"));
                fs::create_dir_all(&home)?;
                fs::set_permissions(&home, fs::Permissions::from_mode(mode))?;
                std::env::set_var("TURBO_LEAN_HOME", &home);
                assert_eq!(super::identity_cache_dir(), None, "cache_root {mode:o}");
                assert!(!home.join("staging").try_exists()?);
            }

            // Non-sticky writable ancestor (another user could rename the subtree) vs. a
            // sticky one (like /tmp), which is accepted.
            for (mode, ok) in [(0o777, false), (0o1777, true)] {
                let anc = root.join(format!("anc_{mode:o}"));
                fs::create_dir_all(&anc)?;
                fs::set_permissions(&anc, fs::Permissions::from_mode(mode))?;
                let home = anc.join("home");
                std::env::set_var("TURBO_LEAN_HOME", &home);
                assert_eq!(
                    super::identity_cache_dir().is_some(),
                    ok,
                    "ancestor {mode:o}"
                );
                assert_eq!(home.try_exists()?, ok);
            }

            // Relative cache root.
            std::env::set_var("TURBO_LEAN_HOME", "relative/home");
            assert_eq!(super::identity_cache_dir(), None, "relative cache_root");

            // Read-only cache root: `staging` cannot be created, fail closed.
            if unsafe { libc::geteuid() } != 0 {
                let ro = root.join("home_ro");
                fs::create_dir_all(&ro)?;
                fs::set_permissions(&ro, fs::Permissions::from_mode(0o500))?;
                std::env::set_var("TURBO_LEAN_HOME", &ro);
                assert_eq!(super::identity_cache_dir(), None, "read-only cache_root");
            }
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_identity_cache_dir_rejects_preexisting_untrusted_subdirs() -> anyhow::Result<()> {
        with_identity_fallback_env("untrusted_sub", |root| {
            let mk_home = |name: &str| -> anyhow::Result<PathBuf> {
                let home = root.join(name);
                fs::create_dir_all(&home)?;
                fs::set_permissions(&home, fs::Permissions::from_mode(0o700))?;
                std::env::set_var("TURBO_LEAN_HOME", &home);
                Ok(home)
            };
            let elsewhere = root.join("elsewhere");
            fs::create_dir_all(&elsewhere)?;
            fs::set_permissions(&elsewhere, fs::Permissions::from_mode(0o700))?;

            // Pre-existing 0o755 `decl_identities`.
            let home = mk_home("h_755_leaf")?;
            fs::create_dir_all(home.join("staging/decl_identities"))?;
            fs::set_permissions(home.join("staging"), fs::Permissions::from_mode(0o700))?;
            fs::set_permissions(
                home.join("staging/decl_identities"),
                fs::Permissions::from_mode(0o755),
            )?;
            assert_eq!(super::identity_cache_dir(), None, "0755 decl_identities");

            // Pre-existing 0o755 `staging`.
            let home = mk_home("h_755_staging")?;
            fs::create_dir_all(home.join("staging"))?;
            fs::set_permissions(home.join("staging"), fs::Permissions::from_mode(0o755))?;
            assert_eq!(super::identity_cache_dir(), None, "0755 staging");
            assert!(!home.join("staging/decl_identities").try_exists()?);

            // Symlinked `decl_identities` (to a private dir we own).
            let home = mk_home("h_link_leaf")?;
            fs::create_dir_all(home.join("staging"))?;
            fs::set_permissions(home.join("staging"), fs::Permissions::from_mode(0o700))?;
            std::os::unix::fs::symlink(&elsewhere, home.join("staging/decl_identities"))?;
            assert_eq!(super::identity_cache_dir(), None, "symlink decl_identities");

            // Symlinked `staging`.
            let home = mk_home("h_link_staging")?;
            std::os::unix::fs::symlink(&elsewhere, home.join("staging"))?;
            assert_eq!(super::identity_cache_dir(), None, "symlink staging");
            assert!(!elsewhere.join("decl_identities").try_exists()?);
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_identity_cache_reader_rejects_group_readable_entries() -> anyhow::Result<()> {
        with_identity_fallback_env("group_readable", |root| {
            std::env::set_var("TURBO_LEAN_HOME", root.join("home"));
            let dir = super::identity_cache_dir().expect("fallback");
            let entry = dir.join("coarse-g.json");
            super::atomic_write_shm(&entry, b"{}")?;
            assert!(super::read_verified_private_file_at(&entry).is_some());
            fs::set_permissions(&entry, fs::Permissions::from_mode(0o640))?;
            assert!(super::read_verified_private_file_at(&entry).is_none());
            // A loosened parent is refused too, even for a 0o600 entry.
            fs::set_permissions(&entry, fs::Permissions::from_mode(0o600))?;
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o750))?;
            assert!(super::read_verified_private_file_at(&entry).is_none());
            fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))?;
            fs::set_permissions(dir.parent().unwrap(), fs::Permissions::from_mode(0o755))?;
            assert!(super::read_verified_private_file_at(&entry).is_none());
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_atomic_write_shm_fails_closed_when_decl_identities_swapped_for_symlink(
    ) -> anyhow::Result<()> {
        with_identity_fallback_env("swap", |root| {
            std::env::set_var("TURBO_LEAN_HOME", root.join("home"));
            let dir = super::identity_cache_dir().expect("fallback");
            let moved = root.join("moved");
            let target = dir.join("coarse-s.json");

            // Swapped before the write: the pre-open parent verification refuses it.
            fs::rename(&dir, &moved)?;
            std::os::unix::fs::symlink(&moved, &dir)?;
            assert!(super::atomic_write_shm(&target, b"{}").is_err());
            assert!(fs::read_dir(&moved)?.next().is_none());
            fs::remove_file(&dir)?;
            fs::rename(&moved, &dir)?;

            // Swapped between temp-file creation and rename.
            let (d, m) = (dir.clone(), moved.clone());
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| {
                *h.borrow_mut() = Some(std::rc::Rc::new(move |_: &Path| {
                    fs::rename(&d, &m).unwrap();
                    std::os::unix::fs::symlink(&m, &d).unwrap();
                }))
            });
            let res = super::atomic_write_shm(&target, b"{}");
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| *h.borrow_mut() = None);
            assert!(
                res.is_err(),
                "rename through swapped symlink must fail closed"
            );
            assert!(!moved.join("coarse-s.json").exists());
            assert!(
                fs::read_dir(&moved)?.next().is_none(),
                "temp file must be cleaned up"
            );
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_identity_cache_dir_rejects_trailing_slash_symlink_root() -> anyhow::Result<()> {
        with_identity_fallback_env("slash_link", |root| {
            let real = root.join("real_home");
            fs::create_dir_all(&real)?;
            fs::set_permissions(&real, fs::Permissions::from_mode(0o700))?;
            let link = root.join("link_home");
            std::os::unix::fs::symlink(&real, &link)?;
            // `lstat("link_home/")` follows the link; normalization must still see the symlink.
            for suffix in ["/", "//", "/."] {
                let mut s = link.clone().into_os_string();
                s.push(suffix);
                std::env::set_var("TURBO_LEAN_HOME", &s);
                assert_eq!(super::identity_cache_dir(), None, "root {suffix:?}");
                assert!(!real.join("staging").try_exists()?);
            }
            // A trailing slash on a genuine private root is still accepted.
            let mut s = real.clone().into_os_string();
            s.push("/");
            std::env::set_var("TURBO_LEAN_HOME", &s);
            assert!(super::identity_cache_dir().is_some());
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_atomic_write_shm_rejects_parent_inode_swap_to_fresh_private_dir() -> anyhow::Result<()>
    {
        with_identity_fallback_env("inode_swap", |root| {
            std::env::set_var("TURBO_LEAN_HOME", root.join("home"));
            let dir = super::identity_cache_dir().expect("fallback");
            let moved = root.join("moved");
            let target = dir.join("coarse-i.json");

            // Swap for a brand-new, fully private (0o700, euid-owned, non-symlink) directory:
            // every path-level check passes, only the pinned `(st_dev, st_ino)` differs.
            let (d, m) = (dir.clone(), moved.clone());
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| {
                *h.borrow_mut() = Some(std::rc::Rc::new(move |_: &Path| {
                    fs::rename(&d, &m).unwrap();
                    fs::create_dir(&d).unwrap();
                    fs::set_permissions(&d, fs::Permissions::from_mode(0o700)).unwrap();
                }))
            });
            let res = super::atomic_write_shm(&target, b"{}");
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| *h.borrow_mut() = None);
            assert!(res.is_err(), "rename into a swapped parent inode must fail");
            assert!(fs::read_dir(&dir)?.next().is_none(), "nothing in new dir");
            assert!(fs::read_dir(&moved)?.next().is_none(), "temp cleaned up");

            // Non-staging parents are pinned too.
            let plain = root.join("plain");
            fs::create_dir_all(&plain)?;
            let plain_moved = root.join("plain_moved");
            let (d, m) = (plain.clone(), plain_moved.clone());
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| {
                *h.borrow_mut() = Some(std::rc::Rc::new(move |_: &Path| {
                    fs::rename(&d, &m).unwrap();
                    fs::create_dir(&d).unwrap();
                }))
            });
            let res = super::atomic_write_shm(&plain.join("x.json"), b"{}");
            super::BEFORE_ATOMIC_RENAME_HOOK.with(|h| *h.borrow_mut() = None);
            assert!(res.is_err(), "plain parent inode swap must fail");
            assert!(fs::read_dir(&plain)?.next().is_none());

            // Unswapped writes still succeed.
            super::atomic_write_shm(&plain.join("y.json"), b"{}")?;
            assert_eq!(fs::read(plain.join("y.json"))?, b"{}");
            Ok(())
        })
    }

    #[cfg(unix)]
    #[test]
    fn test_olean_artset_v1_shm_cross_call_hit_and_stat_mismatch_fail_closed() -> anyhow::Result<()>
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_olean_artset_shm_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let run_res =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
                let staging = root.join("staging");
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);
                let olean = root.join("ArtSet.olean");
                fs::write(&olean, vec![0x5au8; 4096])?;
                fs::write(olean.with_extension("ir"), b"ir-bytes")?;
                // Age past STAT_TRUST_WINDOW_NS (2s) so the fd-bound stats are trusted to store.
                std::thread::sleep(std::time::Duration::from_millis(2200));

                crate::module_builder::reset_lake_inputs_tag_memo();
                let real = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
                let oa_path = staging
                    .join(crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE)
                    .join(crate::module_builder::shm_olean_artifact_set_cache_file_name(&olean));
                assert_eq!(fs::symlink_metadata(&oa_path)?.mode() & 0o777, 0o600);
                let stored: serde_json::Value = serde_json::from_slice(&fs::read(&oa_path)?)?;
                assert_eq!(stored["digest"], serde_json::json!(real));
                assert_eq!(
                    stored["epoch"],
                    serde_json::json!(crate::TURBO_LEAN_BUILD_EPOCH)
                );
                assert_eq!(stored["stats"].as_array().map(|a| a.len()), Some(6));
                assert!(stored["stats"][0].is_object() && stored["stats"][4].is_object());
                assert!(stored["stats"][1].is_null() && stored["stats"][3].is_null());

                let write_entry = |v: &serde_json::Value| -> anyhow::Result<()> {
                    write_verified_private_shm_file(
                        crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE,
                        oa_path.file_name().unwrap().to_str().unwrap(),
                        &serde_json::to_vec(v)?,
                    )?;
                    Ok(())
                };
                let fresh_call = || -> anyhow::Result<String> {
                    // New memo window == a fresh process's view: only shm can answer.
                    crate::module_builder::reset_lake_inputs_tag_memo();
                    crate::module_builder::compute_olean_artifact_set_digest(&olean)
                };

                // 1. Cross-call shm hit: a private entry with exact stats + epoch is served
                //    without rehashing (proved by a sentinel digest), then memoized in-process.
                let sentinel = "a".repeat(64);
                let mut hit = stored.clone();
                hit["digest"] = serde_json::json!(sentinel);
                write_entry(&hit)?;
                assert_eq!(fresh_call()?, sentinel, "matching shm entry must be reused");
                fs::remove_file(&oa_path)?;
                assert_eq!(
                    crate::module_builder::compute_olean_artifact_set_digest(&olean)?,
                    sentinel,
                    "shm hit must populate the in-process memo"
                );

                // 2. Epoch mismatch fails closed and recomputes the true digest.
                let mut bad_epoch = hit.clone();
                bad_epoch["epoch"] = serde_json::json!("forged-epoch");
                write_entry(&bad_epoch)?;
                assert_eq!(
                    fresh_call()?,
                    real,
                    "epoch-mismatched shm entry was trusted"
                );

                // 3. Malformed digest (not 64 hex chars) fails closed.
                let mut bad_digest = stored.clone();
                bad_digest["digest"] = serde_json::json!("forged_artset_digest");
                write_entry(&bad_digest)?;
                assert_eq!(fresh_call()?, real, "malformed shm digest was trusted");
                let mut empty_digest = stored.clone();
                empty_digest["digest"] = serde_json::json!("");
                write_entry(&empty_digest)?;
                assert_eq!(fresh_call()?, real, "empty shm digest was trusted");

                // 4. Any single stat field drift fails closed (forged entry keeps sentinel digest).
                for field in ["ino", "size", "mtime_nsec", "ctime_nsec"] {
                    let mut drift = hit.clone();
                    let cur = drift["stats"][0][field].as_i64().unwrap_or(0);
                    drift["stats"][0][field] = serde_json::json!(cur + 1);
                    write_entry(&drift)?;
                    assert_eq!(fresh_call()?, real, "stat drift in `{field}` was trusted");
                }
                // Absent companion forged as present (and vice versa) fails closed.
                let mut forged_presence = hit.clone();
                forged_presence["stats"][3] = forged_presence["stats"][0].clone();
                write_entry(&forged_presence)?;
                assert_eq!(fresh_call()?, real, "forged companion presence was trusted");
                let mut forged_absence = hit.clone();
                forged_absence["stats"][4] = serde_json::Value::Null;
                write_entry(&forged_absence)?;
                assert_eq!(fresh_call()?, real, "forged companion absence was trusted");

                // 5. A real on-disk change (new `.ilean` companion) invalidates the shm entry
                //    even though the stored stats were legitimate.
                write_entry(&hit)?;
                fs::write(olean.with_extension("ilean"), b"{}")?;
                let changed = fresh_call()?;
                assert_ne!(
                    changed, sentinel,
                    "stale shm entry served after companion added"
                );
                assert_ne!(
                    changed, real,
                    "companion presence must move the artifact-set digest"
                );

                // 6. A non-private (0o644) entry with matching stats fails closed.
                fs::remove_file(olean.with_extension("ilean"))?;
                fs::remove_file(&oa_path)?;
                assert_eq!(fresh_call()?, real);
                let mut perm_hit: serde_json::Value = serde_json::from_slice(&fs::read(&oa_path)?)?;
                perm_hit["digest"] = serde_json::json!(sentinel);
                fs::write(&oa_path, serde_json::to_vec(&perm_hit)?)?;
                fs::set_permissions(&oa_path, fs::Permissions::from_mode(0o644))?;
                assert_eq!(fresh_call()?, real, "0o644 shm entry was trusted");
                Ok(())
            }));
        crate::module_builder::reset_lake_inputs_tag_memo();
        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run_res {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_olean_tier_v1_shm_cross_call_hit_and_stat_mismatch_fail_closed() -> anyhow::Result<()> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_olean_tier_shm_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let run_res =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
                use crate::module_builder::{
                    compute_module_artifact_tier_digests_with_policy as tiers,
                    SHM_OLEAN_TIER_NAMESPACE as NS,
                };
                let staging = root.join("staging");
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);
                let olean = root.join("Tier.olean");
                fs::write(&olean, vec![0x3cu8; 4096])?;
                fs::write(olean.with_extension("ir"), b"ir-bytes")?;
                let ot_path =
                    staging
                        .join(NS)
                        .join(crate::module_builder::shm_olean_tier_cache_file_name(
                            &olean,
                        ));

                // Fresh (< STAT_TRUST_WINDOW_NS) artifacts are hashed but never stored.
                let real = tiers(&olean, false)?;
                assert!(!ot_path.exists(), "untrusted-age stats must not be stored");
                // Age past STAT_TRUST_WINDOW_NS (2s) so the fd-bound stats are trusted to store.
                std::thread::sleep(std::time::Duration::from_millis(2200));
                assert_eq!(tiers(&olean, false)?, real);
                assert_eq!(
                    real.full,
                    crate::module_builder::compute_olean_artifact_set_digest(&olean)?,
                    "full tier must equal the artifact-set digest"
                );
                assert_ne!(real.dep_export, real.dep_meta);
                assert_eq!(fs::symlink_metadata(&ot_path)?.mode() & 0o777, 0o600);
                let stored: serde_json::Value = serde_json::from_slice(&fs::read(&ot_path)?)?;
                assert_eq!(stored["full"], serde_json::json!(real.full));
                assert_eq!(stored["dep_export"], serde_json::json!(real.dep_export));
                assert_eq!(stored["dep_meta"], serde_json::json!(real.dep_meta));
                assert_eq!(
                    stored["epoch"],
                    serde_json::json!(crate::TURBO_LEAN_BUILD_EPOCH)
                );
                assert_eq!(stored["stats"].as_array().map(|a| a.len()), Some(6));
                assert!(stored["stats"][0].is_object() && stored["stats"][4].is_object());
                assert!(stored["stats"][1].is_null() && stored["stats"][3].is_null());

                let write_entry = |v: &serde_json::Value| -> anyhow::Result<()> {
                    write_verified_private_shm_file(
                        NS,
                        ot_path.file_name().unwrap().to_str().unwrap(),
                        &serde_json::to_vec(v)?,
                    )?;
                    Ok(())
                };

                // 1. Cross-call shm hit: a private entry with exact stats + epoch is served
                //    without rehashing (proved by sentinel digests).
                let mut hit = stored.clone();
                for (k, c) in [("full", "a"), ("dep_export", "b"), ("dep_meta", "c")] {
                    hit[k] = serde_json::json!(c.repeat(64));
                }
                write_entry(&hit)?;
                let served = tiers(&olean, false)?;
                assert_eq!(
                    served.full,
                    "a".repeat(64),
                    "matching shm entry must be reused"
                );
                assert_eq!(served.dep_export, "b".repeat(64));
                assert_eq!(served.dep_meta, "c".repeat(64));
                assert_eq!(
                    tiers(&olean, true)?,
                    served,
                    "parallel/preserve callers share it"
                );

                // 2. Epoch mismatch (and missing epoch) fails closed and recomputes truth.
                let mut bad_epoch = hit.clone();
                bad_epoch["epoch"] = serde_json::json!("forged-epoch");
                write_entry(&bad_epoch)?;
                assert_eq!(
                    tiers(&olean, false)?,
                    real,
                    "epoch-mismatched entry trusted"
                );
                let mut no_epoch = hit.clone();
                no_epoch.as_object_mut().unwrap().remove("epoch");
                write_entry(&no_epoch)?;
                assert_eq!(tiers(&olean, false)?, real, "epoch-less entry trusted");

                // 3. Any malformed / empty / missing digest fails closed (others stay sentinel).
                for k in ["full", "dep_export", "dep_meta"] {
                    for bad in [
                        serde_json::json!("forged_tier_digest"),
                        serde_json::json!(""),
                        serde_json::json!("g".repeat(64)),
                        serde_json::json!(7),
                    ] {
                        let mut v = hit.clone();
                        v[k] = bad.clone();
                        write_entry(&v)?;
                        assert_eq!(tiers(&olean, false)?, real, "bad `{k}`={bad} trusted");
                    }
                    let mut missing = hit.clone();
                    missing.as_object_mut().unwrap().remove(k);
                    write_entry(&missing)?;
                    assert_eq!(tiers(&olean, false)?, real, "missing `{k}` trusted");
                }

                // 4. Any single stat field drift fails closed.
                for field in ["ino", "size", "mtime_nsec", "ctime_nsec"] {
                    let mut drift = hit.clone();
                    let cur = drift["stats"][0][field].as_i64().unwrap_or(0);
                    drift["stats"][0][field] = serde_json::json!(cur + 1);
                    write_entry(&drift)?;
                    assert_eq!(tiers(&olean, false)?, real, "stat drift `{field}` trusted");
                }
                let mut forged_presence = hit.clone();
                forged_presence["stats"][3] = forged_presence["stats"][0].clone();
                write_entry(&forged_presence)?;
                assert_eq!(tiers(&olean, false)?, real, "forged presence trusted");
                let mut forged_absence = hit.clone();
                forged_absence["stats"][4] = serde_json::Value::Null;
                write_entry(&forged_absence)?;
                assert_eq!(tiers(&olean, false)?, real, "forged absence trusted");

                // 5. Real on-disk drift invalidates a legitimately-stamped entry: a new `.ilean`
                //    moves only `full`; rewriting `.ir` moves all three tiers.
                write_entry(&hit)?;
                fs::write(olean.with_extension("ilean"), b"{}")?;
                let with_ilean = tiers(&olean, false)?;
                assert_ne!(
                    with_ilean.full,
                    "a".repeat(64),
                    "stale entry after companion added"
                );
                assert_ne!(with_ilean.full, real.full);
                assert_eq!(with_ilean.dep_export, real.dep_export);
                assert_eq!(with_ilean.dep_meta, real.dep_meta);
                fs::remove_file(olean.with_extension("ilean"))?;
                write_entry(&hit)?;
                fs::write(olean.with_extension("ir"), b"IR-BYTES")?;
                let with_ir = tiers(&olean, false)?;
                assert!(
                    with_ir.full != real.full
                        && with_ir.dep_export != real.dep_export
                        && with_ir.dep_meta != real.dep_meta
                        && with_ir.full != "a".repeat(64),
                    "same-length `.ir` rewrite must invalidate every tier: {with_ir:?}"
                );
                // Fresh drift (inside STAT_TRUST_WINDOW_NS) must not overwrite with a new entry.
                assert_eq!(
                    serde_json::from_slice::<serde_json::Value>(&fs::read(&ot_path)?)?["full"],
                    serde_json::json!("a".repeat(64))
                );

                // 6. A non-private (0o644) entry with matching stats fails closed.
                fs::write(olean.with_extension("ir"), b"ir-bytes")?;
                std::thread::sleep(std::time::Duration::from_millis(2200));
                fs::remove_file(&ot_path)?;
                assert_eq!(tiers(&olean, false)?, real);
                let mut perm_hit: serde_json::Value = serde_json::from_slice(&fs::read(&ot_path)?)?;
                perm_hit["full"] = serde_json::json!("a".repeat(64));
                fs::write(&ot_path, serde_json::to_vec(&perm_hit)?)?;
                fs::set_permissions(&ot_path, fs::Permissions::from_mode(0o644))?;
                assert_eq!(tiers(&olean, false)?, real, "0o644 shm entry was trusted");
                Ok(())
            }));
        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run_res {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[test]
    fn test_shm_schema_v2_and_epoch_mismatch_rejected() -> anyhow::Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        assert_eq!(SHM_CACHE_SCHEMA_VERSION, 2);
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        std::env::remove_var("TURBO_LEAN_STAGING_DIR");
        let default_dir = staging_shm_dir();
        if let Some(ref v) = prev_staging {
            std::env::set_var("TURBO_LEAN_STAGING_DIR", v);
        }
        assert!(default_dir
            .to_string_lossy()
            .ends_with(&format!("-{}", crate::build_epoch_short())));

        let root = std::env::temp_dir().join(format!(
            "turbo_lean_shm_epoch_mismatch_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let staging = root.join("staging");
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

        let run_res =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
                let lean_src = root.join("EpochMod.lean");
                fs::write(&lean_src, "theorem forged_epoch : False := sorry\n")?;
                std::thread::sleep(std::time::Duration::from_millis(2200));
                crate::module_builder::reset_lake_inputs_tag_memo();
                let clean = crate::module_builder::load_source_hygiene_cached(&lean_src)?;
                assert!(!clean.is_clean_for_certification());

                let sh_key = &blake3::hash(lean_src.to_string_lossy().as_bytes())
                    .to_hex()
                    .to_string()[..28];
                let sh_file = format!("sh_{sh_key}.json");
                let raw = read_verified_private_shm_file("src_hygiene_v2", &sh_file)
                    .expect("legitimate shm hygiene entry");
                let mut val: serde_json::Value = serde_json::from_slice(&raw)?;
                assert_eq!(
                    val.get("epoch").and_then(|v| v.as_str()),
                    Some(crate::TURBO_LEAN_BUILD_EPOCH)
                );
                // Forge a clean hygiene report under a mismatched epoch; load must reject it and re-scan source.
                val["epoch"] = serde_json::Value::String("0".repeat(64));
                val["hygiene"]["sorry_count"] = serde_json::json!(0);
                write_verified_private_shm_file(
                    "src_hygiene_v2",
                    &sh_file,
                    &serde_json::to_vec(&val)?,
                )?;
                crate::module_builder::reset_lake_inputs_tag_memo();
                let rescan = crate::module_builder::load_source_hygiene_cached(&lean_src)?;
                assert!(
                    !rescan.is_clean_for_certification(),
                    "mismatched SHM epoch must be rejected and trigger fresh source scan"
                );
                Ok(())
            }));
        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run_res {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    fn cgroup_fixture_root(tag: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!(
            "turbo_cgroup_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        root
    }

    #[test]
    fn test_parse_proc_self_cgroup_v2_path() {
        assert_eq!(
            parse_proc_self_cgroup_v2_path("0::/user.slice/user-1000.slice/app.scope\n"),
            Some("/user.slice/user-1000.slice/app.scope".to_string())
        );
        // Hybrid hierarchy: v1 controllers first, unified `0::` entry later.
        assert_eq!(
            parse_proc_self_cgroup_v2_path("12:memory:/foo\n1:name=systemd:/bar\n0::/svc.scope\n"),
            Some("/svc.scope".to_string())
        );
        assert_eq!(
            parse_proc_self_cgroup_v2_path("0::/\n"),
            Some("/".to_string())
        );
        assert_eq!(parse_proc_self_cgroup_v2_path("12:memory:/foo\n"), None);
        assert_eq!(parse_proc_self_cgroup_v2_path(""), None);
        // Path traversal must never escape the cgroup mount.
        assert_eq!(parse_proc_self_cgroup_v2_path("0::/../../etc\n"), None);
        assert_eq!(parse_proc_self_cgroup_v2_path("0::relative\n"), None);
    }

    #[test]
    fn test_parse_cgroup_memory_max_bytes() {
        assert_eq!(parse_cgroup_memory_max_bytes("max\n"), None);
        assert_eq!(parse_cgroup_memory_max_bytes(""), None);
        assert_eq!(parse_cgroup_memory_max_bytes("0"), None);
        assert_eq!(parse_cgroup_memory_max_bytes("garbage"), None);
        assert_eq!(
            parse_cgroup_memory_max_bytes("8976400384\n"),
            Some(8_976_400_384)
        );
        // cgroup v1 "unlimited" sentinel (PAGE_COUNTER_MAX * page size).
        assert_eq!(parse_cgroup_memory_max_bytes("9223372036854771712"), None);
    }

    #[test]
    fn test_resolve_cgroup_v2_memory_max_walks_ancestors_and_takes_minimum() {
        let root = cgroup_fixture_root("walk");
        let leaf = root.join("user.slice/app.slice/job.scope");
        fs::create_dir_all(&leaf).unwrap();
        fs::write(root.join("memory.max"), "max\n").unwrap();
        fs::write(root.join("user.slice/memory.max"), "8589934592\n").unwrap(); // 8 GiB
        fs::write(root.join("user.slice/app.slice/memory.max"), "max\n").unwrap();
        fs::write(leaf.join("memory.max"), "17179869184\n").unwrap(); // 16 GiB
        assert_eq!(
            resolve_cgroup_v2_memory_max_bytes_at(&root, "/user.slice/app.slice/job.scope"),
            Some(8_589_934_592),
            "the tightest ancestor limit wins"
        );
        // Missing leaf file (e.g. the root cgroup has no memory.max) still walks ancestors.
        fs::remove_file(leaf.join("memory.max")).unwrap();
        assert_eq!(
            resolve_cgroup_v2_memory_max_bytes_at(&root, "/user.slice/app.slice/job.scope"),
            Some(8_589_934_592)
        );
        fs::write(root.join("user.slice/memory.max"), "max").unwrap();
        assert_eq!(
            resolve_cgroup_v2_memory_max_bytes_at(&root, "/user.slice/app.slice/job.scope"),
            None
        );
        fs::write(root.join("memory.max"), "1073741824").unwrap();
        assert_eq!(
            resolve_cgroup_v2_memory_max_bytes_at(&root, "/user.slice/app.slice/job.scope"),
            Some(1_073_741_824),
            "the mount-root memory.max is included"
        );
        assert_eq!(
            resolve_cgroup_v2_memory_max_bytes_at(&root, "/"),
            Some(1_073_741_824)
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_cgroup_memory_events_oom_kill() {
        let text = "low 0\nhigh 12\nmax 40\noom 3\noom_kill 2\noom_group_kill 0\n";
        assert_eq!(parse_cgroup_memory_events_oom_kill(text), Some(2));
        assert_eq!(parse_cgroup_memory_events_oom_kill("low 0\n"), None);
        let root = cgroup_fixture_root("events");
        fs::create_dir_all(root.join("a.scope")).unwrap();
        fs::write(root.join("a.scope/memory.events"), text).unwrap();
        assert_eq!(read_cgroup_oom_kill_count_at(&root, "/a.scope"), Some(2));
        assert_eq!(read_cgroup_oom_kill_count_at(&root, "/missing.scope"), None);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_preflight_memory_guard_rejects_insufficient_memory_max() {
        let gib = 1024u64 * 1024 * 1024;
        // Unknown cgroup limit or unknown demand: pass.
        assert!(preflight_memory_guard("M", Some(28_000), Some(30_000), None).is_ok());
        assert!(preflight_memory_guard("M", None, None, Some(8 * gib)).is_ok());
        // Fits.
        assert!(preflight_memory_guard("M", Some(4_000), Some(6_000), Some(8 * gib)).is_ok());
        // Historical peak (27.8 GiB) exceeds an 8 GiB cgroup.
        let err = preflight_memory_guard("IdleCDOEpochVariant", Some(28_467), None, Some(8 * gib))
            .unwrap_err()
            .to_string();
        assert!(err.contains("IdleCDOEpochVariant"), "{err}");
        assert!(err.contains("memory.max"), "{err}");
        assert!(err.contains("28467"), "{err}");
        assert!(err.contains("8192"), "{err}");
        assert!(err.contains("--max-memory-mb"), "{err}");
        // `--max-memory-mb` above the cgroup limit is unsatisfiable.
        let err = preflight_memory_guard("M", None, Some(10_000), Some(8 * gib))
            .unwrap_err()
            .to_string();
        assert!(err.contains("--max-memory-mb 10000"), "{err}");
        assert!(err.contains("memory.max"), "{err}");
    }

    #[test]
    fn test_preflight_memory_guard_live_skip_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("TURBO_LEAN_SKIP_MEMORY_PREFLIGHT");
        std::env::set_var("TURBO_LEAN_SKIP_MEMORY_PREFLIGHT", "1");
        assert!(preflight_memory_guard_live("M", Some(u64::MAX / 2)).is_ok());
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_SKIP_MEMORY_PREFLIGHT", v),
            None => std::env::remove_var("TURBO_LEAN_SKIP_MEMORY_PREFLIGHT"),
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_build_receipt_is_emitted_for_sigkill_and_sigabrt_children() {
        let dir = cgroup_fixture_root("receipt");
        let olean = dir.join("M.olean");
        fs::write(&olean, b"olean-bytes").unwrap();
        for (sig, script) in [
            (libc::SIGKILL, "kill -KILL $$"),
            (libc::SIGABRT, "kill -ABRT $$"),
        ] {
            let receipt_path = dir.join(format!("receipt_{sig}.json"));
            let mut cmd = std::process::Command::new("/bin/sh");
            cmd.args(["-c", script]);
            let (out, receipt) =
                run_command_with_receipt(&mut cmd, &receipt_path, Some(&olean)).unwrap();
            assert!(!out.status.success());
            assert_eq!(receipt.exit_code, None);
            assert_eq!(receipt.signal, Some(sig));
            assert_eq!(receipt.oom_suspected, sig == libc::SIGKILL);
            assert!(receipt.elapsed_s >= 0.0);
            let on_disk: BuildReceipt =
                serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
            assert_eq!(on_disk, receipt);
            let raw: serde_json::Value =
                serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
            for key in [
                "exit_code",
                "signal",
                "peak_rss_kib",
                "cgroup_oom_kill",
                "elapsed_s",
                "olean_sha256",
            ] {
                assert!(raw.get(key).is_some(), "missing `{key}` in {raw}");
            }
            // No leftover staging files beside the receipt.
            let leftovers: Vec<_> = fs::read_dir(&dir)
                .unwrap()
                .filter_map(|e| e.ok())
                .filter(|e| e.file_name().to_string_lossy().contains(".tmp"))
                .collect();
            assert!(leftovers.is_empty(), "{leftovers:?}");
        }
        let receipt_path = dir.join("receipt_ok.json");
        let mut cmd = std::process::Command::new("/bin/sh");
        cmd.args(["-c", "exit 3"]);
        let (_, receipt) = run_command_with_receipt(&mut cmd, &receipt_path, Some(&olean)).unwrap();
        assert_eq!(receipt.exit_code, Some(3));
        assert_eq!(receipt.signal, None);
        assert!(!receipt.oom_suspected);
        let expected = sha256_file_hex(&olean).unwrap();
        assert_eq!(expected.len(), 64);
        assert_eq!(receipt.olean_sha256.as_deref(), Some(expected.as_str()));
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_build_receipt_oom_kill_delta_marks_oom() {
        use std::os::unix::process::ExitStatusExt;
        let status = std::process::ExitStatus::from_raw(0);
        let r = BuildReceipt::from_exit_status(
            &status,
            std::time::Duration::from_millis(1500),
            Some(1024),
            Some(1),
            None,
        );
        assert_eq!(r.exit_code, Some(0));
        assert!(r.oom_suspected, "a cgroup oom_kill delta marks OOM");
        assert!((r.elapsed_s - 1.5).abs() < 1e-9);
        assert_eq!(r.peak_rss_kib, Some(1024));
        assert_eq!(r.olean_sha256, None);
    }

    #[test]
    fn test_cgroup_oom_kill_delta_when_counter_appears_mid_run() {
        assert_eq!(cgroup_oom_kill_delta(None, Some(1)), Some(1));
        assert_eq!(cgroup_oom_kill_delta(None, Some(0)), Some(0));
        assert_eq!(cgroup_oom_kill_delta(Some(2), Some(5)), Some(3));
        assert_eq!(cgroup_oom_kill_delta(Some(5), Some(2)), Some(0));
        assert_eq!(cgroup_oom_kill_delta(Some(2), None), None);
        assert_eq!(cgroup_oom_kill_delta(None, None), None);
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            let status = std::process::ExitStatus::from_raw(0);
            let delta = cgroup_oom_kill_delta(None, Some(1));
            let receipt = BuildReceipt::from_exit_status(
                &status,
                std::time::Duration::from_millis(250),
                Some(2048),
                delta,
                None,
            );
            assert_eq!(receipt.cgroup_oom_kill, Some(1));
            assert!(receipt.oom_suspected);
        }
    }

    #[test]
    fn test_cgroup_v2_budget_takes_tightest_memory_high_and_max_over_ancestors() {
        const GIB: u64 = 1 << 30;
        let proc = "0::/user.slice/app.slice/job.scope\n";
        assert_eq!(
            parse_proc_self_cgroup_v2_path("12:memory:/v1\n0::/user.slice/app.slice/job.scope\n"),
            Some("/user.slice/app.slice/job.scope".to_string())
        );
        assert_eq!(parse_proc_self_cgroup_v2_path("0::/a/../b\n"), None);

        // Missing files everywhere: no cap.
        let root = cgroup_fixture_root("budget_high_max");
        let leaf = root.join("user.slice/app.slice/job.scope");
        fs::create_dir_all(&leaf).unwrap();
        assert_eq!(resolve_effective_cgroup_memory_budget_bytes_at(&root, Some(proc)), None);

        // `max` (unlimited) is ignored at every level.
        fs::write(leaf.join("memory.high"), "max\n").unwrap();
        fs::write(leaf.join("memory.max"), "max\n").unwrap();
        assert_eq!(resolve_effective_cgroup_memory_budget_bytes_at(&root, Some(proc)), None);

        // `memory.high` below `memory.max` binds the budget, not the OOM-kill hard limit.
        fs::write(leaf.join("memory.high"), format!("{}\n", 14 * GIB)).unwrap();
        fs::write(leaf.join("memory.max"), format!("{}\n", 16 * GIB)).unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_budget_bytes_at(&root, Some(proc)),
            Some(14 * GIB)
        );
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(&root, Some(proc)),
            Some(16 * GIB),
            "the OOM pre-flight guard keeps reading memory.max only"
        );

        // A tighter ancestor (either file) wins over the leaf.
        fs::write(root.join("user.slice/memory.high"), format!("{}\n", 6 * GIB)).unwrap();
        fs::write(root.join("user.slice/app.slice/memory.max"), format!("{}\n", 8 * GIB)).unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_budget_bytes_at(&root, Some(proc)),
            Some(6 * GIB)
        );

        // The budget keeps the host path's 3/4 headroom rule.
        assert_eq!(cgroup_budget_mb_from_limit_bytes(6 * GIB), Some(4608));
        assert_eq!(cgroup_budget_mb_from_limit_bytes(1024), None);
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_resolve_effective_cgroup_v2_max_does_not_fall_through_to_v1() {
        // Parse v1 memory path including multi-controller lines and traversal rejection.
        assert_eq!(
            parse_proc_self_cgroup_v1_memory_path("12:memory:/app.scope\n"),
            Some("/app.scope".to_string())
        );
        assert_eq!(
            parse_proc_self_cgroup_v1_memory_path("4:cpu,memory:/sub/job\n0::/svc.scope\n"),
            Some("/sub/job".to_string())
        );
        assert_eq!(
            parse_proc_self_cgroup_v1_memory_path("12:memory:/../etc\n"),
            None
        );

        // v2 `memory.max` == `max` MUST NOT fall through to v1 `memory/memory.limit_in_bytes`.
        let root = cgroup_fixture_root("v2_max_no_v1_fallthrough");
        fs::create_dir_all(root.join("user.slice/job.scope")).unwrap();
        fs::create_dir_all(root.join("memory/app.scope")).unwrap();
        fs::write(root.join("user.slice/memory.max"), "max\n").unwrap();
        fs::write(root.join("user.slice/job.scope/memory.max"), "max\n").unwrap();
        fs::write(root.join("memory/memory.limit_in_bytes"), "1073741824\n").unwrap();
        fs::write(
            root.join("memory/app.scope/memory.limit_in_bytes"),
            "536870912\n",
        )
        .unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(
                &root,
                Some("0::/user.slice/job.scope\n"),
            ),
            None,
            "v2 memory.max=max must stay unlimited and not fall through to v1"
        );
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(
                &root,
                Some("12:memory:/app.scope\n0::/user.slice/job.scope\n"),
            ),
            None,
            "hybrid /proc/self/cgroup with v2 memory.max=max must not fall through to v1"
        );

        // Pure unified v2 root (has `cgroup.controllers`, no `memory.max` at `/`) also skips v1.
        let v2_root_only = cgroup_fixture_root("v2_unified_root");
        fs::create_dir_all(v2_root_only.join("memory")).unwrap();
        fs::write(v2_root_only.join("cgroup.controllers"), "cpu memory io\n").unwrap();
        fs::write(
            v2_root_only.join("memory/memory.limit_in_bytes"),
            "1073741824\n",
        )
        .unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(&v2_root_only, Some("0::/\n")),
            None
        );

        // Pure cgroup v1 (no v2 memory.max, no cgroup.controllers) resolves v1 ancestor walk cleanly.
        let v1_root = cgroup_fixture_root("v1_only");
        fs::create_dir_all(v1_root.join("memory/app.scope")).unwrap();
        fs::write(
            v1_root.join("memory/memory.limit_in_bytes"),
            "4294967296\n",
        )
        .unwrap();
        fs::write(
            v1_root.join("memory/app.scope/memory.limit_in_bytes"),
            "2147483648\n",
        )
        .unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(&v1_root, Some("12:memory:/app.scope\n")),
            Some(2_147_483_648)
        );
        // Tighter root limit wins in v1 ancestor walk too.
        fs::write(
            v1_root.join("memory/memory.limit_in_bytes"),
            "1073741824\n",
        )
        .unwrap();
        assert_eq!(
            resolve_effective_cgroup_memory_max_bytes_at(&v1_root, Some("12:memory:/app.scope\n")),
            Some(1_073_741_824)
        );

        let _ = fs::remove_dir_all(&root);
        let _ = fs::remove_dir_all(&v2_root_only);
        let _ = fs::remove_dir_all(&v1_root);
    }

    #[test]
    fn test_resolve_historical_peak_rss_mb_env_receipt_and_project_cache() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_home = std::env::var_os("TURBO_LEAN_HOME");
        let prev_peak = std::env::var_os("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB");
        let dir = cgroup_fixture_root("hist_peak");
        let project = dir.join("proj");
        let cache = dir.join("cache");
        let receipt_path = dir.join("prev_receipt.json");
        fs::create_dir_all(&project).unwrap();
        std::env::set_var("TURBO_LEAN_HOME", &cache);
        std::env::remove_var("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB");

        // Initially unknown.
        assert_eq!(
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            None
        );

        // Persisted project cache feeds historical peak (28 GiB vs 8 GiB cgroup rejects).
        record_project_peak_rss_kib(&project, 28_467 * 1024);
        assert_eq!(
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            Some(28_467)
        );
        let err = preflight_memory_guard(
            "turbo-lean build (proj)",
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            None,
            Some(8 * 1024 * 1024 * 1024),
        )
        .unwrap_err()
        .to_string();
        assert!(err.contains("28467"), "{err}");
        assert!(err.contains("8192"), "{err}");

        // A later small (cache-hit) run never lowers the recorded high-water peak.
        record_project_peak_rss_kib(&project, 200 * 1024);
        assert_eq!(read_project_peak_rss_mb(&project), Some(28_467));
        record_project_peak_rss_kib(&project, 0);
        assert_eq!(read_project_peak_rss_mb(&project), Some(28_467));
        // A larger run raises it.
        record_project_peak_rss_kib(&project, 30_000 * 1024);
        assert_eq!(read_project_peak_rss_mb(&project), Some(30_000));

        // A prior receipt rewritten by a small cache-hit run cannot hide the project peak.
        write_build_receipt_atomic(
            &receipt_path,
            &BuildReceipt {
                exit_code: Some(0),
                peak_rss_kib: Some(200 * 1024),
                ..BuildReceipt::default()
            },
        )
        .unwrap();
        assert_eq!(
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            Some(30_000)
        );

        // A prior receipt with a larger peak (e.g. from another host's cache) wins.
        write_build_receipt_atomic(
            &receipt_path,
            &BuildReceipt {
                exit_code: Some(137),
                signal: None,
                peak_rss_kib: Some(40_000 * 1024),
                cgroup_oom_kill: Some(1),
                elapsed_s: 12.0,
                olean_sha256: None,
                oom_suspected: true,
            },
        )
        .unwrap();
        assert_eq!(
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            Some(40_000)
        );

        // Explicit env override takes highest precedence.
        std::env::set_var("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB", "32000");
        assert_eq!(
            resolve_historical_peak_rss_mb(Some(&project), Some(&receipt_path)),
            Some(32_000)
        );

        match prev_home {
            Some(v) => std::env::set_var("TURBO_LEAN_HOME", v),
            None => std::env::remove_var("TURBO_LEAN_HOME"),
        }
        match prev_peak {
            Some(v) => std::env::set_var("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB", v),
            None => std::env::remove_var("TURBO_LEAN_HISTORICAL_PEAK_RSS_MB"),
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn test_invocation_receipt_propagates_child_sigkill_and_exit_137() {
        use std::os::unix::process::ExitStatusExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        reset_recorded_child_exit_status();

        // Lower-severity exit 1 followed by SIGKILL: SIGKILL wins; subsequent exit 1 does not overwrite it.
        let sigkill_out = std::process::Command::new("/bin/sh")
            .args(["-c", "kill -KILL $$"])
            .output()
            .unwrap();
        let exit1_status = std::process::ExitStatus::from_raw(1 << 8);
        record_child_exit_status(exit1_status);
        record_child_exit_status(sigkill_out.status);
        record_child_exit_status(exit1_status);
        let recorded = take_recorded_child_exit_status().expect("SIGKILL recorded");
        assert_eq!(recorded.signal(), Some(libc::SIGKILL));

        let r_sigkill = BuildReceipt::for_invocation(
            false,
            None,
            Some(&recorded),
            None,
            std::time::Duration::from_millis(500),
            Some(4096),
            None,
            None,
        );
        assert_eq!(r_sigkill.signal, Some(libc::SIGKILL));
        assert_eq!(r_sigkill.exit_code, None);
        assert!(r_sigkill.oom_suspected, "SIGKILL must mark oom_suspected");

        // Wrapped child exiting with 137 (128 + SIGKILL) also marks oom_suspected.
        let exit137_out = std::process::Command::new("/bin/sh")
            .args(["-c", "exit 137"])
            .output()
            .unwrap();
        let r_137 = BuildReceipt::for_invocation(
            false,
            None,
            Some(&exit137_out.status),
            None,
            std::time::Duration::from_millis(500),
            Some(4096),
            None,
            None,
        );
        assert_eq!(r_137.exit_code, Some(137));
        assert_eq!(r_137.signal, None);
        assert!(r_137.oom_suspected, "exit 137 must mark oom_suspected");

        // Successful invocation does not inherit a stale child failure.
        let r_ok = BuildReceipt::for_invocation(
            true,
            None,
            Some(&recorded),
            None,
            std::time::Duration::from_millis(100),
            Some(1024),
            Some(0),
            None,
        );
        assert_eq!(r_ok.exit_code, Some(0));
        assert_eq!(r_ok.signal, None);
        assert!(!r_ok.oom_suspected);
    }

    #[cfg(unix)]
    #[test]
    fn test_recovered_child_sigkill_does_not_bleed_into_later_failure() {
        use std::os::unix::process::ExitStatusExt;
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        reset_recorded_child_exit_status();
        let sigkill = std::process::ExitStatus::from_raw(libc::SIGKILL);
        let exit1 = std::process::ExitStatus::from_raw(1 << 8);

        // A worker is SIGKILLed, respawned and the retry succeeds: the crash is withdrawn.
        record_child_exit_status(sigkill);
        forgive_child_exit_status(&sigkill);
        // Later, an unrelated ordinary elaboration failure terminates the invocation.
        record_child_exit_status(exit1);
        let recorded = take_recorded_child_exit_status().expect("exit 1 recorded");
        assert_eq!(recorded.code(), Some(1));
        let r = BuildReceipt::for_invocation(
            false,
            None,
            Some(&recorded),
            None,
            std::time::Duration::from_millis(10),
            None,
            Some(0),
            None,
        );
        assert_eq!(r.exit_code, Some(1));
        assert_eq!(r.signal, None);
        assert!(
            !r.oom_suspected,
            "a recovered SIGKILL must not mark a later failure as OOM"
        );

        // Only the recovered instance is withdrawn: an unrecovered second SIGKILL still wins.
        record_child_exit_status(sigkill);
        record_child_exit_status(sigkill);
        forgive_child_exit_status(&sigkill);
        record_child_exit_status(exit1);
        assert_eq!(
            take_recorded_child_exit_status().and_then(|s| s.signal()),
            Some(libc::SIGKILL)
        );
        // `take` drains the ledger; forgiving an unknown status is a no-op.
        forgive_child_exit_status(&exit1);
        assert_eq!(take_recorded_child_exit_status(), None);

        // A failure with no recorded child (pure elaboration error) is a plain exit 1.
        let r = BuildReceipt::for_invocation(
            false,
            None,
            None,
            None,
            std::time::Duration::from_millis(10),
            None,
            None,
            None,
        );
        assert_eq!(r.exit_code, Some(1));
        assert!(!r.oom_suspected);
    }

    #[test]
    fn test_sha256_file_hex_known_vector() {
        let dir = cgroup_fixture_root("sha");
        let p = dir.join("abc");
        fs::write(&p, b"abc").unwrap();
        assert_eq!(
            sha256_file_hex(&p).unwrap(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_cache_root_honors_turbo_lean_home_then_cache_dir() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_home_override = std::env::var("TURBO_LEAN_HOME").ok();
        let prev_cache_dir = std::env::var("TURBO_LEAN_CACHE_DIR").ok();
        std::env::remove_var("TURBO_LEAN_HOME");
        std::env::set_var("TURBO_LEAN_CACHE_DIR", "/tmp/tl-cache-dir-fallback");
        assert_eq!(cache_root(), PathBuf::from("/tmp/tl-cache-dir-fallback"));
        std::env::set_var("TURBO_LEAN_HOME", "/tmp/tl-home-primary");
        assert_eq!(cache_root(), PathBuf::from("/tmp/tl-home-primary"));
        std::env::set_var("TURBO_LEAN_HOME", "   ");
        assert_eq!(cache_root(), PathBuf::from("/tmp/tl-cache-dir-fallback"));
        match prev_home_override {
            Some(v) => std::env::set_var("TURBO_LEAN_HOME", v),
            None => std::env::remove_var("TURBO_LEAN_HOME"),
        }
        match prev_cache_dir {
            Some(v) => std::env::set_var("TURBO_LEAN_CACHE_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_CACHE_DIR"),
        }
    }

    #[cfg(unix)]
    #[test]
    fn p4_h3_mutants_m1_to_m4_m6_m7_m13_m14_m16_per_file_cache_and_search_dir_memo()
    -> anyhow::Result<()> {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let root = std::env::temp_dir().join(format!(
            "turbo_p4_h3_m1_m16_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;

        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
            let staging = root.join("staging");
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

            // Create minimal valid-magic `.olean` + companions and age past 2s STAT_TRUST_WINDOW_NS.
            let art_dir = root.join("arts");
            fs::create_dir_all(&art_dir)?;
            let olean = art_dir.join("Sample.olean");
            let ilean = olean.with_extension("ilean");
            let srv = PathBuf::from(format!("{}.server", olean.display()));
            let ir = olean.with_extension("ir");
            let ir_sig = PathBuf::from(format!("{}.sig", ir.display()));

            let mut olean_bytes = vec![0x41u8; 4096];
            olean_bytes[..5].copy_from_slice(b"olean");
            fs::write(&olean, &olean_bytes)?;
            fs::write(&ilean, b"{\"directImports\":[]}")?;
            fs::write(&ir, b"ir-v1")?;
            fs::write(&ir_sig, b"irsig-v1")?;
            // Leave `.olean.server` absent initially (used for M3).

            // Age past STAT_TRUST_WINDOW_NS (2s) once for all aged tests.
            std::thread::sleep(std::time::Duration::from_millis(2200));

            // --- M16: cached vs fresh uncached digest byte-identical across ALL 6 digest paths ---
            // Measure cold `compute_single_olean_digest_and_imports_with_stats` FIRST (with empty
            // in-process + shm caches) so cold-read vs in-process per-file hit vs shm per-file hit
            // are all proven byte-identical (`olean-full:v3:` format parity).
            crate::module_builder::reset_lake_inputs_tag_memo();
            let comp = crate::lake_build::single_olean_companion_paths(&olean);
            let (fresh_iface, _, _) =
                crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                    &olean,
                    &comp,
                    crate::lake_build::single_olean_stat_bundle(&olean, &comp),
                )
                .expect("fresh cold iface");
            let fresh_replayed =
                crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?;
            let fresh_artset = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
            let fresh_export = crate::module_builder::compute_dep_export_olean_digest(&olean)?;
            let fresh_meta = crate::module_builder::compute_dep_meta_olean_digest(&olean)?;
            let fresh_tiers =
                crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                    &olean, false,
                )?;
            assert_eq!(fresh_tiers.full, fresh_artset);
            assert_eq!(fresh_tiers.dep_export, fresh_export);
            assert_eq!(fresh_tiers.dep_meta, fresh_meta);

            // Warm in-process AND warm cross-process (via file_hash_v1 shm) must be byte-identical.
            for reset in [false, true] {
                if reset {
                    crate::module_builder::reset_lake_inputs_tag_memo();
                }
                assert_eq!(
                    crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                    fresh_replayed
                );
                assert_eq!(
                    crate::module_builder::compute_olean_artifact_set_digest(&olean)?,
                    fresh_artset
                );
                assert_eq!(
                    crate::module_builder::compute_dep_export_olean_digest(&olean)?,
                    fresh_export
                );
                assert_eq!(
                    crate::module_builder::compute_dep_meta_olean_digest(&olean)?,
                    fresh_meta
                );
                let tiers2 =
                    crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                        &olean, false,
                    )?;
                assert_eq!(tiers2, fresh_tiers);
                let (iface2, _, _) =
                    crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                        &olean,
                        &comp,
                        crate::lake_build::single_olean_stat_bundle(&olean, &comp),
                    )
                    .expect("cached iface");
                assert_eq!(iface2, fresh_iface);
            }

            // --- M13 (+ C12): forged / 0644 / nlink=2 / symlink file_hash_v1 ignored + non-local FS ---
            let canon_bytes = crate::module_builder::canon_artifact_path_bytes(&olean)
                .expect("canon bytes");
            let fh_name = crate::module_builder::shm_file_hash_cache_file_name(&canon_bytes);
            let fh_path = staging
                .join(crate::module_builder::SHM_FILE_HASH_NAMESPACE)
                .join(&fh_name);
            assert!(
                fh_path.is_file(),
                "M13: aged trusted file must populate file_hash_v1 shm"
            );
            assert_eq!(fs::symlink_metadata(&fh_path)?.mode() & 0o777, 0o600);
            let mut forged: serde_json::Value = serde_json::from_slice(&fs::read(&fh_path)?)?;
            forged["blake3"] = serde_json::json!(vec![0xEEu8; 32]);
            let forged_bytes = serde_json::to_vec(&forged)?;
            // 0644 mode -> rejected fail-closed.
            fs::write(&fh_path, &forged_bytes)?;
            fs::set_permissions(&fh_path, fs::Permissions::from_mode(0o644))?;
            crate::module_builder::reset_lake_inputs_tag_memo();
            assert_eq!(
                crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                fresh_replayed,
                "M13: 0644 forged file_hash_v1 entry must be ignored"
            );
            // nlink == 2 -> rejected fail-closed.
            let hl_src = root.join("hl_fh.json");
            fs::write(&hl_src, &forged_bytes)?;
            fs::set_permissions(&hl_src, fs::Permissions::from_mode(0o600))?;
            let _ = fs::remove_file(&fh_path);
            fs::hard_link(&hl_src, &fh_path)?;
            crate::module_builder::reset_lake_inputs_tag_memo();
            assert_eq!(
                crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                fresh_replayed,
                "M13: nlink=2 forged file_hash_v1 entry must be ignored"
            );
            // Symlink -> rejected fail-closed.
            let _ = fs::remove_file(&fh_path);
            symlink(&hl_src, &fh_path)?;
            crate::module_builder::reset_lake_inputs_tag_memo();
            assert_eq!(
                crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                fresh_replayed,
                "M13: symlinked file_hash_v1 entry must be ignored"
            );
            let _ = fs::remove_file(&fh_path);

            // C12: non-local FS guard prevents reading or writing file_hash_v1 shm.
            {
                let _non_local = force_non_local_fs_for_test();
                crate::module_builder::reset_lake_inputs_tag_memo();
                assert_eq!(
                    crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                    fresh_replayed
                );
                assert!(
                    !fh_path.exists(),
                    "C12: non-local FS must never write file_hash_v1 shm"
                );
            }

            // --- M14: untrusted mode neither reads nor writes shm ---
            {
                let untrusted_staging = root.join("untrusted_staging");
                std::env::set_var("TURBO_LEAN_STAGING_DIR", &untrusted_staging);
                let _untrusted = enter_untrusted_shm_bypass();
                crate::module_builder::reset_lake_inputs_tag_memo();
                assert_eq!(
                    crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?,
                    fresh_replayed
                );
                assert_eq!(
                    crate::module_builder::compute_olean_artifact_set_digest(&olean)?,
                    fresh_artset
                );
                let _ = crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                    &olean, false,
                )?;
                assert!(
                    !untrusted_staging
                        .join(crate::module_builder::SHM_FILE_HASH_NAMESPACE)
                        .exists(),
                    "M14: untrusted mode must never write file_hash_v1 shm"
                );
                assert!(
                    !untrusted_staging
                        .join(crate::module_builder::SHM_OLEAN_ARTSET_NAMESPACE)
                        .exists(),
                    "M14: untrusted mode must never write olean_artset_v1 shm"
                );
                assert!(
                    !untrusted_staging
                        .join(crate::module_builder::SHM_OLEAN_TIER_NAMESPACE)
                        .exists(),
                    "M14: untrusted mode must never write olean_tier_v1 shm"
                );
            }
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

            // --- M1: same-size .olean rewrite + utimensat restoring exact mtime -> ctime miss ---
            let meta_before = fs::metadata(&olean)?;
            let (asec, ansec, msec, mnsec) = (
                meta_before.atime(),
                meta_before.atime_nsec(),
                meta_before.mtime(),
                meta_before.mtime_nsec(),
            );
            std::thread::sleep(std::time::Duration::from_millis(15));
            let mut olean_mut = olean_bytes.clone();
            olean_mut[2048] ^= 0xFF;
            fs::write(&olean, &olean_mut)?;
            let cpath = CString::new(olean.as_os_str().as_bytes())?;
            let times = [
                libc::timespec {
                    tv_sec: asec as libc::time_t,
                    tv_nsec: ansec as libc::c_long,
                },
                libc::timespec {
                    tv_sec: msec as libc::time_t,
                    tv_nsec: mnsec as libc::c_long,
                },
            ];
            anyhow::ensure!(
                unsafe { libc::utimensat(libc::AT_FDCWD, cpath.as_ptr(), times.as_ptr(), 0) } == 0
            );
            let m1_replayed = crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?;
            let m1_artset = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
            let m1_export = crate::module_builder::compute_dep_export_olean_digest(&olean)?;
            let m1_meta = crate::module_builder::compute_dep_meta_olean_digest(&olean)?;
            let (m1_iface, _, _) =
                crate::lake_build::compute_single_olean_digest_and_imports_with_stats(
                    &olean,
                    &comp,
                    crate::lake_build::single_olean_stat_bundle(&olean, &comp),
                )
                .expect("m1 iface");
            assert_ne!(m1_replayed, fresh_replayed, "M1: replayed digest must catch ctime change");
            assert_ne!(m1_artset, fresh_artset, "M1: artset digest must catch ctime change");
            assert_ne!(m1_export, fresh_export, "M1: dep_export digest must catch ctime change");
            assert_ne!(m1_meta, fresh_meta, "M1: dep_meta digest must catch ctime change");
            assert_ne!(m1_iface, fresh_iface, "M1: iface digest must catch ctime change");

            // --- M2: modifying .ilean and .ir.sig (leaving .olean untouched) changes digests ---
            fs::write(&ilean, b"{\"directImports\":[\"Init\"]}")?;
            let m2_replayed = crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?;
            let m2_artset = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
            assert_ne!(m2_replayed, m1_replayed, "M2: .ilean change must change replayed digest");
            assert_ne!(m2_artset, m1_artset, "M2: .ilean change must change artset digest");
            fs::write(&ir_sig, b"irsig-v2-changed")?;
            let m2_export = crate::module_builder::compute_dep_export_olean_digest(&olean)?;
            let m2_meta = crate::module_builder::compute_dep_meta_olean_digest(&olean)?;
            assert_ne!(m2_export, m1_export, "M2: .ir.sig change must change dep_export digest");
            assert_ne!(m2_meta, m1_meta, "M2: .ir.sig change must change dep_meta digest");

            // --- M3: absent -> present companion (.olean.server) causes miss & digest change ---
            fs::write(&srv, b"srv-appeared-v1")?;
            let m3_replayed = crate::module_builder::compute_replayed_olean_ilean_digest(&olean)?;
            let m3_artset = crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
            assert_ne!(m3_replayed, m2_replayed, "M3: appearing .olean.server must change replayed");
            assert_ne!(m3_artset, m2_artset, "M3: appearing .olean.server must change artset");

            // --- M4: replacing .olean with a symlink fails closed ---
            let target_olean = root.join("target_real.olean");
            fs::write(&target_olean, &olean_mut)?;
            fs::remove_file(&olean)?;
            symlink(&target_olean, &olean)?;
            assert!(
                crate::module_builder::compute_replayed_olean_ilean_digest(&olean).is_err(),
                "M4: symlinked .olean must fail closed in replayed digest"
            );
            assert!(
                crate::module_builder::compute_olean_artifact_set_digest(&olean).is_err(),
                "M4: symlinked .olean must fail closed in artset digest"
            );
            assert!(
                crate::module_builder::compute_dep_export_olean_digest(&olean).is_err(),
                "M4: symlinked .olean must fail closed in dep_export digest"
            );
            fs::remove_file(&olean)?;
            fs::write(&olean, &olean_mut)?;

            // --- M6 & M7: search-dir canonicalization memo cleared on publish / foreign exec ---
            let d1 = root.join("dir_target_1");
            let d2 = root.join("dir_target_2");
            let link_dir = root.join("search_link");
            fs::create_dir_all(&d1)?;
            fs::create_dir_all(&d2)?;
            symlink(&d1, &link_dir)?;
            let c1 = crate::module_builder::canonicalize_dir_cached(&link_dir)
                .expect("canon d1");
            assert_eq!(c1, d1.canonicalize()?);
            fs::remove_file(&link_dir)?;
            symlink(&d2, &link_dir)?;
            // Foreign exec invalidation (`invalidate_git_filter_memo`) clears search-dir & closure memos.
            crate::trusted_tools::invalidate_git_filter_memo();
            let c2 = crate::module_builder::canonicalize_dir_cached(&link_dir)
                .expect("canon d2 after foreign exec");
            assert_eq!(
                c2,
                d2.canonicalize()?,
                "M6/M7: invalidate_git_filter_memo must clear search-dir canonicalization memo"
            );
            // Direct clear (as invoked on publish / exclusive flock) also observes retargeted symlink.
            fs::remove_file(&link_dir)?;
            symlink(&d1, &link_dir)?;
            crate::module_builder::clear_search_dir_canonical_memo();
            let c3 = crate::module_builder::canonicalize_dir_cached(&link_dir)
                .expect("canon d1 after publish clear");
            assert_eq!(c3, d1.canonicalize()?, "M7: publish clear must invalidate search-dir memo");

            Ok(())
        }));

        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[cfg(unix)]
    #[test]
    fn p4_h3_mutants_m8_m9_m10_m11_m12_source_closure_hygiene_and_prebuilt() -> anyhow::Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let prev_axioms = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
        let root = std::env::temp_dir().join(format!(
            "turbo_p4_h3_m8_m12_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;

        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
            let staging = root.join("staging");
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

            // --- M8: LakeClosureCache input_dep_memo catches transitive .lean edit with unchanged config ---
            let proj = root.join("proj_m8");
            fs::create_dir_all(proj.join("M8"))?;
            fs::write(
                proj.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage «m8»\nlean_lib «M8»\n",
            )?;
            fs::write(proj.join("M8/Leaf.lean"), "def leaf : Nat := 1\n")?;
            fs::write(proj.join("M8/Top.lean"), "import M8.Leaf\ndef top : Nat := leaf\n")?;
            let cfg = crate::module_builder::resolve_project_config(&proj)?;
            let top_spec =
                crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, "M8.Top")
                    .expect("M8.Top spec");
            let mut cache = crate::module_builder::LakeClosureCache::for_project(&cfg);
            assert!(
                !cache.module_closure_depends_on_lake_inputs(&cfg, &top_spec),
                "M8: initially M8.Top closure does not use include_str/inputs"
            );
            // Edit M8/Leaf.lean (unchanged lakefile.lean!) to gain an `include_str` host/input dep.
            std::thread::sleep(std::time::Duration::from_millis(15));
            fs::write(
                proj.join("M8/Leaf.lean"),
                "def leaf : String := include_str \"../lakefile.lean\"\n",
            )?;
            assert!(
                cache.module_closure_depends_on_lake_inputs(&cfg, &top_spec),
                "M8: editing transitive import with unchanged config must flip closure_depends_on_lake_inputs to true"
            );

            // --- M9: LEAN_PATH / prebuilt .olean change causes interface hash miss ---
            let lp_dir = root.join("prebuilt_lib");
            fs::create_dir_all(&lp_dir)?;
            let pb_olean = lp_dir.join("PreMod.olean");
            let mut pb_v1 = vec![0x11u8; 4096];
            pb_v1[..5].copy_from_slice(b"olean");
            fs::write(&pb_olean, &pb_v1)?;
            let lp_str = lp_dir.to_string_lossy().to_string();
            let h_v1 = crate::lake_build::compute_imported_olean_interface_hashes(
                "import PreMod\ndef x := 1\n",
                Path::new(""),
                Some(&lp_str),
            );
            std::thread::sleep(std::time::Duration::from_millis(15));
            let mut pb_v2 = pb_v1.clone();
            pb_v2[1000] = 0x22;
            fs::write(&pb_olean, &pb_v2)?;
            let h_v2 = crate::lake_build::compute_imported_olean_interface_hashes(
                "import PreMod\ndef x := 1\n",
                Path::new(""),
                Some(&lp_str),
            );
            assert_ne!(
                h_v1, h_v2,
                "M9: LEAN_PATH prebuilt .olean change must immediately change interface hashes"
            );

            // --- M11: <= 64 KiB source written within 2s is NOT stored in PROJECT_SOURCE_BLAKE3_MEMO ---
            let small_src = root.join("SmallFresh.lean");
            fs::write(&small_src, "def x : Nat := 1\n")?;
            let hb1 = crate::lake_build::compute_cached_source_blake3(&small_src).expect("hb1");
            // Same-size rewrite immediately within <2s window: must NOT serve stale hash.
            fs::write(&small_src, "def x : Nat := 2\n")?;
            let hb2 = crate::lake_build::compute_cached_source_blake3(&small_src).expect("hb2");
            assert_ne!(hb1, hb2, "M11: <=64 KiB source rewritten within 2s must not serve stale hash");

            // --- M10: <= 64 KiB source on coarse-timestamp FS (1s granularity) -> NO reuse ---
            crate::zygote::digest_test_hooks::set_forced_ts_granularity_ns(Some(1_000_000_000));
            while crate::zygote::wall_clock_ns().rem_euclid(1_000_000_000) > 250_000_000 {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            let coarse_small = root.join("SmallCoarse.lean");
            fs::write(&coarse_small, "def y : Nat := 100\n")?;
            let ch1 = crate::lake_build::compute_cached_source_blake3(&coarse_small).expect("ch1");
            fs::write(&coarse_small, "def y : Nat := 200\n")?;
            let ch2 = crate::lake_build::compute_cached_source_blake3(&coarse_small).expect("ch2");
            crate::zygote::digest_test_hooks::set_forced_ts_granularity_ns(None);
            assert_ne!(ch1, ch2, "M10: <=64 KiB source on coarse FS must never reuse cached hash");

            // --- M12: cached raw HygieneReport respects policy changes (allowed_axioms / allow_sorry) ---
            let hyg_src = root.join("PolicyHygiene.lean");
            fs::write(
                &hyg_src,
                "theorem t : True := by native_decide\n",
            )?;
            std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV);
            let rep1 = crate::module_builder::load_source_hygiene_cached(&hyg_src)?;
            assert!(
                rep1.native_violation(),
                "M12: native_decide must violate default axiom policy"
            );
            std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "Lean.ofReduceBool");
            let rep2 = crate::module_builder::load_source_hygiene_cached(&hyg_src)?;
            assert!(
                !rep2.native_violation(),
                "M12: policy change must flip native_violation even when raw HygieneReport is cached"
            );

            Ok(())
        }));

        crate::zygote::digest_test_hooks::set_forced_ts_granularity_ns(None);
        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        match prev_axioms {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        let _ = fs::remove_dir_all(&root);
        match run {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    /// P4-H3 M5: legacy first-publication race mid-digest fails closed, locked digest callers
    /// holding an external/legacy exclusive flock never self-deadlock on `.turbo_publish.lock`,
    /// and `clear_search_dir_canonical_memo` advances `current_memo_window()`.
    #[cfg(unix)]
    #[test]
    fn p4_h3_mutant_m5_legacy_publication_mid_digest_and_no_self_deadlock() -> anyhow::Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let root = std::env::temp_dir().join(format!(
            "turbo_p4_h3_m5_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;

        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
            let staging = root.join("staging");
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

            let proj = root.join("pkg");
            let lib_dir = proj.join(".lake/build/lib/lean");
            fs::create_dir_all(&lib_dir)?;
            let olean = lib_dir.join("Mod.olean");
            let ilean = lib_dir.join("Mod.ilean");
            let legacy_lock = proj.join(".lake/build/.turbo_publish.lock");

            let mut olean_v1 = vec![0x31u8; 256];
            olean_v1[..5].copy_from_slice(b"olean");
            fs::write(&olean, &olean_v1)?;
            fs::write(&ilean, b"{\"directImports\":[]}")?;

            // (a) M5: read-only publication guard detects a legacy publisher that creates
            // `.turbo_publish.lock` and rewrites `.olean`/`.ilean` mid-read.
            let guard = acquire_publish_flock(&proj, false, true)?;
            let watched = [olean.clone(), ilean.clone()];
            let race_err = guard
                .read_consistent(&watched, || {
                    let _ = fs::read(&olean)?;
                    // Simulate legacy binary creating `.turbo_publish.lock` & mutating artifacts mid-read.
                    fs::write(&legacy_lock, b"")?;
                    let mut olean_v2 = vec![0x32u8; 256];
                    olean_v2[..5].copy_from_slice(b"olean");
                    fs::write(&olean, &olean_v2)?;
                    fs::write(&ilean, b"{\"directImports\":[\"Init\"]}")?;
                    Ok(())
                })
                .expect_err("M5: legacy first-publication mid-digest must fail closed");
            let err_msg = race_err.to_string();
            assert!(
                err_msg.contains("appeared or changed") || err_msg.contains("changed during"),
                "M5: unexpected race error: {err_msg}"
            );
            drop(guard);

            // (b) Bug 2 regression: when caller holds an exclusive legacy flock on
            // `.turbo_publish.lock` and calls `compute_olean_artifact_set_digest_locked(..., None)`,
            // `resolve_artifact_bundle_hashes` must NOT re-acquire a second flock (no self-deadlock).
            crate::module_builder::reset_lake_inputs_tag_memo();
            let legacy_excl = acquire_flock(&legacy_lock, true, false)?
                .expect("exclusive legacy flock acquired");
            let dig_locked =
                crate::module_builder::compute_olean_artifact_set_digest_locked(&olean, None)?;
            drop(legacy_excl);
            let dig_unlocked =
                crate::module_builder::compute_olean_artifact_set_digest(&olean)?;
            assert_eq!(
                dig_locked, dig_unlocked,
                "M5: locked digest under external legacy flock must succeed without deadlock and match unlocked digest"
            );

            // (c) Bug 1A regression: `clear_search_dir_canonical_memo()` advances `current_memo_window()`
            // so any in-flight memo capture cannot re-insert stale entries after clear.
            let w_before = crate::module_builder::current_memo_window();
            crate::module_builder::clear_search_dir_canonical_memo();
            let w_after = crate::module_builder::current_memo_window();
            assert!(
                w_after > w_before,
                "clear_search_dir_canonical_memo must advance current_memo_window ({w_before} -> {w_after})"
            );

            Ok(())
        }));

        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    /// P4-H3 M15: manifest toolchain / lean_githash / pkg_config_digest skew is still caught by
    /// `load_verified_project_manifest` and `identity_stale` in `ensure_project_imports_fresh`
    /// even when per-file `file_hash_v1`, `src_analysis_v1`, and `PROJECT_CONFIG_MEMO` are warm.
    #[cfg(unix)]
    #[test]
    fn p4_h3_mutant_m15_manifest_toolchain_skew_caught_by_identity_stale() -> anyhow::Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_staging = std::env::var_os("TURBO_LEAN_STAGING_DIR");
        let root = std::env::temp_dir().join(format!(
            "turbo_p4_h3_m15_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root)?;

        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> anyhow::Result<()> {
            let staging = root.join("staging");
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &staging);

            let proj = root.join("proj_m15");
            fs::create_dir_all(proj.join("M15"))?;
            fs::create_dir_all(proj.join(".lake/build/lib/lean/M15"))?;
            fs::write(
                proj.join("lakefile.toml"),
                "name = \"m15\"\n[[lean_lib]]\nname = \"M15\"\n",
            )?;
            fs::write(proj.join("turbo-lean.toml"), "[worktree]\nauto_link = false\n")?;
            let dep_src = proj.join("M15/Dep.lean");
            let main_src = proj.join("M15/Main.lean");
            let dep_text = "def depVal : Nat := 42\n";
            fs::write(&dep_src, dep_text)?;
            fs::write(&main_src, "import M15.Dep\ndef mainVal : Nat := depVal\n")?;

            let cfg = crate::module_builder::resolve_project_config(&proj)?;
            let dep_olean = proj.join(".lake/build/lib/lean/M15/Dep.olean");
            let dep_ilean = proj.join(".lake/build/lib/lean/M15/Dep.ilean");
            let mut olean_bytes = vec![0x42u8; 256];
            olean_bytes[..5].copy_from_slice(b"olean");
            // A v2 header stamped with the resolved compiler's githash: `auto_link = false`
            // enforces the `.olean` skew gate, which fails closed on unparseable headers.
            // Without a resolved compiler (`lean-not-installed`) there is no gate to satisfy.
            if cfg.lean_githash.len() == 40 {
                olean_bytes[5] = 2;
                olean_bytes[40..80].copy_from_slice(cfg.lean_githash.as_bytes());
            }
            fs::write(&dep_olean, &olean_bytes)?;
            fs::write(&dep_ilean, b"{\"directImports\":[]}")?;

            // Warm per-file artifact hash + source analysis + project config caches.
            let dep_dig = crate::module_builder::compute_olean_artifact_set_digest(&dep_olean)?;
            let dep_an = crate::module_builder::load_source_analysis_cached(&dep_src)?;
            let dep_src_b3 = blake3::Hash::from(dep_an.blake3).to_hex().to_string();
            let _ = crate::module_builder::load_source_analysis_cached(&main_src)?;

            let manifest_path = proj.join(".lake/build/.turbo_verified_sources.json");
            let write_manifest = |tc: &str, gh: &str, pcd: &str| -> anyhow::Result<()> {
                let mut modules = std::collections::BTreeMap::new();
                modules.insert(
                    "M15/Dep.lean".to_string(),
                    crate::module_builder::VerifiedDepModuleEntry {
                        src_blake3: dep_src_b3.clone(),
                        olean_artifact_digest: dep_dig.clone(),
                        lake_inputs_digest: String::new(),
                        kernel_audited: true,
                        import_olean_digests: std::collections::BTreeMap::new(),
                        artifact_stat_fingerprint: String::new(),
                        ..Default::default()
                    },
                );
                let manifest = crate::module_builder::VerifiedDepManifest {
                    pkg_name: cfg.root_pkg.name.clone(),
                    toolchain: tc.to_string(),
                    lean_githash: gh.to_string(),
                    pkg_config_digest: pcd.to_string(),
                    lake_inputs_digest: String::new(),
                    workspace_config_digest: cfg.canonical_config_digest.clone(),
                    allowed_axioms: crate::splitter::allowed_axioms(),
                    kernel_policy_digest: crate::splitter::current_policy_identity(),
                    modules,
                    cfg: None,
                    dep_import_memo: crate::module_builder::DepImportMemo::default(),
                };
                fs::write(&manifest_path, serde_json::to_vec(&manifest)?)?;
                Ok(())
            };

            // Matching manifest identity -> accepted by `load_verified_project_manifest`.
            write_manifest(&cfg.toolchain, &cfg.lean_githash, &cfg.root_pkg.config_digest)?;
            assert!(
                crate::lake_build::load_verified_project_manifest(&proj).is_some(),
                "M15 setup: matching manifest identity must load cleanly"
            );

            // Skew 1: toolchain mismatch -> `load_verified_project_manifest` rejects AND
            // `ensure_project_imports_fresh` catches `identity_stale` under opt-out (fail closed).
            write_manifest(
                "leanprover/lean4:v4.99.0-skew",
                &cfg.lean_githash,
                &cfg.root_pkg.config_digest,
            )?;
            assert!(
                crate::lake_build::load_verified_project_manifest(&proj).is_none(),
                "M15: skewed manifest toolchain must be rejected"
            );
            assert!(
                crate::lake_build::ensure_project_imports_fresh(
                    &proj,
                    std::slice::from_ref(&main_src),
                    None,
                    false,
                )
                .is_err(),
                "M15: toolchain skew must be caught by identity_stale even with warm file/source caches"
            );

            // Skew 2: lean_githash mismatch -> caught by `identity_stale`.
            write_manifest(
                &cfg.toolchain,
                "0000000000000000000000000000000000000000",
                &cfg.root_pkg.config_digest,
            )?;
            assert!(
                crate::lake_build::load_verified_project_manifest(&proj).is_none(),
                "M15: skewed manifest lean_githash must be rejected"
            );
            assert!(
                crate::lake_build::ensure_project_imports_fresh(
                    &proj,
                    std::slice::from_ref(&main_src),
                    None,
                    false,
                )
                .is_err(),
                "M15: lean_githash skew must be caught by identity_stale even with warm file/source caches"
            );

            // Skew 3: pkg_config_digest mismatch -> caught by `identity_stale`.
            write_manifest(
                &cfg.toolchain,
                &cfg.lean_githash,
                "deadbeefdeadbeefdeadbeefdeadbeef",
            )?;
            assert!(
                crate::lake_build::load_verified_project_manifest(&proj).is_none(),
                "M15: skewed manifest pkg_config_digest must be rejected"
            );
            assert!(
                crate::lake_build::ensure_project_imports_fresh(
                    &proj,
                    std::slice::from_ref(&main_src),
                    None,
                    false,
                )
                .is_err(),
                "M15: pkg_config_digest skew must be caught by identity_stale even with warm file/source caches"
            );

            Ok(())
        }));

        match prev_staging {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&root);
        match run {
            Ok(r) => r,
            Err(p) => std::panic::resume_unwind(p),
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_peerlock6_anchored_staging_and_distilled_nofollow_regressions() -> anyhow::Result<()> {
        use std::os::unix::ffi::OsStrExt;
        with_identity_fallback_env("peerlock6", |root| {
            let (outside, fifo, dkey) = (root.join("outside"), root.join("outside/d.fifo"), blake3::hash(b"Foo.bartheorem bar : True").to_hex());
            fs::create_dir_all(outside.join("splits"))?;
            fs::write(outside.join("forged_hints.json"), format!("{{\"{dkey}\":[\"Forged.c\"]}}"))?;
            fs::write(outside.join("forged_nodes.json"), format!("{{\"{dkey}\":777}}"))?;
            assert_eq!(unsafe { libc::mkfifo(std::ffi::CString::new(fifo.as_os_str().as_bytes())?.as_ptr(), 0o600) }, 0);
            assert_peerlock6_contracts(root, &outside, &fifo)
        })
    }
}

#[cfg(all(test, unix))]
pub(crate) fn assert_peerlock6_contracts(root: &Path, outside: &Path, fifo: &Path) -> anyhow::Result<()> {
    use std::os::unix::fs::{symlink, PermissionsExt};
    struct EnvRestore([(&'static str, Option<std::ffi::OsString>); 2]);
    impl Drop for EnvRestore { fn drop(&mut self) { for (k, v) in &self.0 { match v { Some(x) => std::env::set_var(k, x), None => std::env::remove_var(k) } } } }
    let _er = EnvRestore([("TURBO_LEAN_HOME", std::env::var_os("TURBO_LEAN_HOME")), ("TURBO_LEAN_STAGING_DIR", std::env::var_os("TURBO_LEAN_STAGING_DIR"))]);
    let (pub755, real_st, sym_st, ws_pkg, caller_st, proj) = (
        root.join("p755"), root.join("real_st"), root.join("sym/staging"),
        root.join("staging/my_pkg"), root.join("caller/staging"), root.join("tproj"),
    );
    for d in [&pub755, &real_st, sym_st.parent().unwrap(), &ws_pkg, &caller_st, &proj] { fs::create_dir_all(d)?; }
    symlink(&real_st, &sym_st)?;
    for d in [pub755.clone(), root.join("staging"), ws_pkg.clone(), caller_st.clone()] { fs::set_permissions(&d, fs::Permissions::from_mode(0o755))?; }
    std::env::set_var("TURBO_LEAN_STAGING_DIR", &pub755);
    let st = crate::db::TurboStore::open(Some(&sym_st))?;
    assert_eq!(st.fast_staging_dir(), sym_st.join("staging"));
    ensure_private_dir_all(&st.fast_staging_dir().join("file_splits_v11"))?;
    drop(open_staging_dir_nofollow(&st.fast_staging_dir())?);
    drop(StagedTempFile::write(st.fast_staging_dir().join("x.tmp"), b"x")?);
    drop(acquire_publish_flock(&ws_pkg, true, false)?);
    for rp in [root.join("staging/out/receipt.json"), root.join("staging/receipt.json")] { write_build_receipt_atomic(&rp, &BuildReceipt::default())?; }
    std::env::set_var("TURBO_LEAN_STAGING_DIR", &caller_st);
    ensure_private_dir_all(&caller_st.join("transport"))?;
    assert!((fs::symlink_metadata(&caller_st)?.permissions().mode() & 0o777) == 0o755 && (fs::symlink_metadata(caller_st.join("transport"))?.permissions().mode() & 0o777) == 0o700);

    fs::write(proj.join("turbo-lean.toml"), "[telemetry]\nmode = \"metrics\"\n")?;
    let plain_st = crate::db::TurboStore::open(Some(&root.join("d2_st")))?;
    std::env::set_var("TURBO_LEAN_HOME", &plain_st.root);
    std::env::set_var("TURBO_LEAN_STAGING_DIR", plain_st.root.join("staging"));
    for (fh, fn_) in [(outside.join("forged_hints.json"), outside.join("forged_nodes.json")), (fifo.to_path_buf(), fifo.to_path_buf())] {
        for (p, tgt) in [(plain_st.root.join("staging/distilled_hints.json"), &fh), (plain_st.root.join("distilled_hints.json"), &fh),
            (plain_st.root.join("staging/distilled_proof_nodes.json"), &fn_), (plain_st.root.join("distilled_proof_nodes.json"), &fn_)] {
            let _ = fs::remove_file(&p);
            symlink(tgt, &p)?;
        }
        assert!(lookup_distilled_constants("Foo.bar", "theorem bar : True").is_empty() && lookup_distilled_proof_term_nodes("Foo.bar", "theorem bar : True").is_none());
        record_distilled_constants("Foo.bar", "theorem bar : True", &["Nat.add".into()]);
        record_distilled_proof_term_nodes(&proj, "Foo.bar", "theorem bar : True", 55);
        assert!(lookup_distilled_constants("Foo.bar", "theorem bar : True").is_empty() && lookup_distilled_proof_term_nodes("Foo.bar", "theorem bar : True").is_none());
    }
    std::env::set_var("TURBO_LEAN_HOME", &sym_st);
    std::env::set_var("TURBO_LEAN_STAGING_DIR", &pub755);
    record_distilled_constants("Foo.bar", "theorem bar : True", &["Nat.add".into()]);
    record_distilled_proof_term_nodes(&proj, "Foo.bar", "theorem bar : True", 55);
    assert_eq!(lookup_distilled_constants("Foo.bar", "theorem bar : True"), vec!["Nat.add".to_string()]);
    assert_eq!(lookup_distilled_proof_term_nodes("Foo.bar", "theorem bar : True"), Some(55));

    let (sp_sub, sp_mv, out_sp) = (st.fast_staging_dir().join("mid"), root.join("mid_mv"), outside.join("splits"));
    ensure_private_dir_all(&sp_sub)?;
    fs::write(sp_sub.join("item.json"), [b'Z'; 128])?;
    set_after_spill_scan_hook(Some(std::rc::Rc::new(move |_| { fs::rename(&sp_sub, &sp_mv).unwrap(); symlink(&out_sp, &sp_sub).unwrap(); })));
    let res = spill_shm_to_disk_dir(&st.fast_staging_dir(), &st.root.join("disk_spill"), 0);
    set_after_spill_scan_hook(None);
    assert_eq!(res.unwrap_err().raw_os_error(), Some(libc::ELOOP));
    assert!(!st.root.join("disk_spill/item.json").exists());
    Ok(())
}
