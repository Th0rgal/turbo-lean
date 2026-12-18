use anyhow::{Context, Result};
use rusqlite::{params, Connection, OptionalExtension};
use serde::{Deserialize, Serialize};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

pub(crate) fn canonical_digest(hash: &str) -> bool {
    hash.len() == 64 && hash.bytes().all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn now_unix() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs() as i64
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BlobEntry {
    pub blob_hash: String,
    pub kind: String,
    pub size_bytes: u64,
    pub rel_path: String,
}

fn trace_module(path: &str) -> Option<(&str, &str)> {
    if path.starts_with("thm:") {
        return None;
    }
    path.strip_suffix(".trace")?.rsplit_once("/lib/lean/")
}

fn trace_outputs_null(bytes: &[u8]) -> serde_json::Result<bool> {
    let trace: serde_json::Value = serde_json::from_slice(bytes)?;
    Ok(trace.get("outputs") == Some(&serde_json::Value::Null))
}

// Only an orphan hash paired with a trace needs a content check. Match the
// cleanup namespace exactly, including nested packages and module directories.
fn check_trace_companions<'a, T>(
    rows: impl Iterator<Item = (&'a str, T)> + Clone,
    read: impl Fn(&str, T) -> Result<Vec<u8>>,
) -> Result<()> {
    if !rows.clone().any(|(path, _)| path.ends_with(".c.hash")) {
        return Ok(());
    }
    let paths: std::collections::HashSet<_> = rows.clone().map(|(path, _)| path).collect();
    for (path, row) in rows {
        let Some((prefix, module)) = trace_module(path) else { continue };
        let c = format!("{prefix}/ir/{module}.c");
        if !paths.contains(c.as_str()) && paths.contains(format!("{c}.hash").as_str()) {
            let null = trace_outputs_null(&read(path, row)?)
                .with_context(|| format!("Invalid trace {path} for orphan {c}.hash"))?;
            anyhow::ensure!(!null, "Refusing orphan {c}.hash without {c}: {path} has null outputs");
        }
    }
    Ok(())
}

pub(crate) fn check_worktree_trace_companions<'a>(
    root: &Path,
    paths: impl Iterator<Item = &'a str> + Clone,
) -> Result<()> {
    check_trace_companions(paths.map(|path| (path, ())), |path, ()| {
        let fd = open_dir_fd(&root.canonicalize()?, true)?;
        read_worktree_trace(&fd, path)
    })
}

fn read_worktree_trace(root: &File, path: &str) -> Result<Vec<u8>> {
    let (parent, leaf) = open_rel_parent_dir_nofollow(root, path, false)?;
    let (mut file, _) = open_regular_at_nofollow(parent.as_raw_fd(), &leaf)?;
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn verify_worktree_output_fd(root_fd: &File, root: &Path, out: &BlobEntry) -> Result<()> {
    let ok = open_rel_parent_dir_nofollow(root_fd, &out.rel_path, false)
        .and_then(|(pdir, leaf)| open_regular_at_nofollow(pdir.as_raw_fd(), &leaf))
        .is_ok_and(|(mut f, m)| m.len() == out.size_bytes && verify_fd_digest(&mut f, Some(&out.blob_hash), Some(out.size_bytes)).is_ok());
    anyhow::ensure!(ok, "Worktree opt-out prevents restoring `{}` from CAS; build with Lake first", root.join(&out.rel_path).display());
    Ok(())
}

/// Reuse verified outputs without touching the worktree or the CAS. Validate the
/// entire manifest before accepting a cache hit; an opt-out must not hide stale
/// or missing artifacts behind a successful no-op restoration.
pub(crate) fn reuse_worktree_outputs(worktree_root: &Path, outputs: &[BlobEntry]) -> Result<usize> {
    check_worktree_trace_companions(worktree_root, outputs.iter().map(|o| o.rel_path.as_str()))?;
    let mut root_fd: Option<File> = None;
    for out in outputs.iter().filter(|o| !o.rel_path.starts_with("thm:")) {
        anyhow::ensure!(crate::materialize_plan::is_safe_rel_path(&out.rel_path),
            "Refusing unsafe relative path `{}` in CAS manifest", out.rel_path);
        let rfd = match root_fd.as_ref() {
            Some(fd) => fd,
            None => root_fd.insert(open_dir_fd(&worktree_root.canonicalize().unwrap_or_else(|_| worktree_root.to_path_buf()), true)?),
        };
        verify_worktree_output_fd(rfd, worktree_root, out)?;
    }
    Ok(0)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ActionRecord {
    pub action_key: String,
    pub toolchain_githash: String,
    pub kind: String,
    pub status: String,
    pub fencing_token: i64,
    pub output_manifest_hash: String,
    pub duration_ms: i64,
    pub peak_pss_bytes: i64,
    pub heartbeats: i64,
    pub trust_domain: String,
    pub outputs: Vec<BlobEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StorageStatus {
    pub cache_root: String,
    pub total_blobs: usize,
    pub total_actions: usize,
    pub active_worktrees: usize,
    pub active_inflight_leases: usize,
    pub total_coalesced_waits: i64,
    pub total_shard_hits: i64,
    pub saved_compute_ms: i64,
    pub fastcheck_cached_bins: usize,
    pub fastcheck_cached_bytes: u64,
    pub reclaimable_bytes: u64,
    pub worktree_retained_bytes: u64,
    pub pinned_bytes: u64,
    pub total_logical_bytes: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GcReport {
    pub pruned_worktrees: usize,
    pub evicted_actions: usize,
    pub unlinked_blobs: usize,
    pub cleaned_staging_files: usize,
    pub pruned_fastcheck_bins: usize,
    pub freed_reclaimable_bytes: u64,
    pub remaining_reclaimable_bytes: u64,
    #[serde(default)]
    pub superseded_evicted: usize,
    #[serde(default)]
    pub compressed_blobs: usize,
    #[serde(default)]
    pub reaped_zygote_workers: usize,
}

/// Shared store-level publication guard (`LOCK_SH` on `<store>/locks/gc_publish.lock`) held
/// across blob staging through action/pack metadata publication so concurrent `run_gc` (`LOCK_EX`)
/// cannot orphan-reclaim, supersede, or `TLZ1`-compress in-flight blobs before their referencer
/// rows commit.
pub struct CasPublicationGuard {
    file: File,
}

impl Drop for CasPublicationGuard {
    fn drop(&mut self) {
        unsafe {
            use std::os::unix::io::AsRawFd;
            libc::flock(self.file.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

pub(crate) struct CasExclusiveGcGuard {
    file: File,
}

impl Drop for CasExclusiveGcGuard {
    fn drop(&mut self) {
        unsafe {
            use std::os::unix::io::AsRawFd;
            libc::flock(self.file.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

const STORE_TREE_DURABLE_MARKER: &str = "store_tree_durable.v1";

fn same_dir_inode(a: &Path, b: &Path) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(ma), Ok(mb)) = (fs::metadata(a), fs::metadata(b)) {
            return ma.dev() == mb.dev() && ma.ino() == mb.ino();
        }
    }
    a == b
}

/// Find the deepest pre-existing canonical directory along `raw_locks` using real OS traversal on
/// every existing prefix (handling symlinks, relative paths, and `..`). When a missing component is
/// encountered (even if followed by `..`, which `fs::create_dir_all` creates component-by-component
/// on Unix), the deepest existing canonical directory reached before that missing component is the
/// exact pre-existing parent directory into which the highest newly created entry is linked.
fn deepest_preexisting_boundary_for_locks(raw_locks: &Path) -> Result<(PathBuf, Vec<PathBuf>)> {
    let mut cur = PathBuf::new();
    let mut deepest: Option<PathBuf> = None;
    let mut saw_missing = false;
    let mut missing_prefixes = Vec::new();
    for comp in raw_locks.components() {
        cur.push(comp);
        if saw_missing {
            missing_prefixes.push(cur.clone());
            continue;
        }
        match fs::metadata(&cur) {
            Ok(_) => {
                deepest = Some(fs::canonicalize(&cur)?);
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                saw_missing = true;
                missing_prefixes.push(cur.clone());
            }
            // If an existing upper ancestor is traverse-only (e.g., `0111` or unusual FS returning
            // `PermissionDenied` on `stat("/")` while allowing `+x` traversal into a writable child),
            // continue probing deeper prefixes until we reach the writable existing workspace boundary.
            Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => continue,
            Err(e) => return Err(e.into()),
        }
    }
    let boundary = deepest
        .ok_or_else(|| anyhow::anyhow!("no existing ancestor for {}", raw_locks.display()))?;
    Ok((boundary, missing_prefixes))
}

/// Ensure `<store_root>/locks` exists using real OS path traversal (`fs::create_dir_all` +
/// `fs::canonicalize` on the created directory) and durably persist `<store_root>/locks`,
/// `store_root`, every newly created intermediate directory, and the immediate pre-existing parent
/// directory naming the highest newly created entry (including `.` for relative `--cache-dir`
/// roots, symlinked prefixes, and partially created racing-peer ancestry) before returning the
/// canonical `<store_root>/locks` path.
///
/// Concurrency, permission & crash invariants:
/// - Never lexically strip `..` or `file_name()` on unresolved prefixes: `fs::create_dir_all` on
///   `raw_locks` performs real OS component-by-component creation (including any missing
///   intermediate followed by `..`, which is synced before walking canonical `abs_locks` ancestors),
///   after which `fs::canonicalize` yields the exact canonical `locks/` directory inode.
/// - Every directory from `abs_locks` up through `required_stop` (the deepest pre-existing ancestor
///   observed before creation, floored at `abs_store.parent()`) MUST succeed its directory barrier
///   or initialization fails closed without writing `store_tree_durable.v1`.
/// - Above `required_stop`, a racing peer paused partway through `fs::create_dir_all` (even before
///   creating `locks/`) may have just created `required_stop` inside an unsynced outer workspace
///   directory. We therefore continue syncing upward across readable/writable user ancestors
///   regardless of whether `locks/` already existed, stopping cleanly at the first pre-existing
///   traverse-only (`0711`/`EACCES`) or read-only (`EROFS`/`EINVAL` on `/`) host boundary while
///   failing closed on genuine I/O errors (`EIO`, `ENOSPC`, etc.) or on barriers whose `File::open`
///   succeeded (`PermissionDenied` from the sync/fsync itself).
pub(crate) fn ensure_store_locks_dir_durable(store_root: &Path) -> Result<PathBuf> {
    let raw_store = if store_root.is_absolute() { store_root.to_path_buf() } else { std::env::current_dir()?.join(store_root) };
    crate::shm_cache::register_store_root(store_root);
    crate::shm_cache::register_store_root(&raw_store);
    let raw_locks = raw_store.join("locks");
    if open_store_subdir_fd(&raw_store, "locks", false)
        .and_then(|lfd| open_file_in_dir_nofollow(&lfd, STORE_TREE_DURABLE_MARKER, false, false))
        .is_ok()
    {
        return Ok(fs::canonicalize(&raw_store)?.join("locks"));
    }
    if fs::symlink_metadata(&raw_locks).is_ok_and(|m| m.file_type().is_symlink()) {
        return Err(std::io::Error::from_raw_os_error(libc::ELOOP)).with_context(|| format!("Refusing symlinked locks {}", raw_locks.display()));
    }
    let (pre_existing_boundary, missing_prefixes) = deepest_preexisting_boundary_for_locks(&raw_locks)?;
    fs::create_dir_all(&raw_store)?;
    let locks_fd = open_store_subdir_fd(&raw_store, "locks", true)?;
    let abs_locks = fs::canonicalize(&raw_store)?.join("locks");
    if open_file_in_dir_nofollow(&locks_fd, STORE_TREE_DURABLE_MARKER, false, false).is_ok() {
        return Ok(abs_locks);
    }
    durability_barrier(&locks_fd)?;
    let abs_store = abs_locks.parent().unwrap_or(&abs_locks);
    let required_stop = if same_dir_inode(&pre_existing_boundary, &abs_locks)
        || same_dir_inode(&pre_existing_boundary, abs_store)
    {
        abs_store.parent().unwrap_or(abs_store).to_path_buf()
    } else {
        pre_existing_boundary
    };
    let mut synced_dirs = vec![abs_locks.clone()];
    for mp in missing_prefixes.iter().rev() {
        let canon = fs::canonicalize(mp)?;
        if !same_dir_inode(&canon, &required_stop)
            && !synced_dirs.iter().any(|d| same_dir_inode(d, &canon))
        {
            sync_dir(&canon)?;
            synced_dirs.push(canon);
        }
    }

    let mut reached_required_stop = false;
    let mut anc = abs_locks.parent();
    while let Some(p) = anc {
        if p.as_os_str().is_empty() {
            break;
        }
        if !reached_required_stop {
            if !synced_dirs.iter().any(|d| same_dir_inode(d, p)) {
                sync_dir(p)?;
                synced_dirs.push(p.to_path_buf());
            }
            if same_dir_inode(p, &required_stop) || p.parent().is_none() {
                reached_required_stop = true;
            }
        } else {
            // Partially created racing-peer ancestry recovery: a concurrent initializer paused
            // after creating an intermediate ancestor (whether or not `locks/` existed yet) may not
            // have synced the outer workspace directory naming that intermediate. Sync upward across
            // readable ancestors, stopping cleanly only if `File::open` hits a traverse-only host
            // boundary (`EACCES`/`EPERM`) or `fsync` hits a read-only/virtual root mount (`EROFS`/`EINVAL`).
            if !synced_dirs.iter().any(|d| same_dir_inode(d, p)) {
                let dir_file = match File::open(p) {
                    Ok(f) => f,
                    Err(ioe)
                        if matches!(ioe.kind(), std::io::ErrorKind::PermissionDenied)
                            || matches!(ioe.raw_os_error(), Some(libc::EACCES | libc::EPERM)) =>
                    {
                        break;
                    }
                    Err(ioe) => return Err(ioe.into()),
                };
                match durability_barrier(&dir_file) {
                    Ok(()) => {
                        synced_dirs.push(p.to_path_buf());
                    }
                    Err(ioe) if matches!(ioe.raw_os_error(), Some(libc::EROFS | libc::EINVAL)) => {
                        break;
                    }
                    Err(ioe) => return Err(ioe.into()),
                }
            }
            if p.parent().is_none() {
                break;
            }
        }
        anc = p.parent();
    }
    if open_file_in_dir_nofollow(&locks_fd, STORE_TREE_DURABLE_MARKER, false, false).is_err() {
        write_in_store_subdir_durable(&raw_store, "locks", STORE_TREE_DURABLE_MARKER, 0o644, b"1\n")?;
    }
    Ok(abs_locks)
}

pub(crate) fn open_store_lock_durable(store_root: &Path, name: &str) -> Result<File> {
    let _ = ensure_store_locks_dir_durable(store_root)?;
    let created = open_store_lock_file(store_root, name, false).is_err();
    let file = open_store_lock_file(store_root, name, true)?;
    if created { sync_store_subdir(store_root, "locks")?; }
    Ok(file)
}

pub fn acquire_cas_publication_guard(store_root: &Path) -> Result<CasPublicationGuard> {
    use std::os::unix::io::AsRawFd;
    let file = open_store_lock_durable(store_root, "gc_publish.lock")?;
    if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_SH) } != 0 {
        return Err(std::io::Error::last_os_error()).context("flock(LOCK_SH) gc_publish.lock");
    }
    Ok(CasPublicationGuard { file })
}

fn try_acquire_cas_gc_guard(store_root: &Path) -> Result<Option<CasExclusiveGcGuard>> {
    use std::os::unix::io::AsRawFd;
    let file = open_store_lock_durable(store_root, "gc_publish.lock")?;
    if unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
        Ok(Some(CasExclusiveGcGuard { file }))
    } else {
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::WouldBlock
            || err.raw_os_error() == Some(libc::EWOULDBLOCK)
            || err.raw_os_error() == Some(libc::EAGAIN)
        {
            Ok(None)
        } else {
            Err(err).context("flock(LOCK_EX | LOCK_NB) gc_publish.lock")
        }
    }
}

// Ephemeral staging snapshot required for checked native unit/csimp publication.
// A freshly produced pin-zero unit is valid, but cannot justify borrowing.
#[derive(Default)]
struct UnitStage {
    pin: i64,
    inodes: std::collections::HashMap<String, u64>,
    borrowed: std::collections::HashSet<String>,
}

pub struct SingleflightLease {
    unit_stage: Option<UnitStage>,
    pub action_key: String,
    pub toolchain: String,
    pub kind: String,
    pub fencing_token: i64,
    pub lock_file: File,
}

impl Drop for SingleflightLease {
    fn drop(&mut self) {
        unsafe {
            use std::os::unix::io::AsRawFd;
            libc::flock(self.lock_file.as_raw_fd(), libc::LOCK_UN);
        }
    }
}

pub enum SingleflightOutcome {
    CacheHit {
        outputs: Vec<BlobEntry>,
        coalesced: bool,
    },
    Leader(SingleflightLease),
}

const WORKTREE_LEASES_DDL: &str = "
    CREATE TABLE IF NOT EXISTS worktree_leases (
        worktree_id TEXT PRIMARY KEY,
        worktree_path TEXT NOT NULL,
        pid INTEGER NOT NULL,
        head_commit TEXT NOT NULL DEFAULT '',
        last_seen INTEGER NOT NULL
    );
    CREATE TABLE IF NOT EXISTS worktree_file_blobs (
        worktree_id TEXT NOT NULL,
        rel_path TEXT NOT NULL,
        blob_hash TEXT NOT NULL,
        updated_at INTEGER NOT NULL,
        PRIMARY KEY (worktree_id, rel_path)
    );
    CREATE INDEX IF NOT EXISTS idx_wfb_blob ON worktree_file_blobs(blob_hash);
";

const KERNEL_REPLAYED_OLEANS_DDL: &str = "
    CREATE TABLE IF NOT EXISTS kernel_replayed_oleans (
        artifact_digest TEXT NOT NULL,
        replay_version INTEGER NOT NULL,
        toolchain_hash TEXT NOT NULL,
        module_name TEXT NOT NULL DEFAULT '',
        verified_at INTEGER NOT NULL,
        PRIMARY KEY (artifact_digest, replay_version, toolchain_hash)
    );
";

const KERNEL_REPLAYED_OLEANS_AUTH_DDL: &str = "
    CREATE TABLE IF NOT EXISTS kernel_replayed_oleans_auth (
        artifact_digest TEXT NOT NULL,
        environment_digest TEXT NOT NULL,
        replay_version INTEGER NOT NULL,
        toolchain_hash TEXT NOT NULL,
        module_name TEXT NOT NULL,
        replay_mac TEXT NOT NULL,
        verified_at INTEGER NOT NULL,
        PRIMARY KEY (module_name, artifact_digest, environment_digest, replay_version, toolchain_hash)
    );
";

const KERNEL_AUDITED_OLEANS_AUTH_DDL: &str = "
    CREATE TABLE IF NOT EXISTS kernel_audited_oleans_auth (
        artifact_digest TEXT NOT NULL,
        environment_digest TEXT NOT NULL,
        replay_version INTEGER NOT NULL,
        toolchain_hash TEXT NOT NULL,
        policy_digest TEXT NOT NULL,
        module_name TEXT NOT NULL,
        audit_mac TEXT NOT NULL,
        verified_at INTEGER NOT NULL,
        PRIMARY KEY (module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest)
    );
";

/// One row per imported `.olean` cone whose every module had a valid replay or audit authority
/// row (see `ReplayLookupBatchCache::import_cone_digest`). It lives in `state.db` so it is cleared
/// with those rows (schema migration, database reset); created lazily on stores predating it.
const VERIFIED_IMPORT_CONES_DDL: &str = "
    CREATE TABLE IF NOT EXISTS verified_import_cones (
        cone_digest TEXT NOT NULL,
        toolchain_hash TEXT NOT NULL,
        cone_mac TEXT NOT NULL,
        verified_at INTEGER NOT NULL,
        PRIMARY KEY (cone_digest, toolchain_hash)
    );
";
const VERIFIED_IMPORT_CONES_CAP: i64 = 256;

/// Tables granting kernel-replay / audit authority; a schema migration clears them together.
const REPLAY_AUTHORITY_TABLES: [&str; 4] = [
    "kernel_replayed_oleans",
    "kernel_replayed_oleans_auth",
    "kernel_audited_oleans_auth",
    "verified_import_cones",
];

/// `PRAGMA user_version` of `state.db`; v9 binds module names into authority rows (H-C3a-01).
pub(crate) const STATE_DB_SCHEMA_VERSION: i64 = 9;

const VERIFIER_REPLAY_HMAC_KEY_FILENAME: &str = ".verifier_replay_hmac_key";

fn canonical_or_lexical_path(p: &Path) -> PathBuf {
    if let Ok(canon) = p.canonicalize() {
        return canon;
    }
    let abs = if p.is_absolute() {
        p.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("/"))
            .join(p)
    };
    let mut cur = abs.as_path();
    let mut tail = Vec::new();
    while let Some(name) = cur.file_name() {
        if let Ok(canon_cur) = cur.canonicalize() {
            let mut out = canon_cur;
            for comp in tail.into_iter().rev() {
                out.push(comp);
            }
            return out;
        }
        tail.push(name.to_os_string());
        match cur.parent() {
            Some(parent) => cur = parent,
            None => break,
        }
    }
    abs
}

fn path_is_inside_any_disallowed_root(candidate: &Path, disallowed_roots: &[PathBuf]) -> bool {
    if disallowed_roots.is_empty() {
        return false;
    }
    let mut cand_paths = vec![canonical_or_lexical_path(candidate)];
    if let Ok(meta) = fs::symlink_metadata(candidate) {
        if meta.file_type().is_symlink() {
            // If symlink itself sits inside a disallowed root (or points into one), reject both.
            let raw_parent = candidate
                .parent()
                .map(canonical_or_lexical_path)
                .unwrap_or_else(|| candidate.to_path_buf());
            if let Some(fname) = candidate.file_name() {
                cand_paths.push(raw_parent.join(fname));
            }
        }
    }
    for root in disallowed_roots {
        if root.as_os_str().is_empty() {
            continue;
        }
        let canon_root = canonical_or_lexical_path(root);
        if cand_paths.iter().any(|cp| cp.starts_with(&canon_root)) {
            return true;
        }
    }
    false
}

/// Constant-time comparison of two hex MACs.
fn mac_eq(stored: &str, expected: &str) -> bool {
    stored.len() == expected.len()
        && stored
            .bytes()
            .zip(expected.bytes())
            .fold(0u8, |acc, (a, b)| acc | (a ^ b))
            == 0
}

fn compute_import_cone_mac(key: &[u8; 32], cone_digest: &str, toolchain_hash: &str) -> String {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(b"turbo-lean-verified-import-cone-mac-v1\n");
    for part in [crate::TURBO_LEAN_BUILD_EPOCH, cone_digest, toolchain_hash] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    h.update(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
    h.finalize().to_hex().to_string()
}

/// Keyed MAC of a replay row (`policy_digest = None`) or an audit row. The v3 domains bind the
/// canonical module name (H-C3a-01): a row recorded under one name never authenticates another
/// name with the same digest tuple, and v2 rows (digest tuple only) never verify.
fn compute_kernel_authority_mac(key: &[u8; 32], row: &AuthorityRow<'_>) -> String {
    let mut h = blake3::Hasher::new_keyed(key);
    h.update(match row.policy_digest {
        None => b"turbo-lean-verifier-replay-mac-v3\n".as_slice(),
        Some(_) => b"turbo-lean-verifier-audit-mac-v3\n".as_slice(),
    });
    let parts = [crate::TURBO_LEAN_BUILD_EPOCH, row.module_name, row.artifact_digest, row.environment_digest, row.toolchain_hash];
    for part in parts.into_iter().chain(row.policy_digest) {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
    }
    h.update(&row.replay_version.to_le_bytes());
    h.finalize().to_hex().to_string()
}

/// One kernel-replay (`policy_digest = None`) or audit (`Some(policy)`) authority row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct AuthorityRow<'a> {
    pub(crate) module_name: &'a str,
    pub(crate) artifact_digest: &'a str,
    pub(crate) environment_digest: &'a str,
    pub(crate) replay_version: u32,
    pub(crate) toolchain_hash: &'a str,
    pub(crate) policy_digest: Option<&'a str>,
}

impl AuthorityRow<'_> {
    fn is_well_formed(&self) -> bool {
        !self.module_name.is_empty()
            && !self.artifact_digest.is_empty()
            && !self.environment_digest.is_empty()
            && self.replay_version > 0
            && !self.toolchain_hash.is_empty()
    }
}

/// Test-only fault injection for `TurboStore::install_authority_rows`.
#[cfg(test)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum AuthorityInstallFault {
    /// The store declines the batch as if it had lost replay-authority eligibility.
    Decline,
    /// The batch fails after writing this many rows (inside its transaction).
    FailAfter(usize),
}

#[cfg(test)]
thread_local! {
    pub(crate) static AUTHORITY_INSTALL_FAULT: std::cell::Cell<Option<AuthorityInstallFault>> =
        const { std::cell::Cell::new(None) };
}

fn fill_os_csprng_bytes(buf: &mut [u8]) -> Result<()> {
    use std::io::Read;
    let mut f = File::open("/dev/urandom")
        .context("Failed to open `/dev/urandom` for verifier replay HMAC key generation")?;
    f.read_exact(buf)
        .context("Failed to read 32 CSPRNG bytes from `/dev/urandom`")?;
    anyhow::ensure!(
        buf.iter().any(|&b| b != 0),
        "CSPRNG returned all-zero key from `/dev/urandom`"
    );
    Ok(())
}

fn read_verified_replay_hmac_key_file(key_path: &Path, disallowed_roots: &[PathBuf]) -> Option<[u8; 32]> {
    let store_root = key_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    if path_is_inside_any_disallowed_root(store_root, disallowed_roots) || path_is_inside_any_disallowed_root(key_path, disallowed_roots) {
        return None;
    }
    if matches!(open_store_subdir_fd(store_root, "locks", false), Err(e) if e.kind() != std::io::ErrorKind::NotFound) {
        return None;
    }
    #[cfg(unix)]
    {
        use std::{io::Read, os::unix::fs::MetadataExt};
        let (mut f, meta) = open_store_regular_nofollow(store_root, key_path).ok()?;
        if !meta.file_type().is_file() || meta.uid() != unsafe { libc::geteuid() } || (meta.mode() & 0o077) != 0 || meta.len() != 32 {
            return None;
        }
        let mut key = [0u8; 32];
        f.read_exact(&mut key).ok()?;
        (!key.iter().all(|&b| b == 0)).then_some(key)
    }
}

pub(crate) fn export_auth_key(workspace: Option<&Path>) -> Option<[u8; 32]> {
    let root = crate::shm_cache::persistent_cache_root()?;
    let excluded: Vec<_> = workspace.into_iter().map(Path::to_owned).collect();
    if path_is_inside_any_disallowed_root(&root, &excluded) { return None; }
    ensure_store_locks_dir_durable(&root).ok()?;
    #[cfg(unix)]
    if !crate::shm_cache::resolved_ancestors_trusted(&root.canonicalize().ok()?) { return None; }
    get_or_create_verified_replay_hmac_key(&root, &excluded)
}

fn get_or_create_verified_replay_hmac_key_checked(store_root: &Path, disallowed_roots: &[PathBuf]) -> Result<Option<[u8; 32]>> {
    use std::os::unix::{fs::PermissionsExt, io::AsRawFd};
    let (db_path, key_path) = (store_root.join("state.db"), store_root.join(VERIFIER_REPLAY_HMAC_KEY_FILENAME));
    if [store_root, db_path.as_path(), key_path.as_path()].iter().any(|p| path_is_inside_any_disallowed_root(p, disallowed_roots)) {
        return Ok(None);
    }
    ignore_missing(open_store_subdir_fd(store_root, "locks", false).map(drop))?;
    if let Some(existing) = read_verified_replay_hmac_key_file(&key_path, disallowed_roots) { return Ok(Some(existing)); }
    let lock_file = open_store_lock_file(store_root, "verifier_replay_hmac_key.lock", true)?;
    while unsafe { libc::flock(lock_file.as_raw_fd(), libc::LOCK_EX) } != 0 {
        let err = std::io::Error::last_os_error();
        if err.kind() != std::io::ErrorKind::Interrupted { return Err(err.into()); }
    }
    struct ReplayLockGuard(File);
    impl Drop for ReplayLockGuard { fn drop(&mut self) { unlock_flock_fd(&self.0); } }
    let _lock = ReplayLockGuard(lock_file);
    if let Some(existing) = read_verified_replay_hmac_key_file(&key_path, disallowed_roots) { return Ok(Some(existing)); }
    let (root_fd, key_c) = (open_dir_fd(store_root, false)?, c_store_leaf(VERIFIER_REPLAY_HMAC_KEY_FILENAME)?);
    match stat_in_dir_nofollow(&root_fd, &key_c) {
        Ok((mode, _, _)) => {
            anyhow::ensure!((mode & libc::S_IFMT) == libc::S_IFREG, "Refusing non-regular replay HMAC key");
            let _ = unlinkat_in_dir(&root_fd, &key_c);
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    let mut fresh_key = [0u8; 32];
    fill_os_csprng_bytes(&mut fresh_key)?;
    let (mut f, tmp_name) = open_unique_staging_file_at(root_fd.as_raw_fd(), ".verifier_replay_hmac_key", 0o600)?;
    let install = (|| -> std::io::Result<()> {
        f.set_permissions(fs::Permissions::from_mode(0o600))?;
        f.write_all(&fresh_key)?;
        durability_barrier(&f)?;
        if unsafe { libc::renameat(root_fd.as_raw_fd(), tmp_name.as_ptr(), root_fd.as_raw_fd(), key_c.as_ptr()) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        durability_barrier(&root_fd)
    })();
    drop(f);
    if let Err(e) = install {
        let _ = unlinkat_in_dir(&root_fd, &tmp_name);
        if let Some(existing) = read_verified_replay_hmac_key_file(&key_path, disallowed_roots) { return Ok(Some(existing)); }
        return Err(e.into());
    }
    read_verified_replay_hmac_key_file(&key_path, disallowed_roots).map(Some).context("Failed to verify installed replay HMAC key")
}

fn get_or_create_verified_replay_hmac_key(store_root: &Path, disallowed_roots: &[PathBuf]) -> Option<[u8; 32]> {
    get_or_create_verified_replay_hmac_key_checked(store_root, disallowed_roots).ok().flatten()
}

#[cfg(test)]
thread_local! {
    static REPLAY_SKIP_NOTES_FOR_TEST: std::cell::RefCell<Vec<String>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Notes `emit_replay_skip_note` has printed on this thread since the last call. Thread-local so
/// that parallel tests which also skip attestations never see each other's notes.
#[cfg(test)]
pub(crate) fn take_replay_skip_notes_for_test() -> Vec<String> {
    REPLAY_SKIP_NOTES_FOR_TEST.with(|notes| std::mem::take(&mut *notes.borrow_mut()))
}

/// Says on stderr that `import_attested_replayed_oleans` skipped attestations. Tests also record
/// the line per thread, see `take_replay_skip_notes_for_test`.
fn emit_replay_skip_note(note: &str) {
    eprintln!("{note}");
    #[cfg(test)]
    REPLAY_SKIP_NOTES_FOR_TEST.with(|notes| notes.borrow_mut().push(note.to_owned()));
}

/// Comma-joins the first four items and counts the rest, so the note stays one short line.
fn join_capped<T: std::fmt::Display>(items: &std::collections::BTreeSet<T>) -> String {
    const SHOWN: usize = 4;
    let mut joined = items
        .iter()
        .take(SHOWN)
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    if items.len() > SHOWN {
        joined.push_str(&format!(", and {} more", items.len() - SHOWN));
    }
    joined
}

/// One-line explanation of the attestations `import_attested_replayed_oleans` skips, or `None`
/// when it skips none. It restates that function's eligibility rule to say which check each
/// skipped entry fails: an entry can fail several, and each failure is counted on its own.
/// `allowed_toolchain_hashes` is the set of Lean toolchains installed on this host.
fn skipped_replay_attestations_note(
    replayed_oleans: &[crate::pack::AttestedOleanReplay],
    allowed_toolchain_hashes: &std::collections::HashSet<String>,
) -> Option<String> {
    use std::collections::BTreeSet;
    let current = crate::zygote::ZYGOTE_REPLAY_VERSION;
    let mut skipped = 0usize;
    let mut empty_field = 0usize;
    let mut other_version = 0usize;
    let mut versions_seen: BTreeSet<u32> = BTreeSet::new();
    let mut unknown_toolchain = 0usize;
    let mut toolchains_seen: BTreeSet<String> = BTreeSet::new();
    for r in replayed_oleans {
        let has_empty_field = r.artifact_digest.is_empty()
            || r.environment_digest.is_empty()
            || r.toolchain_hash.is_empty();
        let has_other_version = r.replay_version != current;
        let has_unknown_toolchain =
            !r.toolchain_hash.is_empty() && !allowed_toolchain_hashes.contains(&r.toolchain_hash);
        if !(has_empty_field || has_other_version || has_unknown_toolchain) {
            continue;
        }
        skipped += 1;
        if has_empty_field {
            empty_field += 1;
        }
        if has_other_version {
            other_version += 1;
            versions_seen.insert(r.replay_version);
        }
        if has_unknown_toolchain {
            unknown_toolchain += 1;
            // The pack supplies this text: escape control characters, keep a short prefix.
            toolchains_seen.insert(
                r.toolchain_hash
                    .chars()
                    .take(12)
                    .flat_map(char::escape_debug)
                    .collect(),
            );
        }
    }
    if skipped == 0 {
        return None;
    }
    let mut reasons = Vec::new();
    if other_version > 0 {
        reasons.push(format!(
            "{other_version} with replay_version {} (this build accepts {current})",
            join_capped(&versions_seen)
        ));
    }
    if unknown_toolchain > 0 {
        reasons.push(format!(
            "{unknown_toolchain} with toolchain {} (not installed on this host)",
            join_capped(&toolchains_seen)
        ));
    }
    if empty_field > 0 {
        reasons.push(format!(
            "{empty_field} with an empty digest or toolchain field"
        ));
    }
    Some(format!(
        "[turbo-lean] WARNING: skipped {skipped} of {} kernel-replay attestation(s) in the imported pack, so they are not installed: {}",
        replayed_oleans.len(),
        reasons.join("; ")
    ))
}

fn template_shm_path() -> (PathBuf, u32) {
    let shm_base = if Path::new("/dev/shm").is_dir() {
        PathBuf::from("/dev/shm")
    } else {
        std::env::temp_dir()
    };
    let uid = unsafe { libc::geteuid() };
    (
        shm_base.join(format!(
            "turbo_lean_template_state_v11_{}_{}.db",
            crate::build_epoch_short(),
            uid
        )),
        uid,
    )
}

fn par_filter_map<T: Sync, R: Send, F: Fn(&T) -> Option<R> + Sync>(items: &[T], f: F) -> Vec<R> {
    if items.len() < 16 {
        return items.iter().filter_map(&f).collect();
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .min(items.len());
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let f_ref = &f;
    let chunks: Vec<Vec<R>> = std::thread::scope(|s| {
        (0..workers)
            .map(|_| {
                let next_ref = &next_idx;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if i >= items.len() {
                            break;
                        }
                        if let Some(r) = f_ref(&items[i]) {
                            local.push(r);
                        }
                    }
                    local
                })
            })
            .collect::<Vec<_>>()
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    chunks.into_iter().flatten().collect()
}

struct StagedTheoremShard {
    action_key: String,
    decl_name: String,
    blob_hash: String,
    inode: i64,
    size: i64,
    dur_ms: i64,
}

struct StagedTheoremShards {
    toolchain: String,
    trust_domain: String,
    now: i64,
    unique_blobs: usize,
    rows: Vec<StagedTheoremShard>,
    _pub_guard: CasPublicationGuard,
}

enum CasRollbackEntry {
    UnlinkCreated { hash: String, dest: PathBuf, created_key: (u64, u64) },
    RestoreDisplaced { hash: String, dest: PathBuf, created_key: (u64, u64), old_key: (u64, u64), rb_path: PathBuf },
}

pub struct TurboStore {
    pub root: PathBuf,
    pub conn: Connection,
    inflight_staged_shards: std::cell::RefCell<Option<StagedTheoremShards>>,
    cas_rollback_journal: std::cell::RefCell<Vec<CasRollbackEntry>>,
    authority_snapshot: std::cell::RefCell<AuthoritySnapshot>,
}

/// Per-batch snapshot of the replay / audit authority rows for one `(toolchain_hash,
/// replay_version)` (#814). After `AUTHORITY_SNAPSHOT_THRESHOLD` single-row lookups in a batch,
/// both tables are read once into memory instead of one `SELECT` per module; a cold check on a
/// FUSE home spent hours on those small reads. A row is still only honoured when its MAC
/// verifies under the caller's key. `ReplayLookupBatchCache::new` starts a fresh batch, this
/// process's writes update the snapshot, and other processes' writes made after the load are
/// only seen by the next batch (a miss re-replays; it never grants authority).
#[derive(Default)]
struct AuthoritySnapshot {
    lookups: u32,
    sql_queries: u64,
    loaded: Option<(String, u32)>,
    rows: std::collections::HashMap<AuthoritySnapshotKey, String>,
}

/// `(module_name, artifact_digest, environment_digest, policy_digest)`: `None` for replay rows.
type AuthoritySnapshotKey = (String, String, String, Option<String>);

impl AuthoritySnapshot {
    fn key(row: &AuthorityRow<'_>) -> AuthoritySnapshotKey {
        (
            row.module_name.to_string(),
            row.artifact_digest.to_string(),
            row.environment_digest.to_string(),
            row.policy_digest.map(str::to_string),
        )
    }
}

const AUTHORITY_SNAPSHOT_THRESHOLD: u32 = 8;

/// `statfs(2)` magic numbers of filesystems where each SQLite page read is a round trip to
/// user space or the network (#814).
const REMOTE_FS_MAGICS: [(u64, &str); 4] = [
    (0x6573_5546, "FUSE"),
    (0x6969, "NFS"),
    (0xFF53_4D42, "CIFS"),
    (0xFE53_4D42, "SMB2"),
];

/// The FUSE / network filesystem `dir` is on, or `None` for a local one (or off Linux).
pub(crate) fn remote_fs_kind(dir: &Path) -> Option<&'static str> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::ffi::OsStrExt;
        let c = std::ffi::CString::new(dir.as_os_str().as_bytes()).ok()?;
        let mut st: libc::statfs = unsafe { std::mem::zeroed() };
        if unsafe { libc::statfs(c.as_ptr(), &mut st) } != 0 {
            return None;
        }
        let magic = (st.f_type as u64) & 0xFFFF_FFFF;
        REMOTE_FS_MAGICS.iter().find(|(m, _)| *m == magic).map(|(_, n)| *n)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = dir;
        None
    }
}

/// Connection pragmas for a store on a local (`remote = false`) or FUSE / network filesystem.
/// On the latter, mmap reads fault page by page through the FUSE daemon, so mmap is off and the
/// in-process page cache is 256 MiB instead of 64 MiB.
pub(crate) fn sqlite_tuning_pragmas(remote: bool) -> &'static str {
    if remote {
        "PRAGMA synchronous = NORMAL; PRAGMA foreign_keys = ON; PRAGMA mmap_size = 0; PRAGMA temp_store = MEMORY; PRAGMA cache_size = -262144;"
    } else {
        "PRAGMA synchronous = NORMAL; PRAGMA foreign_keys = ON; PRAGMA mmap_size = 268435456; PRAGMA temp_store = MEMORY; PRAGMA cache_size = -65536;"
    }
}

impl Drop for TurboStore {
    fn drop(&mut self) { self.rollback_cas_journal(false); }
}

fn sqlite_busy_retry<T>(mut op: impl FnMut() -> Result<T>) -> Result<T> {
    use rusqlite::ErrorCode::{DatabaseBusy, DatabaseLocked};
    let start = std::time::Instant::now();
    for attempt in 0..8 {
        match op() {
            Err(err)
                if matches!(
                    err.downcast_ref::<rusqlite::Error>()
                        .and_then(rusqlite::Error::sqlite_error_code),
                    Some(DatabaseBusy | DatabaseLocked)
                ) && start.elapsed().as_secs() < 30 =>
            {
                let delay = 1 << attempt;
                let jitter = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .subsec_nanos() as u64
                    % delay;
                std::thread::sleep(std::time::Duration::from_millis(delay + jitter));
            }
            result => return result,
        }
    }
    op()
}

fn write_tx(conn: &Connection) -> Result<rusqlite::Transaction<'_>> {
    let start = crate::module_builder::BUILD_CLOCK.get().map(|_| std::time::Instant::now());
    let result = sqlite_busy_retry(|| {
        Ok(rusqlite::Transaction::new_unchecked(
            conn,
            rusqlite::TransactionBehavior::Immediate,
        )?)
    });
    if let Some(start) = start {
        crate::module_builder::timeline!("sqlite_tx_wait_us", (start.elapsed().as_micros(), format!("{:?}", std::thread::current().id()), result.is_ok()));
    }
    result
}

fn begin_bulk_write<'a>(
    conn: &'a Connection,
    _pragma_guard: &RestoreIntegrityPragmas<'a>,
) -> Result<rusqlite::Transaction<'a>> {
    write_tx(conn)
}

impl TurboStore {
    fn upsert(&self, sql: &str, values: &[&dyn rusqlite::ToSql]) -> Result<usize> {
        sqlite_busy_retry(|| Ok(self.conn.execute(sql, values)?))
    }

    pub fn init_schema(&self) -> Result<()> {
        sqlite_busy_retry(|| Ok(self.conn.execute_batch(WORKTREE_LEASES_DDL)?))
    }

    pub fn open(custom_root: Option<&Path>) -> Result<Self> {
        let root = match custom_root {
            Some(p) => p.to_path_buf(),
            None => crate::shm_cache::cache_root(),
        };

        let conn = sqlite_busy_retry(|| Self::open_db(&root))?;
        let mut store = Self {
            root,
            conn,
            inflight_staged_shards: std::cell::RefCell::new(None),
            cas_rollback_journal: std::cell::RefCell::new(Vec::new()),
            authority_snapshot: std::cell::RefCell::new(AuthoritySnapshot::default()),
        };
        crate::pack::replay_pending_deferred_packs(&mut store)?;

        Ok(store)
    }

    fn open_db(root: &Path) -> Result<Connection> {
        use std::os::unix::io::AsRawFd;
        crate::shm_cache::register_store_root(root);
        let db_path = root.join("state.db");
        let has_header = || -> Result<bool> { Ok(check_store_sqlite_files_nofollow(root)?.is_some_and(|n| n >= 4096)) };
        let lock_init = || -> Result<File> {
            let _ = ensure_store_locks_dir_durable(root)?;
            let locks = open_store_subdir_fd(root, "locks", false)?;
            locks.lock()?;
            Ok(locks)
        };
        let mut guard = if has_header()? { None } else { Some(lock_init()?) };
        let cold = !has_header()?;
        if cold { crate::pack::purge_orphan_locks_sidecars_on_cold_db_durable(root)?; }
        let root_fd = open_dir_fd(root, false)?;
        for sub in ["locks", "blobs", "staging"] { child_directory(&root_fd, std::ffi::OsStr::new(sub), true)?; }
        verify_sqlite_files_in_dir_nofollow(&root_fd)?;
        if cold {
            durability_barrier(&root_fd)?;
            let (template_path, _) = template_shm_path();
            if let Ok((mut tf, _)) = open_regular_nofollow(&template_path) {
                if let Ok((mut df, tmp_c)) = open_unique_staging_file_at(root_fd.as_raw_fd(), ".state.db.init", 0o644) {
                    if std::io::copy(&mut tf, &mut df).is_ok() {
                        let db_c = c_store_leaf("state.db")?;
                        unsafe { let _ = libc::linkat(root_fd.as_raw_fd(), tmp_c.as_ptr(), root_fd.as_raw_fd(), db_c.as_ptr(), 0); }
                    }
                    drop(df);
                    let _ = unlinkat_in_dir(&root_fd, &tmp_c);
                }
            }
            verify_sqlite_files_in_dir_nofollow(&root_fd)?;
        }
        let conn = Connection::open(&db_path).with_context(|| format!("Failed to open SQLite DB at {}", db_path.display()))?;
        conn.busy_timeout(std::time::Duration::from_secs(30))?;
        conn.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, true)?;
        conn.execute_batch(sqlite_tuning_pragmas(remote_fs_kind(root).is_some()))?;
        verify_sqlite_files_in_dir_nofollow(&root_fd)?;
        let version = || conn.query_row("PRAGMA user_version", [], |row| row.get::<_, i64>(0));
        if version()? < STATE_DB_SCHEMA_VERSION {
            if guard.is_none() { guard = Some(lock_init()?); }
            let uver = version()?;
            if uver < STATE_DB_SCHEMA_VERSION { Self::initialize_schema(&conn, root, uver)?; }
            verify_sqlite_files_in_dir_nofollow(&root_fd)?;
        }
        drop(guard);
        Ok(conn)
    }

    fn initialize_schema(conn: &Connection, root: &Path, uver: i64) -> Result<()> {
        conn.execute_batch("PRAGMA journal_mode = WAL;")?;
        let has_table = |name: &str| {
            conn.query_row(
                "SELECT EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name=?1)",
                [name],
                |row| row.get::<_, bool>(0),
            )
        };
        if uver == 0 && !has_table("actions")? {
            let (template_path, uid) = template_shm_path();
            let schema = format!(
                "BEGIN IMMEDIATE;
                 CREATE TABLE IF NOT EXISTS meta_counters (name TEXT PRIMARY KEY, val INTEGER NOT NULL);
                 INSERT OR IGNORE INTO meta_counters (name, val) VALUES ('fencing_seq', 1), ('coalesced_waits', 0);
                 CREATE TABLE IF NOT EXISTS blobs (
                     blob_hash TEXT PRIMARY KEY, kind TEXT NOT NULL, size_bytes INTEGER NOT NULL, inode INTEGER NOT NULL,
                     created_at INTEGER NOT NULL, last_accessed INTEGER NOT NULL, pin_level INTEGER NOT NULL DEFAULT 0,
                     trust_domain TEXT NOT NULL DEFAULT 'trusted'
                 );
                 CREATE TABLE IF NOT EXISTS actions (
                     action_key TEXT PRIMARY KEY, toolchain_githash TEXT NOT NULL, kind TEXT NOT NULL, status TEXT NOT NULL,
                     fencing_token INTEGER NOT NULL, output_manifest_hash TEXT, duration_ms INTEGER NOT NULL DEFAULT 0,
                     peak_pss_bytes INTEGER NOT NULL DEFAULT 0, heartbeats INTEGER NOT NULL DEFAULT 0,
                     trust_domain TEXT NOT NULL DEFAULT 'trusted', updated_at INTEGER NOT NULL, hit_count INTEGER NOT NULL DEFAULT 0
                 );
                 CREATE INDEX IF NOT EXISTS idx_actions_kind_status_domain ON actions(kind, status, trust_domain);
                 CREATE TABLE IF NOT EXISTS action_outputs (
                     action_key TEXT NOT NULL REFERENCES actions(action_key) ON DELETE CASCADE,
                     rel_path TEXT NOT NULL, blob_hash TEXT NOT NULL REFERENCES blobs(blob_hash),
                     PRIMARY KEY (action_key, rel_path)
                 );
                 CREATE TABLE IF NOT EXISTS worktrees (
                     worktree_id TEXT PRIMARY KEY, root_path TEXT NOT NULL UNIQUE, project_name TEXT NOT NULL, last_seen INTEGER NOT NULL
                 );
                 CREATE TABLE IF NOT EXISTS worktree_installations (
                     worktree_id TEXT NOT NULL REFERENCES worktrees(worktree_id) ON DELETE CASCADE,
                     rel_path TEXT NOT NULL, blob_hash TEXT NOT NULL REFERENCES blobs(blob_hash), link_mode TEXT NOT NULL,
                     PRIMARY KEY (worktree_id, rel_path)
                 );
                 {}
                 {}
                 {}
                 {}
                 {}
                 CREATE TABLE IF NOT EXISTS inflight_leases (
                     action_key TEXT PRIMARY KEY, fencing_token INTEGER NOT NULL, worker_pid INTEGER NOT NULL,
                     boot_id TEXT NOT NULL, started_at INTEGER NOT NULL, waiter_count INTEGER NOT NULL DEFAULT 1
                 );
                 CREATE TABLE IF NOT EXISTS attestations (
                     action_key TEXT NOT NULL REFERENCES actions(action_key) ON DELETE CASCADE,
                     checker_name TEXT NOT NULL, checker_version TEXT NOT NULL, axioms_json TEXT NOT NULL,
                     signature TEXT, verified_at INTEGER NOT NULL, PRIMARY KEY (action_key, checker_name)
                 );
                 CREATE TABLE IF NOT EXISTS lake_env_cache (project_key TEXT PRIMARY KEY, env_json TEXT NOT NULL, updated_at INTEGER NOT NULL);
                 CREATE TABLE IF NOT EXISTS file_split_cache (
                     file_hash TEXT PRIMARY KEY, split_json TEXT NOT NULL, hygiene_issues_json TEXT NOT NULL, updated_at INTEGER NOT NULL
                 );
                 CREATE TABLE IF NOT EXISTS file_stat_cache (
                     path_key TEXT PRIMARY KEY, mtime_sec INTEGER NOT NULL, mtime_nsec INTEGER NOT NULL,
                     size_bytes INTEGER NOT NULL, split_key TEXT NOT NULL, updated_at INTEGER NOT NULL
                 );
                 PRAGMA user_version = {};
                 COMMIT;",
                WORKTREE_LEASES_DDL,
                KERNEL_REPLAYED_OLEANS_DDL,
                KERNEL_REPLAYED_OLEANS_AUTH_DDL,
                KERNEL_AUDITED_OLEANS_AUTH_DDL,
                VERIFIED_IMPORT_CONES_DDL,
                STATE_DB_SCHEMA_VERSION
            );
            conn.execute_batch(&schema)?;
            if !template_path.exists() {
                let tmp = template_path.with_file_name(format!(
                    "turbo_lean_tpl_tmp_{uid}_{}.db",
                    crate::pack::next_tmp_id()
                ));
                let created = Connection::open(&tmp).and_then(|template| {
                    template.execute_batch("PRAGMA journal_mode = WAL;")?;
                    template.execute_batch(&schema)
                });
                if created.is_ok() {
                    let _ = fs::rename(&tmp, &template_path);
                }
                let _ = fs::remove_file(tmp);
            }
        } else {
            if uver < 8 {
                crate::pack::purge_pre_epoch_locks_sidecars_durable(root)?;
            }
            let tx = write_tx(conn)?;
            // v9 keys both authority tables by module name (H-C3a-01): rows of older shapes are
            // dropped, never reinterpreted (their v2 MACs authenticate no name either).
            tx.execute_batch(
                "DROP TABLE IF EXISTS kernel_replayed_oleans_auth;
                 DROP TABLE IF EXISTS kernel_audited_oleans_auth;",
            )?;
            for (since, ddl) in [
                (2, WORKTREE_LEASES_DDL),
                (3, KERNEL_REPLAYED_OLEANS_DDL),
                (9, KERNEL_REPLAYED_OLEANS_AUTH_DDL),
                (9, KERNEL_AUDITED_OLEANS_AUTH_DDL),
            ] {
                if uver < since {
                    tx.execute_batch(ddl)?;
                }
            }
            // Before v8 every cache table is stale; v8 -> v9 only changes authority identity.
            let stale_caches: &[&str] = if uver < 8 {
                &["file_stat_cache", "file_split_cache", "lake_env_cache", "inflight_leases", "attestations", "action_outputs", "actions"]
            } else {
                &[]
            };
            for &table in stale_caches.iter().chain(REPLAY_AUTHORITY_TABLES.iter()) {
                if has_table(table)? {
                    tx.execute(&format!("DELETE FROM {table}"), [])?;
                }
            }
            if uver < 8 {
                let _ = unlink_store_nofollow(root, &root.join("file_splits.sst"));
            }
            tx.execute_batch(&format!("PRAGMA user_version = {STATE_DB_SCHEMA_VERSION};"))?;
            tx.commit()?;
        }
        Ok(())
    }

    /// Compute the deterministic BLAKE3 cache key for `file_split_cache` from an existing
    /// hex-encoded BLAKE3 digest of the raw file bytes (`BLAKE3("file-split:v17:" + epoch + ":" + src_blake3_hex)`).
    pub fn compute_file_split_key_from_src_hash(src_blake3_hex: &str) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"file-split:v17:");
        hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        hasher.update(b":");
        hasher.update(src_blake3_hex.as_bytes());
        hasher.finalize().to_hex().to_string()
    }

    /// Compute the deterministic BLAKE3 cache key for `file_split_cache`.
    pub fn compute_file_split_key(raw_bytes: &[u8]) -> String {
        Self::compute_file_split_key_from_src_hash(blake3::hash(raw_bytes).to_hex().as_str())
    }

    /// Compute the exact `LeanSys.Hash.xxh64String` + `bloomProbeMask` 3-bit 64-bit Bloom filter mask
    /// for `key` using `c_abi::mix64_word` (byte-for-byte compatible with `LeanSys.Lsm`).
    fn leansys_bloom_bits(key: &str) -> u64 {
        let bytes = key.as_bytes();
        let len = bytes.len();
        let seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut acc = seed ^ ((len as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        let mut i = 0usize;
        while i + 8 <= len {
            let w = u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap_or([0; 8]));
            acc = crate::c_abi::mix64_word(acc, w);
            i += 8;
        }
        let rem = len - i;
        if rem > 0 {
            let mut tail = [0u8; 8];
            tail[..rem].copy_from_slice(&bytes[i..]);
            let w = u64::from_le_bytes(tail);
            let mask = (1u64 << (rem * 8)) - 1;
            acc = crate::c_abi::mix64_word(acc, w & mask);
        }
        let fin = crate::c_abi::mix64_word(acc, (len as u64) ^ 0x94D0_49BB_1331_11EB);
        let h = if fin == 0 { 1 } else { fin };
        let b0 = h & 63;
        let b1 = (h >> 21) & 63;
        let b2 = (h >> 42) & 63;
        (1u64 << b0) | (1u64 << b1) | (1u64 << b2)
    }

    /// Read and validate the 24-byte footer and `[index_off..footer_off]` index slice of
    /// `file_splits.sst` via positional `Seek + read_exact` (never loading the value pages into RAM),
    /// gated by `c_abi::verify_sst_block` and `c_abi::verify_ios_jetsam_budget`.
    #[allow(clippy::type_complexity)]
    fn leansys_sst_read_index(file: &mut fs::File) -> Option<(u64, Vec<(String, u64, usize)>)> {
        use std::io::{Read, Seek, SeekFrom};
        let file_size = file.metadata().ok()?.len();
        if file_size < 24 {
            return None;
        }
        let footer_off = file_size - 24;
        file.seek(SeekFrom::Start(footer_off)).ok()?;
        let mut footer = [0u8; 24];
        file.read_exact(&mut footer).ok()?;
        let magic = u32::from_le_bytes(footer[0..4].try_into().ok()?);
        let num_entries = u32::from_le_bytes(footer[4..8].try_into().ok()?);
        let index_off = u64::from_le_bytes(footer[8..16].try_into().ok()?);
        let bloom = u64::from_le_bytes(footer[16..24].try_into().ok()?);
        if !crate::c_abi::verify_sst_block(
            magic,
            num_entries,
            index_off,
            footer_off,
            file_size,
            bloom,
        ) {
            return None;
        }
        let index_len_u64 = footer_off.checked_sub(index_off)?;
        let aligned_idx_alloc =
            ((index_len_u64.saturating_add(24).saturating_add(16383)) / 16384) * 16384;
        if !crate::c_abi::verify_ios_jetsam_budget(0, aligned_idx_alloc, 268_435_456, 16383, false)
        {
            return None;
        }
        let index_len = usize::try_from(index_len_u64).ok()?;
        let mut idx_buf = vec![0u8; index_len];
        file.seek(SeekFrom::Start(index_off)).ok()?;
        file.read_exact(&mut idx_buf).ok()?;
        let mut entries = Vec::with_capacity(num_entries as usize);
        let mut p = 0usize;
        for _ in 0..num_entries {
            if p + 12 > index_len {
                return None;
            }
            let k_len = u32::from_le_bytes(idx_buf[p..p + 4].try_into().ok()?) as usize;
            let v_off = u32::from_le_bytes(idx_buf[p + 4..p + 8].try_into().ok()?) as u64;
            let v_len = u32::from_le_bytes(idx_buf[p + 8..p + 12].try_into().ok()?) as usize;
            if p + 12 + k_len > index_len || v_off.saturating_add(v_len as u64) > index_off {
                return None;
            }
            let k_str = std::str::from_utf8(&idx_buf[p + 12..p + 12 + k_len])
                .ok()?
                .to_string();
            entries.push((k_str, v_off, v_len));
            p += 12 + k_len;
        }
        Some((bloom, entries))
    }

    /// Lookup `content_hashes` in the zero-SQLite `LeanSys.Lsm` SST image (`file_splits.sst`)
    /// using bounded positional reads of the 24-byte footer, the index block, and only the
    /// requested `[v_off..v_off+v_len]` value slices (0 B resident value RAM for unrequested keys).
    pub fn leansys_sst_lookup_splits(
        &self,
        content_hashes: &[String],
    ) -> std::collections::HashMap<String, String> {
        use std::io::{Read, Seek, SeekFrom};
        let mut out = std::collections::HashMap::new();
        if content_hashes.is_empty() {
            return out;
        }
        let sst_path = self.root.join("file_splits.sst");
        let Ok((mut file, _)) = open_store_regular_nofollow(&self.root, &sst_path) else {
            return out;
        };
        let Some((bloom, entries)) = Self::leansys_sst_read_index(&mut file) else {
            return out;
        };
        for q in content_hashes {
            let bits = Self::leansys_bloom_bits(q);
            if (bloom & bits) != bits {
                continue;
            }
            if let Ok(idx) = entries.binary_search_by(|(k, _, _)| k.as_str().cmp(q.as_str())) {
                let (_, v_off, v_len) = entries[idx];
                if file.seek(SeekFrom::Start(v_off)).is_ok() {
                    let mut val_buf = vec![0u8; v_len];
                    if file.read_exact(&mut val_buf).is_ok() {
                        if let Ok(val_str) = String::from_utf8(val_buf) {
                            out.insert(q.clone(), val_str);
                        }
                    }
                }
            }
        }
        out
    }

    /// Persist `(file_hash, split_json)` entries into `file_splits.sst` (`LeanSys.Lsm` SST format,
    /// gated by `c_abi::verify_sst_block` and `c_abi::verify_module_cache_key`).
    pub fn leansys_sst_write_splits(&self, entries: &[(String, String)]) -> Result<()> {
        use std::io::{Read, Seek, SeekFrom};
        if entries.is_empty() {
            return Ok(());
        }
        let keys_valid = entries.iter().all(|(k, _)| !k.is_empty());
        let vals_valid = entries.iter().all(|(_, v)| !v.is_empty());
        let fits_u32 = entries.iter().fold(0u64, |acc, (k, v)| {
            acc + (k.len() as u64) + (v.len() as u64)
        }) < (u32::MAX as u64);
        if !crate::c_abi::verify_module_cache_key(
            keys_valid,
            vals_valid,
            fits_u32,
            !self.root.as_os_str().is_empty(),
            true,
        ) {
            anyhow::bail!(
                "C-ABI gate `leansys_verify_module_cache_key` rejected split cache entries"
            );
        }
        let mut merged = std::collections::HashMap::new();
        let sst_path = self.root.join("file_splits.sst");
        if let Ok((mut file, _)) = open_store_regular_nofollow(&self.root, &sst_path) {
            if let Some((_, existing_idx)) = Self::leansys_sst_read_index(&mut file) {
                for (k, v_off, v_len) in existing_idx {
                    if file.seek(SeekFrom::Start(v_off)).is_ok() {
                        let mut val_buf = vec![0u8; v_len];
                        if file.read_exact(&mut val_buf).is_ok() {
                            if let Ok(val_str) = String::from_utf8(val_buf) {
                                merged.insert(k, val_str);
                            }
                        }
                    }
                }
            }
        }
        for (k, v) in entries {
            merged.insert(k.clone(), v.clone());
        }
        let mut sorted: Vec<(String, String)> = merged.into_iter().collect();
        sorted.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        sorted.dedup_by(|a, b| a.0 == b.0);
        let mut cap = 24usize;
        for (k, v) in &sorted {
            cap += 12 + k.len() + v.len();
        }
        let mut buf = Vec::with_capacity(cap);
        let mut bloom = 0u64;
        for (k, v) in &sorted {
            bloom |= Self::leansys_bloom_bits(k);
            buf.extend_from_slice(v.as_bytes());
        }
        let index_off = buf.len() as u64;
        let mut v_off = 0u32;
        for (k, v) in &sorted {
            buf.extend_from_slice(&(k.len() as u32).to_le_bytes());
            buf.extend_from_slice(&v_off.to_le_bytes());
            buf.extend_from_slice(&(v.len() as u32).to_le_bytes());
            buf.extend_from_slice(k.as_bytes());
            v_off = v_off.saturating_add(v.len() as u32);
        }
        let footer_off = buf.len() as u64;
        let magic = 0x4C53_5354u32;
        let num_entries = sorted.len() as u32;
        buf.extend_from_slice(&magic.to_le_bytes());
        buf.extend_from_slice(&num_entries.to_le_bytes());
        buf.extend_from_slice(&index_off.to_le_bytes());
        buf.extend_from_slice(&bloom.to_le_bytes());
        if !crate::c_abi::verify_sst_block(
            magic,
            num_entries,
            index_off,
            footer_off,
            buf.len() as u64,
            bloom,
        ) {
            anyhow::bail!("C-ABI gate `leansys_verify_sst_block` rejected file_splits.sst");
        }
        match stat_store_nofollow(&self.root, &sst_path) {
            Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()),
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
        let created = match sst_path.parent() {
            Some(parent) => ensure_dir_tracking(parent, &self.root)?,
            None => Vec::new(),
        };
        write_bytes_durable(&sst_path, &buf, &created)?;
        Ok(())
    }

    /// Batch-lookup raw `split_json` strings from `file_splits.sst` (`LeanSys.Lsm`) first,
    /// falling back to `file_split_cache` for any remaining misses.
    pub fn batch_get_cached_file_splits(
        &self,
        content_hashes: &[String],
    ) -> Result<std::collections::HashMap<String, String>> {
        let mut out = self.leansys_sst_lookup_splits(content_hashes);
        if out.len() == content_hashes.len() {
            return Ok(out);
        }
        let misses: Vec<String> = content_hashes
            .iter()
            .filter(|h| !out.contains_key(*h))
            .cloned()
            .collect();
        for (fh, (split_json, _)) in batch_get_file_splits(&self.conn, &misses)? {
            out.insert(fh, split_json);
        }
        Ok(out)
    }

    /// Batch-store raw `(file_hash, split_json)` pairs into `file_splits.sst` (`LeanSys.Lsm`)
    /// and `file_split_cache`.
    pub fn batch_put_cached_file_splits(&self, entries: &[(String, String)]) -> Result<()> {
        if entries.is_empty() {
            return Ok(());
        }
        let _ = self.leansys_sst_write_splits(entries);
        let raw_entries: Vec<(String, String, String)> = entries
            .iter()
            .map(|(fh, sj)| (fh.clone(), sj.clone(), "[]".to_string()))
            .collect();
        batch_put_file_splits(&self.conn, &raw_entries)
    }

    /// Batch-lookup multiple file split results from `file_split_cache` in a single SQLite transaction.
    pub fn batch_get_file_splits(
        &self,
        file_hashes: &[String],
    ) -> Result<std::collections::HashMap<String, crate::splitter::SplitResult>> {
        let raw_vec: Vec<(String, String)> = batch_get_file_splits(&self.conn, file_hashes)?
            .into_iter()
            .map(|(fh, (split_json, _))| (fh, split_json))
            .collect();
        Ok(par_filter_map(&raw_vec, |(fh, split_json)| {
            serde_json::from_str::<crate::splitter::SplitResult>(split_json)
                .ok()
                .map(|split| (fh.clone(), split))
        })
        .into_iter()
        .collect())
    }

    /// Batch-store multiple parsed `SplitResult`s into `file_split_cache` in a single SQLite transaction.
    pub fn batch_put_file_splits(
        &self,
        entries: &[(String, &crate::splitter::SplitResult)],
    ) -> Result<()> {
        if entries.is_empty() {
            return Ok(());
        }
        let raw_entries = par_filter_map(entries, |(fh, split)| {
            let mut compact = (*split).clone();
            let keep_proof_text = compact.hygiene.has_sorry;
            compact.skeleton_source.clear();
            for sh in &mut compact.shards {
                sh.shard_source.clear();
                sh.signature_text.clear();
                sh.cone_env_hash.clear();
                if !keep_proof_text {
                    sh.proof_text.clear();
                }
            }
            let split_json = serde_json::to_string(&compact).ok()?;
            let hygiene_json = serde_json::to_string(&split.hygiene.flagged_items).ok()?;
            Some((fh.clone(), split_json, hygiene_json))
        });
        batch_put_file_splits(&self.conn, &raw_entries)
    }

    /// Extract a high-resolution `(mtime_sec, mtime_nsec_mixed, size_bytes)` stat tuple from `fs::Metadata`.
    pub fn extract_file_stat_tuple(meta: &fs::Metadata) -> (i64, i64, i64) {
        let mtime_nsec = meta.mtime_nsec()
            ^ (meta.ctime_nsec().wrapping_mul(31))
            ^ ((meta.ino() as i64).wrapping_mul(131));
        (meta.mtime(), mtime_nsec, meta.len() as i64)
    }

    /// Batch-lookup `(split_key, SplitResult)` by `(path_key, mtime_sec, mtime_nsec, size_bytes)`
    /// via a single SQLite join across `file_stat_cache` and `file_split_cache` without reading file contents.
    pub fn batch_get_file_splits_by_stat(
        &self,
        stats: &[(String, i64, i64, i64)],
    ) -> Result<std::collections::HashMap<String, (String, crate::splitter::SplitResult)>> {
        let raw_vec = batch_get_raw_file_splits_by_stat(&self.conn, stats)?;
        Ok(
            par_filter_map(&raw_vec, |(path_key, split_key, split_json)| {
                serde_json::from_str::<crate::splitter::SplitResult>(split_json)
                    .ok()
                    .map(|split| (path_key.clone(), (split_key.clone(), split)))
            })
            .into_iter()
            .collect(),
        )
    }

    /// Batch-insert or update `(path_key, mtime_sec, mtime_nsec, size_bytes, split_key)` rows in `file_stat_cache`.
    pub fn batch_put_file_stats(&self, entries: &[(String, i64, i64, i64, String)]) -> Result<()> {
        batch_put_file_stats(&self.conn, entries)
    }

    /// Compute the deterministic BLAKE3 cache key for `resolve_lake_env`:
    /// `BLAKE3(canon_project_dir + lean-toolchain + lakefile.lean + lake-manifest.json)`
    pub fn compute_lake_env_key(canon_project_dir: &Path) -> String {
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"lake-env-cache-v2\n");
        hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        hasher.update(b"\n");
        hasher.update(canon_project_dir.to_string_lossy().as_bytes());
        hasher.update(b"\n");
        for fname in [
            "lean-toolchain",
            "lakefile.lean",
            "lakefile.toml",
            "lake-manifest.json",
        ] {
            let p = canon_project_dir.join(fname);
            hasher.update(fname.as_bytes());
            hasher.update(b":");
            if let Ok(bytes) = fs::read(&p) {
                hasher.update(&bytes);
            }
            hasher.update(b"\n");
        }
        hasher.finalize().to_hex().to_string()
    }

    pub fn get_lake_env(
        &self,
        project_key: &str,
    ) -> Result<Option<std::collections::HashMap<String, String>>> {
        let env_json: Option<String> = self
            .conn
            .query_row(
                "SELECT env_json FROM lake_env_cache WHERE project_key = ?1",
                params![project_key],
                |r| r.get(0),
            )
            .optional()?;
        match env_json {
            Some(s) => {
                let map: std::collections::HashMap<String, String> = serde_json::from_str(&s)?;
                Ok(Some(map))
            }
            None => Ok(None),
        }
    }

    pub fn put_lake_env(
        &self,
        project_key: &str,
        env_map: &std::collections::HashMap<String, String>,
    ) -> Result<()> {
        let env_json = serde_json::to_string(env_map)?;
        let now = now_unix();
        self.upsert(
            "INSERT INTO lake_env_cache (project_key, env_json, updated_at)
             VALUES (?1, ?2, ?3)
             ON CONFLICT(project_key) DO UPDATE SET
                env_json = excluded.env_json,
                updated_at = excluded.updated_at",
            params![project_key, env_json, now],
        )?;
        Ok(())
    }

    pub fn blob_path(&self, blob_hash: &str) -> PathBuf {
        if !canonical_digest(blob_hash) { return PathBuf::new(); }
        self.root.join("blobs").join(&blob_hash[..2]).join(blob_hash)
    }

    /// Return a RAM-backed `tmpfs` staging directory (`/dev/shm/turbo-lean-staging-<uid>`) when available,
    /// falling back to `self.root.join("staging")` so temporary `.lean` shard files never touch disk.
    pub fn fast_staging_dir(&self) -> PathBuf {
        crate::shm_cache::register_store_root(&self.root);
        if Path::new("/dev/shm").is_dir() || std::env::var("TURBO_LEAN_STAGING_DIR").is_ok() {
            if let Some(dir) = crate::shm_cache::ensure_verified_private_staging_dir(None) {
                return dir;
            }
        }
        let fallback = self.root.join("staging");
        #[cfg(unix)]
        return match open_store_subdir_fd(&self.root, "staging", true) {
            Ok(fd) => {
                use std::os::unix::fs::PermissionsExt;
                let _ = fd.set_permissions(fs::Permissions::from_mode(0o700));
                fallback
            }
            Err(_) => PathBuf::from("/dev/null/turbo-lean-invalid-staging"),
        };
        #[cfg(not(unix))]
        {
            let _ = fs::create_dir_all(&fallback);
            fallback
        }
    }

    /// Batch-lookup multiple theorem shard keys in a single SQLite pass, verifying that the
    /// backing CAS blobs are digest-intact on disk BEFORE incrementing `hit_count` and
    /// `last_accessed`.
    pub fn batch_get_theorem_shards(
        &self,
        shard_keys: &[String],
        trust_domain: &str,
    ) -> Result<std::collections::HashMap<String, String>> {
        if shard_keys.is_empty() {
            return Ok(std::collections::HashMap::new());
        }
        let now = now_unix();
        let mut verified = std::collections::HashMap::with_capacity(shard_keys.len());
        let mut intact_cache: std::collections::HashMap<String, bool> =
            std::collections::HashMap::new();
        let mut hit_keys_in_order = Vec::new();
        let mut touched_blobs = std::collections::HashSet::new();

        if shard_keys.len() >= 128 {
            let mut db_map = std::collections::HashMap::with_capacity(shard_keys.len());
            {
                let mut scan_stmt = self.conn.prepare_cached(
                    "SELECT a.action_key, ao.blob_hash, b.size_bytes, b.last_accessed
                     FROM actions a JOIN action_outputs ao ON ao.action_key = a.action_key
                     JOIN blobs b ON b.blob_hash = ao.blob_hash
                     WHERE a.kind = 'theorem_shard' AND a.status = 'completed'
                       AND ((?1 = 'trusted' AND a.trust_domain = 'trusted' AND b.trust_domain = 'trusted')
                            OR (?1 != 'trusted' AND (a.trust_domain = 'trusted' OR a.trust_domain = ?1)))",
                )?;
                let mut rows = scan_stmt.query(params![trust_domain])?;
                while let Some(row) = rows.next()? {
                    db_map.insert(
                        row.get::<_, String>(0)?,
                        (
                            row.get::<_, String>(1)?,
                            row.get::<_, i64>(2)?,
                            row.get::<_, i64>(3)?,
                        ),
                    );
                }
            }
            for key in shard_keys {
                if let Some((blob_hash, sz, last_acc)) = db_map.get(key) {
                    let intact = *intact_cache.entry(blob_hash.clone()).or_insert_with(|| {
                        matches!(
                            probe_blob_digest(&self.blob_path(blob_hash), blob_hash, *sz as u64),
                            BlobDisk::Intact
                        )
                    });
                    if intact {
                        hit_keys_in_order.push(key.as_str());
                        if now - *last_acc >= 60 {
                            touched_blobs.insert(blob_hash.clone());
                        }
                        verified.insert(key.clone(), blob_hash.clone());
                    }
                }
            }
        } else {
            let mut sel_stmt = self.conn.prepare_cached(
                "SELECT ao.blob_hash, b.size_bytes, b.last_accessed FROM actions a
                 JOIN action_outputs ao ON ao.action_key = a.action_key
                 JOIN blobs b ON b.blob_hash = ao.blob_hash
                 WHERE a.action_key = ?1 AND a.status = 'completed'
                   AND ((?2 = 'trusted' AND a.trust_domain = 'trusted' AND b.trust_domain = 'trusted')
                        OR (?2 != 'trusted' AND (a.trust_domain = 'trusted' OR a.trust_domain = ?2)))
                 LIMIT 1",
            )?;
            for key in shard_keys {
                if let Some((blob_hash, sz, last_acc)) = sel_stmt
                    .query_row(params![key, trust_domain], |r| {
                        Ok((
                            r.get::<_, String>(0)?,
                            r.get::<_, i64>(1)?,
                            r.get::<_, i64>(2)?,
                        ))
                    })
                    .optional()?
                {
                    let intact = *intact_cache.entry(blob_hash.clone()).or_insert_with(|| {
                        matches!(
                            probe_blob_digest(&self.blob_path(&blob_hash), &blob_hash, sz as u64),
                            BlobDisk::Intact
                        )
                    });
                    if intact {
                        hit_keys_in_order.push(key.as_str());
                        if now - last_acc >= 60 {
                            touched_blobs.insert(blob_hash.clone());
                        }
                        verified.insert(key.clone(), blob_hash);
                    }
                }
            }
        }

        if !hit_keys_in_order.is_empty() {
            let tx = write_tx(&self.conn)?;
            {
                let mut upd_action = tx.prepare_cached(
                    "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
                )?;
                for k in hit_keys_in_order {
                    upd_action.execute(params![k])?;
                }
                if !touched_blobs.is_empty() {
                    let mut upd_blob = tx.prepare_cached(
                        "UPDATE blobs SET last_accessed = ?1 WHERE blob_hash = ?2",
                    )?;
                    for bh in touched_blobs {
                        upd_blob.execute(params![now, &bh])?;
                    }
                }
            }
            tx.commit()?;
        }
        Ok(verified)
    }

    /// Batch check for completed action keys in `trust_domain` (or `'trusted'`) whose backing
    /// output CAS blobs exist and verify their BLAKE3 digests on disk.
    pub fn batch_completed_action_keys(
        &self,
        keys: &[String],
        trust_domain: &str,
    ) -> Result<std::collections::HashSet<String>> {
        if keys.is_empty() {
            return Ok(std::collections::HashSet::new());
        }
        let mut hits = std::collections::HashSet::with_capacity(keys.len());
        let mut intact_cache: std::collections::HashMap<String, bool> =
            std::collections::HashMap::new();
        let mut stmt = self.conn.prepare_cached(
            "SELECT ao.blob_hash, b.size_bytes
             FROM actions a
             JOIN action_outputs ao ON ao.action_key = a.action_key
             JOIN blobs b ON b.blob_hash = ao.blob_hash
             WHERE a.action_key = ?1 AND a.status = 'completed'
               AND ((?2 = 'trusted' AND a.trust_domain = 'trusted' AND b.trust_domain = 'trusted')
                    OR (?2 != 'trusted' AND (a.trust_domain = 'trusted' OR a.trust_domain = ?2)))",
        )?;
        for k in keys {
            let outputs: Vec<(String, i64)> = stmt
                .query_map(params![k, trust_domain], |r| Ok((r.get(0)?, r.get(1)?)))?
                .collect::<std::result::Result<Vec<_>, _>>()?;
            if !outputs.is_empty()
                && outputs.iter().all(|(bh, sz)| {
                    *intact_cache.entry(bh.clone()).or_insert_with(|| {
                        matches!(
                            probe_blob_digest(&self.blob_path(bh), bh, (*sz).max(0) as u64),
                            BlobDisk::Intact
                        )
                    })
                })
            {
                hits.insert(k.clone());
            }
        }
        if !hits.is_empty() {
            let tx = write_tx(&self.conn)?;
            {
                let mut upd = tx.prepare_cached(
                    "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
                )?;
                for k in &hits {
                    upd.execute(params![k])?;
                }
            }
            tx.commit()?;
        }
        Ok(hits)
    }

    /// Batch-insert or update imported `.tlpack` blobs, actions, and action_outputs inside a single
    /// `BEGIN IMMEDIATE ... COMMIT` SQLite transaction.
    pub fn batch_import_pack_metadata(
        &mut self,
        blobs: &[(String, String, i64, i64)],
        actions: &[ActionRecord],
    ) -> Result<(usize, usize)> {
        self.batch_import_pack_metadata_with_domain(blobs, actions, "trusted")
    }

    pub fn batch_import_pack_metadata_with_domain(
        &mut self,
        blobs: &[(String, String, i64, i64)],
        actions: &[ActionRecord],
        trust_domain: &str,
    ) -> Result<(usize, usize)> {
        let counts =
            batch_import_pack_metadata_with_domain(&self.conn, blobs, actions, trust_domain)?;
        self.sync_sqlite_durable()?;
        Ok(counts)
    }

    /// Durably persist committed SQLite WAL/database pages before publishing external filesystem
    /// completion stamps (`locks/last_import_stamp`, `locks/cached_portable_manifest.json`) or
    /// unlinking durable deferred-pack recovery spool records.
    ///
    /// First requests `PRAGMA wal_checkpoint(PASSIVE)` (under `PRAGMA synchronous = FULL`) so
    /// checkpointed database pages are synced when no concurrent reader pins the WAL, then
    /// explicitly opens and runs `durability_barrier` (`fsync`) on `state.db` and `state.db-wal`
    /// (if present), plus `sync_dir(&self.root)` if `state.db-wal` had not yet been synced in the
    /// directory. Fails closed (`Err`) if any barrier fails so callers never retire recovery spools
    /// or publish warm-import stamps ahead of SQLite durability.
    pub(crate) fn sync_sqlite_durable(&self) -> Result<()> {
        let root_fd = open_dir_fd(&self.root, false)?;
        verify_sqlite_files_in_dir_nofollow(&root_fd)?;
        let prior_sync: i64 = self.conn.query_row("PRAGMA synchronous", [], |r| r.get(0)).unwrap_or(1);
        self.conn.execute_batch("PRAGMA synchronous = FULL;")?;
        let ckpt_res: Result<(i64, i64, i64)> = self.conn
            .query_row("PRAGMA wal_checkpoint(PASSIVE)", [], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
            .map_err(Into::into);
        let _ = self.conn.execute_batch(&format!("PRAGMA synchronous = {};", prior_sync.max(1)));
        let (_busy, log_frames, ckpt_frames) = ckpt_res?;
        let (db_path, wal_path) = (self.root.join("state.db"), self.root.join("state.db-wal"));
        let (db_file, _) = open_store_regular_nofollow(&self.root, &db_path)
            .with_context(|| format!("open {} for SQLite durability barrier", db_path.display()))?;
        durability_barrier(&db_file).with_context(|| format!("fsync {} for SQLite durability barrier", db_path.display()))?;
        match open_store_regular_nofollow(&self.root, &wal_path) {
            Ok((wal_file, _)) => {
                durability_barrier(&wal_file).with_context(|| format!("fsync {} for SQLite durability barrier", wal_path.display()))?;
                durability_barrier(&root_fd)?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                anyhow::ensure!(log_frames <= ckpt_frames, "SQLite WAL {} disappeared with {} uncheckpointed frames ({} logged, {} checkpointed)",
                    wal_path.display(), log_frames - ckpt_frames, log_frames, ckpt_frames);
            }
            Err(e) => return Err(e).with_context(|| format!("open {} for SQLite durability barrier", wal_path.display())),
        }
        Ok(())
    }

    /// Digest-checked presence of a CAS blob against its `blobs` row (or direct BLAKE3 check when
    /// the blob has no row yet).
    fn blob_intact_by_row(&self, blob_hash: &str) -> bool {
        let path = self.blob_path(blob_hash);
        let recorded: Option<i64> = self
            .conn
            .prepare_cached("SELECT size_bytes FROM blobs WHERE blob_hash = ?1")
            .and_then(|mut st| st.query_row(params![blob_hash], |r| r.get(0)).optional())
            .ok()
            .flatten();
        match recorded {
            Some(sz) => matches!(
                probe_blob_digest(&path, blob_hash, sz.max(0) as u64),
                BlobDisk::Intact
            ),
            None => read_cas_blob_verified(&path, blob_hash, None).is_some(),
        }
    }

    /// Digest-checked presence test for every output blob of an action.
    fn entries_intact_on_disk(&self, entries: &[BlobEntry]) -> bool {
        entries.iter().all(|e| {
            matches!(
                probe_blob_digest(&self.blob_path(&e.blob_hash), &e.blob_hash, e.size_bytes),
                BlobDisk::Intact
            )
        })
    }

    /// A `.done` marker is only trusted while its action still has a completed row in the DB
    /// (GC may have evicted it) and all of its blobs are intact on disk.
    fn done_outputs_valid(
        &self,
        action_key: &str,
        trust_domain: &str,
        outputs: &[BlobEntry],
    ) -> bool {
        !outputs.is_empty()
            && self
                .conn
                .query_row(
                    "SELECT 1 FROM actions WHERE action_key = ?1 AND trust_domain = ?2 AND status = 'completed'",
                    params![action_key, trust_domain],
                    |_| Ok(()),
                )
                .optional()
                .ok()
                .flatten()
                .is_some()
            && self.entries_intact_on_disk(outputs)
    }

    pub fn get_cached_action_no_hit_bump(
        &self,
        action_key: &str,
        trust_domain: &str,
    ) -> Result<Option<Vec<BlobEntry>>> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT b.blob_hash, b.kind, b.size_bytes, ao.rel_path
             FROM actions a
             JOIN action_outputs ao ON ao.action_key = a.action_key
             JOIN blobs b ON b.blob_hash = ao.blob_hash
             WHERE a.action_key = ?1
               AND (a.trust_domain = ?2 OR (?2 = 'local_unaudited' AND a.trust_domain = 'trusted'))
               AND a.status = 'completed'
               AND (a.trust_domain != 'trusted' OR b.trust_domain = 'trusted')
             ORDER BY ao.rel_path ASC",
        )?;
        let entries: Vec<BlobEntry> = stmt
            .query_map(params![action_key, trust_domain], |row| {
                Ok(BlobEntry {
                    blob_hash: row.get(0)?,
                    kind: row.get(1)?,
                    size_bytes: row.get::<_, i64>(2)? as u64,
                    rel_path: row.get(3)?,
                })
            })?
            .collect::<std::result::Result<Vec<_>, _>>()?;
        if entries.is_empty() {
            return Ok(None);
        }
        if !self.entries_intact_on_disk(&entries) {
            return Ok(None);
        }
        Ok(Some(entries))
    }

    pub(crate) fn get_cached_action_duration_ms(
        &self,
        action_key: &str,
        trust_domain: &str,
    ) -> Option<u64> {
        let dur: Option<i64> = self
            .conn
            .prepare_cached(
                "SELECT duration_ms
                 FROM actions
                 WHERE action_key = ?1
                   AND (trust_domain = ?2 OR (?2 = 'local_unaudited' AND trust_domain = 'trusted'))
                   AND status = 'completed' AND kind = 'module_unit'",
            )
            .and_then(|mut st| st.query_row(params![action_key, trust_domain], |r| r.get(0)).optional())
            .ok()
            .flatten();
        dur.filter(|&d| d > 0).map(|d| d as u64)
    }

    pub fn get_cached_action(
        &self,
        action_key: &str,
        trust_domain: &str,
    ) -> Result<Option<Vec<BlobEntry>>> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT b.blob_hash, b.kind, b.size_bytes, ao.rel_path, b.last_accessed
             FROM actions a
             JOIN action_outputs ao ON ao.action_key = a.action_key
             JOIN blobs b ON b.blob_hash = ao.blob_hash
             WHERE a.action_key = ?1
               AND (a.trust_domain = ?2 OR (?2 = 'local_unaudited' AND a.trust_domain = 'trusted'))
               AND a.status = 'completed'
               AND (a.trust_domain != 'trusted' OR b.trust_domain = 'trusted')
             ORDER BY ao.rel_path ASC",
        )?;

        let mut needs_touch = false;
        let now = now_unix();
        let entries: Vec<BlobEntry> = stmt
            .query_map(params![action_key, trust_domain], |row| {
                let last_acc: i64 = row.get(4)?;
                if now - last_acc >= 60 {
                    needs_touch = true;
                }
                Ok(BlobEntry {
                    blob_hash: row.get(0)?,
                    kind: row.get(1)?,
                    size_bytes: row.get::<_, i64>(2)? as u64,
                    rel_path: row.get(3)?,
                })
            })?
            .collect::<std::result::Result<Vec<_>, _>>()?;

        if entries.is_empty() {
            return Ok(None);
        }

        // Verify all blobs actually exist on disk
        if !self.entries_intact_on_disk(&entries) {
            return Ok(None);
        }

        if let Ok(tx) = write_tx(&self.conn) {
            if let Err(error) = tx.execute(
                "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
                params![action_key],
            ) {
                eprintln!(
                    "Action hit-count update on cache hit for {action_key} failed: {error:#}"
                );
            }
            if needs_touch {
                let _ = tx.execute(
                    "UPDATE blobs SET last_accessed = ?1
                     WHERE blob_hash IN (SELECT blob_hash FROM action_outputs WHERE action_key = ?2)",
                    params![now, action_key],
                );
            }
            let _ = tx.commit();
        }

        Ok(Some(entries))
    }

    /// Crash-safe Singleflight acquisition using OS kernel `flock` + monotonic fencing tokens.
    /// If another unaware agent is already computing `action_key`, this blocks on the kernel
    /// lock and returns `SingleflightOutcome::CacheHit { coalesced: true }` as soon as the
    /// leader publishes the result.
    pub fn acquire_singleflight(
        &mut self,
        action_key: &str,
        toolchain: &str,
        kind: &str,
        trust_domain: &str,
    ) -> Result<SingleflightOutcome> {
        let done_name = format!("{action_key}.done");
        if trust_domain == "trusted" {
            if let Some((done_bytes, _)) = read_in_store_subdir(&self.root, "locks", &done_name)? {
                if let Ok(outputs) = serde_json::from_slice::<Vec<BlobEntry>>(&done_bytes) {
                    if self.done_outputs_valid(action_key, trust_domain, &outputs) {
                        if let Ok(tx) = write_tx(&self.conn) {
                            if let Err(error) = tx.execute(
                                "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
                                params![action_key],
                            ) {
                                eprintln!(
                                    "Action hit-count update on singleflight done marker for {action_key} failed: {error:#}"
                                );
                            }
                            let _ = tx.commit();
                        }
                        return Ok(SingleflightOutcome::CacheHit {
                            outputs,
                            coalesced: false,
                        });
                    }
                }
            }
        }
        if let Some(outputs) = self.get_cached_action(action_key, trust_domain)? {
            return Ok(SingleflightOutcome::CacheHit {
                outputs,
                coalesced: false,
            });
        }

        let lock_name = format!("{action_key}.lock");
        let waiters_name = format!("{action_key}.waiters");
        let lock_file = open_store_lock_file(&self.root, &lock_name, true)?;

        use std::os::unix::io::AsRawFd;
        let fd = lock_file.as_raw_fd();

        // Try non-blocking exclusive lock first
        let rc = unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) };
        let mut waited_on_peer = false;

        if rc != 0 {
            // Another agent is currently running this exact action!
            waited_on_peer = true;
            let mut counted_by_leader = false;
            if let Ok(mut wf) = open_store_lock_file(&self.root, &waiters_name, true) {
                let wfd = wf.as_raw_fd();
                if unsafe { libc::flock(wfd, libc::LOCK_EX) } == 0 {
                    let mut buf = Vec::new();
                    if wf.read_to_end(&mut buf).is_ok()
                        && !buf.starts_with(b"S")
                        && wf.write_all(b"1").is_ok()
                    {
                        counted_by_leader = true;
                    }
                    unsafe {
                        libc::flock(wfd, libc::LOCK_UN);
                    }
                }
            }

            // Block in kernel on shared lock so all followers wake up in parallel as soon as leader finishes
            let wait_rc = unsafe { libc::flock(fd, libc::LOCK_SH) };
            if wait_rc != 0 {
                anyhow::bail!("flock wait failed for action {}", action_key);
            }

            if trust_domain == "trusted" {
                if let Ok(Some((done_bytes, _))) = read_in_store_subdir(&self.root, "locks", &done_name) {
                    if let Ok(outputs) = serde_json::from_slice::<Vec<BlobEntry>>(&done_bytes) {
                        if self.done_outputs_valid(action_key, trust_domain, &outputs) {
                            if !counted_by_leader {
                                if let Ok(tx) = write_tx(&self.conn) {
                                    let _ = tx.execute(
                                        "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
                                        params![action_key],
                                    );
                                    let _ = tx.execute(
                                        "UPDATE meta_counters SET val = val + 1 WHERE name = 'coalesced_waits'",
                                        [],
                                    );
                                    let _ = tx.commit();
                                }
                            }
                            unsafe {
                                libc::flock(fd, libc::LOCK_UN);
                            }
                            return Ok(SingleflightOutcome::CacheHit {
                                outputs,
                                coalesced: true,
                            });
                        }
                    }
                }
            }

            // Leader did not write .done (e.g. crashed before publishing); upgrade to LOCK_EX for recovery
            let ex_rc = unsafe { libc::flock(fd, libc::LOCK_EX) };
            if ex_rc != 0 {
                anyhow::bail!("flock upgrade failed for action {}", action_key);
            }
        }

        // `.lock` files are never unlinked, so `lock_file` is always the inode at `lock_path`;
        // verify defensively and restart if anything external replaced it.
        let lock_id = |m: fs::Metadata| (m.dev(), m.ino());
        if open_store_lock_file(&self.root, &lock_name, false)
            .and_then(|f| f.metadata())
            .ok()
            .map(lock_id)
            != lock_file.metadata().ok().map(lock_id)
        {
            unsafe {
                libc::flock(fd, libc::LOCK_UN);
            }
            drop(lock_file);
            return self.acquire_singleflight(action_key, toolchain, kind, trust_domain);
        }

        // Now we hold LOCK_EX! If we waited on a peer, re-check if the prior holder completed the action
        if waited_on_peer {
            if let Some(outputs) = self.get_cached_action(action_key, trust_domain)? {
                let _ = self.conn.execute(
                    "UPDATE meta_counters SET val = val + 1 WHERE name = 'coalesced_waits'",
                    [],
                );
                unsafe {
                    libc::flock(fd, libc::LOCK_UN);
                }
                return Ok(SingleflightOutcome::CacheHit {
                    outputs,
                    coalesced: true,
                });
            }
        }

        if waited_on_peer {
            let _ = unlink_in_store_subdir(&self.root, "locks", &done_name, false);
            let _ = unlink_in_store_subdir(&self.root, "locks", &waiters_name, false);
        }

        Ok(SingleflightOutcome::Leader(SingleflightLease {
            unit_stage: None,
            action_key: action_key.to_string(),
            toolchain: toolchain.to_string(),
            kind: kind.to_string(),
            fencing_token: 0,
            lock_file,
        }))
    }

    // Publication acquires this after the action lease and GC guard. Never acquire
    // another action lease while holding this lock. Contention must not
    // send a competing writer down the unconditional replace path.
    pub(crate) fn native_ingest_guard(&self) -> Result<File> {
        let dir = open_store_subdir_fd(&self.root, "blobs", false)?;
        let start = std::time::Instant::now();
        let mut delay = std::time::Duration::from_micros(500);
        loop {
            match try_flock_fd(&dir, true) {
                Ok(()) => {
                    crate::module_builder::timeline!("ingest_guard_wait_us", (start.elapsed().as_micros(), format!("{:?}", std::thread::current().id())));
                    self.rollback_cas_journal(false);
                    return Ok(dir);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    anyhow::ensure!(start.elapsed().as_secs() < 10, "native CAS ingest busy");
                    std::thread::sleep(delay);
                    delay = (delay * 2).min(std::time::Duration::from_millis(5));
                }
                Err(e) => return Err(e.into()),
            }
        }
    }

    // Only borrow a completed output as a content reference. No new seal,
    // registration or hardlink. The caller supplies independently read bytes.
    pub(crate) fn reference_native_blob(
        &self, hash: &str, kind: &str, rel: &str, bytes: &[u8],
        batch_dirs: Option<&mut std::collections::BTreeSet<PathBuf>>,
    ) -> Result<bool> {
        anyhow::ensure!(blake3::hash(bytes).to_hex().as_str() == hash, "Local digest mismatch");
        Ok(matches!(
            self.reference_checked_native_blob(hash, kind, rel, bytes.len() as u64, batch_dirs)?,
            NativePeer::Eligible
        ))
    }

    fn reference_checked_native_blob(
        &self, hash: &str, kind: &str, rel: &str, size: u64,
        batch_dirs: Option<&mut std::collections::BTreeSet<PathBuf>>,
    ) -> Result<NativePeer> {
        let observed = self.inspect_native_peer(hash, kind, rel, size)?;
        let NativePeer::Eligible = observed else {
            return Ok(observed);
        };
        let dest = self.blob_path(hash);
        let parent = dest.parent().expect("blob shard");
        if let Some(dirs) = batch_dirs {
            dirs.insert(parent.to_owned());
            dirs.extend(ensure_dir_tracking(parent, &self.root)?);
        } else {
            sync_store_dir(&self.root, parent)?;
            for dir in ensure_dir_tracking(parent, &self.root)? {
                sync_store_dir(&self.root, &dir)?;
            }
        }
        Ok(NativePeer::Eligible)
    }

    fn inspect_native_peer(
        &self, hash: &str, kind: &str, rel: &str, size: u64,
    ) -> Result<NativePeer> {
        // The schema stores kind per digest, not per output. A conflicting
        // kind would be read back incorrectly even after a physical rewrite.
        let prior_kind: Option<String> = self.conn.query_row(
            "SELECT kind FROM blobs WHERE blob_hash=?1", [hash], |r| r.get(0),
        ).optional()?;
        anyhow::ensure!(
            prior_kind.as_deref().is_none_or(|k| k == kind),
            "Ambiguous native CAS kind for {hash}"
        );
        let dest = self.blob_path(hash);
        let (mut peer, meta) = match open_store_regular_nofollow(&self.root, &dest) {
            Ok(pair) => pair,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(NativePeer::Missing),
            Err(e) => return Err(e.into()),
        };
        // Failure to qualify for borrowing is not a failure to produce.
        // Never derive ownership, a new pin or audit authority from this FD.
        if meta.mode() & 0o7777 != 0o444 || meta.len() != size {
            return Ok(NativePeer::LocalCopy(meta));
        }
        let registered: bool = self.conn.query_row(
            "SELECT EXISTS (
                SELECT 1 FROM blobs b JOIN action_outputs o USING(blob_hash)
                JOIN actions a USING(action_key)
                WHERE b.blob_hash=?1 AND b.inode=?2 AND b.size_bytes=?3
                  AND b.trust_domain='trusted' AND b.kind=?5
                  AND a.status='completed' AND a.trust_domain='trusted'
                  AND (
                    (substr(?4,1,4)<>'thm:' AND substr(o.rel_path,1,4)<>'thm:'
                       AND b.pin_level >= 1 AND (a.kind='module_unit' OR
                         (a.kind='module_full' AND EXISTS (
                            SELECT 1 FROM attestations t WHERE t.action_key=a.action_key
                            AND t.checker_name='turbo-lean-ci-gate'))))
                    OR (o.rel_path=?4 AND ?4='thm:trace_log' AND ?5='trace_log'
                        AND a.kind='module_unit' AND b.pin_level >= 1)
                    OR (o.rel_path=?4 AND ?4='thm:csimp_posture' AND ?5='csimp_posture'
                        AND b.pin_level >= 0 AND a.kind IN ('csimp_obs','module_unit'))
                  )
            )",
            params![hash, meta.ino() as i64, size, rel, kind],
            |r| r.get(0),
        )?;
        if !registered {
            return Ok(NativePeer::LocalCopy(meta));
        }
        let mut digest = blake3::Hasher::new();
        let length = std::io::copy(&mut peer, &mut digest)?;
        anyhow::ensure!(length == meta.len(), "Native peer size changed");
        if digest.finalize().to_hex().as_str() != hash {
            return Ok(NativePeer::LocalCopy(meta));
        }
        durability_barrier(&peer)?;
        let (_, current) = open_store_regular_nofollow(&self.root, &dest)?;
        anyhow::ensure!(
            current.is_file() && current.mode() == meta.mode()
                && (current.dev(), current.ino()) == (meta.dev(), meta.ino())
                && (current.ctime(), current.ctime_nsec()) == (meta.ctime(), meta.ctime_nsec()),
            "CAS output changed during reference verification: {hash}"
        );
        Ok(NativePeer::Eligible)
    }

    fn commit_cas_entries(&self, entries: Vec<CasRollbackEntry>) {
        let mut unlinked = false;
        for entry in entries {
            match entry {
                CasRollbackEntry::UnlinkCreated { created_key, .. } => mark_cas_inode_committed(created_key),
                CasRollbackEntry::RestoreDisplaced { created_key, old_key, rb_path, .. } => {
                    mark_cas_inode_committed(created_key);
                    let _ = unlink_store_nofollow(&self.root, &rb_path);
                    unlinked = true;
                    if old_key != created_key { unseal_cas_inode(old_key.0, old_key.1); }
                }
            }
        }
        if unlinked { let _ = sync_store_subdir(&self.root, "staging"); }
    }

    fn rollback_cas_entries(&self, entries: Vec<CasRollbackEntry>, already_fenced: bool) {
        rollback_cas_entries_at(&self.root, Some(&self.conn), entries, already_fenced);
    }

    fn commit_cas_journal(&self) { self.commit_cas_entries(std::mem::take(&mut *self.cas_rollback_journal.borrow_mut())); }
    fn rollback_cas_journal(&self, already_fenced: bool) { self.rollback_cas_entries(std::mem::take(&mut *self.cas_rollback_journal.borrow_mut()), already_fenced); }

    fn finish_cas_tx<T>(&self, tx: rusqlite::Transaction<'_>, body: Result<T>, rb_entries: Vec<CasRollbackEntry>, already_fenced: bool) -> Result<T> {
        let res = match body { Ok(v) => tx.commit().map(|()| v).map_err(anyhow::Error::from), Err(e) => { drop(tx); Err(e) } };
        match &res { Ok(_) => self.commit_cas_entries(rb_entries), Err(_) => self.rollback_cas_entries(rb_entries, already_fenced) }
        res
    }

    fn reusable_cas_inode(&self, dest: &Path, hash: &str, expected_len: u64, allow_committed_row: bool) -> Result<Option<i64>> {
        self.reusable_cas_inode_inner(dest, hash, expected_len, allow_committed_row, None)
    }

    fn reusable_cas_inode_inner(&self, dest: &Path, hash: &str, expected_len: u64, allow_committed_row: bool, dirs: Option<&mut std::collections::BTreeSet<PathBuf>>) -> Result<Option<i64>> {
        let (mut file, meta) = match open_store_regular_nofollow(&self.root, dest) {
            Ok(pair) => pair,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(_) if stat_store_nofollow(&self.root, dest).is_ok_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFREG) => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        if meta.mode() & 0o7777 != 0o444 || meta.uid() != unsafe { libc::geteuid() } { return Ok(None); }
        let ino = meta.ino() as i64;
        let owned = is_exclusively_created_immutable_cas_inode(&meta, hash)
            || (allow_committed_row && self.conn.query_row("SELECT EXISTS(SELECT 1 FROM blobs WHERE blob_hash = ?1 AND inode = ?2)", params![hash, ino], |r| r.get::<_, bool>(0))?);
        if !owned || !verify_open_cas_blob_ref(&mut file, hash, expected_len)? { return Ok(None); }
        durability_barrier(&file)?;
        if let Some(parent) = dest.parent() {
            let ancestors = ensure_dir_tracking(parent, &self.root)?;
            if let Some(dirs) = dirs {
                dirs.insert(parent.to_owned());
                dirs.extend(ancestors);
            } else {
                sync_store_dir(&self.root, parent)?;
                for dir in ancestors { sync_store_dir(&self.root, &dir)?; }
            }
        }
        Ok(Some(ino))
    }

    fn prestage_cas_if_needed(&self, dest: &Path, hash: &str, bytes: &[u8], allow_committed_row: bool) -> Result<Option<PrivateStagedCasBlob>> {
        if self.reusable_cas_inode(dest, hash, bytes.len() as u64, allow_committed_row)?.is_some() { Ok(None) }
        else { PrivateStagedCasBlob::create(&self.root, dest, hash, bytes, false).map(Some) }
    }

    fn resolve_or_install_cas_blob(&self, dest: &Path, hash: &str, bytes: &[u8], staged_opt: Option<PrivateStagedCasBlob>, allow_committed_row: bool, rb_out: &mut Vec<CasRollbackEntry>) -> Result<i64> {
        if let Some(ino) = self.reusable_cas_inode(dest, hash, bytes.len() as u64, allow_committed_row)? { return Ok(ino); }
        let st = match staged_opt { Some(s) => s, None => PrivateStagedCasBlob::create(&self.root, dest, hash, bytes, false)? };
        st.install_onto(dest, hash, false, rb_out)
    }

    fn swap_cas_blob_and_sync_ledger(&self, dest: &Path, hash: &str, bytes: &[u8], allow_tlz1: bool, force_replace: bool, touch_access: bool, precheck_nlink_one: Option<(u64, u64)>) -> Result<bool> {
        let (staged, tx, locks, mut rb_entries) = (PrivateStagedCasBlob::create(&self.root, dest, hash, bytes, allow_tlz1)?, write_tx(&self.conn)?, cas_exclusive_locks(dest)?, Vec::new());
        let body = (|| -> Result<bool> {
            if let Some(exp_key) = precheck_nlink_one {
                let Ok((_, cur_m)) = open_store_regular_nofollow(&self.root, dest) else { return Ok(false); };
                if (cur_m.dev(), cur_m.ino()) != exp_key || cur_m.nlink() != 1 { return Ok(false); }
            }
            let new_ino = staged.install_onto(dest, hash, force_replace, &mut rb_entries)?;
            let updated = if touch_access { tx.execute("UPDATE blobs SET inode = ?1, last_accessed = ?2 WHERE blob_hash = ?3", params![new_ino, now_unix(), hash])? }
                else { tx.execute("UPDATE blobs SET inode = ?1 WHERE blob_hash = ?2", params![new_ino, hash])? };
            anyhow::ensure!(updated == 1, "CAS blob {hash} missing from ledger");
            Ok(true)
        })();
        let res = self.finish_cas_tx(tx, body, rb_entries, true);
        drop(locks);
        res
    }

    fn open_cas_stripe_fds<'a>(&self, root_fd: &File, hashes: impl IntoIterator<Item = &'a str>, require_canonical: bool) -> Result<Vec<File>> {
        let blobs_fd = child_directory(root_fd, std::ffi::OsStr::new("blobs"), false)?;
        let (mut seen_shards, mut stripes) = ([false; 256], std::collections::BTreeSet::new());
        for h in hashes {
            if require_canonical { anyhow::ensure!(canonical_digest(h), "Invalid unit digest"); }
            else { validate_cas_digest_gate(h)?; anyhow::ensure!(h.len() >= 2, "Invalid CAS digest: {h}"); }
            let p_str = &h[..2];
            let prefix = parse_cas_shard_prefix(std::ffi::OsStr::new(p_str))?;
            if !std::mem::replace(&mut seen_shards[prefix as usize], true) {
                ignore_missing(child_directory(&blobs_fd, std::ffi::OsStr::new(p_str), false).map(drop))?;
            }
            stripes.insert(prefix % CAS_LOCK_STRIPES);
        }
        drop(blobs_fd);
        if stripes.is_empty() { return Ok(Vec::new()); }
        let locks_fd = child_directory(root_fd, std::ffi::OsStr::new("locks"), true)?;
        Ok(stripes.into_iter().map(|s| open_file_in_dir_nofollow(&locks_fd, &format!("cas_stripe_{s:02x}.lock"), true, true)).collect::<std::io::Result<_>>()?)
    }

    fn lock_cas_stripes_for_hashes<'a>(&self, hashes: impl IntoIterator<Item = &'a str>) -> Result<Option<CasBatchStripeLocks>> {
        let root_fd = open_dir_fd(&self.root, false)?;
        let fds = self.open_cas_stripe_fds(&root_fd, hashes, false)?;
        if fds.is_empty() { return Ok(None); }
        retry_cas_flock(true, || {
            try_flock_fd(&root_fd, false)?;
            for (i, fd) in fds.iter().enumerate() {
                if let Err(e) = try_flock_fd(fd, true) {
                    for prev in fds[..i].iter().rev() { unlock_flock_fd(prev); }
                    unlock_flock_fd(&root_fd);
                    return Err(e);
                }
            }
            Ok(())
        })?;
        Ok(Some(CasBatchStripeLocks { _stripes: fds, _root: root_fd }))
    }

    /// Stage bytes into an immutable `0444` CAS blob and return its BLAKE3 hash.
    pub fn store_immutable_blob(&self, bytes: &[u8], kind: &str, trust_domain: &str, pin_level: i64) -> Result<String> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let hash = blake3::hash(bytes).to_hex().to_string();
        validate_cas_digest_gate(&hash)?;
        let dest = self.blob_path(&hash);
        let staged_opt = self.prestage_cas_if_needed(&dest, &hash, bytes, true)?;
        let tx = write_tx(&self.conn)?;
        let locks = cas_exclusive_locks(&dest)?;
        let mut rb_entries = Vec::new();
        let body = (|| -> Result<()> {
            let inode = self.resolve_or_install_cas_blob(&dest, &hash, bytes, staged_opt, true, &mut rb_entries)?;
            tx.execute(BLOBS_SYNC_UPSERT_SQL, params![hash, kind, bytes.len() as i64, inode, now_unix(), pin_level, trust_domain])?;
            Ok(())
        })();
        let res = self.finish_cas_tx(tx, body, rb_entries, true);
        drop(locks);
        res?;
        Ok(hash)
    }

    /// Stage and insert multiple immutable `0444` CAS blobs in a single atomic SQLite transaction.
    /// Each item in `items` is `(blob_hash, bytes, kind, rel_path, size_bytes)`. If `blob_hash` is empty,
    /// it is computed via `blake3::hash(&bytes)`.
    pub fn batch_store_immutable_blobs(
        &mut self,
        items: &[(String, Vec<u8>, String, String, u64)],
        trust_domain: &str,
        pin_level: i64,
    ) -> Result<Vec<BlobEntry>> {
        self.stage_blob_batch(items, trust_domain, pin_level, None)
    }

    pub(crate) fn stage_blob_batch(
        &mut self,
        items: &[(String, Vec<u8>, String, String, u64)],
        trust_domain: &str,
        pin_level: i64,
        ingest: Option<(&File, &mut SingleflightLease)>,
    ) -> Result<Vec<BlobEntry>> {
        self.stage_batch_inner(items, trust_domain, pin_level, ingest, &[], &[], None)
    }

    #[cfg(test)]
    fn publish_module_group(
        &mut self, jobs: Vec<(String, i64, Vec<(String, Vec<u8>, String, String, u64)>)>,
        toolchain: &str, domain: &str, pin: i64,
    ) -> Result<()> {
        self.publish_verified_group(jobs, Default::default(), &[], toolchain, domain, pin, None)
    }

    /// Sort both kinds of lease before taking publication, ingest and DB locks.
    /// Snapshot-only hits still commit their independently verified authority.
    /// For changed outputs the writer omits both authority and observations.
    /// Already queued groups drain even after a scheduler failure; a single
    /// job exceeding the file limit fails closed rather than splitting a module.
    pub(crate) fn publish_verified_group(
        &mut self, jobs: Vec<(String, i64, Vec<(String, Vec<u8>, String, String, u64)>)>,
        observations: std::collections::BTreeMap<String, Vec<u8>>,
        rows: &[crate::zygote::VerifiedAuthorityRow], toolchain: &str, domain: &str, pin: i64,
        budget: Option<&SyncBudget<'_>>,
    ) -> Result<()> {
        anyhow::ensure!(jobs.len() <= 32 && observations.len() <= 32, "oversized CAS group");
        anyhow::ensure!(domain == "trusted" || (observations.is_empty() && rows.is_empty()), "Untrusted authority group");
        let mut jobs: Vec<_> = jobs.into_iter().map(|(key, ms, blobs)| (key, ms, blobs, "module_unit")).collect();
        for (key, bytes) in observations {
            crate::kernel::parse_compiled_csimp_observation_json(&bytes)?;
            let size = bytes.len() as u64;
            jobs.push((key, 0, vec![(String::new(), bytes, "csimp_posture".into(), "thm:csimp_posture".into(), size)], "csimp_obs"));
        }
        jobs.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        anyhow::ensure!(jobs.windows(2).all(|p| p[0].0 != p[1].0), "duplicate CAS action");
        let mut actions = Vec::new();
        let mut items = Vec::new();
        for (key, duration, blobs, kind) in jobs {
            anyhow::ensure!(!blobs.is_empty(), "empty module action");
            if kind == "module_unit" { crate::module_builder::timeline!("cas_start", key); }
            if let SingleflightOutcome::Leader(lease) = self.acquire_singleflight(&key, toolchain, kind, domain)? {
                let start = items.len();
                items.extend(blobs);
                actions.push((lease, duration, start..items.len()));
            }
        }
        if actions.is_empty() && rows.is_empty() { return Ok(()); }
        anyhow::ensure!(items.len() <= 128, "CAS group exceeds file limit");
        ensure_checked_integrity_pragmas(&self.conn)?;
        if actions.is_empty() {
            return self.install_verified_group_rows(rows, None);
        }
        let _guard = acquire_cas_publication_guard(&self.root)?;
        crate::module_builder::timeline!("ingest_wait", actions.len());
        let _ingest = (domain == "trusted").then(|| self.native_ingest_guard()).transpose()?;
        crate::module_builder::timeline!("ingest_ready", actions.len());
        let result = self.stage_batch_inner(&items, domain, pin, None, &actions, rows, budget);
        if !rows.is_empty() { self.reset_authority_snapshot(); }
        let _ = unlink_in_store_subdir(&self.root, "locks", "cached_portable_manifest.json", false);
        if result.is_err() {
            for (lease, _, _) in &actions { self.remove_singleflight_done(&lease.action_key); }
        }
        let entries = result?;
        for (lease, _, range) in &actions {
            if lease.kind == "module_unit" { crate::module_builder::timeline!("cas_committed", lease.action_key); }
            if domain == "trusted" {
                self.write_singleflight_done(&lease.action_key, &entries[range.clone()])?;
            }
        }
        Ok(())
    }

    fn stage_batch_inner(
        &mut self, items: &[(String, Vec<u8>, String, String, u64)], trust_domain: &str,
        pin_level: i64, ingest: Option<(&File, &mut SingleflightLease)>,
        actions: &[(SingleflightLease, i64, std::ops::Range<usize>)],
        rows: &[crate::zygote::VerifiedAuthorityRow],
        budget: Option<&SyncBudget<'_>>,
    ) -> Result<Vec<BlobEntry>> {
        if items.is_empty() { return Ok(Vec::new()); }
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let grouped = !actions.is_empty();
        let (now, guarded) = (now_unix(), (grouped || ingest.is_some()) && trust_domain == "trusted");
        let mut dirs = grouped.then(std::collections::BTreeSet::new);
        let mut files = Vec::new();
        let mut entries = Vec::with_capacity(items.len());
        let mut plan: Vec<(String, &[u8], String, Option<PrivateStagedCasBlob>)> = Vec::new();
        let (mut planned_seen, mut borrowed, mut kinds) = (
            std::collections::HashSet::new(), std::collections::HashSet::new(), std::collections::HashMap::new(),
        );
        for (pre_hash, bytes, kind, rel_path, size_bytes) in items {
            let hash = if pre_hash.is_empty() { blake3::hash(bytes).to_hex().to_string() } else { pre_hash.clone() };
            if guarded {
                anyhow::ensure!(
                    !rel_path.starts_with("thm:")
                        || (rel_path == "thm:csimp_posture" && kind == "csimp_posture")
                        || (rel_path == "thm:trace_log" && kind == "trace_log"),
                    "Unsupported native metadata kind"
                );
                anyhow::ensure!(
                    *size_bytes == bytes.len() as u64 && blake3::hash(bytes).to_hex().as_str() == hash,
                    "Native batch payload mismatch"
                );
                if let Some(first) = kinds.insert(hash.clone(), kind.as_str()) {
                    anyhow::ensure!(first == kind.as_str(), "Ambiguous native batch kind");
                }
            }
            if !planned_seen.contains(&hash) && !borrowed.contains(&hash) {
                if guarded && self.reference_native_blob(&hash, kind, rel_path, bytes, dirs.as_mut())? {
                    borrowed.insert(hash.clone());
                } else {
                    validate_cas_digest_gate(&hash)?;
                    let dest = self.blob_path(&hash);
                    crate::module_builder::timeline!("blob_write_start", bytes.len());
                    let st = if grouped {
                        if self.reusable_cas_inode_inner(&dest, &hash, bytes.len() as u64, !guarded, dirs.as_mut())?.is_some() {
                            None
                        } else {
                            let (stage, file) = PrivateStagedCasBlob::write_sealed(&self.root, &dest, &hash, bytes, false)?;
                            files.push(file);
                            Some(stage)
                        }
                    } else { self.prestage_cas_if_needed(&dest, &hash, bytes, !guarded)? };
                    crate::module_builder::timeline!("blob_write_end", bytes.len());
                    plan.push((hash.clone(), bytes.as_slice(), kind.clone(), st));
                    planned_seen.insert(hash.clone());
                }
            }
            let actual_size = if *size_bytes > 0 { *size_bytes } else { bytes.len() as u64 };
            entries.push(BlobEntry { blob_hash: hash, kind: kind.clone(), size_bytes: actual_size, rel_path: normalize_curdir_rel_path(rel_path) });
        }

        if grouped {
            crate::module_builder::timeline!("group_sync_files", files.len());
            sync_stages(files, budget)?;
            for (_, _, range) in actions {
                entries[range.clone()].sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
            }
        }
        let waiters: Vec<_> = actions.iter().map(|(lease, _, _)| self.seal_singleflight_waiters(&lease.action_key)).collect();
        crate::module_builder::timeline!("stage_tx_wait", entries.len());
        let tx = write_tx(&self.conn)?;
        crate::module_builder::timeline!("stage_tx_begin", entries.len());
        let stripe_locks = {
            let r = self.lock_cas_stripes_for_hashes(entries.iter().map(|e| e.blob_hash.as_str()));
            if guarded { r.context("Unit CAS shard busy")? } else { r? }
        };
        let mut stage = UnitStage { pin: pin_level, ..Default::default() };
        crate::module_builder::timeline!("stage_stripes", entries.len());
        let mut seen_blobs: std::collections::HashMap<String, (i64, i64, String)> =
            std::collections::HashMap::with_capacity(plan.len());
        let mut rb_entries = Vec::new();
        let publish = || -> Result<()> {
            for (hash, bytes, kind, staged_opt) in plan {
                let dest = self.blob_path(&hash);
                let ino = if grouped {
                    if let Some(ino) = self.reusable_cas_inode_inner(&dest, &hash, bytes.len() as u64, !guarded, dirs.as_mut())? {
                        ino
                    } else {
                        // A peer may have disappeared after the optimistic reuse probe.
                        let stage = match staged_opt {
                            Some(st) => st,
                            None => PrivateStagedCasBlob::create(&self.root, &dest, &hash, bytes, false)?,
                        };
                        stage.install_inner(&dest, &hash, false, &mut rb_entries, dirs.as_mut())?
                    }
                } else { self.resolve_or_install_cas_blob(&dest, &hash, bytes, staged_opt, !guarded, &mut rb_entries)? };
                seen_blobs.insert(hash, (ino, bytes.len() as i64, kind));
            }
            if let Some(dirs) = dirs {
                crate::module_builder::timeline!("group_sync_dirs", dirs.len());
                // Every descendant sorts after its ancestor. Synchronize all
                // prefix directories before blobs, then the root, under stripes.
                for dir in dirs.iter().rev() { sync_store_dir(&self.root, dir)?; }
            }
            if guarded {
                for out in &entries {
                    let hash = &out.blob_hash;
                    if borrowed.contains(hash) { self.require_unit_peer(out)?; }
                    let (_, meta) = open_store_regular_nofollow(&self.root, &self.blob_path(hash))?;
                    if let Some((ino, _, _)) = seen_blobs.get(hash) {
                        anyhow::ensure!(*ino == meta.ino() as i64, "Unit staging inode changed");
                    }
                    stage.inodes.insert(hash.clone(), meta.ino());
                }
            }
            crate::module_builder::timeline!("stage_installed", entries.len());
            for hash in &borrowed {
                let count = tx.execute(
                    "UPDATE blobs SET pin_level=MAX(pin_level,?1), last_accessed=?2
                     WHERE blob_hash=?3 AND trust_domain='trusted'",
                    params![pin_level, now, hash],
                )?;
                anyhow::ensure!(count == 1, "CAS reference disappeared");
            }
            let mut ins_blob = tx.prepare_cached(BLOBS_SYNC_UPSERT_SQL)?;
            for (hash, (inode, size, kind)) in &seen_blobs {
                ins_blob.execute(params![hash, kind, size, inode, now, pin_level, trust_domain])?;
            }
            drop(ins_blob);
            stage.borrowed = borrowed;
            self.install_verified_group_rows(rows, Some(&tx))?;
            for ((lease, duration, range), count) in actions.iter().zip(waiters) {
                let outputs = &entries[range.clone()];
                let manifest = self.validate_manifest(lease, outputs)?;
                if guarded {
                    for out in outputs { self.check_unit_output(out, &stage)?; }
                }
                let updated = Self::insert_action(&tx, lease, outputs, *duration, 0, 0, trust_domain, &manifest, count)?;
                anyhow::ensure!(!guarded || updated == 1, "Trusted action not published");
            }
            #[cfg(test)]
            if grouped && guarded {
                BEFORE_UNIT_COMMIT.with(|h| { if let Some(run) = h.take() { run(); } });
            }
            Ok(())
        };
        // Keep the rollback journal and stripe guards alive across writer unwinding.
        let body = if grouped {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(publish))
                .unwrap_or_else(|_| Err(anyhow::anyhow!("CAS group transaction panicked")))
        } else { publish() };
        let commit_res = self.finish_cas_tx(tx, body, rb_entries, true);
        crate::module_builder::timeline!("stage_tx_end", entries.len());
        drop(stripe_locks);
        commit_res?;
        if let Some((_, lease)) = ingest {
            lease.unit_stage = Some(stage);
        }
        #[cfg(test)]
        if guarded {
            AFTER_UNIT_STAGE.with(|hook| { if let Some(run) = hook.take() { run(); } });
        }
        if !grouped { entries.sort_by(|a, b| a.rel_path.cmp(&b.rel_path)); }
        Ok(entries)
    }

    /// Batch-insert pre-linked immutable CAS blobs `(blob_hash, kind, size_bytes, inode)` in a single SQLite transaction.
    pub fn batch_register_linked_blobs(
        &mut self,
        blobs: &[(String, String, i64, i64)],
        trust_domain: &str,
        pin_level: i64,
    ) -> Result<()> {
        if blobs.is_empty() {
            return Ok(());
        }
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        for (hash, _, size, _) in blobs {
            if !matches!(
                probe_blob_digest(&self.blob_path(hash), hash, (*size).max(0) as u64),
                BlobDisk::Intact
            ) {
                anyhow::bail!(
                    "Refusing to register CAS blob {}: missing or torn on disk",
                    hash
                );
            }
        }
        let now = now_unix();
        let tx = write_tx(&self.conn)?;
        {
            let mut ins_blob = tx.prepare_cached(
                "INSERT INTO blobs (blob_hash, kind, size_bytes, inode, created_at, last_accessed, pin_level, trust_domain)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?5, ?6, ?7)
                 ON CONFLICT(blob_hash) DO UPDATE SET
                    last_accessed = excluded.last_accessed,
                    size_bytes = CASE WHEN excluded.size_bytes > 0 THEN excluded.size_bytes ELSE blobs.size_bytes END,
                    pin_level = MAX(blobs.pin_level, excluded.pin_level),
                    trust_domain = CASE WHEN blobs.trust_domain = 'trusted' THEN 'trusted' ELSE excluded.trust_domain END",
            )?;
            for (hash, kind, size, inode) in blobs {
                ins_blob.execute(params![
                    hash,
                    kind,
                    size,
                    inode,
                    now,
                    pin_level,
                    trust_domain
                ])?;
            }
        }
        tx.commit()?;
        Ok(())
    }

    /// Verify that a cached theorem-shard action in `trust_domain` has an intact receipt blob
    /// whose `"decl"` AND `"kernel_type_hash"` match the freshly attested probe values.
    pub fn has_attested_decl_receipt(
        &self,
        action_key: &str,
        trust_domain: &str,
        expected_decl: &str,
        expected_kernel_type_hash: &str,
    ) -> bool {
        let Ok(Some(entries)) = self.get_cached_action_no_hit_bump(action_key, trust_domain) else {
            return false;
        };
        self.outputs_have_attested_decl_receipt(&entries, expected_decl, expected_kernel_type_hash)
    }

    pub fn outputs_have_attested_decl_receipt(
        &self,
        entries: &[BlobEntry],
        expected_decl: &str,
        expected_kernel_type_hash: &str,
    ) -> bool {
        entries.iter().any(|entry| {
            let Some(bytes) = self.read_verified_blob(&entry.blob_hash) else {
                return false;
            };
            let Ok(val) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
                return false;
            };
            let version = |field: &str| val[field].as_u64().and_then(|v| u32::try_from(v).ok());
            val["decl"].as_str().is_some_and(|d| {
                crate::splitter::canonicalize_lean_name(d)
                    == crate::splitter::canonicalize_lean_name(expected_decl)
            }) && val["kernel_type_hash"].as_str() == Some(expected_kernel_type_hash)
                && crate::zygote::verifier_provenance_ok(
                    version("scanner_version").unwrap_or(0),
                    version("replay_version").unwrap_or(0),
                )
        })
    }

    /// Evict an unattested or stale cached action and its `.done` marker so singleflight can
    /// re-acquire leader ownership and publish an attested receipt.
    pub fn invalidate_action_for_reattestation(&self, action_key: &str) -> Result<()> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        self.remove_singleflight_markers(action_key);
        let tx = write_tx(&self.conn)?;
        tx.execute(
            "DELETE FROM action_outputs WHERE action_key = ?1",
            params![action_key],
        )?;
        tx.execute(
            "DELETE FROM actions WHERE action_key = ?1",
            params![action_key],
        )?;
        tx.commit()?;
        crate::pack::invalidate_imported_pack_attestations_durable(&self.root)?;
        Ok(())
    }

    pub fn has_cached_action_readonly(&self, action_key: &str, trust_domain: &str) -> Result<bool> {
        let mut stmt = self.conn.prepare_cached(
            "SELECT ao.blob_hash
             FROM actions a
             JOIN action_outputs ao ON ao.action_key = a.action_key
             JOIN blobs b ON b.blob_hash = ao.blob_hash
             WHERE a.action_key = ?1
               AND (a.trust_domain = ?2 OR (?2 = 'local_unaudited' AND a.trust_domain = 'trusted'))
               AND a.status = 'completed'
               AND (a.trust_domain != 'trusted' OR b.trust_domain = 'trusted')",
        )?;
        let hashes: Vec<String> = stmt
            .query_map(params![action_key, trust_domain], |row| row.get(0))?
            .collect::<std::result::Result<Vec<_>, _>>()?;
        if hashes.is_empty() {
            return Ok(false);
        }
        Ok(hashes.iter().all(|h| self.blob_intact_by_row(h)))
    }

    /// Read and digest-verify a CAS blob (transparently decompressing cold `TLZ1` blobs).
    pub(crate) fn read_verified_blob(&self, blob_hash: &str) -> Option<Vec<u8>> {
        let path = self.blob_path(blob_hash);
        let recorded: Option<i64> = self
            .conn
            .prepare_cached("SELECT size_bytes FROM blobs WHERE blob_hash = ?1")
            .and_then(|mut st| st.query_row(params![blob_hash], |r| r.get(0)).optional())
            .ok()
            .flatten();
        read_cas_blob_verified(&path, blob_hash, recorded.map(|sz| sz.max(0) as u64))
    }

    pub fn batch_get_theorem_shards_readonly(
        &self,
        shard_keys: &[String],
        trust_domain: &str,
    ) -> Result<std::collections::HashMap<String, String>> {
        if shard_keys.is_empty() {
            return Ok(std::collections::HashMap::new());
        }
        let mut verified = std::collections::HashMap::with_capacity(shard_keys.len());
        let mut intact_cache: std::collections::HashMap<String, bool> =
            std::collections::HashMap::new();
        let mut sel_stmt = self.conn.prepare_cached(
            "SELECT ao.blob_hash, b.size_bytes
             FROM actions a
             JOIN action_outputs ao ON ao.action_key = a.action_key
             JOIN blobs b ON b.blob_hash = ao.blob_hash
             WHERE a.action_key = ?1 AND a.status = 'completed'
               AND ((?2 = 'trusted' AND a.trust_domain = 'trusted' AND b.trust_domain = 'trusted')
                    OR (?2 != 'trusted' AND (a.trust_domain = 'trusted' OR a.trust_domain = ?2)))
             LIMIT 1",
        )?;
        for key in shard_keys {
            if let Some((blob_hash, sz)) = sel_stmt
                .query_row(params![key, trust_domain], |r| {
                    Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)?))
                })
                .optional()?
            {
                let intact = *intact_cache.entry(blob_hash.clone()).or_insert_with(|| {
                    matches!(
                        probe_blob_digest(
                            &self.blob_path(&blob_hash),
                            &blob_hash,
                            sz.max(0) as u64
                        ),
                        BlobDisk::Intact
                    )
                });
                if intact {
                    verified.insert(key.clone(), blob_hash);
                }
            }
        }
        Ok(verified)
    }

    pub fn batch_increment_action_hits(&self, action_keys: &[String]) -> Result<()> {
        if action_keys.is_empty() {
            return Ok(());
        }
        let tx = write_tx(&self.conn)?;
        {
            let mut upd = tx.prepare_cached(
                "UPDATE actions SET hit_count = hit_count + 1 WHERE action_key = ?1",
            )?;
            for k in action_keys {
                // Hit counts are best-effort statistics: report a failed row and keep going.
                if let Err(error) = upd.execute(params![k]) {
                    eprintln!("Action hit-count update for {k} failed: {error:#}");
                }
            }
        }
        tx.commit()?;
        Ok(())
    }

    pub fn prestage_theorem_shard_blobs(
        &self,
        items: &[(String, String, Vec<u8>, i64)],
    ) -> Result<()> {
        prestage_theorem_shard_blobs_at(&self.root, items)
    }

    pub fn begin_inflight_publish_theorem_shards(
        &self,
        toolchain: &str,
        trust_domain: &str,
        items: &[(String, String, Vec<u8>, i64)],
    ) -> Result<()> {
        let _ = self.inflight_staged_shards.borrow_mut().take();
        if items.is_empty() {
            return Ok(());
        }
        let pub_guard = acquire_cas_publication_guard(&self.root)?;
        let now = now_unix();
        let mut staged = Vec::with_capacity(items.len());
        let mut seen_blobs: std::collections::HashMap<String, (i64, i64)> =
            std::collections::HashMap::with_capacity(items.len());
        let mut seen_prefix = [false; 256];
        let mut created_parents = std::collections::HashSet::new();

        for (action_key, decl_name, receipt_bytes, dur_ms) in items {
            let hash = blake3::hash(receipt_bytes).to_hex().to_string();
            let (inode, size) = if let Some(&(ino, sz)) = seen_blobs.get(&hash) {
                (ino, sz)
            } else {
                let dest = self.blob_path(&hash);
                let prefix = if hash.len() >= 2 { &hash[..2] } else { "00" };
                let p_idx = u8::from_str_radix(prefix, 16).unwrap_or(0) as usize;
                if !seen_prefix[p_idx] {
                    seen_prefix[p_idx] = true;
                    if let Some(parent) = dest.parent() {
                        created_parents.extend(ensure_dir_tracking(parent, &self.root)?);
                    }
                }
                // Inode is left 0 as before; only completeness matters here.
                let (_, sz) = match ensure_blob_file(&self.root, &dest, &hash, receipt_bytes, false)
                {
                    Ok(v) => v,
                    Err(e) => {
                        let mut dirs: Vec<PathBuf> = created_parents.into_iter().collect();
                        dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
                        for dir in dirs {
                            let _ = sync_store_dir(&self.root, &dir);
                        }
                        return Err(e);
                    }
                };
                let ino = 0i64;
                seen_blobs.insert(hash.clone(), (ino, sz));
                (ino, sz)
            };
            staged.push(StagedTheoremShard {
                action_key: action_key.clone(),
                decl_name: decl_name.clone(),
                blob_hash: hash,
                inode,
                size,
                dur_ms: *dur_ms,
            });
        }

        let mut dirs: Vec<PathBuf> = created_parents.into_iter().collect();
        dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
        for dir in dirs {
            sync_store_dir(&self.root, &dir)?;
        }

        *self.inflight_staged_shards.borrow_mut() = Some(StagedTheoremShards {
            toolchain: toolchain.to_string(),
            trust_domain: trust_domain.to_string(),
            now,
            unique_blobs: seen_blobs.len(),
            rows: staged,
            _pub_guard: pub_guard,
        });
        Ok(())
    }

    fn commit_inflight_publish_inner(&self, lease_action_key: Option<&str>) -> Result<()> {
        let Some(staged) = self.inflight_staged_shards.borrow_mut().take() else {
            return Ok(());
        };
        for row in &staged.rows {
            if !matches!(
                probe_blob_digest(
                    &self.blob_path(&row.blob_hash),
                    &row.blob_hash,
                    row.size as u64
                ),
                BlobDisk::Intact
            ) {
                anyhow::bail!(
                    "Refusing to publish theorem shard {}: CAS blob {} missing or torn on disk",
                    row.action_key,
                    row.blob_hash
                );
            }
        }
        let waiters = lease_action_key
            .map(|ak| self.seal_singleflight_waiters(ak))
            .unwrap_or(0);
        let mut lease_done_entry: Option<(String, BlobEntry)> = None;

        let commit_now = now_unix().max(staged.now);
        let res = (|| -> Result<()> {
            let pragma_guard = lower_bulk_integrity_pragmas(&self.conn);
            let tx = begin_bulk_write(&self.conn, &pragma_guard)?;
            let end_fencing_token: i64 = {
                let mut upd_seq = self.conn.prepare_cached(
                    "UPDATE meta_counters SET val = val + ?1 WHERE name = 'fencing_seq' RETURNING val",
                )?;
                upd_seq.query_row(params![staged.rows.len() as i64], |r| r.get(0))?
            };
            let base_fencing_token = end_fencing_token - (staged.rows.len() as i64);
            let mut ins_blob = self.conn.prepare_cached(
                "INSERT INTO blobs (blob_hash, kind, size_bytes, inode, created_at, last_accessed, pin_level, trust_domain)
                 VALUES (?1, 'expr_shard', ?2, ?3, ?4, ?4, 0, ?5)
                 ON CONFLICT(blob_hash) DO UPDATE SET
                    last_accessed = excluded.last_accessed,
                    size_bytes = CASE WHEN excluded.size_bytes > 0 THEN excluded.size_bytes ELSE blobs.size_bytes END,
                    pin_level = MAX(blobs.pin_level, excluded.pin_level),
                    trust_domain = CASE WHEN blobs.trust_domain = 'trusted' THEN 'trusted' ELSE excluded.trust_domain END",
            )?;
            let mut ins_act = self.conn.prepare_cached(
                "INSERT INTO actions (action_key, toolchain_githash, kind, status, fencing_token,
                                      output_manifest_hash, duration_ms, peak_pss_bytes, heartbeats, trust_domain, updated_at, hit_count)
                 VALUES (?1, ?2, 'theorem_shard', 'completed', ?3, ?4, ?5, 0, 0, ?6, ?7, ?8)
                 ON CONFLICT(action_key) DO UPDATE SET
                    status = 'completed',
                    fencing_token = excluded.fencing_token,
                    output_manifest_hash = excluded.output_manifest_hash,
                    duration_ms = excluded.duration_ms,
                    trust_domain = excluded.trust_domain,
                    updated_at = excluded.updated_at,
                    hit_count = actions.hit_count + excluded.hit_count
                 WHERE actions.trust_domain != 'trusted' OR excluded.trust_domain = 'trusted'",
            )?;
            let mut del_out = self
                .conn
                .prepare_cached("DELETE FROM action_outputs WHERE action_key = ?1")?;
            let mut ins_out = self.conn.prepare_cached(
                "INSERT INTO action_outputs (action_key, rel_path, blob_hash)
                 VALUES (?1, ?2, ?3)",
            )?;

            let mut inserted_blobs = std::collections::HashSet::with_capacity(staged.unique_blobs);
            for (idx, row) in staged.rows.into_iter().enumerate() {
                if inserted_blobs.insert(row.blob_hash.clone()) {
                    ins_blob.execute(params![
                        row.blob_hash,
                        row.size,
                        row.inode,
                        commit_now,
                        staged.trust_domain
                    ])?;
                }
                let fencing_token = base_fencing_token + (idx as i64) + 1;
                let rel_path = format!("thm:{}", row.decl_name);
                let mut mh = blake3::Hasher::new();
                mh.update(rel_path.as_bytes());
                mh.update(b":");
                mh.update(row.blob_hash.as_bytes());
                mh.update(b"\n");
                let manifest_hash = mh.finalize().to_hex().to_string();
                let hit_inc = if lease_action_key == Some(row.action_key.as_str()) {
                    waiters
                } else {
                    0
                };

                let updated = ins_act.execute(params![
                    row.action_key,
                    staged.toolchain,
                    fencing_token,
                    manifest_hash,
                    row.dur_ms,
                    staged.trust_domain,
                    commit_now,
                    hit_inc
                ])?;
                if updated > 0 {
                    del_out.execute(params![row.action_key])?;
                    ins_out.execute(params![row.action_key, rel_path, row.blob_hash])?;
                    if staged.trust_domain == "trusted"
                        && lease_action_key == Some(row.action_key.as_str())
                    {
                        lease_done_entry = Some((
                            row.action_key,
                            BlobEntry {
                                blob_hash: row.blob_hash,
                                kind: "expr_shard".to_string(),
                                size_bytes: row.size as u64,
                                rel_path,
                            },
                        ));
                    }
                }
            }
            if waiters > 0 {
                let mut upd_waits = self.conn.prepare_cached(
                    "UPDATE meta_counters SET val = val + ?1 WHERE name = 'coalesced_waits'",
                )?;
                upd_waits.execute(params![waiters])?;
            }
            tx.commit()?;
            drop(pragma_guard);
            Ok(())
        })();
        let _ = unlink_in_store_subdir(&self.root, "locks", "cached_portable_manifest.json", false);
        res?;
        if let Some((ak, entry)) = lease_done_entry {
            self.write_singleflight_done(&ak, &[entry])?;
        }
        Ok(())
    }

    pub fn commit_inflight_publish(&self) -> Result<()> {
        self.commit_inflight_publish_inner(None)
    }

    pub fn commit_inflight_publish_for_lease(&self, action_key: &str) -> Result<()> {
        self.commit_inflight_publish_inner(Some(action_key))
    }

    pub fn rollback_inflight_publish(&self) {
        let _ = self.inflight_staged_shards.borrow_mut().take();
    }

    pub fn batch_publish_theorem_shards(
        &mut self,
        toolchain: &str,
        trust_domain: &str,
        items: &[(String, String, Vec<u8>, i64)],
    ) -> Result<()> {
        if items.is_empty() {
            return Ok(());
        }
        self.begin_inflight_publish_theorem_shards(toolchain, trust_domain, items)?;
        self.commit_inflight_publish()
    }

    fn seal_singleflight_waiters(&self, action_key: &str) -> i64 {
        use std::os::unix::io::AsRawFd;
        let waiters_name = format!("{action_key}.waiters");
        let mut count = 0i64;
        if let Ok(mut wf) = open_store_lock_file(&self.root, &waiters_name, false) {
            let wfd = wf.as_raw_fd();
            if unsafe { libc::flock(wfd, libc::LOCK_EX) } == 0 {
                let mut buf = Vec::new();
                if wf.read_to_end(&mut buf).is_ok() && !buf.starts_with(b"S") {
                    count = buf.iter().filter(|&&b| b == b'1').count() as i64;
                }
                let _ = wf.set_len(0);
                let _ = std::io::Seek::seek(&mut wf, std::io::SeekFrom::Start(0));
                let _ = wf.write_all(b"S");
                let _ = unlink_in_store_subdir(&self.root, "locks", &waiters_name, false);
                unsafe {
                    libc::flock(wfd, libc::LOCK_UN);
                }
            }
        }
        count
    }

    pub fn write_singleflight_done(&self, action_key: &str, outputs: &[BlobEntry]) -> Result<()> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let bytes = serde_json::to_vec(outputs)?;
        write_in_store_subdir_durable(&self.root, "locks", &format!("{action_key}.done"), 0o644, &bytes)
    }

    pub fn remove_singleflight_done(&self, action_key: &str) {
        let _ = unlink_in_store_subdir(&self.root, "locks", &format!("{action_key}.done"), false);
    }

    // Map distinct 2-hex CAS shards onto the fixed 16-stripe lock ring (`<= 16` FDs total),
    // acquired in strictly ascending stripe order `0x00..=0x0f` after `BEGIN IMMEDIATE`.
    fn lock_unit_shards(&self, outputs: &[BlobEntry]) -> Result<Vec<File>> {
        let root_fd = open_dir_fd(&self.root, false)?;
        let fds = self.open_cas_stripe_fds(&root_fd, outputs.iter().map(|o| o.blob_hash.as_str()), true)?;
        drop(root_fd);
        retry_cas_flock(true, || {
            for (i, fd) in fds.iter().enumerate() {
                if let Err(e) = try_flock_fd(fd, true) {
                    for prev in fds[..i].iter().rev() { unlock_flock_fd(prev); }
                    return Err(e);
                }
            }
            Ok(())
        }).context("Unit CAS shard busy")?;
        Ok(fds)
    }

    fn require_unit_peer(&self, out: &BlobEntry) -> Result<()> {
        anyhow::ensure!(matches!(
            self.inspect_native_peer(&out.blob_hash, &out.kind, &out.rel_path, out.size_bytes)?,
            NativePeer::Eligible
        ), "Unit reference lost eligibility");
        Ok(())
    }

    fn check_unit_output(&self, out: &BlobEntry, stage: &UnitStage) -> Result<()> {
        let hash = &out.blob_hash;
        let path = self.blob_path(hash);
        let (file, meta) = open_store_regular_nofollow(&self.root, &path)?;
        anyhow::ensure!(
            stage.inodes.get(hash) == Some(&meta.ino()),
            "Unit staged inode changed"
        );
        let pin = stage.pin.max(0);
        if stage.borrowed.contains(hash) {
            self.require_unit_peer(out)?;
        }
        let registered: bool = self.conn.query_row(
            "SELECT EXISTS(SELECT 1 FROM blobs WHERE blob_hash=?1 AND inode=?2
             AND kind=?3 AND size_bytes=?4 AND trust_domain='trusted' AND pin_level>=?5)",
            params![hash, meta.ino() as i64, out.kind, out.size_bytes, pin], |r| r.get(0),
        )?;
        anyhow::ensure!(
            registered
                && meta.mode() & 0o7777 == 0o444
                && verify_open_cas_blob(file, hash, out.size_bytes)?,
            "Unit CAS registration changed"
        );
        Ok(())
    }

    /// Fence-checked publication of all outputs for an action.
    pub fn publish_action(
        &mut self,
        lease: &SingleflightLease,
        outputs: &[BlobEntry],
        duration_ms: i64,
        peak_pss_bytes: i64,
        heartbeats: i64,
        trust_domain: &str,
    ) -> Result<String> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let checked = trust_domain == "trusted"
            && matches!(lease.kind.as_str(), "module_unit" | "csimp_obs");
        let stage = if checked {
            ensure_checked_integrity_pragmas(&self.conn)?;
            Some(lease.unit_stage.as_ref().context("Unit stage missing")?)
        } else {
            None
        };
        let manifest_hash = self.validate_manifest(lease, outputs)?;
        let waiters = self.seal_singleflight_waiters(&lease.action_key);
        let _pragma_guard = (!checked).then(|| lower_bulk_integrity_pragmas(&self.conn));
        let tx = write_tx(&self.conn)?;
        let shards = if let Some(stage) = stage {
            let locks = self.lock_unit_shards(outputs)?;
            for out in outputs { self.check_unit_output(out, stage)?; }
            locks
        } else { Vec::new() };
        let act_updated = Self::insert_action(&tx, lease, outputs, duration_ms, peak_pss_bytes, heartbeats, trust_domain, &manifest_hash, waiters)?;
        #[cfg(test)]
        if checked {
            BEFORE_UNIT_COMMIT.with(|hook| {
                if let Some(run) = hook.take() { run(); }
            });
        }
        let commit_res = tx.commit();
        drop(shards);
        drop(_pragma_guard);
        let _ = unlink_in_store_subdir(&self.root, "locks", "cached_portable_manifest.json", false);
        commit_res?;
        if trust_domain == "trusted" && act_updated > 0 {
            self.write_singleflight_done(&lease.action_key, outputs)?;
        }
        Ok(manifest_hash)
    }

    fn validate_manifest(&self, lease: &SingleflightLease, outputs: &[BlobEntry]) -> Result<String> {
        for o in outputs {
            if !matches!(
                probe_blob_digest(&self.blob_path(&o.blob_hash), &o.blob_hash, o.size_bytes),
                BlobDisk::Intact
            ) {
                anyhow::bail!(
                    "Refusing to publish action {}: CAS blob {} ({}) missing or torn on disk",
                    lease.action_key,
                    o.blob_hash,
                    o.rel_path
                );
            }
        }
        let mut manifest_hasher = blake3::Hasher::new();
        for o in outputs {
            manifest_hasher.update(o.rel_path.as_bytes());
            manifest_hasher.update(b":");
            manifest_hasher.update(o.blob_hash.as_bytes());
            manifest_hasher.update(b"\n");
        }
        Ok(manifest_hasher.finalize().to_hex().to_string())
    }

    #[allow(clippy::too_many_arguments)]
    fn insert_action(tx: &rusqlite::Transaction<'_>, lease: &SingleflightLease,
        outputs: &[BlobEntry], duration_ms: i64, peak_pss_bytes: i64, heartbeats: i64,
        trust_domain: &str, manifest_hash: &str, waiters: i64) -> Result<usize> {
        let now = now_unix();
        tx.execute(
            "UPDATE meta_counters SET val = val + 1 WHERE name = 'fencing_seq'",
            [],
        )?;
        let fencing_token: i64 = tx.query_row(
            "SELECT val FROM meta_counters WHERE name = 'fencing_seq'",
            [],
            |r| r.get(0),
        )?;

        let act_updated = tx.execute(
            "INSERT INTO actions (action_key, toolchain_githash, kind, status, fencing_token,
                                  output_manifest_hash, duration_ms, peak_pss_bytes, heartbeats, trust_domain, updated_at, hit_count)
             VALUES (?1, ?2, ?3, 'completed', ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)
             ON CONFLICT(action_key) DO UPDATE SET
                status = 'completed',
                fencing_token = excluded.fencing_token,
                output_manifest_hash = excluded.output_manifest_hash,
                duration_ms = excluded.duration_ms,
                peak_pss_bytes = excluded.peak_pss_bytes,
                heartbeats = excluded.heartbeats,
                trust_domain = excluded.trust_domain,
                updated_at = excluded.updated_at,
                hit_count = actions.hit_count + excluded.hit_count
             WHERE actions.trust_domain != 'trusted' OR excluded.trust_domain = 'trusted'",
            params![
                lease.action_key,
                lease.toolchain,
                lease.kind,
                fencing_token,
                manifest_hash,
                duration_ms,
                peak_pss_bytes,
                heartbeats,
                trust_domain,
                now,
                waiters
            ],
        )?;

        if act_updated > 0 {
            tx.execute(
                "DELETE FROM action_outputs WHERE action_key = ?1",
                params![lease.action_key],
            )?;

            {
                let mut ins_out = tx.prepare_cached(
                    "INSERT INTO action_outputs (action_key, rel_path, blob_hash) VALUES (?1, ?2, ?3)",
                )?;
                for o in outputs {
                    ins_out.execute(params![lease.action_key, o.rel_path, o.blob_hash])?;
                }
            }
        }

        if waiters > 0 {
            tx.execute(
                "UPDATE meta_counters SET val = val + ?1 WHERE name = 'coalesced_waits'",
                params![waiters],
            )?;
        }

        Ok(act_updated)
    }

    /// Stage an immutable CAS blob and fence-publish its single-output action in one atomic SQLite transaction.
    pub fn publish_action_with_blob(
        &mut self,
        lease: &SingleflightLease,
        bytes: &[u8],
        kind: &str,
        rel_path: &str,
        duration_ms: i64,
        trust_domain: &str,
    ) -> Result<String> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let blob_hash = blake3::hash(bytes).to_hex().to_string();
        validate_cas_digest_gate(&blob_hash)?;
        let dest = self.blob_path(&blob_hash);
        let size = bytes.len() as i64;
        let staged_opt = self.prestage_cas_if_needed(&dest, &blob_hash, bytes, true)?;

        let mut manifest_hasher = blake3::Hasher::new();
        manifest_hasher.update(rel_path.as_bytes());
        manifest_hasher.update(b":");
        manifest_hasher.update(blob_hash.as_bytes());
        manifest_hasher.update(b"\n");
        let manifest_hash = manifest_hasher.finalize().to_hex().to_string();
        let waiters = self.seal_singleflight_waiters(&lease.action_key);

        let now = now_unix();
        let mut act_updated = 0usize;
        let commit_res = (|| -> Result<()> {
            let pragma_guard = lower_bulk_integrity_pragmas(&self.conn);
            let tx = begin_bulk_write(&self.conn, &pragma_guard)?;
            let locks = cas_exclusive_locks(&dest)?;
            let mut rb_entries = Vec::new();
            let body = (|| -> Result<()> {
                let inode = self.resolve_or_install_cas_blob(&dest, &blob_hash, bytes, staged_opt, true, &mut rb_entries)?;
                let fencing_token: i64 = tx.query_row(
                    "UPDATE meta_counters SET val = val + 1 WHERE name = 'fencing_seq' RETURNING val",
                    [], |r| r.get(0),
                )?;
                tx.execute(BLOBS_SYNC_UPSERT_SQL, params![blob_hash, kind, size, inode, now, 0i64, trust_domain])?;
                act_updated = tx.execute(
                    "INSERT INTO actions (action_key, toolchain_githash, kind, status, fencing_token,
                                          output_manifest_hash, duration_ms, peak_pss_bytes, heartbeats, trust_domain, updated_at, hit_count)
                     VALUES (?1, ?2, ?3, 'completed', ?4, ?5, ?6, 0, 0, ?7, ?8, ?9)
                     ON CONFLICT(action_key) DO UPDATE SET
                        status = 'completed', fencing_token = excluded.fencing_token,
                        output_manifest_hash = excluded.output_manifest_hash, duration_ms = excluded.duration_ms,
                        peak_pss_bytes = 0, heartbeats = 0, trust_domain = excluded.trust_domain,
                        updated_at = excluded.updated_at, hit_count = actions.hit_count + excluded.hit_count
                     WHERE actions.trust_domain != 'trusted' OR excluded.trust_domain = 'trusted'",
                    params![lease.action_key, lease.toolchain, lease.kind, fencing_token, manifest_hash, duration_ms, trust_domain, now, waiters],
                )?;
                if act_updated > 0 {
                    tx.execute("DELETE FROM action_outputs WHERE action_key = ?1", params![lease.action_key])?;
                    tx.execute("INSERT INTO action_outputs (action_key, rel_path, blob_hash) VALUES (?1, ?2, ?3)", params![lease.action_key, rel_path, blob_hash])?;
                }
                if waiters > 0 {
                    tx.execute("UPDATE meta_counters SET val = val + ?1 WHERE name = 'coalesced_waits'", params![waiters])?;
                }
                Ok(())
            })();
            let res = self.finish_cas_tx(tx, body, rb_entries, true);
            drop(locks);
            drop(pragma_guard);
            res
        })();
        let _ = unlink_in_store_subdir(&self.root, "locks", "cached_portable_manifest.json", false);
        commit_res?;
        if trust_domain == "trusted" && act_updated > 0 {
            let single_out = [BlobEntry {
                blob_hash,
                kind: kind.to_string(),
                size_bytes: size as u64,
                rel_path: rel_path.to_string(),
            }];
            self.write_singleflight_done(&lease.action_key, &single_out)?;
        }
        Ok(manifest_hash)
    }

    pub fn record_attestation(
        &self,
        action_key: &str,
        checker_name: &str,
        checker_version: &str,
        axioms: &[String],
        signature: Option<&str>,
    ) -> Result<()> {
        let axioms_json = serde_json::to_string(axioms)?;
        let now = now_unix();
        self.upsert(
            "INSERT INTO attestations (action_key, checker_name, checker_version, axioms_json, signature, verified_at)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6)
             ON CONFLICT(action_key, checker_name) DO UPDATE SET
                checker_version = excluded.checker_version,
                axioms_json = excluded.axioms_json,
                signature = excluded.signature,
                verified_at = excluded.verified_at",
            params![action_key, checker_name, checker_version, axioms_json, signature, now],
        )?;
        Ok(())
    }

    pub(crate) fn is_store_outside_disallowed_roots(&self, disallowed_roots: &[PathBuf]) -> bool {
        let db_path = self.root.join("state.db");
        let key_path = self.root.join(VERIFIER_REPLAY_HMAC_KEY_FILENAME);
        !path_is_inside_any_disallowed_root(&self.root, disallowed_roots)
            && !path_is_inside_any_disallowed_root(&db_path, disallowed_roots)
            && !path_is_inside_any_disallowed_root(&key_path, disallowed_roots)
    }

    /// Records one replay authority row through `install_authority_rows`. `Ok(false)`: the store
    /// declined it (checkout-local / project-writable stores never hold replay authority; the
    /// verification still succeeded and later runs simply re-run kernel replay).
    pub(crate) fn record_kernel_replayed_olean(
        &self,
        artifact_digest: &str,
        environment_digest: &str,
        replay_version: u32,
        toolchain_hash: &str,
        module_name: &str,
        disallowed_roots: &[PathBuf],
    ) -> Result<bool> {
        let row = AuthorityRow {
            module_name,
            artifact_digest,
            environment_digest,
            replay_version,
            toolchain_hash,
            policy_digest: None,
        };
        Ok(self.install_authority_rows(&[row], disallowed_roots)?.is_some())
    }

    /// Publishes `rows` in one transaction: all of them or none (H-C3a-06). `Ok(None)` when this
    /// store declines replay authority (inside a disallowed root, or no verifiable HMAC key);
    /// otherwise the `(replay, audit)` rows actually written. A malformed row (empty module name,
    /// digest or toolchain, replay version 0) fails the whole batch closed.
    pub(crate) fn install_authority_rows(
        &self,
        rows: &[AuthorityRow<'_>],
        disallowed_roots: &[PathBuf],
    ) -> Result<Option<(usize, usize)>> {
        self.install_authority_rows_inner(rows, disallowed_roots, None)
    }

    fn install_verified_group_rows(&self, rows: &[crate::zygote::VerifiedAuthorityRow], outer: Option<&rusqlite::Transaction<'_>>) -> Result<()> {
        let Some(first) = rows.first() else { return Ok(()); };
        anyhow::ensure!(rows.iter().all(|row| row.roots == first.roots), "Mixed authority roots");
        let borrowed: Vec<_> = rows.iter().map(|row| row.as_row()).collect();
        self.install_authority_rows_inner(&borrowed, &first.roots, outer)?;
        Ok(())
    }

    fn install_authority_rows_inner(
        &self, rows: &[AuthorityRow<'_>], disallowed_roots: &[PathBuf],
        outer: Option<&rusqlite::Transaction<'_>>,
    ) -> Result<Option<(usize, usize)>> {
        anyhow::ensure!(
            rows.iter().all(AuthorityRow::is_well_formed),
            "Refusing to record an empty or unnamed kernel-replay/audit authority row (fail-closed)"
        );
        #[cfg(test)]
        let fault = AUTHORITY_INSTALL_FAULT.with(std::cell::Cell::get);
        #[cfg(test)]
        if fault == Some(AuthorityInstallFault::Decline) {
            return Ok(None);
        }
        if !self.is_store_outside_disallowed_roots(disallowed_roots) {
            return Ok(None);
        }
        if rows.is_empty() {
            return Ok(Some((0, 0)));
        }
        let Some(key) = get_or_create_verified_replay_hmac_key_checked(&self.root, disallowed_roots)? else {
            return Ok(None);
        };
        let macs: Vec<String> = rows.iter().map(|r| compute_kernel_authority_mac(&key, r)).collect();
        let now = now_unix();
        let owned = outer.is_none().then(|| write_tx(&self.conn)).transpose()?;
        let tx = outer.or(owned.as_ref()).context("Missing authority transaction")?;
        let (mut replay, mut audit) = (0usize, 0usize);
        {
            let mut ins_replay = tx.prepare_cached(
                "INSERT INTO kernel_replayed_oleans_auth (
                    module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, replay_mac, verified_at
                 )
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7)
                 ON CONFLICT(module_name, artifact_digest, environment_digest, replay_version, toolchain_hash) DO UPDATE SET
                    replay_mac = excluded.replay_mac,
                    verified_at = excluded.verified_at",
            )?;
            let mut ins_audit = tx.prepare_cached(
                "INSERT INTO kernel_audited_oleans_auth (
                    module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest, audit_mac, verified_at
                 )
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)
                 ON CONFLICT(module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest) DO UPDATE SET
                    audit_mac = excluded.audit_mac,
                    verified_at = excluded.verified_at",
            )?;
            for (r, mac) in rows.iter().zip(&macs) {
                #[cfg(test)]
                if fault == Some(AuthorityInstallFault::FailAfter(replay + audit)) {
                    anyhow::bail!("Injected authority install failure after {} rows", replay + audit);
                }
                let (m, a, e, v, tc) = (
                    r.module_name,
                    r.artifact_digest,
                    r.environment_digest,
                    i64::from(r.replay_version),
                    r.toolchain_hash,
                );
                match r.policy_digest {
                    None => replay += ins_replay.execute(params![m, a, e, v, tc, mac, now])?,
                    Some(p) => audit += ins_audit.execute(params![m, a, e, v, tc, p, mac, now])?,
                }
            }
        }
        // The group owner resets the memo after commit or rollback. Never
        // expose a provisional authority MAC through the connection cache.
        let Some(owned) = owned else { return Ok(Some((replay, audit))); };
        owned.commit()?;
        for (r, mac) in rows.iter().zip(macs) {
            self.note_authority_row(r, mac);
        }
        Ok(Some((replay, audit)))
    }

    pub(crate) fn load_verified_replay_hmac_key(
        &self,
        disallowed_roots: &[PathBuf],
    ) -> Option<[u8; 32]> {
        if !self.is_store_outside_disallowed_roots(disallowed_roots) {
            return None;
        }
        let key_path = self.root.join(VERIFIER_REPLAY_HMAC_KEY_FILENAME);
        read_verified_replay_hmac_key_file(&key_path, disallowed_roots)
    }

    /// Whether this store attests that every module of the imported `.olean` cone `cone_digest`
    /// (see `ReplayLookupBatchCache::import_cone_digest`) had a valid replay or audit authority row.
    /// The row's MAC is keyed by the replay HMAC key and bound to the build epoch like the row MACs.
    pub(crate) fn has_verified_import_cone(
        &self,
        key: &[u8; 32],
        cone_digest: &str,
        toolchain_hash: &str,
    ) -> bool {
        let Ok(mut stmt) = self.conn.prepare_cached(
            "SELECT cone_mac, verified_at FROM verified_import_cones
             WHERE cone_digest = ?1 AND toolchain_hash = ?2",
        ) else {
            return false;
        };
        let Ok((stored_mac, verified_at)) = stmt
            .query_row(params![cone_digest, toolchain_hash], |r| {
                Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)?))
            })
        else {
            return false;
        };
        let expected_mac = compute_import_cone_mac(key, cone_digest, toolchain_hash);
        let valid = stored_mac.len() == expected_mac.len()
            && stored_mac
                .as_bytes()
                .iter()
                .zip(expected_mac.as_bytes().iter())
                .fold(0u8, |acc, (&a, &b)| acc | (a ^ b))
                == 0;
        let now = now_unix();
        if valid && verified_at < now - 3600 {
            // Keep hot cones out of the cap's eviction order; best effort (read-only stores).
            let _ = self.upsert(
                "UPDATE verified_import_cones SET verified_at = ?3
                 WHERE cone_digest = ?1 AND toolchain_hash = ?2",
                params![cone_digest, toolchain_hash, now],
            );
        }
        valid
    }

    /// Record a verified import cone, keeping only the most recent `VERIFIED_IMPORT_CONES_CAP`.
    pub(crate) fn record_verified_import_cone(
        &self,
        key: &[u8; 32],
        cone_digest: &str,
        toolchain_hash: &str,
    ) -> Result<()> {
        sqlite_busy_retry(|| Ok(self.conn.execute_batch(VERIFIED_IMPORT_CONES_DDL)?))?;
        self.upsert(
            "INSERT INTO verified_import_cones (cone_digest, toolchain_hash, cone_mac, verified_at)
             VALUES (?1, ?2, ?3, ?4)
             ON CONFLICT(cone_digest, toolchain_hash) DO UPDATE SET
                cone_mac = excluded.cone_mac,
                verified_at = excluded.verified_at",
            params![
                cone_digest,
                toolchain_hash,
                compute_import_cone_mac(key, cone_digest, toolchain_hash),
                now_unix()
            ],
        )?;
        self.upsert(
            "DELETE FROM verified_import_cones WHERE rowid NOT IN (
                SELECT rowid FROM verified_import_cones ORDER BY verified_at DESC, rowid DESC LIMIT ?1
             )",
            params![VERIFIED_IMPORT_CONES_CAP],
        )?;
        Ok(())
    }

    /// Whether this store holds `row` under a MAC that verifies with `key`.
    pub(crate) fn has_authority_row_with_key(&self, key: &[u8; 32], row: &AuthorityRow<'_>) -> bool {
        row.is_well_formed()
            && self
                .authority_row_mac(row)
                .is_some_and(|stored| mac_eq(&stored, &compute_kernel_authority_mac(key, row)))
    }

    pub(crate) fn has_kernel_replayed_olean_with_key(
        &self,
        key: &[u8; 32],
        module_name: &str,
        artifact_digest: &str,
        environment_digest: &str,
        replay_version: u32,
        toolchain_hash: &str,
    ) -> bool {
        let row = AuthorityRow {
            module_name,
            artifact_digest,
            environment_digest,
            replay_version,
            toolchain_hash,
            policy_digest: None,
        };
        self.has_authority_row_with_key(key, &row)
    }

    #[cfg(test)]
    pub(crate) fn has_kernel_replayed_olean(
        &self,
        module_name: &str,
        artifact_digest: &str,
        environment_digest: &str,
        replay_version: u32,
        toolchain_hash: &str,
        disallowed_roots: &[PathBuf],
    ) -> bool {
        let Some(key) = self.load_verified_replay_hmac_key(disallowed_roots) else {
            return false;
        };
        self.has_kernel_replayed_olean_with_key(
            &key,
            module_name,
            artifact_digest,
            environment_digest,
            replay_version,
            toolchain_hash,
        )
    }

    /// Records one audit authority row through `install_authority_rows` (`Ok(false)`: declined).
    #[allow(clippy::too_many_arguments)]
    #[cfg(test)]
    pub(crate) fn record_kernel_audited_olean(
        &self,
        artifact_digest: &str,
        environment_digest: &str,
        replay_version: u32,
        toolchain_hash: &str,
        policy_digest: &str,
        module_name: &str,
        disallowed_roots: &[PathBuf],
    ) -> Result<bool> {
        let row = AuthorityRow {
            module_name,
            artifact_digest,
            environment_digest,
            replay_version,
            toolchain_hash,
            policy_digest: Some(policy_digest),
        };
        Ok(self.install_authority_rows(&[row], disallowed_roots)?.is_some())
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn has_kernel_audited_olean_with_key(
        &self,
        key: &[u8; 32],
        module_name: &str,
        artifact_digest: &str,
        environment_digest: &str,
        replay_version: u32,
        toolchain_hash: &str,
        policy_digest: &str,
    ) -> bool {
        let row = AuthorityRow {
            module_name,
            artifact_digest,
            environment_digest,
            replay_version,
            toolchain_hash,
            policy_digest: Some(policy_digest),
        };
        self.has_authority_row_with_key(key, &row)
    }

    /// Starts a new authority-lookup batch (see `AuthoritySnapshot`).
    pub(crate) fn reset_authority_snapshot(&self) {
        let mut snap = self.authority_snapshot.borrow_mut();
        *snap = AuthoritySnapshot { sql_queries: snap.sql_queries, ..Default::default() };
    }

    #[cfg(test)]
    pub(crate) fn authority_sql_queries(&self) -> u64 {
        self.authority_snapshot.borrow().sql_queries
    }

    /// Stored MAC of `row` (keyed by module name, digests, version, toolchain and policy): from
    /// the batch snapshot once it is loaded, else from one single-row `SELECT`.
    fn authority_row_mac(&self, row: &AuthorityRow<'_>) -> Option<String> {
        let mut snap = self.authority_snapshot.borrow_mut();
        let is_loaded = |snap: &AuthoritySnapshot| {
            snap.loaded
                .as_ref()
                .is_some_and(|(tc, v)| tc == row.toolchain_hash && *v == row.replay_version)
        };
        if !is_loaded(&snap) {
            snap.lookups += 1;
            if snap.lookups > AUTHORITY_SNAPSHOT_THRESHOLD {
                snap.sql_queries += 2;
                if let Ok(rows) = self.load_authority_rows(row.toolchain_hash, row.replay_version) {
                    snap.rows = rows;
                    snap.loaded = Some((row.toolchain_hash.to_string(), row.replay_version));
                }
            }
        }
        if is_loaded(&snap) {
            return snap.rows.get(&AuthoritySnapshot::key(row)).cloned();
        }
        snap.sql_queries += 1;
        drop(snap);
        let (m, a, e, v, tc) = (
            row.module_name,
            row.artifact_digest,
            row.environment_digest,
            i64::from(row.replay_version),
            row.toolchain_hash,
        );
        let res = match row.policy_digest {
            None => self.conn.prepare_cached(
                "SELECT replay_mac FROM kernel_replayed_oleans_auth
                 WHERE module_name = ?1 AND artifact_digest = ?2 AND environment_digest = ?3 AND replay_version = ?4 AND toolchain_hash = ?5
                 LIMIT 1",
            ).and_then(|mut st| st.query_row(params![m, a, e, v, tc], |r| r.get(0))),
            Some(p) => self.conn.prepare_cached(
                "SELECT audit_mac FROM kernel_audited_oleans_auth
                 WHERE module_name = ?1 AND artifact_digest = ?2 AND environment_digest = ?3 AND replay_version = ?4 AND toolchain_hash = ?5 AND policy_digest = ?6
                 LIMIT 1",
            ).and_then(|mut st| st.query_row(params![m, a, e, v, tc, p], |r| r.get(0))),
        };
        res.ok()
    }

    fn load_authority_rows(
        &self,
        toolchain_hash: &str,
        replay_version: u32,
    ) -> rusqlite::Result<std::collections::HashMap<AuthoritySnapshotKey, String>> {
        let v = i64::from(replay_version);
        let mut rows = std::collections::HashMap::new();
        for sql in [
            "SELECT module_name, artifact_digest, environment_digest, NULL, replay_mac FROM kernel_replayed_oleans_auth
             WHERE toolchain_hash = ?1 AND replay_version = ?2",
            "SELECT module_name, artifact_digest, environment_digest, policy_digest, audit_mac FROM kernel_audited_oleans_auth
             WHERE toolchain_hash = ?1 AND replay_version = ?2",
        ] {
            for r in self.conn.prepare(sql)?.query_map(params![toolchain_hash, v], |r| {
                Ok(((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?), r.get(4)?))
            })? {
                let (k, mac) = r?;
                rows.insert(k, mac);
            }
        }
        Ok(rows)
    }

    /// Keeps a loaded snapshot in step with a row this process just wrote.
    fn note_authority_row(&self, row: &AuthorityRow<'_>, mac: String) {
        let mut snap = self.authority_snapshot.borrow_mut();
        if snap.loaded.as_ref().is_some_and(|(t, v)| t == row.toolchain_hash && *v == row.replay_version) {
            snap.rows.insert(AuthoritySnapshot::key(row), mac);
        }
    }

    /// Every row of the replay (`audit = false`) or audit table whose module-name-bound MAC
    /// verifies under this store's replay HMAC key, optionally filtered by toolchain and replay
    /// version. Rows with an empty module name or a legacy MAC domain are never exported.
    fn export_verified_authority_rows(
        &self,
        audit: bool,
        filter: Option<(&str, u32)>,
        disallowed_roots: &[PathBuf],
    ) -> Result<Vec<(String, String, String, u32, String, Option<String>)>> {
        let Some(key) = self.load_verified_replay_hmac_key(disallowed_roots) else {
            return Ok(Vec::new());
        };
        let sql = if audit {
            "SELECT module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest, audit_mac
             FROM kernel_audited_oleans_auth
             ORDER BY module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest"
        } else {
            "SELECT module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, NULL, replay_mac
             FROM kernel_replayed_oleans_auth
             ORDER BY module_name, artifact_digest, environment_digest, replay_version, toolchain_hash"
        };
        let mut stmt = self.conn.prepare(sql)?;
        let rows = stmt.query_map([], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, String>(1)?,
                r.get::<_, String>(2)?,
                r.get::<_, i64>(3)?,
                r.get::<_, String>(4)?,
                r.get::<_, Option<String>>(5)?,
                r.get::<_, String>(6)?,
            ))
        })?;
        let mut out = Vec::new();
        for row in rows {
            let (m, a, e, v, tc, p, stored_mac) = row?;
            let Ok(v) = u32::try_from(v) else { continue };
            if filter.is_some_and(|(ftc, fv)| ftc != tc || fv != v) {
                continue;
            }
            let r = AuthorityRow {
                module_name: &m,
                artifact_digest: &a,
                environment_digest: &e,
                replay_version: v,
                toolchain_hash: &tc,
                policy_digest: p.as_deref(),
            };
            if r.is_well_formed() && mac_eq(&stored_mac, &compute_kernel_authority_mac(&key, &r)) {
                out.push((m, a, e, v, tc, p));
            }
        }
        Ok(out)
    }

    pub(crate) fn export_verified_kernel_replayed_oleans(
        &self,
        disallowed_roots: &[PathBuf],
    ) -> Result<Vec<crate::pack::AttestedOleanReplay>> {
        Ok(self
            .export_verified_authority_rows(false, None, disallowed_roots)?
            .into_iter()
            .map(|(module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, _)| {
                crate::pack::AttestedOleanReplay {
                    artifact_digest,
                    environment_digest,
                    replay_version,
                    toolchain_hash,
                    module_name,
                }
            })
            .collect())
    }

    /// `(module_name, artifact_digest, environment_digest, policy_digest)` of every audit row for
    /// `(toolchain_hash, replay_version)` whose MAC verifies under this store's replay HMAC key.
    pub(crate) fn export_verified_kernel_audited_oleans(
        &self,
        toolchain_hash: &str,
        replay_version: u32,
        disallowed_roots: &[PathBuf],
    ) -> Result<Vec<(String, String, String, String)>> {
        Ok(self
            .export_verified_authority_rows(true, Some((toolchain_hash, replay_version)), disallowed_roots)?
            .into_iter()
            .map(|(m, a, e, _, _, p)| (m, a, e, p.unwrap_or_default()))
            .collect())
    }

    /// Installs the eligible attested replay rows of a trusted pack in one transaction and
    /// returns how many were written (0 when the store declines replay authority).
    pub(crate) fn import_attested_replayed_oleans(
        &mut self,
        replayed_oleans: &[crate::pack::AttestedOleanReplay],
        trust_domain: &str,
        allowed_toolchain_hashes: &std::collections::HashSet<String>,
        disallowed_roots: &[PathBuf],
    ) -> Result<usize> {
        if trust_domain != "trusted"
            || replayed_oleans.is_empty()
            || !self.is_store_outside_disallowed_roots(disallowed_roots)
        {
            return Ok(0);
        }
        let eligible: Vec<AuthorityRow<'_>> = replayed_oleans
            .iter()
            .map(|r| AuthorityRow {
                module_name: &r.module_name,
                artifact_digest: &r.artifact_digest,
                environment_digest: &r.environment_digest,
                replay_version: r.replay_version,
                toolchain_hash: &r.toolchain_hash,
                policy_digest: None,
            })
            .filter(|r| {
                r.is_well_formed()
                    && r.replay_version == crate::zygote::ZYGOTE_REPLAY_VERSION
                    && allowed_toolchain_hashes.contains(r.toolchain_hash)
            })
            .collect();
        // An empty allowlist (no Lean toolchain on this host) rejects every entry in the filter
        // above, so it needs no guard of its own and the skip is named like any other.
        if let Some(note) =
            skipped_replay_attestations_note(replayed_oleans, allowed_toolchain_hashes)
        {
            emit_replay_skip_note(&note);
        }
        if eligible.is_empty() {
            return Ok(0);
        }
        Ok(self
            .install_authority_rows(&eligible, disallowed_roots)?
            .map_or(0, |(replay, _)| replay))
    }

    fn check_cas_trace_companions(&self, outputs: &[BlobEntry]) -> Result<()> {
        check_trace_companions(outputs.iter().map(|o| (o.rel_path.as_str(), o)), |path, o| {
            read_cas_blob_verified(&self.blob_path(&o.blob_hash), &o.blob_hash, Some(o.size_bytes))
                .with_context(|| format!("Cannot verify trace {path} for orphan C hash"))
        })
    }

    /// Single-transaction publication of an ingested worktree build action:
    /// atomically registers `reg_blobs`, publishes `action_key` + `outputs`, records
    /// `worktrees` + `worktree_installations`, optionally caches `lake_env`, and optionally
    /// records a verification `attestation`.
    #[allow(clippy::too_many_arguments)]
    pub fn publish_ingested_worktree_action(
        &mut self,
        lease_opt: Option<&SingleflightLease>,
        action_key: &str,
        toolchain: &str,
        kind: &str,
        worktree_root: &Path,
        project_name: &str,
        reg_blobs: &[(String, String, i64, i64)],
        outputs: &[BlobEntry],
        duration_ms: i64,
        trust_domain: &str,
        pin_level: i64,
        lake_env: Option<(&str, &std::collections::HashMap<String, String>)>,
        attestation: Option<(&str, &str, &[String], Option<&str>)>,
    ) -> Result<(String, usize)> {
        let _pub_guard = acquire_cas_publication_guard(&self.root).inspect_err(|_| self.rollback_cas_journal(false))?;
        self.check_cas_trace_companions(outputs).inspect_err(|_| self.rollback_cas_journal(false))?;
        for (hash, _, size, _) in reg_blobs {
            if !matches!(probe_blob_digest(&self.blob_path(hash), hash, (*size).max(0) as u64), BlobDisk::Intact) {
                self.rollback_cas_journal(false);
                anyhow::bail!("Refusing to publish ingested action {action_key}: staged CAS blob {hash} missing or torn on disk");
            }
        }
        for o in outputs {
            if !matches!(probe_blob_digest(&self.blob_path(&o.blob_hash), &o.blob_hash, o.size_bytes), BlobDisk::Intact) {
                self.rollback_cas_journal(false);
                anyhow::bail!("Refusing to publish ingested action {action_key}: CAS blob {} ({}) missing or torn on disk", o.blob_hash, o.rel_path);
            }
        }
        let mut manifest_hasher = blake3::Hasher::new();
        for o in outputs {
            manifest_hasher.update(o.rel_path.as_bytes());
            manifest_hasher.update(b":");
            manifest_hasher.update(o.blob_hash.as_bytes());
            manifest_hasher.update(b"\n");
        }
        let manifest_hash = manifest_hasher.finalize().to_hex().to_string();
        let waiters = if lease_opt.is_some() {
            self.seal_singleflight_waiters(action_key)
        } else {
            0
        };

        let canon_root = worktree_root
            .canonicalize()
            .unwrap_or_else(|_| worktree_root.to_path_buf());
        let root_str = canon_root.to_string_lossy().to_string();
        let wt_id = blake3::hash(root_str.as_bytes()).to_hex().to_string();
        let now = now_unix();

        let checked = trust_domain == "trusted" && attestation.is_some();
        // Keep the connection's integrity settings through every checked exit,
        // including refusal and rollback, and restore lowered settings on all
        // unchecked exits before returning to the caller.
        let _pragma_guard = if checked {
            ensure_checked_integrity_pragmas(&self.conn).inspect_err(|_| self.rollback_cas_journal(false))?;
            None
        } else {
            Some(lower_bulk_integrity_pragmas(&self.conn))
        };
        let tx = write_tx(&self.conn).inspect_err(|_| self.rollback_cas_journal(false))?;
        // BEGIN IMMEDIATE stabilizes the provenance rows. Exclude cooperating
        // physical replacements through COMMIT as well. Neither lock alone
        // suffices: a writer may have swapped identical bytes before its SQL.
        let (mut fence, mut unchecked_stripes, mut act_updated, mut linked) = (None, None, 0usize, 0usize);
        let body = (|| -> Result<()> {
            if checked {
                let root = open_dir_fd(&self.root, false)?;
                drop(child_directory(&root, std::ffi::OsStr::new("blobs"), false)?);
                retry_cas_flock(true, || try_flock_fd(&root, true))
                    .context("CAS replacement active at CI commit")?;
                fence = Some(root);
                for (hash, _, _, inode) in reg_blobs {
                    let (_, meta) = open_store_regular_nofollow(&self.root, &self.blob_path(hash))?;
                    anyhow::ensure!(meta.ino() as i64 == *inode,
                        "Native CI registration changed before commit: {hash}");
                }
            } else {
                let j_hashes: Vec<String> = self.cas_rollback_journal.borrow().iter().map(|e| match e {
                    CasRollbackEntry::UnlinkCreated { hash, .. } | CasRollbackEntry::RestoreDisplaced { hash, .. } => hash.clone(),
                }).collect();
                unchecked_stripes = self.lock_cas_stripes_for_hashes(
                    reg_blobs.iter().map(|b| b.0.as_str()).chain(j_hashes.iter().map(String::as_str)),
                )?;
            }

            tx.execute("UPDATE meta_counters SET val = val + 1 WHERE name = 'fencing_seq'", [])?;
            let fencing_token: i64 = tx.query_row("SELECT val FROM meta_counters WHERE name = 'fencing_seq'", [], |r| r.get(0))?;

            if !reg_blobs.is_empty() {
                let mut ins_blob = tx.prepare_cached(
                    "INSERT INTO blobs (blob_hash, kind, size_bytes, inode, created_at, last_accessed, pin_level, trust_domain)
                     VALUES (?1, ?2, ?3, ?4, ?5, ?5, ?6, ?7)
                     ON CONFLICT(blob_hash) DO UPDATE SET
                        inode = CASE WHEN excluded.trust_domain = 'trusted'
                                     THEN excluded.inode ELSE blobs.inode END,
                        last_accessed = excluded.last_accessed,
                        size_bytes = CASE WHEN excluded.size_bytes > 0 THEN excluded.size_bytes ELSE blobs.size_bytes END,
                        pin_level = MAX(blobs.pin_level, excluded.pin_level),
                        trust_domain = CASE WHEN blobs.trust_domain = 'trusted' THEN 'trusted' ELSE excluded.trust_domain END",
                )?;
                for (hash, bkind, size, inode) in reg_blobs {
                    ins_blob.execute(params![hash, bkind, size, inode, now, pin_level, trust_domain])?;
                }
            }

            if checked {
                let mut accounted: std::collections::HashSet<&str> = reg_blobs.iter().map(|b| b.0.as_str()).collect();
                for out in outputs {
                    if accounted.insert(&out.blob_hash) {
                        anyhow::ensure!(matches!(
                            self.inspect_native_peer(&out.blob_hash, &out.kind, &out.rel_path, out.size_bytes)?,
                            NativePeer::Eligible
                        ), "Native CI reference changed before commit: {}", out.blob_hash);
                        let count = tx.execute(
                            "UPDATE blobs SET pin_level=MAX(pin_level,?1), last_accessed=?2
                             WHERE blob_hash=?3 AND trust_domain='trusted' AND kind=?4
                               AND size_bytes=?5 AND pin_level >= 1",
                            params![pin_level, now, out.blob_hash, out.kind, out.size_bytes],
                        )?;
                        anyhow::ensure!(count == 1, "Native CI reference disappeared");
                    }
                }
            }

            act_updated = tx.execute(
                "INSERT INTO actions (action_key, toolchain_githash, kind, status, fencing_token,
                                      output_manifest_hash, duration_ms, peak_pss_bytes, heartbeats, trust_domain, updated_at, hit_count)
                 VALUES (?1, ?2, ?3, 'completed', ?4, ?5, ?6, 0, 0, ?7, ?8, ?9)
                 ON CONFLICT(action_key) DO UPDATE SET
                    status = 'completed', fencing_token = excluded.fencing_token,
                    output_manifest_hash = excluded.output_manifest_hash, duration_ms = excluded.duration_ms,
                    trust_domain = excluded.trust_domain, updated_at = excluded.updated_at,
                    hit_count = actions.hit_count + excluded.hit_count
                 WHERE actions.trust_domain != 'trusted' OR excluded.trust_domain = 'trusted'",
                params![action_key, toolchain, kind, fencing_token, manifest_hash, duration_ms, trust_domain, now, waiters],
            )?;

            if act_updated > 0 {
                tx.execute("DELETE FROM action_outputs WHERE action_key = ?1", params![action_key])?;
                let mut ins_out = tx.prepare_cached("INSERT INTO action_outputs (action_key, rel_path, blob_hash) VALUES (?1, ?2, ?3)")?;
                for o in outputs { ins_out.execute(params![action_key, o.rel_path, o.blob_hash])?; }
            }

            if waiters > 0 {
                tx.execute("UPDATE meta_counters SET val = val + ?1 WHERE name = 'coalesced_waits'", params![waiters])?;
            }

            record_worktree_outputs_and_supersede(&tx, &wt_id, &root_str, project_name, now, outputs)?;

            {
                let mut ins_inst = tx.prepare_cached(
                    "INSERT INTO worktree_installations (worktree_id, rel_path, blob_hash, link_mode)
                     VALUES (?1, ?2, ?3, ?4)
                     ON CONFLICT(worktree_id, rel_path) DO UPDATE SET
                        blob_hash = excluded.blob_hash, link_mode = excluded.link_mode",
                )?;
                for out in outputs {
                    if !out.rel_path.starts_with("thm:") {
                        let rp = Path::new(&out.rel_path);
                        let is_exe = matches!(out.kind.as_str(), "exe" | "exe_bin" | "dynlib") || is_lake_build_bin_executable_path(rp);
                        let link_mode = if is_detached_worktree_rel_path(rp, is_exe) { "copy" } else { "hardlink" };
                        ins_inst.execute(params![wt_id, out.rel_path, out.blob_hash, link_mode])?;
                        linked += 1;
                    }
                }
            }

            if let Some((env_key, env_map)) = lake_env {
                if !env_map.is_empty() {
                    let env_json = serde_json::to_string(env_map)?;
                    tx.execute(
                        "INSERT INTO lake_env_cache (project_key, env_json, updated_at) VALUES (?1, ?2, ?3)
                         ON CONFLICT(project_key) DO UPDATE SET env_json = excluded.env_json, updated_at = excluded.updated_at",
                        params![env_key, env_json, now],
                    )?;
                }
            }

            if let Some((checker_name, checker_version, axioms, signature)) = attestation {
                let axioms_json = serde_json::to_string(axioms)?;
                tx.execute(
                    "INSERT INTO attestations (action_key, checker_name, checker_version, axioms_json, signature, verified_at)
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6)
                     ON CONFLICT(action_key, checker_name) DO UPDATE SET
                        checker_version = excluded.checker_version, axioms_json = excluded.axioms_json,
                        signature = excluded.signature, verified_at = excluded.verified_at",
                    params![action_key, checker_name, checker_version, axioms_json, signature, now],
                )?;
            }

            #[cfg(test)]
            if checked {
                BEFORE_CI_COMMIT.with(|hook| { if let Some(run) = hook.take() { run(); } });
            }
            Ok(())
        })();
        let fenced = fence.is_some() || unchecked_stripes.is_some();
        let commit_res = match body {
            Ok(()) => tx.commit().map_err(anyhow::Error::from),
            Err(e) => { drop(tx); Err(e) }
        };
        match &commit_res {
            Ok(()) => self.commit_cas_journal(),
            Err(_) => self.rollback_cas_journal(fenced),
        }
        drop((fence, unchecked_stripes));
        drop(_pragma_guard);
        let _ = unlink_in_store_subdir(&self.root, "locks", "cached_portable_manifest.json", false);
        commit_res?;
        if trust_domain == "trusted" && act_updated > 0 {
            self.write_singleflight_done(action_key, outputs)?;
        }
        Ok((manifest_hash, linked))
    }

    /// Materialize CAS blobs into a worktree using FICLONE reflink (if supported),
    /// or safe unlink + 0444 hardlink (protecting mmap Shared_Clean inodes from SIGBUS truncation),
    /// or copy fallback across filesystems.
    /// With worktree linking disabled, only validate existing outputs; never
    /// normalize their permissions/inodes or restore missing/different files.
    pub fn materialize_into_worktree(
        &mut self,
        worktree_root: &Path,
        project_name: &str,
        outputs: &[BlobEntry],
    ) -> Result<usize> {
        anyhow::ensure!(outputs.iter().all(|out| out.rel_path.starts_with("thm:") || canonical_digest(&out.blob_hash)), "Invalid CAS digest");
        if crate::lake_build::worktree_auto_link_disabled(worktree_root) {
            return reuse_worktree_outputs(worktree_root, outputs);
        }
        self.check_cas_trace_companions(outputs)?;
        let (canon_root, root_fd) = anchor_worktree(worktree_root)?;
        let pinned = root_fd.metadata()?;
        let root_str = canon_root.to_string_lossy().to_string();
        let wt_id = blake3::hash(root_str.as_bytes()).to_hex().to_string();
        let now = now_unix();

        let wt_last_seen: Option<i64> = self
            .conn
            .query_row(
                "SELECT last_seen FROM worktrees WHERE worktree_id = ?1",
                params![wt_id],
                |r| r.get(0),
            )
            .ok();

        let mut existing_map: std::collections::HashMap<String, String> =
            std::collections::HashMap::with_capacity(outputs.len());
        if outputs.len() <= 128 {
            let mut q_stmt = self.conn.prepare_cached(
                "SELECT blob_hash FROM worktree_installations WHERE worktree_id = ?1 AND rel_path = ?2",
            )?;
            for out in outputs {
                if out.rel_path.starts_with("thm:") {
                    continue;
                }
                if let Ok(bh) =
                    q_stmt.query_row(params![&wt_id, &out.rel_path], |r| r.get::<_, String>(0))
                {
                    existing_map.insert(out.rel_path.clone(), bh);
                }
            }
        } else {
            let mut q_stmt = self.conn.prepare_cached(
                "SELECT rel_path, blob_hash FROM worktree_installations WHERE worktree_id = ?1",
            )?;
            let rows = q_stmt.query_map(params![wt_id], |r| {
                Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?))
            })?;
            for row in rows {
                let (rp, bh) = row?;
                existing_map.insert(rp, bh);
            }
        }

        use crate::materialize_plan::{
            is_safe_rel_path, propose_verified_plan, ArtifactReq, ExistingArtifact,
            HardlinkAndSkipVerifiedPlanner, MaterializeMode,
        };
        let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active();
        let cached_or_fd_digest = |p: &Path, f: &mut File, meta: &fs::Metadata, expected_len: u64| -> Option<String> {
            let sig = crate::zygote::OleanFileStatSig::from_meta(meta);
            crate::module_builder::lookup_cached_artifact_file_hash(p, sig, false, allow_shm)
                .map(|h| blake3::Hash::from(h.blake3).to_hex().to_string())
                .or_else(|| verify_fd_digest(f, None, Some(expected_len)).ok())
        };
        let dest_policy_ok = |dst_in_lake_build: bool, is_exe_bin: bool, hash: &str, sm: Option<&fs::Metadata>, dm: &fs::Metadata| -> bool {
            if dst_in_lake_build {
                let same_ino = sm.is_some_and(|s| s.dev() == dm.dev() && s.ino() == dm.ino());
                let required = if is_exe_bin { 0o700 } else { 0o200 };
                !same_ino && dm.nlink() == 1 && dm.mode() & required == required
                    && (!is_exe_bin || dm.uid() == unsafe { libc::geteuid() })
            } else if let Some(s) = sm {
                let dst_owned = is_exclusively_created_immutable_cas_inode(dm, hash);
                dst_owned && ((s.dev() == dm.dev() && s.ino() == dm.ino()
                    && is_exclusively_created_immutable_cas_inode(s, hash))
                    || s.dev() != dm.dev())
            } else { false }
        };
        let sub_opted_out = |p: &Path| crate::lake_build::worktree_auto_link_disabled(p.ancestors().find(|a| a.is_dir()).unwrap_or(&canon_root));
        let (mut reqs, mut existing, mut opted_out) = (Vec::with_capacity(outputs.len()), Vec::new(), Vec::new());
        // Stat signatures of destinations whose digest the plan verified, when old enough to trust.
        let plan_started_ns = crate::zygote::wall_clock_ns();
        let mut verified_sigs: std::collections::HashMap<&str, crate::zygote::OleanFileStatSig> =
            std::collections::HashMap::new();
        let mut out_by_dest: std::collections::HashMap<&str, (&BlobEntry, PathBuf, bool, bool)> =
            std::collections::HashMap::with_capacity(outputs.len());
        for out in outputs.iter().filter(|o| !o.rel_path.starts_with("thm:")) {
            let safe = is_safe_rel_path(&out.rel_path);
            let rel_p = Path::new(&out.rel_path);
            let dst = if safe { canon_root.join(rel_p) } else { PathBuf::new() };
            if safe && sub_opted_out(dst.parent().unwrap_or(&canon_root)) { opted_out.push(out); continue; }
            let is_exe_bin = safe && (matches!(out.kind.as_str(), "exe" | "exe_bin" | "dynlib")
                || is_lake_build_bin_executable_path(rel_p));
            let dst_in_lake_build = safe && is_detached_worktree_rel_path(rel_p, is_exe_bin);
            let src = self.blob_path(&out.blob_hash);
            let src_meta = open_store_regular_nofollow(&self.root, &src).ok().map(|(_, m)| m);
            let parent_open = if safe {
                open_rel_parent_dir_nofollow(&root_fd, &out.rel_path, false).ok()
            } else { None };
            let dst_dev = parent_open.as_ref().and_then(|(d, _)| d.metadata().ok()).map(|m| m.dev())
                .unwrap_or(pinned.dev());
            // A read-only blob from another process is not ours to hardlink.
            // Replacing it to claim ownership races concurrent installers of the
            // same digest. Plan a verified copy unless we already pin this inode.
            let hardlink_ok = safe && src_meta.as_ref().is_some_and(|sm| {
                dst_dev == sm.dev()
                    && sm.mode() & 0o777 == 0o444
                    && is_exclusively_created_immutable_cas_inode(sm, &out.blob_hash)
            });
            reqs.push(ArtifactReq {
                dest: out.rel_path.clone(), expected_digest: out.blob_hash.clone(), required: true,
                expected_size: out.size_bytes,
                require_detached: !safe || dst_in_lake_build || is_mutable_sidecar_dest(&dst, is_exe_bin),
                same_fs_hardlink_ok: hardlink_ok,
            });
            if !safe { continue; }
            if let Some(Ok((mut dst_f, dm))) = parent_open.as_ref().map(|(d, leaf)| open_regular_at_nofollow(d.as_raw_fd(), leaf)) {
                let policy_compatible = dest_policy_ok(dst_in_lake_build, is_exe_bin, &out.blob_hash, src_meta.as_ref(), &dm);
                let verified_digest = if policy_compatible && dm.len() == out.size_bytes {
                    if !dst_in_lake_build && src_meta.as_ref().is_some_and(|s| s.dev() == dm.dev() && s.ino() == dm.ino()) {
                        Some(out.blob_hash.clone())
                    } else {
                        cached_or_fd_digest(&dst, &mut dst_f, &dm, out.size_bytes)
                    }
                } else { None };
                let sig = crate::zygote::OleanFileStatSig::from_meta(&dm);
                if verified_digest.is_some() && crate::module_builder::olean_stat_sig_trusted_at(&sig, plan_started_ns) {
                    verified_sigs.insert(out.rel_path.as_str(), sig);
                }
                existing.push(ExistingArtifact {
                    dest: out.rel_path.clone(), size_bytes: dm.len(), verified_digest, policy_compatible,
                });
            }
            out_by_dest.insert(out.rel_path.as_str(), (out, dst, is_exe_bin, dst_in_lake_build));
        }
        let plan = propose_verified_plan(&HardlinkAndSkipVerifiedPlanner, &reqs, &existing)?;
        for out in opted_out { verify_worktree_output_fd(&root_fd, &canon_root, out)?; }

        #[cfg(test)]
        if let Some(hook) = BEFORE_MATERIALIZE_PLAN_EXEC_HOOK.with(|h| h.borrow().clone()) {
            hook(&canon_root);
        }

        check_root_identity(&canon_root, &pinned)?;
        let mut linked = 0usize;
        let mut db_updates: Vec<(&str, &str, &'static str)> = Vec::new();
        // An output the plan verified and whose stat signature has not changed since is skipped
        // without reading, decompressing or re-hashing the CAS blob or the file (#792).
        let unchanged_since_plan = |op: &crate::materialize_plan::MaterializeOp| -> Option<(&BlobEntry, bool)> {
            let &(out, _, is_exe_bin, dst_in_lake_build) = out_by_dest.get(op.dest.as_str())?;
            let sig = verified_sigs.get(op.dest.as_str()).filter(|_| op.mode == MaterializeMode::SkipExistingVerified)?;
            let src_meta = open_regular_nofollow(&self.blob_path(&op.source_digest)).ok().map(|(_, m)| m);
            let (pdir, leaf) = open_rel_parent_dir_nofollow(&root_fd, &out.rel_path, false).ok()?;
            let (_, dm) = open_regular_at_nofollow(pdir.as_raw_fd(), &leaf).ok()?;
            (crate::zygote::OleanFileStatSig::from_meta(&dm) == *sig
                && dest_policy_ok(dst_in_lake_build, is_exe_bin, &out.blob_hash, src_meta.as_ref(), &dm))
                .then_some((out, dst_in_lake_build))
        };
        let mut jobs = Vec::with_capacity(plan.len());
        for op in &plan {
            if let Some((out, dst_in_lake_build)) = unchanged_since_plan(op) {
                if existing_map.get(&out.rel_path) != Some(&out.blob_hash) {
                    db_updates.push((&out.rel_path, &out.blob_hash, if dst_in_lake_build { "copy" } else { "hardlink" }));
                }
                linked += 1;
                continue;
            }
            let &(out, ref dst, is_exe_bin, dst_in_lake_build) = out_by_dest
                .get(op.dest.as_str()).ok_or_else(|| anyhow::anyhow!("Validated op `{}` missing", op.dest))?;
            // Recover packed or compressed content, but never replace a raw
            // blob for this plan. A hardlink still requires staged ownership.
            let src = self.ensure_blob_uncompressed_with_promote(&op.source_digest, false)?;
            jobs.push((op, out, dst, is_exe_bin, dst_in_lake_build, src));
        }
        // Parallel pass (#793): the CAS blobs are ready, so verify skips and install blobs on
        // bounded workers. Each install still stages into a private temp dir, verifies the digest
        // and renames, exactly as the serial loop did; results are applied in plan order.
        // I/O-bound: at least 4 workers even on a small or pinned CPU set.
        let workers = std::thread::available_parallelism().map_or(4, |n| n.get()).clamp(4, 8);
        let results = crate::lake_build::par_map_indexed(jobs.len(), 64, workers, |i| -> Result<Option<&'static str>> {
            let &(op, out, dst, is_exe_bin, dst_in_lake_build, ref src) = &jobs[i];
            let mode = if op.mode == MaterializeMode::SkipExistingVerified {
                let src_meta = verify_cas_source_or_evict_torn(&self.root, src, &op.source_digest, out.size_bytes)?;
                let skip_ok = open_rel_parent_dir_nofollow(&root_fd, &out.rel_path, false)
                        .and_then(|(pdir, leaf)| open_regular_at_nofollow(pdir.as_raw_fd(), &leaf))
                        .is_ok_and(|(mut dst_f, dm)| {
                            dest_policy_ok(dst_in_lake_build, is_exe_bin, &out.blob_hash, Some(&src_meta), &dm)
                                && dm.len() == out.size_bytes
                                && verify_fd_digest(&mut dst_f, Some(&out.blob_hash), Some(out.size_bytes)).is_ok()
                        });
                if skip_ok {
                    return Ok(None);
                }
                // The skip witness expired. A detached copy is always admissible.
                MaterializeMode::Copy
            } else { op.mode };
            let (parent_fd, leaf_c) = open_rel_parent_dir_nofollow(&root_fd, &out.rel_path, true)
                .with_context(|| format!("Refusing symlinked or invalid parent for `{}`", out.rel_path))?;
            install_blob_in_dir_checked(Some(&self.root), src, &parent_fd, &leaf_c, dst, Some(&out.blob_hash), Some(out.size_bytes), is_exe_bin, dst_in_lake_build, Some(mode))
                .map(Some)
                .inspect_err(|_| { let _ = verify_cas_source_or_evict_torn(&self.root, src, &out.blob_hash, out.size_bytes); })
        });
        for (&(_, out, _, _, dst_in_lake_build, _), res) in jobs.iter().zip(results) {
            let mode = match res? {
                None if existing_map.get(&out.rel_path) == Some(&out.blob_hash) => None,
                None => Some(if dst_in_lake_build { "copy" } else { "hardlink" }),
                installed => installed,
            };
            if out.size_bytes >= OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES as u64 && out.rel_path.ends_with(".olean") {
                collapse_olean_file_hugepages(&canon_root.join(&out.rel_path));
            }
            if let Some(m) = mode {
                db_updates.push((&out.rel_path, &out.blob_hash, m));
            }
            linked += 1;
        }

        let output_rel_paths: std::collections::HashSet<&str> = outputs
            .iter()
            .filter(|o| !o.rel_path.starts_with("thm:"))
            .map(|o| o.rel_path.as_str())
            .collect();
        for out in outputs {
            let Some((prefix, rel_no_ext)) = trace_module(&out.rel_path) else { continue };
            if sub_opted_out(&canon_root.join(prefix)) { continue; }
            let unlink_rel = |rel: &str| {
                ignore_missing(open_rel_parent_dir_nofollow(&root_fd, rel, false)
                    .and_then(|(dir, leaf)| unlinkat_in_dir(&dir, &leaf)))
            };
            for suffix in ["ltar", "ltar.hash", "bc", "bc.hash"] {
                let ir_rel = format!("{prefix}/ir/{rel_no_ext}.{suffix}");
                if !output_rel_paths.contains(ir_rel.as_str()) { unlink_rel(&ir_rel)?; }
            }
            let c_rel = format!("{prefix}/ir/{rel_no_ext}.c");
            if !output_rel_paths.contains(c_rel.as_str()) {
                let null = read_worktree_trace(&root_fd, &out.rel_path)
                    .is_ok_and(|bytes| trace_outputs_null(&bytes).unwrap_or(false));
                if null {
                    let hash = format!("{c_rel}.hash");
                    anyhow::ensure!(!output_rel_paths.contains(hash.as_str()),
                        "Trace cleanup would remove listed output {hash}");
                    unlink_rel(&c_rel)?;
                    unlink_rel(&hash)?;
                }
            }
        }

        if db_updates.is_empty() && wt_last_seen.map(|ls| now - ls < 60).unwrap_or(false) {
            return Ok(linked);
        }

        let tx = write_tx(&self.conn)?;
        record_worktree_outputs_and_supersede(&tx, &wt_id, &root_str, project_name, now, outputs)?;
        if !db_updates.is_empty() {
            let mut ins_inst = tx.prepare_cached(
                "INSERT INTO worktree_installations (worktree_id, rel_path, blob_hash, link_mode)
                 VALUES (?1, ?2, ?3, ?4)
                 ON CONFLICT(worktree_id, rel_path) DO UPDATE SET
                    blob_hash = excluded.blob_hash, link_mode = excluded.link_mode",
            )?;
            for (rel_path, blob_hash, mode) in db_updates {
                ins_inst.execute(params![wt_id, rel_path, blob_hash, mode])?;
            }
        }
        tx.commit()?;
        Ok(linked)
    }

    /// The bytes of blob `blob_hash`, decompressed in memory and checked against its BLAKE3,
    /// without rewriting the stored file: for small metadata blobs a build only reads.
    pub fn read_blob_verified(&self, blob_hash: &str) -> Result<Vec<u8>> {
        let src = self.blob_path(blob_hash);
        let (mut f, _) = open_store_regular_nofollow(&self.root, &src).with_context(|| {
            format!("CAS blob {} at {} is not a regular file", blob_hash, src.display())
        })?;
        let mut bytes = Vec::new();
        f.read_to_end(&mut bytes)?;
        if bytes.starts_with(b"TLZ1") {
            bytes = decompress_tlz1(&bytes)
                .with_context(|| format!("Failed to decompress TLZ1 blob {}", blob_hash))?;
        }
        anyhow::ensure!(
            blake3::hash(&bytes).to_hex().as_str() == blob_hash,
            "CAS blob {} does not match its hash",
            blob_hash
        );
        Ok(bytes)
    }

    /// Ensure a CAS blob on disk is uncompressed (if it was cold-compressed with `TLZ1`),
    /// atomically rewriting it back to raw `0o444` bytes in the Hot tier so it can be hardlinked.
    pub fn ensure_blob_uncompressed(&self, blob_hash: &str) -> Result<PathBuf> {
        self.ensure_blob_uncompressed_with_promote(blob_hash, true)
    }

    /// `promote_for_hardlink` rewrites an already-uncompressed blob created by another process so
    /// the in-process exclusive-inode registry can hardlink it. Copy/sidecar destinations skip that
    /// rewrite: `TLZ1` bodies are still decompressed, but raw blobs are left in place.
    fn ensure_blob_uncompressed_with_promote(
        &self,
        blob_hash: &str,
        promote_for_hardlink: bool,
    ) -> Result<PathBuf> {
        let _pub_guard = acquire_cas_publication_guard(&self.root)?;
        let src = self.blob_path(blob_hash);
        let mut f = match open_store_regular_nofollow(&self.root, &src) {
            Ok((file, _)) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && canonical_digest(blob_hash) => {
                let raw = crate::pack::recover_packed_blob(self, blob_hash)
                    .with_context(|| format!("CAS blob {blob_hash} is missing"))?;
                self.swap_cas_blob_and_sync_ledger(&src, blob_hash, &raw, false, false, true, None)?;
                return Ok(src);
            }
            Err(e) => {
                anyhow::bail!(
                    "CAS blob {} at {} is not a regular file: {}",
                    blob_hash,
                    src.display(),
                    e
                );
            }
        };
        let mut magic = [0u8; 4];
        if f.read_exact(&mut magic).is_ok() && &magic == b"TLZ1" {
            // Read and pin the inode we sniffed until any self-heal unlink completes so its
            // inode number cannot be recycled underneath the identity recheck.
            let opened_meta = f.metadata()?;
            let (opened_dev, opened_ino) = (opened_meta.dev(), opened_meta.ino());
            let mut compressed = magic.to_vec();
            f.read_to_end(&mut compressed)?;
            if blake3::hash(&compressed).to_hex().as_str() == blob_hash {
                return Ok(src);
            }
            let Some(raw) = decompress_tlz1(&compressed)
                .filter(|b| blake3::hash(b).to_hex().as_str() == blob_hash)
            else {
                // A truncated or corrupt cold body passes the header-only probe; drop it so it
                // self-heals when no shard/root LOCK_EX commit is active and no concurrent
                // promotion has replaced it.
                match cas_exclusive_locks_budget(&src, std::time::Duration::ZERO) {
                    Ok(_locks) => {
                        if stat_store_nofollow(&self.root, &src).is_ok_and(|(mode, _, key)| {
                            (mode & libc::S_IFMT) == libc::S_IFREG && key == (opened_dev, opened_ino)
                        }) {
                            #[cfg(unix)]
                            unseal_cas_inode(opened_dev, opened_ino);
                            let _ = unlink_store_nofollow(&self.root, &src);
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                    Err(e) => return Err(e.into()),
                }
                drop(f);
                anyhow::bail!("Failed to decompress or verify TLZ1 blob {}", blob_hash);
            };
            drop(f);
            self.swap_cas_blob_and_sync_ledger(&src, blob_hash, &raw, false, true, true, None)?;
        } else if promote_for_hardlink {
            #[cfg(unix)]
            if let Ok(meta) = f.metadata() {
                if !is_exclusively_created_immutable_cas_inode(&meta, blob_hash) {
                    use std::io::Seek;
                    if f.seek(std::io::SeekFrom::Start(0)).is_ok() {
                        let mut raw = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
                        if f.read_to_end(&mut raw).is_ok()
                            && blake3::hash(&raw).to_hex().as_str() == blob_hash
                        {
                            drop(f);
                            self.swap_cas_blob_and_sync_ledger(&src, blob_hash, &raw, false, true, true, None)?;
                        }
                    }
                }
            }
        }
        Ok(src)
    }

    /// Refuse to link a CAS blob whose bytes do not verify against `blob_hash`.
    /// A torn or corrupt regular blob is unlinked so the next producer rewrites it.
    fn verify_blob_before_link(&self, blob_hash: &str, src: &Path) -> Result<u64> {
        let recorded: Option<i64> = self
            .conn
            .query_row(
                "SELECT size_bytes FROM blobs WHERE blob_hash = ?1",
                params![blob_hash],
                |r| r.get(0),
            )
            .optional()?;
        let len = match recorded {
            Some(sz) => u64::try_from(sz)?,
            None => open_store_regular_nofollow(&self.root, src)?.1.len(),
        };
        verify_cas_source_or_evict_torn(&self.root, src, blob_hash, len)?;
        Ok(len)
    }

    /// Restore a CAS blob to `dest_path`, transparently re-promoting cold `TLZ1`-compressed
    /// blobs back to raw `0o444` Hot-tier bytes before hardlinking/copying.
    pub fn restore_blob_to_path(&self, blob_hash: &str, dest_path: &Path) -> Result<&'static str> {
        let src = self.ensure_blob_uncompressed(blob_hash)?;
        let len = self.verify_blob_before_link(blob_hash, &src)?;
        install_verified_store_blob_to_path(&self.root, &src, dest_path, blob_hash, len)
    }

    /// Record an active worktree lease and its active file->blob mappings.
    /// Marks any superseded intermediate draft blobs (no longer referenced by any active lease
    /// within the last 7200s and having `pin_level == 0`) with `pin_level = -1` for immediate GC.
    pub fn update_worktree_lease(
        &self,
        worktree_path: &Path,
        head_commit: &str,
        active_file_blobs: &[(String, String)],
    ) -> Result<usize> {
        let wt_path_str = worktree_path.to_string_lossy().to_string();
        let worktree_id = blake3::hash(wt_path_str.as_bytes()).to_hex().to_string();
        let now = now_unix();
        let pid = std::process::id() as i64;

        let tx = write_tx(&self.conn)?;
        tx.execute(
            "INSERT INTO worktree_leases (worktree_id, worktree_path, pid, head_commit, last_seen)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(worktree_id) DO UPDATE SET
                worktree_path = excluded.worktree_path,
                pid = excluded.pid,
                head_commit = excluded.head_commit,
                last_seen = excluded.last_seen",
            params![worktree_id, wt_path_str, pid, head_commit, now],
        )?;

        let mut superseded_candidates = std::collections::HashSet::new();
        {
            let mut q_old = tx.prepare_cached(
                "SELECT blob_hash FROM worktree_file_blobs WHERE worktree_id = ?1 AND rel_path = ?2",
            )?;
            let mut ups_wfb = tx.prepare_cached(
                "INSERT INTO worktree_file_blobs (worktree_id, rel_path, blob_hash, updated_at)
                 VALUES (?1, ?2, ?3, ?4)
                 ON CONFLICT(worktree_id, rel_path) DO UPDATE SET
                    blob_hash = excluded.blob_hash,
                    updated_at = excluded.updated_at",
            )?;
            let mut revive_blob = tx.prepare_cached(
                "UPDATE blobs SET pin_level = 0, last_accessed = ?2 WHERE blob_hash = ?1 AND pin_level < 0",
            )?;

            for (rel_path, blob_hash) in active_file_blobs {
                let old_bh: Option<String> = q_old
                    .query_row(params![worktree_id, rel_path], |r| r.get(0))
                    .optional()?;
                if let Some(prev) = old_bh {
                    if prev != *blob_hash {
                        superseded_candidates.insert(prev);
                    }
                }
                ups_wfb.execute(params![worktree_id, rel_path, blob_hash, now])?;
                let _ = revive_blob.execute(params![blob_hash, now]);
            }
        }

        let newly_superseded = mark_superseded_worktree_blobs(&tx, superseded_candidates, now)?;

        tx.commit()?;
        Ok(newly_superseded)
    }

    pub fn gc_gdsf(&mut self, max_reclaimable_bytes: u64) -> Result<GcReport> {
        self.run_gc(max_reclaimable_bytes, 7 * 86400, true)
    }

    pub fn storage_status(&self) -> Result<StorageStatus> {
        let total_blobs: usize = self
            .conn
            .query_row("SELECT COUNT(*) FROM blobs", [], |r| r.get(0))?;
        let total_actions: usize = self.conn.query_row(
            "SELECT COUNT(*) FROM actions WHERE status = 'completed'",
            [],
            |r| r.get(0),
        )?;
        let active_worktrees: usize =
            self.conn
                .query_row("SELECT COUNT(*) FROM worktrees", [], |r| r.get(0))?;
        let active_inflight_leases: usize =
            self.conn
                .query_row("SELECT COUNT(*) FROM inflight_leases", [], |r| r.get(0))?;
        let total_coalesced_waits: i64 = self
            .conn
            .query_row(
                "SELECT val FROM meta_counters WHERE name = 'coalesced_waits'",
                [],
                |r| r.get(0),
            )
            .unwrap_or(0);
        let (total_shard_hits, saved_compute_ms): (i64, i64) = self
            .conn
            .query_row(
                "SELECT COALESCE(SUM(hit_count), 0), COALESCE(SUM(hit_count * MAX(duration_ms, 1)), 0)
                 FROM actions WHERE status = 'completed'",
                [],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .unwrap_or((0, 0));

        let fc_bins = scan_store_fastcheck_bins(&self.root)?;
        let (fastcheck_cached_bins, fastcheck_cached_bytes) =
            (fc_bins.len(), fc_bins.iter().map(|(_, sz, _)| *sz).sum());

        let mut stmt = self
            .conn
            .prepare("SELECT blob_hash, size_bytes, pin_level FROM blobs")?;
        let rows = stmt.query_map([], |r| {
            Ok((
                r.get::<_, String>(0)?,
                r.get::<_, i64>(1)? as u64,
                r.get::<_, i64>(2)?,
            ))
        })?;

        let mut reclaimable_bytes = 0u64;
        let mut worktree_retained_bytes = 0u64;
        let mut pinned_bytes = 0u64;
        let mut total_logical_bytes = 0u64;

        for row in rows {
            let (hash, size, pin) = row?;
            total_logical_bytes += size;
            let path = self.blob_path(&hash);
            let nlink = match stat_store_nofollow(&self.root, &path) {
                Ok((mode, nl, _)) if (mode & libc::S_IFMT) == libc::S_IFREG => nl,
                Ok(_) => anyhow::bail!("Refusing non-regular CAS blob {}", path.display()),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => 1,
                Err(e) => return Err(e.into()),
            };
            if pin > 0 {
                pinned_bytes += size;
            } else if nlink > 1 {
                worktree_retained_bytes += size;
            } else {
                reclaimable_bytes += size;
            }
        }

        Ok(StorageStatus {
            cache_root: self.root.to_string_lossy().to_string(),
            total_blobs,
            total_actions,
            active_worktrees,
            active_inflight_leases,
            total_coalesced_waits,
            total_shard_hits,
            saved_compute_ms,
            fastcheck_cached_bins,
            fastcheck_cached_bytes,
            reclaimable_bytes,
            worktree_retained_bytes,
            pinned_bytes,
            total_logical_bytes,
        })
    }

    /// Drop the per-action `.done` / `.waiters` markers of an action that GC evicted. The `.lock`
    /// file is never removed: its inode is the singleflight exclusion domain, and unlinking it
    /// between a peer's `open` and its `flock` would let a second caller create and lock a new
    /// inode for the same action.
    fn remove_singleflight_markers(&self, action_key: &str) {
        let _ = unlink_in_store_subdir(&self.root, "locks", &format!("{action_key}.done"), false);
        let _ = unlink_in_store_subdir(&self.root, "locks", &format!("{action_key}.waiters"), false);
    }

    /// Exclusively lock `action_key`'s singleflight file without blocking (`None` if some peer
    /// holds it). A non-existent lock file is created so a concurrent `acquire_singleflight`
    /// shares the same inode and blocks until the caller finishes.
    fn try_lock_singleflight(&self, action_key: &str) -> Option<File> {
        use std::os::unix::io::AsRawFd;
        let f = open_store_lock_file(&self.root, &format!("{action_key}.lock"), true).ok()?;
        if unsafe { libc::flock(f.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) } == 0 {
            Some(f)
        } else {
            None
        }
    }

    fn try_lock_all_singleflights(&self, keys: &[String]) -> Option<Vec<File>> {
        let mut sorted: Vec<&str> = keys.iter().map(|s| s.as_str()).collect();
        sorted.sort_unstable();
        sorted.dedup();
        let mut guards = Vec::with_capacity(sorted.len());
        for k in sorted {
            let Some(f) = self.try_lock_singleflight(k) else {
                for g in guards {
                    unsafe {
                        libc::flock(std::os::unix::io::AsRawFd::as_raw_fd(&g), libc::LOCK_UN)
                    };
                }
                return None;
            };
            guards.push(f);
        }
        Some(guards)
    }

    fn unlock_singleflights(guards: Vec<File>) {
        for g in guards {
            unsafe { libc::flock(std::os::unix::io::AsRawFd::as_raw_fd(&g), libc::LOCK_UN) };
        }
    }

    /// Action keys currently referencing `blob_hash`, read and then re-read while every listed
    /// singleflight lock is held. A key that appears between the two reads (a publisher that
    /// committed after the first scan) makes this return `Ok(None)` so the caller skips the blob,
    /// while SQLite errors propagate via `Err` so GC fails closed.
    fn lock_blob_referencers(&self, blob_hash: &str) -> Result<Option<(Vec<File>, Vec<String>)>> {
        let referencing = |bh: &str| -> std::result::Result<Vec<String>, rusqlite::Error> {
            let mut stmt = self
                .conn
                .prepare_cached("SELECT action_key FROM action_outputs WHERE blob_hash = ?1")?;
            let mut keys: Vec<String> = stmt
                .query_map(params![bh], |r| r.get::<_, String>(0))?
                .collect::<std::result::Result<Vec<_>, _>>()?;
            keys.sort_unstable();
            keys.dedup();
            Ok(keys)
        };
        let first = referencing(blob_hash)?;
        let Some(guards) = self.try_lock_all_singleflights(&first) else {
            return Ok(None);
        };
        let second = match referencing(blob_hash) {
            Ok(keys) => keys,
            Err(e) => {
                Self::unlock_singleflights(guards);
                return Err(e.into());
            }
        };
        if first == second {
            Ok(Some((guards, second)))
        } else {
            Self::unlock_singleflights(guards);
            Ok(None)
        }
    }

    /// `true` when `blob_hash` is pinned, still referenced by an action, or covered by a live
    /// worktree lease. Called only while `lock_blob_referencers` holds every referencing lock;
    /// propagates SQLite errors so GC fails closed rather than misclassifying live blobs as orphans.
    fn blob_still_reachable(
        &self,
        blob_hash: &str,
        now: i64,
        ignore_actions: bool,
    ) -> Result<bool> {
        let sql = if ignore_actions {
            "SELECT 1 FROM blobs WHERE blob_hash = ?1 AND pin_level > 0
             UNION ALL
             SELECT 1 FROM worktree_file_blobs wfb
             JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
             WHERE wfb.blob_hash = ?1 AND (?2 - wl.last_seen) <= 7200
             LIMIT 1"
        } else {
            "SELECT 1 FROM blobs WHERE blob_hash = ?1 AND pin_level > 0
             UNION ALL
             SELECT 1 FROM action_outputs WHERE blob_hash = ?1
             UNION ALL
             SELECT 1 FROM worktree_file_blobs wfb
             JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
             WHERE wfb.blob_hash = ?1 AND (?2 - wl.last_seen) <= 7200
             LIMIT 1"
        };
        Ok(self
            .conn
            .query_row(sql, params![blob_hash, now], |_| Ok(true))
            .optional()?
            .unwrap_or(false))
    }

    fn evict_store_cas_blob(&self, p: &Path) -> Result<u64> {
        match stat_store_nofollow(&self.root, p) {
            Ok((_, nl, (dev, ino))) => {
                #[cfg(unix)] if nl <= 1 { unseal_cas_inode(dev, ino); }
                ignore_missing(unlink_store_nofollow(&self.root, p))?;
                Ok(nl)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(1),
            Err(e) => Err(e.into()),
        }
    }

    /// Smart multi-project Garbage Collector using Cost-Aware GDSF (Greedy-Dual-Size-Frequency):
    /// `KeepScore(Action) = last_accessed + alpha * (duration_ms / max(total_size_bytes, 1))`
    /// Also performs:
    /// - Step A: Immediate Supersession Eviction (`pin_level < 0` and not in any active worktree lease),
    /// - Step B: Standard GDSF Eviction to bring reclaimable bytes under `max_reclaimable_bytes`,
    /// - Step C: Cold Unlinked Blob Compression (`TLZ1`) for `nlink == 1` `.olean`/`.ilean`/`.c` blobs.
    pub fn run_gc(
        &mut self,
        max_reclaimable_bytes: u64,
        prune_worktrees_older_than_secs: i64,
        keep_pinned: bool,
    ) -> Result<GcReport> {
        let now = now_unix();
        let mut pruned_worktrees = 0usize;
        let mut cleaned_staging_files = 0usize;
        let mut pruned_fastcheck_bins = 0usize;
        let mut freed_bytes = 0u64;
        let mut superseded_evicted = 0usize;
        let mut compressed_blobs = 0usize;
        let mut evicted_actions = 0usize;
        let mut unlinked_blobs = 0usize;

        let root_fd = open_dir_fd(&self.root, false)?;
        for sub in ["locks", "blobs", "staging", "fastcheck_bins"] {
            ignore_missing(child_directory(&root_fd, std::ffi::OsStr::new(sub), false).map(drop))
                .with_context(|| format!("Refusing GC on non-directory store path {sub}"))?;
        }
        drop(root_fd);

        // 0a. Bound the nested `/dev/shm` eval reply cache (the flat scan skips subdirs)
        if let Ok((n, b)) = crate::shm_cache::enforce_shm_quota_lru(
            &self.fast_staging_dir().join("eval_shm_cache"),
            0,
        ) {
            cleaned_staging_files += n;
            freed_bytes += b;
        }

        // 0b. Prune old binaries in `<store>/fastcheck_bins` when exceeding max_reclaimable_bytes
        let mut fc_bins = scan_store_fastcheck_bins(&self.root)?;
        let mut fc_total: u64 = fc_bins.iter().map(|(_, sz, _)| *sz).sum();
        if fc_total > max_reclaimable_bytes {
            fc_bins.sort_by_key(|(_, _, mt)| *mt);
            for (name, sz, _) in fc_bins {
                if fc_total <= max_reclaimable_bytes { break; }
                if matches!(unlink_in_store_subdir(&self.root, "fastcheck_bins", &name, false), Ok(true)) {
                    pruned_fastcheck_bins += 1;
                    freed_bytes += sz;
                    fc_total = fc_total.saturating_sub(sz);
                }
            }
        }

        // 1. Prune worktrees whose root directory no longer exists or are older than threshold
        let wt_rows: Vec<(String, String, i64)> = {
            let mut stmt = self
                .conn
                .prepare("SELECT worktree_id, root_path, last_seen FROM worktrees")?;
            let mapped = stmt.query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))?;
            mapped.collect::<std::result::Result<Vec<_>, _>>()?
        };

        for (wt_id, root_path, last_seen) in wt_rows {
            let expired = prune_worktrees_older_than_secs >= 0
                && (now - last_seen) > prune_worktrees_older_than_secs;
            if !Path::new(&root_path).exists() || expired {
                if Path::new(&root_path).exists() {
                    let mut inst_stmt = self.conn.prepare(
                        "SELECT rel_path, blob_hash FROM worktree_installations WHERE worktree_id = ?1",
                    )?;
                    let rels: Vec<(String, String)> = inst_stmt
                        .query_map(params![wt_id], |r| Ok((r.get(0)?, r.get(1)?)))?
                        .collect::<std::result::Result<Vec<_>, _>>()?;
                    for (rel, bh) in rels {
                        let wt_file = Path::new(&root_path).join(&rel);
                        let cas_file = self.blob_path(&bh);
                        let cas_key = match stat_store_nofollow(&self.root, &cas_file) {
                            Ok((mode, _, key)) if (mode & libc::S_IFMT) == libc::S_IFREG => Some(key),
                            Ok(_) => None,
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                            Err(e) => return Err(e.into()),
                        };
                        if let (Ok(m1), Some(key2)) = (fs::symlink_metadata(&wt_file), cas_key) {
                            if m1.is_file() && (m1.dev(), m1.ino()) == key2 {
                                let _ = fs::remove_file(&wt_file);
                            }
                        }
                    }
                }
                self.conn.execute(
                    "DELETE FROM worktrees WHERE worktree_id = ?1",
                    params![wt_id],
                )?;
                pruned_worktrees += 1;
            }
        }

        // Acquire exclusive `gc_publish.lock` BEFORE sweeping `<store>/staging` or `fast_staging_dir()`,
        // so active publishers holding `CasPublicationGuard` (`LOCK_SH`) never have in-flight `.tmp`
        // or `import_*.tlpack.zst` / `export_*.tlpack.raw` files unlinked between write/fsync and
        // `hard_link`/`rename`.
        let Some(gc_guard) = try_acquire_cas_gc_guard(&self.root)? else {
            let reaped_zygote_workers = if cfg!(test) || max_reclaimable_bytes > 0 {
                0
            } else {
                crate::zygote::reap_zygote_workers_and_daemons(Some(&self.root))
            };
            let current_reclaimable = self.storage_status()?.reclaimable_bytes;
            return Ok(GcReport {
                pruned_worktrees,
                evicted_actions,
                unlinked_blobs,
                cleaned_staging_files,
                pruned_fastcheck_bins,
                freed_reclaimable_bytes: freed_bytes,
                remaining_reclaimable_bytes: current_reclaimable,
                superseded_evicted,
                compressed_blobs,
                reaped_zygote_workers,
            });
        };

        // 0. Clean orphaned temporary files in `<store>/staging` (under `CasExclusiveGcGuard`) and
        //    stale files in shared `/dev/shm/turbo-lean-staging-<uid>` (`age_secs >= 30` when shared
        //    outside `self.root` so `run_gc(0, ...)` on one store cannot delete another store's or
        //    live command's fresh 0-second temporary files in `/dev/shm`).
        let mut sweep_fds: Vec<(File, bool)> = Vec::with_capacity(2);
        let store_st_key = if let Ok(sfd) = open_store_subdir_fd(&self.root, "staging", false) {
            let k = sfd.metadata().ok().map(|m| (m.dev(), m.ino()));
            sweep_fds.push((sfd, true));
            k
        } else {
            None
        };
        let fast_staging = self.fast_staging_dir();
        if let Ok(ffd) = crate::shm_cache::open_staging_dir_nofollow(&fast_staging) {
            if ffd.metadata().ok().map(|m| (m.dev(), m.ino())) != store_st_key {
                sweep_fds.push((ffd, false));
            }
        }
        for (st_fd, is_store_owned) in &sweep_fds {
            let (n, b) = sweep_staging_dir_fd(st_fd, *is_store_owned, max_reclaimable_bytes);
            cleaned_staging_files += n;
            freed_bytes += b;
        }

        // Step A (Immediate Supersession Eviction):
        // Always evict any blob in `blobs` with `pin_level < 0` that is not referenced in
        // `worktree_file_blobs` of any active lease (`now - last_seen <= 7200`), even before
        // checking `max_reclaimable_bytes`!
        crate::pack::replay_pending_deferred_packs_inner(self, true)?;
        let superseded_blobs: Vec<(String, u64)> = {
            let mut stmt = self.conn.prepare(
                "SELECT b.blob_hash, b.size_bytes
                 FROM blobs b
                 WHERE b.pin_level < 0
                   AND NOT EXISTS (
                       SELECT 1 FROM worktree_file_blobs wfb
                       JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
                       WHERE wfb.blob_hash = b.blob_hash AND (?1 - wl.last_seen) <= 7200
                   )",
            )?;
            let mapped = stmt.query_map(params![now], |r| {
                Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)? as u64))
            })?;
            mapped.collect::<std::result::Result<Vec<_>, _>>()?
        };

        for (bh, sz) in superseded_blobs {
            if self
                .conn
                .query_row(
                    "SELECT 1 FROM action_outputs ao WHERE ao.blob_hash = ?1 AND EXISTS (
                         SELECT 1 FROM action_outputs ao2
                         WHERE ao2.action_key = ao.action_key AND ao2.blob_hash != ?1
                     ) LIMIT 1",
                    params![bh],
                    |_| Ok(()),
                )
                .optional()?
                .is_some()
            {
                continue;
            }
            // Re-scan under the locks: a publisher that registered this blob on a different action
            // after the first read makes the set change, and this pass skips the blob entirely.
            let Some((guards, live_keys)) = self.lock_blob_referencers(&bh)? else {
                continue;
            };
            let guarded_res = (|| -> Result<bool> {
                let pin_now: Option<i64> = self
                    .conn
                    .query_row(
                        "SELECT pin_level FROM blobs WHERE blob_hash = ?1",
                        params![bh],
                        |r| r.get(0),
                    )
                    .optional()?;
                if pin_now.unwrap_or(0) >= 0 || self.blob_still_reachable(&bh, now, true)? {
                    return Ok(false);
                }
                if !live_keys.is_empty()
                    && self
                        .conn
                        .query_row(
                            "SELECT 1 FROM action_outputs ao WHERE ao.blob_hash = ?1 AND EXISTS (
                                 SELECT 1 FROM action_outputs ao2
                                 WHERE ao2.action_key = ao.action_key AND ao2.blob_hash != ?1
                             ) LIMIT 1",
                            params![bh],
                            |_| Ok(()),
                        )
                        .optional()?
                        .is_some()
                {
                    return Ok(false);
                }
                let p = self.blob_path(&bh);
                let _ = self.evict_store_cas_blob(&p)?;
                for k in &live_keys {
                    self.remove_singleflight_markers(k);
                    self.conn
                        .execute("DELETE FROM actions WHERE action_key = ?1", params![k])?;
                    self.conn.execute(
                        "DELETE FROM action_outputs WHERE action_key = ?1 AND blob_hash = ?2",
                        params![k, bh],
                    )?;
                }
                if live_keys.is_empty() {
                    self.conn.execute(
                        "DELETE FROM action_outputs WHERE blob_hash = ?1",
                        params![bh],
                    )?;
                }
                self.conn.execute(
                    "DELETE FROM worktree_installations WHERE blob_hash = ?1",
                    params![bh],
                )?;
                self.conn
                    .execute("DELETE FROM blobs WHERE blob_hash = ?1", params![bh])?;
                Ok(true)
            })();
            Self::unlock_singleflights(guards);
            if guarded_res? {
                superseded_evicted += 1;
                unlinked_blobs += 1;
                freed_bytes += sz;
            }
        }

        // Step B (Standard GDSF Eviction):
        let initial_status = self.storage_status()?;
        let mut current_reclaimable = initial_status.reclaimable_bytes;

        if current_reclaimable > max_reclaimable_bytes {
            let candidates: Vec<String> = {
                let mut stmt = self.conn.prepare(
                    "SELECT a.action_key,
                            a.updated_at + (a.duration_ms * 1000000) / MAX(1, COALESCE(SUM(b.size_bytes), 1)) AS gdsf_score
                     FROM actions a
                     LEFT JOIN action_outputs ao ON ao.action_key = a.action_key
                     LEFT JOIN blobs b ON b.blob_hash = ao.blob_hash
                     WHERE a.status = 'completed'
                       AND NOT EXISTS (
                           SELECT 1 FROM action_outputs ao2
                           JOIN worktree_file_blobs wfb ON wfb.blob_hash = ao2.blob_hash
                           JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
                           WHERE ao2.action_key = a.action_key AND (?1 - wl.last_seen) <= 7200
                       )
                     GROUP BY a.action_key
                     ORDER BY gdsf_score ASC",
                )?;
                let mapped = stmt.query_map(params![now], |r| r.get::<_, String>(0))?;
                mapped.collect::<std::result::Result<Vec<_>, _>>()?
            };

            for action_key in candidates {
                if current_reclaimable <= max_reclaimable_bytes {
                    break;
                }
                // Recheck under the same lock a publisher holds, and keep it until this action's
                // blobs are gone: a lease taken after the candidate scan (or still held) keeps both
                // the row and its blobs.
                let Some(guard) = self.try_lock_singleflight(&action_key) else {
                    continue;
                };
                let evict_act_res = (|| -> Result<()> {
                    let action_blobs: Vec<(String, u64, i64)> = {
                        let mut stmt = self.conn.prepare(
                            "SELECT DISTINCT b.blob_hash, b.size_bytes, b.pin_level
                             FROM action_outputs ao JOIN blobs b ON b.blob_hash = ao.blob_hash
                             WHERE ao.action_key = ?1",
                        )?;
                        let mapped = stmt.query_map(params![action_key], |r| {
                            Ok((
                                r.get::<_, String>(0)?,
                                r.get::<_, i64>(1)? as u64,
                                r.get::<_, i64>(2)?,
                            ))
                        })?;
                        mapped.collect::<std::result::Result<Vec<_>, _>>()?
                    };
                    self.conn.execute(
                        "DELETE FROM actions WHERE action_key = ?1",
                        params![action_key],
                    )?;
                    self.remove_singleflight_markers(&action_key);
                    evicted_actions += 1;

                    for (bh, sz, pin) in action_blobs {
                        if keep_pinned && pin > 0 {
                            continue;
                        }
                        let still_used: bool = if keep_pinned {
                            self.blob_still_reachable(&bh, now, false)?
                        } else {
                            self.conn
                                .query_row(
                                    "SELECT 1 FROM action_outputs WHERE blob_hash = ?1
                                     UNION ALL
                                     SELECT 1 FROM worktree_file_blobs wfb
                                     JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
                                     WHERE wfb.blob_hash = ?1 AND (?2 - wl.last_seen) <= 7200
                                     LIMIT 1",
                                    params![bh, now],
                                    |_| Ok(true),
                                )
                                .optional()?
                                .unwrap_or(false)
                        };
                        if still_used {
                            continue;
                        }
                        let p = self.blob_path(&bh);
                        let nlink = self.evict_store_cas_blob(&p)?;
                        self.conn.execute(
                            "DELETE FROM worktree_installations WHERE blob_hash = ?1",
                            params![bh],
                        )?;
                        self.conn
                            .execute("DELETE FROM blobs WHERE blob_hash = ?1", params![bh])?;
                        unlinked_blobs += 1;
                        if nlink == 1 && pin <= 0 {
                            freed_bytes += sz;
                            current_reclaimable = current_reclaimable.saturating_sub(sz);
                        }
                    }
                    Ok(())
                })();
                Self::unlock_singleflights(vec![guard]);
                evict_act_res?;

                // Find orphan blobs no longer referenced by any action_outputs or active worktree leases
                let orphan_blobs: Vec<(String, u64, i64)> = {
                    let mut stmt = self.conn.prepare(
                        "SELECT b.blob_hash, b.size_bytes, b.pin_level
                         FROM blobs b
                         LEFT JOIN action_outputs ao ON ao.blob_hash = b.blob_hash
                         WHERE ao.blob_hash IS NULL
                           AND NOT EXISTS (
                               SELECT 1 FROM worktree_file_blobs wfb
                               JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
                               WHERE wfb.blob_hash = b.blob_hash AND (?1 - wl.last_seen) <= 7200
                           )",
                    )?;
                    let mapped = stmt.query_map(params![now], |r| {
                        Ok((
                            r.get::<_, String>(0)?,
                            r.get::<_, i64>(1)? as u64,
                            r.get::<_, i64>(2)?,
                        ))
                    })?;
                    mapped.collect::<std::result::Result<Vec<_>, _>>()?
                };

                for (bh, sz, pin) in orphan_blobs {
                    if keep_pinned && pin > 0 {
                        continue;
                    }
                    // The scan above is stale: lock whoever references it now and skip when a
                    // publisher registered it (or raised its pin) after the scan.
                    let Some((blob_guards, _)) = self.lock_blob_referencers(&bh)? else {
                        continue;
                    };
                    let orphan_res = (|| -> Result<bool> {
                        let reachable = if keep_pinned {
                            self.blob_still_reachable(&bh, now, false)?
                        } else {
                            self.conn
                                .query_row(
                                    "SELECT 1 FROM action_outputs WHERE blob_hash = ?1
                                     UNION ALL
                                     SELECT 1 FROM worktree_file_blobs wfb
                                     JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
                                     WHERE wfb.blob_hash = ?1 AND (?2 - wl.last_seen) <= 7200
                                     LIMIT 1",
                                    params![bh, now],
                                    |_| Ok(true),
                                )
                                .optional()?
                                .unwrap_or(false)
                        };
                        if reachable {
                            return Ok(false);
                        }
                        let p = self.blob_path(&bh);
                        let nlink = self.evict_store_cas_blob(&p)?;
                        self.conn.execute(
                            "DELETE FROM worktree_installations WHERE blob_hash = ?1",
                            params![bh],
                        )?;
                        self.conn
                            .execute("DELETE FROM blobs WHERE blob_hash = ?1", params![bh])?;
                        if nlink == 1 && pin <= 0 {
                            freed_bytes += sz;
                            current_reclaimable = current_reclaimable.saturating_sub(sz);
                        }
                        Ok(true)
                    })();
                    Self::unlock_singleflights(blob_guards);
                    if orphan_res? {
                        unlinked_blobs += 1;
                    }
                }
            }
        }

        // Step C (Cold Unlinked Blob Compression `TLZ1`):
        // For remaining `.olean` / `.ilean` / `.c` blobs on disk whose OS hardlink count is
        // `meta.nlink() == 1` and size >= 512 bytes, compress them in-place using `TLZ1`
        // if compressed size < data.len() * 9 / 10.
        let remaining_blobs: Vec<(String, String)> = {
            let mut stmt = self.conn.prepare("SELECT blob_hash, kind FROM blobs")?;
            let mapped =
                stmt.query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))?;
            mapped.collect::<std::result::Result<Vec<_>, _>>()?
        };

        for (bh, kind) in remaining_blobs {
            let k = kind.trim_start_matches('.');
            let is_compressible_kind = matches!(
                k,
                "olean" | "olean.private" | "olean.server" | "ilean" | "c" | "ir"
            ) || k.ends_with("olean")
                || k.ends_with("ilean");
            if !is_compressible_kind {
                continue;
            }
            let p = self.blob_path(&bh);
            let (_, meta) = match open_store_regular_nofollow(&self.root, &p) {
                Ok(pair) => pair,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e.into()),
            };
            if meta.nlink() != 1 || meta.len() < 512 {
                continue;
            }
            // Hold every referencing action's lock across the swap, re-checking the set under the
            // locks so a publisher that registered the blob after the scan keeps it uncompressed.
            let Some((guards, _)) = self.lock_blob_referencers(&bh)? else {
                continue;
            };
            let Ok((raw_bytes, meta)) = open_store_regular_nofollow(&self.root, &p).and_then(|(mut f, m)| {
                let mut b = Vec::with_capacity(m.len().min(64 * 1024 * 1024) as usize);
                f.read_to_end(&mut b).map(|_| (b, m))
            }) else {
                Self::unlock_singleflights(guards);
                continue;
            };
            if meta.nlink() != 1 || raw_bytes.len() < 512 || raw_bytes.starts_with(b"TLZ1") {
                Self::unlock_singleflights(guards);
                continue;
            }
            if blake3::hash(&raw_bytes).to_hex().as_str() != bh {
                Self::unlock_singleflights(guards);
                continue;
            }
            let compressed = compress_tlz1(&raw_bytes);
            if compressed.len() < (raw_bytes.len() * 9) / 10 {
                let swap_res = self.swap_cas_blob_and_sync_ledger(
                    &p, &bh, &compressed, true, true, false, Some((meta.dev(), meta.ino())),
                );
                Self::unlock_singleflights(guards);
                if swap_res? {
                    compressed_blobs += 1;
                    let saved = (raw_bytes.len() - compressed.len()) as u64;
                    freed_bytes += saved;
                    current_reclaimable = current_reclaimable.saturating_sub(saved);
                }
                continue;
            }
            Self::unlock_singleflights(guards);
        }
        if evicted_actions > 0 || unlinked_blobs > 0 || superseded_evicted > 0 {
            crate::pack::invalidate_imported_pack_attestations_durable(&self.root)?;
        }
        drop(gc_guard);

        let reaped_zygote_workers = if cfg!(test) || max_reclaimable_bytes > 0 {
            0
        } else {
            crate::zygote::reap_zygote_workers_and_daemons(Some(&self.root))
        };

        Ok(GcReport {
            pruned_worktrees,
            evicted_actions,
            unlinked_blobs,
            cleaned_staging_files,
            pruned_fastcheck_bins,
            freed_reclaimable_bytes: freed_bytes,
            remaining_reclaimable_bytes: current_reclaimable,
            superseded_evicted,
            compressed_blobs,
            reaped_zygote_workers,
        })
    }
}

/// Fast pure-Rust `TLZ1` byte-run/LZ77 compressor for cold (`nlink == 1`) `.olean`/`.ilean`/`.c` blobs.
/// Format: `b"TLZ1"` (4 bytes) + `uncompressed_len: u64` LE (8 bytes) + token stream:
/// - `0x00..=0x7F`: literal run of length `(tag as usize) + 1` (1..=128) followed by literal bytes.
/// - `0x80..=0xFF`: back-reference match of length `((tag & 0x7F) as usize) + 4` (4..=131) followed by `offset: u16` LE.
pub fn compress_tlz1(data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(12 + data.len() / 2);
    out.extend_from_slice(b"TLZ1");
    out.extend_from_slice(&(data.len() as u64).to_le_bytes());
    if data.is_empty() {
        return out;
    }

    let flush_literals = |out: &mut Vec<u8>, mut lits: &[u8]| {
        while !lits.is_empty() {
            let chunk_len = lits.len().min(128);
            out.push((chunk_len - 1) as u8);
            out.extend_from_slice(&lits[..chunk_len]);
            lits = &lits[chunk_len..];
        }
    };

    let mut ht = [usize::MAX; 4096];
    let mut lit_start = 0usize;
    let mut ip = 0usize;
    let limit = data.len().saturating_sub(4);

    while ip <= limit && data.len() >= 4 {
        let v = u32::from_le_bytes([data[ip], data[ip + 1], data[ip + 2], data[ip + 3]]);
        let h = ((v.wrapping_mul(2654435761)) >> 20) as usize;
        let ref_pos = ht[h];
        ht[h] = ip;

        if ref_pos < ip && ip - ref_pos <= 65535 && data[ref_pos..ref_pos + 4] == data[ip..ip + 4] {
            if lit_start < ip {
                flush_literals(&mut out, &data[lit_start..ip]);
            }
            let max_match = (data.len() - ip).min(131);
            let mut m_len = 4usize;
            while m_len < max_match && data[ref_pos + m_len] == data[ip + m_len] {
                m_len += 1;
            }
            let offset = (ip - ref_pos) as u16;
            out.push(0x80 | ((m_len - 4) as u8));
            out.extend_from_slice(&offset.to_le_bytes());
            ip += m_len;
            lit_start = ip;
        } else {
            ip += 1;
        }
    }

    if lit_start < data.len() {
        flush_literals(&mut out, &data[lit_start..]);
    }
    out
}

/// Decompress a `TLZ1`-compressed cold blob back to its exact uncompressed bytes.
pub fn decompress_tlz1(data: &[u8]) -> Option<Vec<u8>> {
    if data.len() < 12 || &data[0..4] != b"TLZ1" {
        return None;
    }
    let mut len_bytes = [0u8; 8];
    len_bytes.copy_from_slice(&data[4..12]);
    let uncompressed_len = u64::from_le_bytes(len_bytes) as usize;
    let mut out = Vec::with_capacity(uncompressed_len.min(64 * 1024 * 1024));
    let mut pos = 12usize;

    while pos < data.len() {
        let tag = data[pos];
        pos += 1;
        if (tag & 0x80) == 0 {
            let lit_len = (tag as usize) + 1;
            if pos + lit_len > data.len()
                || !crate::c_abi::verify_tlz1_token(
                    false,
                    0,
                    lit_len as u64,
                    out.len() as u64,
                    uncompressed_len as u64,
                )
            {
                return None;
            }
            out.extend_from_slice(&data[pos..pos + lit_len]);
            pos += lit_len;
        } else {
            let match_len = ((tag & 0x7F) as usize) + 4;
            if pos + 2 > data.len() {
                return None;
            }
            let offset = u16::from_le_bytes([data[pos], data[pos + 1]]) as usize;
            pos += 2;
            if !crate::c_abi::verify_tlz1_token(
                true,
                offset as u64,
                match_len as u64,
                out.len() as u64,
                uncompressed_len as u64,
            ) {
                return None;
            }
            let start = out.len() - offset;
            for i in 0..match_len {
                let b = out[start + i];
                out.push(b);
            }
        }
    }

    if out.len() == uncompressed_len {
        Some(out)
    } else {
        None
    }
}

fn record_worktree_outputs_and_supersede(
    tx: &rusqlite::Transaction<'_>,
    wt_id: &str,
    root_str: &str,
    project_name: &str,
    now: i64,
    outputs: &[BlobEntry],
) -> Result<()> {
    tx.execute(
        "INSERT INTO worktrees (worktree_id, root_path, project_name, last_seen) VALUES (?1, ?2, ?3, ?4)
         ON CONFLICT(worktree_id) DO UPDATE SET last_seen = excluded.last_seen",
        params![wt_id, root_str, project_name, now],
    )?;
    let had_existing_lease: bool = tx
        .query_row(
            "SELECT 1 FROM worktree_leases WHERE worktree_id = ?1 LIMIT 1",
            params![wt_id],
            |_| Ok(true),
        )
        .optional()?
        .unwrap_or(false);
    tx.execute(
        "INSERT INTO worktree_leases (worktree_id, worktree_path, pid, head_commit, last_seen)
         VALUES (?1, ?2, ?3, 'HEAD', ?4)
         ON CONFLICT(worktree_id) DO UPDATE SET
            worktree_path = excluded.worktree_path, pid = excluded.pid, last_seen = excluded.last_seen",
        params![wt_id, root_str, std::process::id() as i64, now],
    )?;

    let mut superseded_candidates = std::collections::HashSet::new();
    if had_existing_lease {
        let mut q_old = tx.prepare_cached(
            "SELECT blob_hash FROM worktree_file_blobs WHERE worktree_id = ?1 AND rel_path = ?2",
        )?;
        let mut ups_wfb = tx.prepare_cached(
            "INSERT INTO worktree_file_blobs (worktree_id, rel_path, blob_hash, updated_at) VALUES (?1, ?2, ?3, ?4)
             ON CONFLICT(worktree_id, rel_path) DO UPDATE SET blob_hash = excluded.blob_hash, updated_at = excluded.updated_at",
        )?;
        for out in outputs {
            if out.rel_path.starts_with("thm:") {
                continue;
            }
            if let Some(prev) = q_old
                .query_row(params![wt_id, out.rel_path], |r| r.get::<_, String>(0))
                .optional()?
            {
                if prev != out.blob_hash {
                    superseded_candidates.insert(prev);
                }
            }
            ups_wfb.execute(params![wt_id, out.rel_path, out.blob_hash, now])?;
        }
    } else {
        let mut ins_wfb = tx.prepare_cached(
            "INSERT OR REPLACE INTO worktree_file_blobs (worktree_id, rel_path, blob_hash, updated_at) VALUES (?1, ?2, ?3, ?4)",
        )?;
        for out in outputs {
            if !out.rel_path.starts_with("thm:") {
                ins_wfb.execute(params![wt_id, out.rel_path, out.blob_hash, now])?;
            }
        }
    }
    let _ = mark_superseded_worktree_blobs(tx, superseded_candidates, now)?;
    Ok(())
}

fn mark_superseded_worktree_blobs(
    tx: &rusqlite::Transaction<'_>,
    superseded_candidates: std::collections::HashSet<String>,
    now: i64,
) -> Result<usize> {
    if superseded_candidates.is_empty() {
        return Ok(0);
    }
    let mut check_active = tx.prepare_cached(
        "SELECT 1 FROM worktree_file_blobs wfb
         JOIN worktree_leases wl ON wl.worktree_id = wfb.worktree_id
         WHERE wfb.blob_hash = ?1 AND (?2 - wl.last_seen) <= 7200 LIMIT 1",
    )?;
    let mut mark_superseded = tx
        .prepare_cached("UPDATE blobs SET pin_level = -1 WHERE blob_hash = ?1 AND pin_level = 0")?;
    let mut newly_superseded = 0usize;
    for old_bh in superseded_candidates {
        if check_active
            .query_row(params![old_bh, now], |r| r.get::<_, i64>(0))
            .optional()?
            .is_none()
            && mark_superseded.execute(params![old_bh])? > 0
        {
            newly_superseded += 1;
        }
    }
    Ok(newly_superseded)
}

/// Batch-insert or update imported `.tlpack` blobs, actions, and action_outputs inside a single
/// `BEGIN IMMEDIATE ... COMMIT` SQLite transaction using cached prepared statements.
pub(crate) fn batch_import_pack_metadata_with_domain(
    conn: &Connection,
    blobs: &[(String, String, i64, i64)],
    actions: &[ActionRecord],
    trust_domain: &str,
) -> Result<(usize, usize)> {
    let td = if trust_domain == "trusted" {
        "trusted"
    } else {
        "untrusted"
    };
    let now = now_unix();
    let pragma_guard = lower_bulk_integrity_pragmas(conn);
    let tx = begin_bulk_write(conn, &pragma_guard)?;
    let counts = (|| -> Result<(usize, usize)> {
        let mut ins_blob = conn.prepare_cached(
            "INSERT INTO blobs (blob_hash, kind, size_bytes, inode, created_at, last_accessed, pin_level, trust_domain)
             VALUES (?1, ?2, ?3, ?4, ?5, ?5, 0, ?6)
             ON CONFLICT(blob_hash) DO UPDATE SET
                last_accessed = excluded.last_accessed,
                size_bytes = CASE WHEN excluded.size_bytes > 0 THEN excluded.size_bytes ELSE blobs.size_bytes END,
                pin_level = MAX(blobs.pin_level, excluded.pin_level),
                trust_domain = CASE WHEN blobs.trust_domain = 'trusted' THEN 'trusted' ELSE excluded.trust_domain END",
        )?;
        for (blob_hash, kind, size_bytes, inode) in blobs {
            ins_blob.execute(params![blob_hash, kind, size_bytes, inode, now, td])?;
        }
        let mut ins_act = conn.prepare_cached(
            "INSERT INTO actions (action_key, toolchain_githash, kind, status, fencing_token,
                                  output_manifest_hash, duration_ms, peak_pss_bytes, heartbeats, trust_domain, updated_at)
             VALUES (?1, ?2, ?3, 'completed', ?4, ?5, ?6, ?7, ?8, ?9, ?10)
             ON CONFLICT(action_key) DO UPDATE SET
                status = 'completed',
                output_manifest_hash = excluded.output_manifest_hash,
                trust_domain = excluded.trust_domain,
                updated_at = excluded.updated_at
             WHERE (actions.trust_domain != 'trusted' OR excluded.trust_domain = 'trusted')
               AND (actions.status != 'completed'
                    OR actions.trust_domain != excluded.trust_domain
                    OR actions.output_manifest_hash IS NOT excluded.output_manifest_hash)",
        )?;
        let mut del_out =
            conn.prepare_cached("DELETE FROM action_outputs WHERE action_key = ?1")?;
        let mut ins_out = conn.prepare_cached(
            "INSERT OR REPLACE INTO action_outputs (action_key, rel_path, blob_hash) VALUES (?1, ?2, ?3)",
        )?;
        let mut promote_blob = conn.prepare_cached(
            "UPDATE blobs SET trust_domain = 'trusted', last_accessed = ?2 WHERE blob_hash = ?1",
        )?;
        for act in actions {
            let _ = ins_act.execute(params![
                act.action_key,
                act.toolchain_githash,
                act.kind,
                act.fencing_token,
                act.output_manifest_hash,
                act.duration_ms,
                act.peak_pss_bytes,
                act.heartbeats,
                td,
                now
            ])?;
            if td == "trusted"
                || conn
                    .query_row(
                        "SELECT 1 FROM actions WHERE action_key = ?1 AND status = 'completed' AND trust_domain = 'trusted'",
                        params![act.action_key],
                        |_| Ok(()),
                    )
                    .is_err()
            {
                del_out.execute(params![act.action_key])?;
                for out in &act.outputs {
                    if td == "trusted" {
                        let _ = promote_blob.execute(params![out.blob_hash, now])?;
                    }
                    ins_out.execute(params![act.action_key, out.rel_path, out.blob_hash])?;
                }
            }
        }
        Ok((actions.len(), blobs.len()))
    })()?;
    tx.commit()?;
    drop(pragma_guard);
    Ok(counts)
}

/// Batch-query cached `file_split_cache` rows inside a single SQLite transaction.
pub fn batch_get_file_splits(
    conn: &Connection,
    file_hashes: &[String],
) -> Result<std::collections::HashMap<String, (String, String)>> {
    if file_hashes.is_empty() {
        return Ok(std::collections::HashMap::new());
    }
    let tx = conn.unchecked_transaction()?;
    let mut hits = std::collections::HashMap::with_capacity(file_hashes.len());
    if file_hashes.len() >= 128 {
        let wanted: std::collections::HashSet<&str> =
            file_hashes.iter().map(|s| s.as_str()).collect();
        let mut stmt = tx.prepare_cached(
            "SELECT file_hash, split_json, hygiene_issues_json FROM file_split_cache",
        )?;
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let fh: String = row.get(0)?;
            if wanted.contains(fh.as_str()) {
                hits.insert(fh, (row.get(1)?, row.get(2)?));
            }
        }
    } else {
        let mut stmt = tx.prepare_cached(
            "SELECT split_json, hygiene_issues_json FROM file_split_cache WHERE file_hash = ?1",
        )?;
        for fh in file_hashes {
            if let Some(pair) = stmt
                .query_row(params![fh], |r| Ok((r.get(0)?, r.get(1)?)))
                .optional()?
            {
                hits.insert(fh.clone(), pair);
            }
        }
    }
    tx.commit()?;
    Ok(hits)
}

/// Batch-insert or update `file_split_cache` rows inside a single `BEGIN IMMEDIATE ... COMMIT` transaction.
pub fn batch_put_file_splits(
    conn: &Connection,
    entries: &[(String, String, String)],
) -> Result<()> {
    if entries.is_empty() {
        return Ok(());
    }
    let now = now_unix();
    let tx = write_tx(conn)?;
    {
        let mut stmt = tx.prepare_cached(
            "INSERT INTO file_split_cache (file_hash, split_json, hygiene_issues_json, updated_at) VALUES (?1, ?2, ?3, ?4)
             ON CONFLICT(file_hash) DO UPDATE SET split_json = excluded.split_json, hygiene_issues_json = excluded.hygiene_issues_json, updated_at = excluded.updated_at",
        )?;
        for (fh, split_json, hygiene_json) in entries {
            stmt.execute(params![fh, split_json, hygiene_json, now])?;
        }
    }
    tx.commit()?;
    Ok(())
}

/// Batch-query `(path_key, split_key, split_json)` by `(path_key, mtime_sec, mtime_nsec, size_bytes)`
/// via a single SQLite transaction joining `file_stat_cache` and `file_split_cache`.
pub fn batch_get_raw_file_splits_by_stat(
    conn: &Connection,
    stats: &[(String, i64, i64, i64)],
) -> Result<Vec<(String, String, String)>> {
    if stats.is_empty() {
        return Ok(Vec::new());
    }
    let tx = conn.unchecked_transaction()?;
    let mut hits = Vec::with_capacity(stats.len());
    if stats.len() >= 64 {
        let wanted: std::collections::HashMap<&str, (i64, i64, i64)> = stats
            .iter()
            .map(|(pk, ms, mn, sz)| (pk.as_str(), (*ms, *mn, *sz)))
            .collect();
        let mut stmt = tx.prepare_cached(
            "SELECT s.path_key, s.mtime_sec, s.mtime_nsec, s.size_bytes, s.split_key, c.split_json
             FROM file_stat_cache s JOIN file_split_cache c ON c.file_hash = s.split_key",
        )?;
        let mut rows = stmt.query([])?;
        while let Some(row) = rows.next()? {
            let pk: String = row.get(0)?;
            if let Some(&(exp_ms, exp_mn, exp_sz)) = wanted.get(pk.as_str()) {
                if row.get::<_, i64>(1)? == exp_ms
                    && row.get::<_, i64>(2)? == exp_mn
                    && row.get::<_, i64>(3)? == exp_sz
                {
                    hits.push((pk, row.get(4)?, row.get(5)?));
                }
            }
        }
    } else {
        let mut stmt = tx.prepare_cached(
            "SELECT s.split_key, c.split_json FROM file_stat_cache s
             JOIN file_split_cache c ON c.file_hash = s.split_key
             WHERE s.path_key = ?1 AND s.mtime_sec = ?2 AND s.mtime_nsec = ?3 AND s.size_bytes = ?4",
        )?;
        for (pk, ms, mn, sz) in stats {
            if let Some((sk, sj)) = stmt
                .query_row(params![pk, ms, mn, sz], |r| Ok((r.get(0)?, r.get(1)?)))
                .optional()?
            {
                hits.push((pk.clone(), sk, sj));
            }
        }
    }
    tx.commit()?;
    Ok(hits)
}

/// Batch-insert or update `file_stat_cache` rows inside a single SQLite transaction.
pub fn batch_put_file_stats(
    conn: &Connection,
    entries: &[(String, i64, i64, i64, String)],
) -> Result<()> {
    if entries.is_empty() {
        return Ok(());
    }
    let now = now_unix();
    let tx = write_tx(conn)?;
    {
        let mut stmt = tx.prepare_cached(
            "INSERT INTO file_stat_cache (path_key, mtime_sec, mtime_nsec, size_bytes, split_key, updated_at) VALUES (?1, ?2, ?3, ?4, ?5, ?6)
             ON CONFLICT(path_key) DO UPDATE SET mtime_sec = excluded.mtime_sec, mtime_nsec = excluded.mtime_nsec,
                size_bytes = excluded.size_bytes, split_key = excluded.split_key, updated_at = excluded.updated_at",
        )?;
        for (pk, ms, mn, sz, sk) in entries {
            stmt.execute(params![pk, ms, mn, sz, sk, now])?;
        }
    }
    tx.commit()?;
    Ok(())
}

/// Ordered crash-durability barrier. Production fsyncs; tests install a recorder.
pub(crate) fn durability_barrier(f: &File) -> std::io::Result<()> {
    if let Some(hook) = DURABILITY_HOOK.with(|h| h.borrow().clone()) {
        return hook(f);
    }
    f.sync_all()
}

type DurabilityHook = std::sync::Arc<dyn Fn(&File) -> std::io::Result<()> + Send + Sync>;

thread_local! {
    static DURABILITY_HOOK: std::cell::RefCell<Option<DurabilityHook>> =
        const { std::cell::RefCell::new(None) };
}

/// Record every barrier this thread takes (`file:<name>` or `dir:<name>`) instead of fsyncing.
#[cfg(test)]
pub(crate) fn set_durability_recorder(log: std::sync::Arc<std::sync::Mutex<Vec<String>>>) {
    set_durability_recorder_with_fault(log, None);
}

#[cfg(test)]
pub(crate) fn set_durability_recorder_with_fault(
    log: std::sync::Arc<std::sync::Mutex<Vec<String>>>,
    fail_label_prefix: Option<&'static str>,
) {
    use std::os::unix::io::AsRawFd;
    DURABILITY_HOOK.with(|h| {
        *h.borrow_mut() = Some(std::sync::Arc::new(move |f| {
            let is_dir = f.metadata().is_ok_and(|m| m.is_dir());
            let name = fs::read_link(format!("/proc/self/fd/{}", f.as_raw_fd()))
                .ok()
                .and_then(|p| p.file_name().map(|s| s.to_string_lossy().into_owned()))
                .unwrap_or_else(|| if is_dir { "dir" } else { "file" }.to_string());
            let prefix = if is_dir { "dir:" } else { "file:" };
            let label = format!("{}{}", prefix, name);
            if fail_label_prefix.is_some_and(|fp| label.starts_with(fp)) {
                log.lock().unwrap().push(format!("err:{label}"));
                return Err(std::io::Error::other(format!(
                    "injected durability barrier failure on {label}"
                )));
            }
            log.lock().unwrap().push(label);
            Ok(())
        }));
    });
}

#[cfg(test)]
pub(crate) fn clear_durability_recorder() {
    DURABILITY_HOOK.with(|h| *h.borrow_mut() = None);
}

fn next_staging_nanos() -> u128 {
    #[cfg(test)]
    if let Some(n) = STAGING_NANOS_HOOK.with(|h| *h.borrow()) {
        return n;
    }
    std::time::SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0)
}

#[cfg(test)]
thread_local! {
    pub(crate) static STAGING_NANOS_HOOK: std::cell::RefCell<Option<u128>> = const { std::cell::RefCell::new(None) };
}

pub(crate) fn sync_dir(dir: &Path) -> Result<()> { durability_barrier(&open_dir_fd(dir, false)?)?; Ok(()) }
pub(crate) fn sync_store_dir(store_root: &Path, dir: &Path) -> Result<()> { durability_barrier(&open_store_dir_fd(store_root, dir, false)?)?; Ok(()) }
pub(crate) fn sync_store_subdir(store_root: &Path, subdir: &str) -> Result<()> { sync_store_dir(store_root, &store_root.join(subdir)) }

/// Allocate a unique staging file `<dir>/<stem>.<pid>.<seq>.<nanos>.tmp` with `O_CREAT | O_EXCL`
/// (`create_new(true)`), retrying up to 8 times if a crashed predecessor with a recycled PID left
/// a colliding filename on disk.
pub(crate) fn open_unique_staging_file_at(dir_fd: libc::c_int, stem: &str, mode: u32) -> std::io::Result<(File, std::ffi::CString)> {
    use std::os::unix::io::FromRawFd;
    use std::sync::atomic::{AtomicU64, Ordering};
    static SEQ: AtomicU64 = AtomicU64::new(0);
    for _attempt in 0..8u64 {
        let nanos = next_staging_nanos();
        #[cfg(test)]
        let seq = if STAGING_NANOS_HOOK.with(|h| h.borrow().is_some()) { _attempt } else { SEQ.fetch_add(1, Ordering::Relaxed) };
        #[cfg(not(test))]
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let name = std::ffi::CString::new(format!("{stem}.{}.{seq}.{nanos}.tmp", std::process::id()))
            .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in staging name"))?;
        let fd = unsafe {
            libc::openat(dir_fd, name.as_ptr(), libc::O_RDWR | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC, mode as libc::c_uint)
        };
        if fd >= 0 {
            return Ok((unsafe { File::from_raw_fd(fd) }, name));
        }
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::AlreadyExists {
            return Err(e);
        }
    }
    Err(std::io::Error::new(std::io::ErrorKind::AlreadyExists, "could not allocate a unique staging file"))
}

fn open_unique_staging_file_anchored(
    store_anchor: Option<&Path>,
    dir: &Path,
    stem: &str,
    mode: u32,
) -> std::io::Result<(File, PathBuf)> {
    use std::os::unix::io::AsRawFd;
    let dfd = open_anchored_dir_fd(store_anchor, dir, false)?;
    let (file, name) = open_unique_staging_file_at(dfd.as_raw_fd(), stem, mode)?;
    Ok((file, dir.join(name.to_string_lossy().as_ref())))
}

struct RestoreIntegrityPragmas<'a> {
    conn: &'a Connection,
    prior_sync: i64,
    prior_fk: i64,
}

impl Drop for RestoreIntegrityPragmas<'_> {
    fn drop(&mut self) {
        if !self.conn.is_autocommit() {
            let _ = self.conn.execute_batch("ROLLBACK;");
        }
        let fk = if self.prior_fk > 0 { "ON" } else { "OFF" };
        let _ = self.conn.execute_batch(&format!(
            "PRAGMA synchronous = {}; PRAGMA foreign_keys = {fk};",
            self.prior_sync.max(1)
        ));
    }
}

fn lower_bulk_integrity_pragmas(conn: &Connection) -> RestoreIntegrityPragmas<'_> {
    let prior_sync: i64 = conn
        .query_row("PRAGMA synchronous", [], |r| r.get(0))
        .unwrap_or(1);
    let prior_fk: i64 = conn
        .query_row("PRAGMA foreign_keys", [], |r| r.get(0))
        .unwrap_or(1);
    let guard = RestoreIntegrityPragmas {
        conn,
        prior_sync: prior_sync.max(1),
        prior_fk: prior_fk.max(1),
    };
    let _ = conn.execute_batch("PRAGMA foreign_keys = OFF; PRAGMA synchronous = OFF;");
    guard
}

fn ensure_checked_integrity_pragmas(conn: &Connection) -> Result<()> {
    let mut fk: i64 = conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
    let mut sync: i64 = conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
    if fk != 1 || sync < 1 {
        conn.execute_batch(&format!(
            "PRAGMA foreign_keys = ON; PRAGMA synchronous = {};",
            sync.max(1)
        ))?;
        fk = conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
        sync = conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
    }
    anyhow::ensure!(
        fk == 1 && sync >= 1,
        "Checked publication requires foreign_keys=1 and synchronous>=1"
    );
    Ok(())
}

const BLOBS_SYNC_UPSERT_SQL: &str =
    "INSERT INTO blobs (blob_hash, kind, size_bytes, inode, created_at, last_accessed, pin_level, trust_domain)
     VALUES (?1, ?2, ?3, ?4, ?5, ?5, ?6, ?7)
     ON CONFLICT(blob_hash) DO UPDATE SET
        inode = excluded.inode,
        last_accessed = excluded.last_accessed,
        size_bytes = CASE WHEN excluded.size_bytes > 0 THEN excluded.size_bytes ELSE blobs.size_bytes END,
        pin_level = MAX(blobs.pin_level, excluded.pin_level),
        trust_domain = CASE WHEN blobs.trust_domain = 'trusted' THEN 'trusted' ELSE excluded.trust_domain END";

fn verify_open_cas_blob_ref(file: &mut File, hash: &str, expected_len: u64) -> Result<bool> {
    let mut buf = Vec::with_capacity(expected_len.min(64 * 1024 * 1024) as usize);
    file.read_to_end(&mut buf)?;
    if buf.len() as u64 == expected_len && blake3::hash(&buf).to_hex().as_str() == hash {
        return Ok(true);
    }
    if buf.len() >= 12
        && &buf[..4] == b"TLZ1"
        && u64::from_le_bytes(buf[4..12].try_into().unwrap()) == expected_len
        && decompress_tlz1(&buf)
            .is_some_and(|raw| raw.len() as u64 == expected_len && blake3::hash(&raw).to_hex().as_str() == hash)
    {
        return Ok(true);
    }
    Ok(false)
}

fn verify_open_cas_blob(mut file: File, hash: &str, expected_len: u64) -> Result<bool> {
    verify_open_cas_blob_ref(&mut file, hash, expected_len)
}

fn rollback_cas_entries_at(root: &Path, conn: Option<&Connection>, entries: Vec<CasRollbackEntry>, already_fenced: bool) {
    if entries.is_empty() { return; }
    if let Some(c) = conn { if !c.is_autocommit() { let _ = c.execute_batch("ROLLBACK;"); } }
    let (no_conn, mut sync_staging) = (conn.is_none(), false);
    for entry in entries.into_iter().rev() {
        let (hash, dest, created_key) = match &entry {
            CasRollbackEntry::UnlinkCreated { hash, dest, created_key }
            | CasRollbackEntry::RestoreDisplaced { hash, dest, created_key, .. } => (hash.as_str(), dest.as_path(), *created_key),
        };
        let _locks = if already_fenced { None } else {
            match cas_exclusive_locks_budget(dest, CAS_ROLLBACK_LOCK_BUDGET) {
                Ok(l) => l,
                Err(_) => {
                    unseal_cas_inode(created_key.0, created_key.1);
                    if let CasRollbackEntry::RestoreDisplaced { old_key, .. } = &entry { unseal_cas_inode(old_key.0, old_key.1); }
                    continue;
                }
            }
        };
        let referenced = conn.map_or(true, |c| {
            c.query_row("SELECT EXISTS(SELECT 1 FROM blobs WHERE blob_hash=?1 AND inode=?2)", params![hash, created_key.1 as i64], |r| r.get::<_, bool>(0)).unwrap_or(true)
        });
        let unseal_created = || {
            if !referenced || no_conn { unseal_cas_inode(created_key.0, created_key.1); }
            else { unseal_uncommitted_cas_inode(created_key.0, created_key.1); }
        };
        match entry {
            CasRollbackEntry::UnlinkCreated { dest, created_key, .. } => {
                if !referenced && stat_store_nofollow(root, &dest).is_ok_and(|(m, nl, k)| (m & libc::S_IFMT) == libc::S_IFREG && nl == 1 && k == created_key) {
                    let _ = unlink_store_nofollow(root, &dest);
                    if let Some(p) = dest.parent() { let _ = sync_store_dir(root, p); }
                }
                unseal_created();
            }
            CasRollbackEntry::RestoreDisplaced { dest, created_key, old_key, rb_path, .. } => {
                let cur = stat_store_nofollow(root, &dest);
                let can_restore = !referenced && match &cur {
                    Ok((m, _, k)) => (m & libc::S_IFMT) == libc::S_IFREG && *k == created_key,
                    Err(e) => e.kind() == std::io::ErrorKind::NotFound,
                };
                let rb_ok = stat_store_nofollow(root, &rb_path).is_ok_and(|(m, _, k)| (m & libc::S_IFMT) == libc::S_IFREG && k == old_key);
                if can_restore && rb_ok {
                    if rename_anchored(Some(root), &rb_path, &dest).is_ok() {
                        if created_key != old_key { unseal_cas_inode(created_key.0, created_key.1); }
                        if let Some(p) = dest.parent() { let _ = sync_store_dir(root, p); }
                        sync_staging = true;
                    } else {
                        if created_key != old_key { unseal_cas_inode(created_key.0, created_key.1); }
                        unseal_cas_inode(old_key.0, old_key.1);
                    }
                } else {
                    let _ = unlink_store_nofollow(root, &rb_path);
                    if created_key != old_key { unseal_created(); }
                    if !no_conn && cur.ok().is_none_or(|(_, _, k)| k != old_key) { unseal_cas_inode(old_key.0, old_key.1); }
                    sync_staging = true;
                }
            }
        }
    }
    if sync_staging { let _ = sync_store_subdir(root, "staging"); }
}

fn validate_cas_digest_gate(hash: &str) -> Result<()> {
    let has_traversal = hash.contains('/') || hash.contains('\\') || hash.contains("..");
    let tag = hash.get(0..16).and_then(|s| u64::from_str_radix(s, 16).ok()).unwrap_or(1).max(1);
    anyhow::ensure!(crate::c_abi::verify_cas_digest(tag, tag, has_traversal), "CAS digest failed LeanSys C-ABI path safety gate: {}", hash);
    Ok(())
}

fn backup_displaced_cas_blob(store_root: &Path, dest: &Path, hash: &str) -> std::io::Result<Option<((u64, u64), PathBuf)>> {
    let (stage_dir, _sfd, stem) = (store_root.join("staging"), open_store_subdir_fd(store_root, "staging", true)?, format!(".rb_{hash}"));
    for _ in 0..16 {
        let old_key = match stat_store_nofollow(store_root, dest) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
            Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
            Ok((_, _, k)) => k,
        };
        let rb_path = reserve_unique_staging_path(Some(store_root), &stage_dir, &stem)?;
        match link_anchored_regular_nofollow(Some(store_root), Some(store_root), dest, &rb_path) {
            Ok(()) => {
                if stat_store_nofollow(store_root, &rb_path).is_ok_and(|(_, _, k)| k == old_key)
                    && stat_store_nofollow(store_root, dest).is_ok_and(|(_, _, k)| k == old_key)
                { return Ok(Some((old_key, rb_path))); }
                let _ = unlink_store_nofollow(store_root, &rb_path);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        }
    }
    Err(std::io::Error::new(std::io::ErrorKind::AlreadyExists, "could not allocate rollback backup hardlink"))
}

struct PrivateStagedCasBlob { store_root: PathBuf, staging_path: PathBuf, key: (u64, u64), created_dirs: Vec<PathBuf>, published: bool }

// Only a pending stage owns a writable descriptor. No pending stage can be
// installed until the whole file-barrier wave succeeds and releases its FDs.
// Reuse lanes for the lifetime of the writer. Each wave transfers ownership,
// closes all FDs before acknowledging and joins every result, even on failure.
struct SyncLane {
    send: std::sync::mpsc::Sender<Vec<File>>,
    done: std::sync::mpsc::Receiver<Result<()>>,
    worker: std::thread::JoinHandle<()>,
}
#[derive(Default)]
struct SyncPool(Vec<SyncLane>);
impl Drop for SyncPool {
    fn drop(&mut self) {
        for lane in self.0.drain(..) {
            drop(lane.send);
            let _ = lane.worker.join();
        }
    }
}
impl SyncPool {
    fn sync(&mut self, files: Vec<File>, count: usize) -> Result<()> {
        debug_assert!((2..=4).contains(&count) && count <= files.len());
        while self.0.len() < count {
            let (send, input) = std::sync::mpsc::channel::<Vec<File>>();
            let (output, done) = std::sync::mpsc::channel();
            let worker = std::thread::Builder::new().spawn(move || {
                for batch in input {
                    let result = std::panic::catch_unwind(|| batch.iter().try_for_each(durability_barrier))
                        .map_err(|_| anyhow::anyhow!("CAS sync worker panicked"))
                        .and_then(|r| r.map_err(Into::into));
                    drop(batch);
                    if output.send(result).is_err() { break; }
                }
            })?;
            self.0.push(SyncLane { send, done, worker });
            crate::module_builder::timeline!("sync_lane_started", self.0.len());
        }
        let mut batches = vec![];
        batches.resize_with(count, Vec::new);
        for (i, file) in files.into_iter().enumerate() { batches[i % count].push(file); }
        let mut pending = Vec::new();
        let mut result = Ok(());
        for (lane, batch) in self.0.iter().zip(batches) {
            if lane.send.send(batch).is_ok() { pending.push(lane); }
            else { result = Err(anyhow::anyhow!("CAS sync lane unavailable")); }
        }
        for lane in pending {
            let reply = lane.done.recv().unwrap_or_else(|_| Err(anyhow::anyhow!("CAS sync lane exited")));
            result = result.and(reply);
        }
        result
    }
}
/// A sampled limit on *extra* file-sync workers, never a wait for admission.
/// The caller blocks for the wave, so lanes replace it during file sync.
pub(crate) struct SyncBudget<'a> {
    pub cores: usize,
    pub compiles: &'a std::sync::atomic::AtomicUsize,
}

thread_local! { static SYNC_LANES: std::cell::RefCell<SyncPool> = Default::default(); }

fn sync_stages(files: Vec<File>, budget: Option<&SyncBudget<'_>>) -> Result<()> {
    let mut count = files.len().min(4);
    if let Some(b) = budget {
        let busy = b.compiles.load(std::sync::atomic::Ordering::Relaxed);
        count = count.min(b.cores.saturating_sub(busy));
        crate::module_builder::timeline!("sync_budget", (b.cores, busy, files.len(), if count < 2 { 0 } else { count }));
    }
    if count < 2 || DURABILITY_HOOK.with(|h| h.borrow().is_some()) {
        for f in &files { durability_barrier(f)?; }
        return Ok(());
    }
    SYNC_LANES.with(|pool| pool.borrow_mut().sync(files, count))
}
impl Drop for PrivateStagedCasBlob {
    fn drop(&mut self) {
        let _ = unlink_store_nofollow(&self.store_root, &self.staging_path);
        if !self.published { unseal_cas_inode(self.key.0, self.key.1); }
    }
}

impl PrivateStagedCasBlob {
    fn create(store_root: &Path, dest: &Path, hash: &str, bytes: &[u8], allow_tlz1: bool) -> Result<Self> {
        let (stage, file) = Self::write_sealed(store_root, dest, hash, bytes, allow_tlz1)?;
        durability_barrier(&file)?;
        Ok(stage)
    }

    fn write_sealed(store_root: &Path, dest: &Path, hash: &str, bytes: &[u8], allow_tlz1: bool) -> Result<(Self, File)> {
        if allow_tlz1 { verify_blob_payload_matches_hash(hash, bytes)?; }
        else if blake3::hash(bytes).to_hex().as_str() != hash {
            anyhow::bail!("Refusing to publish CAS blob {hash}: raw payload digest does not match supplied hash");
        }
        let staging_dir = store_root.join("staging");
        let staging_dirs = ensure_dir_tracking(&staging_dir, store_root)?;
        let mut created_dirs = match dest.parent() { Some(p) => ensure_dir_tracking(p, store_root)?, None => Vec::new() };
        created_dirs.extend(staging_dirs);
        let (mut f, staging_path) = open_unique_staging_file_anchored(Some(store_root), &staging_dir, hash, 0o600)?;
        let mut out = Self { store_root: store_root.to_path_buf(), staging_path, key: (0, 0), created_dirs, published: false };
        f.write_all(bytes)?;
        out.key = seal_exclusively_created_cas_inode_mode(Some(store_root), &f, &out.staging_path, 0o444, hash, false)?;
        Ok((out, f))
    }

    fn install_onto(self, dest: &Path, hash: &str, force_replace: bool, rb_out: &mut Vec<CasRollbackEntry>) -> Result<i64> {
        self.install_inner(dest, hash, force_replace, rb_out, None)
    }

    fn install_inner(mut self, dest: &Path, hash: &str, force_replace: bool, rb_out: &mut Vec<CasRollbackEntry>, dirs: Option<&mut std::collections::BTreeSet<PathBuf>>) -> Result<i64> {
        let mut finish_link = |s: &mut Self| {
            update_sealed_cas_anchor(s.key, Some(&s.staging_path), dest);
            let _ = unlink_store_nofollow(&s.store_root, &s.staging_path);
            s.published = true;
            rb_out.push(CasRollbackEntry::UnlinkCreated { hash: hash.to_string(), dest: dest.to_path_buf(), created_key: s.key });
        };
        let mut linked = false;
        if !force_replace {
            match link_anchored_regular_nofollow(Some(&self.store_root), Some(&self.store_root), &self.staging_path, dest) {
                Ok(()) => { finish_link(&mut self); linked = true; }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e.into()),
            }
        }
        if !linked {
            match backup_displaced_cas_blob(&self.store_root, dest, hash)? {
                Some((old_key, rb_path)) => {
                    if let Err(e) = rename_anchored(Some(&self.store_root), &self.staging_path, dest) {
                        let _ = unlink_store_nofollow(&self.store_root, &rb_path);
                        return Err(e.into());
                    }
                    update_sealed_cas_anchor(self.key, Some(&self.staging_path), dest);
                    self.published = true;
                    rb_out.push(CasRollbackEntry::RestoreDisplaced { hash: hash.to_string(), dest: dest.to_path_buf(), created_key: self.key, old_key, rb_path });
                }
                None => {
                    link_anchored_regular_nofollow(Some(&self.store_root), Some(&self.store_root), &self.staging_path, dest)?;
                    finish_link(&mut self);
                }
            }
        }
        let (_, dm) = open_store_regular_nofollow(&self.store_root, dest)?;
        anyhow::ensure!((dm.dev(), dm.ino()) == self.key, "Lost CAS publication ownership");
        if let Some(dirs) = dirs {
            dirs.insert(dest.parent().context("missing CAS shard")?.to_owned());
            dirs.extend(self.created_dirs.drain(..));
        } else {
            sync_published_anchored(Some(&self.store_root), dest, &self.created_dirs)?;
        }
        Ok(self.key.1 as i64)
    }
}

#[cfg(test)]
thread_local! {
    static AFTER_UNIT_STAGE: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    static BEFORE_UNIT_COMMIT: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    static BEFORE_CI_COMMIT: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
}

const CAS_LOCK_STRIPES: u8 = 16;
const CAS_LOCK_BACKOFF_BUDGET: std::time::Duration = std::time::Duration::from_millis(250);
const CAS_ROLLBACK_LOCK_BUDGET: std::time::Duration = std::time::Duration::from_secs(10);
struct CasSwapLocks { _shard: File, _stripe: File, _root: File }
struct CasBatchStripeLocks { _stripes: Vec<File>, _root: File }

fn parse_cas_shard_prefix(name: &std::ffi::OsStr) -> std::io::Result<u8> {
    let s = name.to_str().filter(|s| s.len() == 2 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid CAS shard prefix"))?;
    u8::from_str_radix(s, 16).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid CAS shard"))
}

fn try_flock_fd(file: &File, exclusive: bool) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let op = (if exclusive { libc::LOCK_EX } else { libc::LOCK_SH }) | libc::LOCK_NB;
    loop {
        if unsafe { libc::flock(file.as_raw_fd(), op) } == 0 { return Ok(()); }
        let err = std::io::Error::last_os_error();
        if err.kind() == std::io::ErrorKind::Interrupted { continue; }
        if err.kind() == std::io::ErrorKind::WouldBlock || err.raw_os_error() == Some(libc::EWOULDBLOCK) {
            return Err(std::io::Error::from(std::io::ErrorKind::WouldBlock));
        }
        return Err(err);
    }
}

fn unlock_flock_fd(file: &File) {
    use std::os::unix::io::AsRawFd;
    unsafe { let _ = libc::flock(file.as_raw_fd(), libc::LOCK_UN); }
}

fn retry_cas_flock_budget<F: FnMut() -> std::io::Result<()>>(budget: std::time::Duration, mut try_acquire: F) -> std::io::Result<()> {
    let (start, mut delay) = (std::time::Instant::now(), std::time::Duration::from_micros(250));
    loop {
        match try_acquire() {
            Ok(()) => return Ok(()),
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && start.elapsed() < budget => {
                let rem = budget.saturating_sub(start.elapsed());
                if rem.is_zero() { return Err(e); }
                std::thread::sleep(delay.min(rem));
                delay = (delay * 2).min(std::time::Duration::from_millis(4));
            }
            Err(e) => return Err(e),
        }
    }
}

fn retry_cas_flock<F: FnMut() -> std::io::Result<()>>(wait: bool, try_acquire: F) -> std::io::Result<()> {
    retry_cas_flock_budget(if wait { CAS_LOCK_BACKOFF_BUDGET } else { std::time::Duration::ZERO }, try_acquire)
}

fn cas_swap_locks_inner(dst: &Path, exclusive: bool, budget: std::time::Duration) -> std::io::Result<Option<CasSwapLocks>> {
    let Some(shard_dir) = dst.parent() else { return Ok(None) };
    let Some(blobs_dir) = shard_dir.parent().filter(|p| p.file_name() == Some(std::ffi::OsStr::new("blobs"))) else { return Ok(None) };
    let shard_name = shard_dir.file_name().ok_or_else(|| std::io::Error::other("missing CAS shard"))?;
    let stripe = parse_cas_shard_prefix(shard_name)? % CAS_LOCK_STRIPES;
    let store_root = blobs_dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    let root = open_dir_fd(store_root, false)?;
    let shard = child_directory(&child_directory(&root, std::ffi::OsStr::new("blobs"), false)?, shard_name, false)?;
    let stripe_fd = open_file_in_dir_nofollow(&child_directory(&root, std::ffi::OsStr::new("locks"), true)?, &format!("cas_stripe_{stripe:02x}.lock"), true, true)?;
    retry_cas_flock_budget(budget, || {
        try_flock_fd(&root, false)?;
        if let Err(e) = try_flock_fd(&stripe_fd, exclusive) { unlock_flock_fd(&root); return Err(e); }
        if let Err(e) = try_flock_fd(&shard, exclusive) { unlock_flock_fd(&stripe_fd); unlock_flock_fd(&root); return Err(e); }
        Ok(())
    })?;
    Ok(Some(CasSwapLocks { _shard: shard, _stripe: stripe_fd, _root: root }))
}

fn cas_swap_locks_mode(dst: &Path, wait: bool) -> std::io::Result<Option<CasSwapLocks>> {
    cas_swap_locks_inner(dst, false, if wait { CAS_LOCK_BACKOFF_BUDGET } else { std::time::Duration::ZERO })
}

fn cas_swap_locks(dst: &Path) -> std::io::Result<Option<CasSwapLocks>> { cas_swap_locks_mode(dst, true) }
fn cas_exclusive_locks_budget(dst: &Path, budget: std::time::Duration) -> std::io::Result<Option<CasSwapLocks>> { cas_swap_locks_inner(dst, true, budget) }
fn cas_exclusive_locks(dst: &Path) -> std::io::Result<Option<CasSwapLocks>> { cas_exclusive_locks_budget(dst, CAS_LOCK_BACKOFF_BUDGET) }

fn rename_anchored(store_anchor: Option<&Path>, src: &Path, dst: &Path) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let ((src_dir, src_leaf), (dst_dir, dst_leaf)) = (open_anchored_parent_and_leaf(store_anchor, src, false)?, open_anchored_parent_and_leaf(store_anchor, dst, false)?);
    if unsafe { libc::renameat(src_dir.as_raw_fd(), src_leaf.as_ptr(), dst_dir.as_raw_fd(), dst_leaf.as_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(())
}

fn rename_cas_output_anchored(store_anchor: Option<&Path>, src: &Path, dst: &Path) -> std::io::Result<()> {
    let anchor = store_anchor.or_else(|| cas_blob_store_root(dst));
    let _locks = cas_swap_locks(dst)?;
    #[cfg(unix)]
    let displaced = stat_anchored_nofollow(anchor, dst).ok().filter(|&(m, nl, _)| (m & libc::S_IFMT) == libc::S_IFREG && nl <= 1).map(|(_, _, k)| k);
    #[cfg(unix)]
    let src_key = stat_anchored_nofollow(anchor, src).ok().filter(|&(m, _, _)| (m & libc::S_IFMT) == libc::S_IFREG).map(|(_, _, k)| k);
    rename_anchored(anchor, src, dst)?;
    #[cfg(unix)]
    if let Some((old_dev, old_ino)) = displaced.filter(|&k| Some(k) != src_key) { unseal_cas_inode(old_dev, old_ino); }
    Ok(())
}

enum NativePeer {
    Missing,
    Eligible,
    // Identity observed on the opened file, never a later pathname sample.
    LocalCopy(fs::Metadata),
}

fn same_native_peer(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    a.is_file() && b.is_file() && a.dev() == b.dev() && a.ino() == b.ino()
        && a.ctime() == b.ctime() && a.ctime_nsec() == b.ctime_nsec()
}

/// Retain the independently checked local bytes until the guarded recheck.
/// Eligible hints share one unlinked data file. It supplies no link authority.
#[derive(Default)]
pub(crate) struct PreparedNativeBatch {
    entries: Vec<(BlobEntry, NativeSource)>,
    backup: Option<File>,
}

enum NativeSource {
    Staged(NativeStaging),
    Backup(u64),
}

struct PendingSlot;

impl PendingSlot {
    fn reserve() -> Option<Self> {
        let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
        let cap = exclusively_created_cas_registry_max_entries();
        if reg.pending + reg.pinned_fds >= cap || reg.pending >= cap - 1 {
            return None;
        }
        reg.pending += 1;
        Some(Self)
    }
}

impl Drop for PendingSlot {
    fn drop(&mut self) {
        let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
        reg.pending -= 1;
    }
}

struct NativeStaging {
    store_root: PathBuf,
    path: PathBuf,
    created_key: ExclusivelyCreatedCasKey,
    created_mtime: (i64, i64),
    created_size: u64,
    #[cfg(target_os = "linux")]
    created_handle: Option<LinuxFileHandle>,
    pin: Option<File>,
    slot: Option<PendingSlot>,
}

impl Drop for NativeStaging {
    fn drop(&mut self) {
        let _ = unlink_store_nofollow(&self.store_root, &self.path);
    }
}

impl NativeStaging {
    fn create(store: &TurboStore, hash: &str, bytes: &[u8], immediate: bool) -> Result<Self> {
        let stage = store.root.join("staging");
        ensure_dir_tracking(&stage, &store.root)?;
        let (mut file, path) = open_unique_staging_file_anchored(Some(&store.root), &stage, hash, 0o600)?;
        let mut staged = Self {
            store_root: store.root.clone(), path, created_key: (0, 0), created_mtime: (0, 0), created_size: 0,
            #[cfg(target_os = "linux")]
            created_handle: None,
            pin: None, slot: None,
        };
        file.write_all(bytes)?;
        file.set_permissions(fs::Permissions::from_mode(0o444))?;
        durability_barrier(&file)?;
        let meta = file.metadata()?;
        anyhow::ensure!(
            meta.is_file() && (meta.permissions().mode() & 0o222) == 0,
            "Sealed native staging inode remained writable or non-regular"
        );
        staged.created_key = (meta.dev(), meta.ino());
        staged.created_mtime = (meta.mtime(), meta.mtime_nsec());
        staged.created_size = meta.len();
        #[cfg(target_os = "linux")]
        { staged.created_handle = linux_file_handle(&file); }
        if !immediate {
            staged.slot = PendingSlot::reserve();
        }
        if immediate || staged.slot.is_some() {
            staged.pin = Some(open_pinned_readonly_cas_fd(Some(&store.root), &file, &staged.path)?);
        }
        Ok(staged)
    }

    fn open_verified(&self) -> Result<File> {
        use std::os::unix::io::AsRawFd;
        let (ro, meta) = open_store_regular_nofollow(&self.store_root, &self.path).context("Missing native snapshot")?;
        #[cfg(target_os = "linux")]
        let handle_ok = self.created_handle.is_none_or(|h| linux_file_handle(&ro) == Some(h));
        #[cfg(not(target_os = "linux"))]
        let handle_ok = true;
        anyhow::ensure!(
            meta.is_file() && meta.mode() & 0o7777 == 0o444 && meta.nlink() == 1
                && (meta.dev(), meta.ino()) == self.created_key
                && (meta.mtime(), meta.mtime_nsec()) == self.created_mtime
                && meta.len() == self.created_size && handle_ok
                && unsafe { libc::fcntl(ro.as_raw_fd(), libc::F_GETFL) } & libc::O_ACCMODE == libc::O_RDONLY,
            "Lost private staging ownership"
        );
        Ok(ro)
    }

    fn validate(&self, entry: &BlobEntry) -> Result<()> {
        let mut f = self.open_verified()?;
        verify_fd_digest(&mut f, Some(&entry.blob_hash), Some(entry.size_bytes))
            .map_err(|_| anyhow::anyhow!("Native snapshot changed"))?;
        Ok(())
    }

    fn take_verified_pin(&mut self) -> Result<Option<File>> {
        if let Some(pin) = self.pin.take() { return Ok(Some(pin)); }
        #[cfg(target_os = "linux")]
        if self.created_handle.is_some() { return self.open_verified().map(Some); }
        Ok(None)
    }

    fn bytes(&self, entry: &BlobEntry) -> Result<Vec<u8>> {
        let leaf = self.path.file_name().and_then(|s| s.to_str()).context("Invalid snapshot leaf")?;
        let (bytes, _) = read_in_store_subdir(&self.store_root, "staging", leaf)?.context("Missing native snapshot")?;
        anyhow::ensure!(bytes.len() as u64 == entry.size_bytes
            && blake3::hash(&bytes).to_hex().as_str() == entry.blob_hash,
            "Native snapshot changed");
        Ok(bytes)
    }
}

impl PreparedNativeBatch {
    fn save_local(&mut self, store: &TurboStore, bytes: &[u8]) -> Result<u64> {
        use std::io::Seek;
        if self.backup.is_none() {
            let dir = store.root.join("staging");
            ensure_dir_tracking(&dir, &store.root)?;
            let (file, path) = open_unique_staging_file_anchored(Some(&store.root), &dir, "native-local", 0o600)?;
            unlink_store_nofollow(&store.root, &path)?;
            self.backup = Some(file);
        }
        let file = self.backup.as_mut().context("Missing native backup")?;
        let offset = file.stream_position()?;
        file.write_all(bytes)?;
        Ok(offset)
    }

    fn load_local(backup: Option<&File>, offset: u64, entry: &BlobEntry) -> Result<Vec<u8>> {
        use std::os::unix::fs::FileExt;
        let file = backup.context("Missing native backup")?;
        let mut bytes = vec![0; usize::try_from(entry.size_bytes)?];
        file.read_exact_at(&mut bytes, offset)?;
        anyhow::ensure!(blake3::hash(&bytes).to_hex().as_str() == entry.blob_hash,
            "Native local backup changed");
        Ok(bytes)
    }

    pub(crate) fn prepare(
        &mut self, store: &TurboStore, entry: &BlobEntry, bytes: &[u8],
    ) -> Result<()> {
        let hash = &entry.blob_hash;
        anyhow::ensure!(entry.size_bytes == bytes.len() as u64
            && blake3::hash(bytes).to_hex().as_str() == hash, "Local digest mismatch");
        let source = match store.inspect_native_peer(hash, &entry.kind, &entry.rel_path, entry.size_bytes)? {
            NativePeer::Eligible => NativeSource::Backup(self.save_local(store, bytes)?),
            _ => NativeSource::Staged(NativeStaging::create(store, hash, bytes, false)?),
        };
        self.entries.push((entry.clone(), source));
        Ok(())
    }

    pub(crate) fn publish(
        self,
        store: &TurboStore,
        _guard: &File,
        registrations: &mut Vec<(String, String, i64, i64)>,
    ) -> Result<()> {
        store.rollback_cas_journal(false);
        let orig_reg_len = registrations.len();
        let Self { entries, backup } = self;
        let mut dirs = std::collections::BTreeSet::new();
        let result = (|| -> Result<()> {
            let mut work = Vec::new();
            let mut batch_published: std::collections::HashMap<String, (u64, u64)> =
                std::collections::HashMap::new();
            // Fail on ambiguous kinds, missing peers and changed snapshots
            // before linking any full-action outputs.
            for (entry, source) in entries {
                let e = &entry;
                let observed = match store.reference_checked_native_blob(
                    &e.blob_hash, &e.kind, &e.rel_path, e.size_bytes, Some(&mut dirs),
                )? {
                    NativePeer::Eligible => continue,
                    NativePeer::Missing => None,
                    NativePeer::LocalCopy(meta) => Some(meta),
                };
                // Validate the entire batch before publishing its first file.
                match &source {
                    NativeSource::Staged(staged) => { staged.validate(e)?; }
                    NativeSource::Backup(offset) => { Self::load_local(backup.as_ref(), *offset, e)?; }
                }
                work.push((entry, source, observed));
            }
            for (entry, source, observed) in work {
                let hash = &entry.blob_hash;
                let dest = store.blob_path(hash);
                if let Some(&prev_key) = batch_published.get(hash) {
                    let (_, m) = open_store_regular_nofollow(&store.root, &dest)?;
                    anyhow::ensure!((m.dev(), m.ino()) == prev_key, "Lost native publication ownership");
                    continue;
                }
                let parent = dest.parent().expect("blob shard");
                dirs.insert(parent.to_owned());
                dirs.extend(ensure_dir_tracking(parent, &store.root)?);
                let mut staged = match source {
                    NativeSource::Staged(mut snapshot) => match snapshot.take_verified_pin()? {
                        Some(pin) => {
                            snapshot.pin = Some(pin);
                            snapshot
                        }
                        None => NativeStaging::create(store, hash, &snapshot.bytes(&entry)?, true)?,
                    },
                    NativeSource::Backup(offset) => {
                        let bytes = Self::load_local(backup.as_ref(), offset, &entry)?;
                        NativeStaging::create(store, hash, &bytes, true)?
                    }
                };
                let mut pin = staged.pin.take().context("Missing private pin")?;
                let meta = pin.metadata()?;
                let key = (meta.dev(), meta.ino());
                let (_, current) = open_store_regular_nofollow(&store.root, &staged.path)?;
                anyhow::ensure!(current.is_file() && current.mode() & 0o7777 == 0o444
                    && current.nlink() == 1 && (current.dev(), current.ino()) == key,
                    "Lost private staging ownership");
                verify_fd_digest(&mut pin, Some(hash), Some(entry.size_bytes))?;
                let _locks = cas_exclusive_locks(&dest)?;
                let links = match link_anchored_regular_nofollow(Some(&store.root), Some(&store.root), &staged.path, &dest) {
                    Ok(()) => {
                        store.cas_rollback_journal.borrow_mut().push(CasRollbackEntry::UnlinkCreated {
                            hash: hash.clone(), dest: dest.clone(), created_key: key,
                        });
                        2
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => {
                        match store.reference_checked_native_blob(
                            hash, &entry.kind, &entry.rel_path, entry.size_bytes, Some(&mut dirs),
                        )? {
                            NativePeer::Eligible => continue,
                            NativePeer::LocalCopy(m)
                                if observed.as_ref().is_some_and(|prior| same_native_peer(prior, &m)) => {
                                // Only the fresh, synced private inode may replace an
                                // ineligible file. Never seal or promote the peer.
                                anyhow::ensure!(same_native_peer(&m, &open_store_regular_nofollow(&store.root, &dest)?.1),
                                    "Native destination changed before repair");
                                let (old_key, rb_path) = backup_displaced_cas_blob(&store.root, &dest, hash)?
                                    .context("Native destination disappeared before repair")?;
                                anyhow::ensure!(old_key == (m.dev(), m.ino()), "Native destination changed before repair");
                                if let Err(e) = rename_anchored(Some(&store.root), &staged.path, &dest) {
                                    let _ = unlink_store_nofollow(&store.root, &rb_path);
                                    return Err(e.into());
                                }
                                store.cas_rollback_journal.borrow_mut().push(CasRollbackEntry::RestoreDisplaced {
                                    hash: hash.clone(), dest: dest.clone(), created_key: key, old_key, rb_path,
                                });
                                dirs.insert(store.root.join("staging"));
                                1
                            }
                            _ => anyhow::bail!("Unverified concurrent CAS publication"),
                        }
                    }
                    Err(err) => return Err(err.into()),
                };
                let (mut linked, m) = open_store_regular_nofollow(&store.root, &dest)?;
                anyhow::ensure!((m.dev(), m.ino()) == key && m.mode() == meta.mode()
                    && m.nlink() == links, "Lost native publication ownership");
                verify_fd_digest(&mut linked, Some(hash), Some(entry.size_bytes))?;
                drop(staged.slot.take());
                register_sealed_cas_inode_at(pin, &m, hash, Some(&dest), false);
                batch_published.insert(hash.clone(), key);
                let ino = m.ino() as i64;
                registrations.push((hash.clone(), entry.kind, entry.size_bytes as i64, ino));
            }
            Ok(())
        })();
        let sync_res = (|| -> Result<()> {
            let mut dirs: Vec<_> = dirs.into_iter().collect();
            dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
            for dir in dirs { sync_store_dir(&store.root, &dir)?; }
            Ok(())
        })();
        if let Err(err) = result.and(sync_res) {
            registrations.truncate(orig_reg_len);
            store.rollback_cas_journal(false);
            return Err(err);
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn stage_and_publish_durable_ext<T, P, Pub>(
    store_anchor: Option<&Path>,
    stage_dir: &Path,
    stem: &str,
    mode: u32,
    immutable_cas_hash: Option<&str>,
    dest: &Path,
    created: &[PathBuf],
    populate: P,
    publish: Pub,
) -> std::io::Result<T>
where
    P: FnOnce(&mut File) -> std::io::Result<()>,
    Pub: FnOnce(&File, &Path, &Path) -> std::io::Result<T>,
{
    let initial_mode = if immutable_cas_hash.is_some() { 0o600 } else { mode };
    let (mut f, staging) = open_unique_staging_file_anchored(store_anchor, stage_dir, stem, initial_mode)?;
    #[cfg(unix)]
    let mut sealed_key: Option<ExclusivelyCreatedCasKey> = None;
    #[cfg(unix)]
    let mut published_staged_inode = false;
    let res = (|| -> std::io::Result<T> {
        populate(&mut f)?;
        #[cfg(unix)]
        if let Some(hash) = immutable_cas_hash {
            sealed_key = Some(seal_exclusively_created_cas_inode(
                store_anchor, &f, &staging, mode, hash,
            )?);
        }
        durability_barrier(&f)?;
        let out = publish(&f, &staging, dest)?;
        #[cfg(unix)]
        if let Some(sk) = sealed_key {
            published_staged_inode =
                open_anchored_regular_nofollow(store_anchor, dest).is_ok_and(|(_, dm)| (dm.dev(), dm.ino()) == sk);
            if published_staged_inode {
                update_sealed_cas_anchor(sk, Some(&staging), dest);
            }
        }
        sync_published_anchored(store_anchor, dest, created)?;
        Ok(out)
    })();
    drop(f);
    let _ = unlink_anchored_nofollow(store_anchor, &staging);
    #[cfg(unix)]
    if let Some((dev, ino)) = sealed_key {
        if res.is_err() || !published_staged_inode {
            unseal_cas_inode(dev, ino);
        }
    }
    res
}

fn stage_and_publish_durable<T, P, Pub>(
    stage_dir: &Path,
    stem: &str,
    mode: u32,
    dest: &Path,
    created: &[PathBuf],
    populate: P,
    publish: Pub,
) -> std::io::Result<T>
where
    P: FnOnce(&mut File) -> std::io::Result<()>,
    Pub: FnOnce(&File, &Path, &Path) -> std::io::Result<T>,
{
    stage_and_publish_durable_ext(
        None, stage_dir, stem, mode, None, dest, created, populate, publish,
    )
}

/// Stage into a private sibling file next to `dest`, populate it via `populate`, `fsync` its bytes,
/// atomically `rename` it onto `dest`, and `fsync` `dest`'s parent plus `created` ancestors.
fn stage_and_rename_durable<F>(
    dest: &Path,
    default_name: &str,
    mode: u32,
    created: &[PathBuf],
    populate: F,
) -> std::io::Result<()>
where
    F: FnOnce(&mut File) -> std::io::Result<()>,
{
    let parent = dest.parent().unwrap_or(dest);
    let stem = format!(
        ".{}",
        dest.file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(default_name)
    );
    stage_and_publish_durable(
        parent,
        &stem,
        mode,
        dest,
        created,
        populate,
        |_f, staging, dst| rename_anchored(None, staging, dst),
    )
}

#[cfg(test)]
type BeforeBlobInstallHook = std::sync::Arc<dyn Fn(&Path, &Path) + Send + Sync>;

#[cfg(test)]
thread_local! {
    static BEFORE_BLOB_INSTALL_HOOK: std::cell::RefCell<Option<BeforeBlobInstallHook>> =
        const { std::cell::RefCell::new(None) };
    static AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK: std::cell::RefCell<Option<BeforeBlobInstallHook>> =
        const { std::cell::RefCell::new(None) };
    static BEFORE_MATERIALIZE_PLAN_EXEC_HOOK: std::cell::RefCell<Option<std::sync::Arc<dyn Fn(&Path) + Send + Sync>>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
pub(crate) fn set_before_materialize_exec_hook(hook: Option<std::sync::Arc<dyn Fn(&Path) + Send + Sync>>) {
    BEFORE_MATERIALIZE_PLAN_EXEC_HOOK.with(|h| *h.borrow_mut() = hook);
}

#[cfg(test)]
pub(crate) fn set_before_blob_install_hook(hook: BeforeBlobInstallHook) {
    BEFORE_BLOB_INSTALL_HOOK.with(|h| *h.borrow_mut() = Some(hook));
}

#[cfg(test)]
pub(crate) fn clear_before_blob_install_hook() {
    BEFORE_BLOB_INSTALL_HOOK.with(|h| *h.borrow_mut() = None);
}

#[cfg(test)]
pub(crate) fn set_after_blob_verify_before_rename_hook(hook: BeforeBlobInstallHook) {
    AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK.with(|h| *h.borrow_mut() = Some(hook));
}

#[cfg(test)]
pub(crate) fn clear_after_blob_verify_before_rename_hook() {
    AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK.with(|h| *h.borrow_mut() = None);
}

pub(crate) fn open_dir_fd(dir: &Path, nofollow: bool) -> std::io::Result<File> {
    use std::os::unix::{ffi::OsStrExt, io::FromRawFd};
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir };
    let c = std::ffi::CString::new(dir.as_os_str().as_bytes()).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in dir"))?;
    let fd = unsafe { libc::open(c.as_ptr(), libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | if nofollow { libc::O_NOFOLLOW } else { 0 }) };
    if fd < 0 { Err(std::io::Error::last_os_error()) } else { Ok(unsafe { File::from_raw_fd(fd) }) }
}

fn normalize_lexical_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => { if !out.pop() { out.push(comp.as_os_str()); } }
            _ => out.push(comp.as_os_str()),
        }
    }
    out
}

pub(crate) fn rel_inside_store(store_root: &Path, target: &Path) -> std::io::Result<PathBuf> {
    if let Ok(rel) = target.strip_prefix(store_root) { return Ok(rel.to_path_buf()); }
    if store_root.as_os_str().is_empty() || store_root == Path::new(".") { return Ok(target.to_path_buf()); }
    normalize_lexical_path(target).strip_prefix(normalize_lexical_path(store_root)).map(Path::to_path_buf)
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "path outside store root"))
}

pub(crate) fn open_store_dir_fd(store_root: &Path, dir: &Path, create: bool) -> std::io::Result<File> {
    let rel = rel_inside_store(store_root, dir)?;
    if create && !store_root.as_os_str().is_empty() && !store_root.exists() {
        if fs::symlink_metadata(store_root).is_ok_and(|m| m.file_type().is_symlink()) { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
        fs::create_dir_all(store_root)?;
    }
    let (mut cur, mut under_cas, mut depth) = (open_dir_fd(store_root, false)?, false, 0usize);
    for comp in rel.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::Normal(seg) => {
                if depth == 0 && seg.to_str().is_some_and(|s| matches!(s, "blobs" | "pkg_cas") || s.starts_with("turbo_lean_shared_cas_blobs_")) { under_cas = true; }
                else if depth == 1 && under_cas { let _ = parse_cas_shard_prefix(seg)?; }
                cur = child_directory(&cur, seg, create)?;
                depth += 1;
            }
            _ => return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-normal store subdir")),
        }
    }
    Ok(cur)
}

pub(crate) fn open_store_subdir_fd(store_root: &Path, subdir: &str, create: bool) -> std::io::Result<File> {
    open_store_dir_fd(store_root, &store_root.join(subdir), create)
}
fn open_anchored_dir_fd(store_anchor: Option<&Path>, dir: &Path, create: bool) -> std::io::Result<File> {
    match store_anchor { Some(root) => open_store_dir_fd(root, dir, create), None => open_dir_fd(dir, false) }
}
pub(crate) fn c_store_leaf(name: &str) -> std::io::Result<std::ffi::CString> {
    if name.is_empty() || name == "." || name == ".." || name.contains('/') || name.contains('\\') {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid store leaf"));
    }
    std::ffi::CString::new(name).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in leaf"))
}
fn open_anchored_parent_and_leaf(store_anchor: Option<&Path>, path: &Path, create: bool) -> std::io::Result<(File, std::ffi::CString)> {
    use std::os::unix::ffi::OsStrExt;
    let leaf = path.file_name().filter(|&l| l != "." && l != "..").ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid leaf"))?;
    let c = std::ffi::CString::new(leaf.as_bytes()).map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in path"))?;
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    Ok((open_anchored_dir_fd(store_anchor, parent, create)?, c))
}
pub(crate) fn stat_in_dir_nofollow(dir_fd: &File, leaf: &std::ffi::CStr) -> std::io::Result<(libc::mode_t, u64, (u64, u64))> {
    use std::os::unix::io::AsRawFd;
    let mut st = unsafe { std::mem::zeroed::<libc::stat>() };
    if unsafe { libc::fstatat(dir_fd.as_raw_fd(), leaf.as_ptr(), &mut st, libc::AT_SYMLINK_NOFOLLOW) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok((st.st_mode as libc::mode_t, st.st_nlink as u64, (st.st_dev as u64, st.st_ino as u64)))
}
fn verify_sqlite_files_in_dir_nofollow(root_fd: &File) -> std::io::Result<Option<u64>> {
    use std::os::unix::io::AsRawFd;
    let mut db_len = None;
    for name in ["state.db", "state.db-wal", "state.db-shm"] {
        let c = c_store_leaf(name)?;
        match stat_in_dir_nofollow(root_fd, &c) {
            Ok((m, _, _)) if (m & libc::S_IFMT) == libc::S_IFREG => {
                if name == "state.db" { db_len = Some(open_regular_at_nofollow(root_fd.as_raw_fd(), &c)?.1.len()); }
            }
            Ok(_) => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }
    }
    Ok(db_len)
}
pub(crate) fn check_store_sqlite_files_nofollow(store_root: &Path) -> std::io::Result<Option<u64>> {
    match open_dir_fd(store_root, false) {
        Ok(rfd) => verify_sqlite_files_in_dir_nofollow(&rfd),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}
fn stat_anchored_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<(libc::mode_t, u64, (u64, u64))> {
    open_anchored_parent_and_leaf(store_anchor, path, false).and_then(|(d, l)| stat_in_dir_nofollow(&d, &l))
}
pub(crate) fn stat_store_nofollow(store_root: &Path, path: &Path) -> std::io::Result<(libc::mode_t, u64, (u64, u64))> { stat_anchored_nofollow(Some(store_root), path) }
fn unlink_anchored_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<()> {
    open_anchored_parent_and_leaf(store_anchor, path, false).and_then(|(d, l)| unlinkat_in_dir(&d, &l))
}
pub(crate) fn unlink_store_nofollow(store_root: &Path, path: &Path) -> std::io::Result<()> { unlink_anchored_nofollow(Some(store_root), path) }
fn open_anchored_regular_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<(File, fs::Metadata)> {
    use std::os::unix::io::AsRawFd;
    match store_anchor {
        Some(root) => open_anchored_parent_and_leaf(Some(root), path, false).and_then(|(d, l)| open_regular_at_nofollow(d.as_raw_fd(), &l)),
        None => open_regular_nofollow(path),
    }
}
pub(crate) fn open_store_regular_nofollow(store_root: &Path, path: &Path) -> std::io::Result<(File, fs::Metadata)> { open_anchored_regular_nofollow(Some(store_root), path) }
fn cas_blob_store_root(path: &Path) -> Option<&Path> {
    let leaf = path.file_name()?.to_str()?;
    if !canonical_digest(leaf) && !leaf.strip_prefix('.').is_some_and(|s| s.len() > 64 && canonical_digest(&s[..64])) { return None; }
    let shard_dir = path.parent()?;
    parse_cas_shard_prefix(shard_dir.file_name()?).ok()?;
    let blobs_dir = shard_dir.parent()?;
    blobs_dir.file_name()?.to_str()
        .is_some_and(|s| matches!(s, "blobs" | "pkg_cas") || s.starts_with("turbo_lean_shared_cas_blobs_"))
        .then(|| blobs_dir.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new(".")))
}
fn open_cas_or_regular_nofollow(path: &Path) -> std::io::Result<(File, fs::Metadata)> { open_anchored_regular_nofollow(cas_blob_store_root(path), path) }
fn scan_store_fastcheck_bins(store_root: &Path) -> Result<Vec<(String, u64, i64)>> {
    let fc_fd = match open_store_subdir_fd(store_root, "fastcheck_bins", false) {
        Ok(fd) => fd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(e.into()),
    };
    let mut out = Vec::new();
    for (fname, _) in list_dir_entries_fd(&fc_fd)? {
        let Some(name) = fname.to_str() else { continue; };
        if let Ok((_, meta)) = c_store_leaf(name).and_then(|c| open_regular_at_nofollow(fc_fd.as_raw_fd(), &c)) {
            out.push((name.to_owned(), meta.len(), meta.mtime()));
        }
    }
    Ok(out)
}

fn open_file_in_dir_nofollow(dir_fd: &File, name: &str, create: bool, write: bool) -> std::io::Result<File> {
    use std::os::unix::io::{AsRawFd, FromRawFd};
    let c = c_store_leaf(name)?;
    let flags = libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC | if write { libc::O_RDWR } else { libc::O_RDONLY } | if create { libc::O_CREAT } else { 0 };
    let fd = unsafe { libc::openat(dir_fd.as_raw_fd(), c.as_ptr(), flags, 0o600 as libc::c_uint) };
    if fd < 0 { return Err(std::io::Error::last_os_error()); }
    let f = unsafe { File::from_raw_fd(fd) };
    if !f.metadata()?.is_file() { return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "non-regular store file")); }
    Ok(f)
}
pub(crate) fn open_store_lock_file(store_root: &Path, name: &str, create: bool) -> std::io::Result<File> {
    open_file_in_dir_nofollow(&open_store_subdir_fd(store_root, "locks", create)?, name, create, true)
}
pub(crate) fn read_in_store_subdir(store_root: &Path, subdir: &str, leaf: &str) -> std::io::Result<Option<(Vec<u8>, fs::Metadata)>> {
    use std::os::unix::io::AsRawFd;
    let c = c_store_leaf(leaf)?;
    let pair = open_store_subdir_fd(store_root, subdir, false).and_then(|sub_fd| open_regular_at_nofollow(sub_fd.as_raw_fd(), &c));
    let (mut f, meta) = match pair {
        Ok(p) => p,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    f.read_to_end(&mut buf)?;
    Ok(Some((buf, meta)))
}
pub(crate) fn unlink_in_store_subdir(store_root: &Path, subdir: &str, leaf: &str, sync_on_remove: bool) -> std::io::Result<bool> {
    let c = c_store_leaf(leaf)?;
    match open_store_subdir_fd(store_root, subdir, false).and_then(|sub_fd| {
        unlinkat_in_dir(&sub_fd, &c)?;
        if sync_on_remove { durability_barrier(&sub_fd)?; }
        Ok(true)
    }) {
        Ok(v) => Ok(v),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}
pub(crate) fn write_in_dir_fd_nofollow(
    dir_fd: &File,
    root_fd: Option<&File>,
    leaf: &str,
    mode: u32,
    sync: bool,
    write_body: impl FnOnce(&mut File) -> std::io::Result<()>,
) -> std::io::Result<()> {
    use std::os::unix::{fs::PermissionsExt, io::AsRawFd};
    let leaf_c = c_store_leaf(leaf)?;
    let check_leaf = || match stat_in_dir_nofollow(dir_fd, &leaf_c) {
        Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(e),
        _ => Ok(()),
    };
    check_leaf()?;
    let (mut f, tmp_name) = open_unique_staging_file_at(dir_fd.as_raw_fd(), &format!(".{leaf}"), mode)?;
    let res = f.set_permissions(fs::Permissions::from_mode(mode)).and_then(|_| write_body(&mut f)).and_then(|_| {
        if sync { durability_barrier(&f)?; }
        check_leaf()?;
        if unsafe { libc::renameat(dir_fd.as_raw_fd(), tmp_name.as_ptr(), dir_fd.as_raw_fd(), leaf_c.as_ptr()) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        if sync {
            durability_barrier(dir_fd)?;
            if let Some(rfd) = root_fd { durability_barrier(rfd)?; }
        }
        Ok(())
    });
    drop(f);
    if res.is_err() { let _ = unlinkat_in_dir(dir_fd, &tmp_name); }
    res
}
pub(crate) fn remove_dir_tree_at_nofollow(parent_fd: &File, name: &str) -> std::io::Result<()> {
    use std::os::unix::{fs::PermissionsExt, io::AsRawFd};
    let c = c_store_leaf(name)?;
    let sub_fd = match child_directory(parent_fd, std::ffi::OsStr::new(name), false) {
        Ok(fd) => fd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    let _ = sub_fd.set_permissions(fs::Permissions::from_mode(0o700));
    for (ent, dt) in list_dir_entries_fd(&sub_fd)? {
        let Some(en) = ent.to_str() else { continue };
        let ec = c_store_leaf(en)?;
        let is_dir = dt == libc::DT_DIR || (dt == libc::DT_UNKNOWN && stat_in_dir_nofollow(&sub_fd, &ec).is_ok_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFDIR));
        if is_dir { remove_dir_tree_at_nofollow(&sub_fd, en)?; } else { unlinkat_in_dir(&sub_fd, &ec)?; }
    }
    drop(sub_fd);
    if unsafe { libc::unlinkat(parent_fd.as_raw_fd(), c.as_ptr(), libc::AT_REMOVEDIR) } != 0 {
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::NotFound { return Err(e); }
    }
    Ok(())
}
fn write_in_store_dir_durable(store_root: &Path, subdir: Option<&str>, leaf: &str, mode: u32, bytes: &[u8]) -> Result<()> {
    if !store_root.as_os_str().is_empty() && !store_root.exists() {
        if fs::symlink_metadata(store_root).is_ok_and(|m| m.file_type().is_symlink()) { return Err(std::io::Error::from_raw_os_error(libc::ELOOP).into()); }
        fs::create_dir_all(store_root)?;
    }
    let root_fd = open_dir_fd(store_root, false)?;
    let sub_opt = match subdir { Some(s) => Some(child_directory(&root_fd, std::ffi::OsStr::new(s), true)?), None => None };
    let dir_fd = sub_opt.as_ref().unwrap_or(&root_fd);
    Ok(write_in_dir_fd_nofollow(dir_fd, Some(&root_fd).filter(|_| sub_opt.is_some()), leaf, mode, true, |f| f.write_all(bytes))?)
}
pub(crate) fn write_in_store_subdir_durable(store_root: &Path, subdir: &str, leaf: &str, mode: u32, bytes: &[u8]) -> Result<()> { write_in_store_dir_durable(store_root, Some(subdir), leaf, mode, bytes) }
pub(crate) fn write_in_store_root_durable(store_root: &Path, leaf: &str, mode: u32, bytes: &[u8]) -> Result<()> { write_in_store_dir_durable(store_root, None, leaf, mode, bytes) }
pub(crate) fn list_dir_entries_fd(dir_fd: &File) -> std::io::Result<Vec<(std::ffi::OsString, u8)>> {
    use std::os::unix::{ffi::OsStringExt, io::AsRawFd};
    let dup_fd = unsafe { libc::fcntl(dir_fd.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 0) };
    if dup_fd < 0 { return Err(std::io::Error::last_os_error()); }
    let dirp = unsafe { libc::fdopendir(dup_fd) };
    if dirp.is_null() { let err = std::io::Error::last_os_error(); unsafe { libc::close(dup_fd); } return Err(err); }
    struct DirGuard(*mut libc::DIR);
    impl Drop for DirGuard { fn drop(&mut self) { unsafe { libc::closedir(self.0); } } }
    let (_guard, mut out) = (DirGuard(dirp), Vec::new());
    unsafe { libc::rewinddir(dirp); }
    loop {
        unsafe { *libc::__errno_location() = 0; }
        let ent = unsafe { libc::readdir(dirp) };
        if ent.is_null() {
            let err = std::io::Error::last_os_error();
            return if err.raw_os_error().unwrap_or(0) != 0 { Err(err) } else { Ok(out) };
        }
        let nb = unsafe { std::ffi::CStr::from_ptr((*ent).d_name.as_ptr()) }.to_bytes();
        if nb != b"." && nb != b".." { out.push((std::ffi::OsString::from_vec(nb.to_vec()), unsafe { (*ent).d_type })); }
    }
}
pub(crate) fn is_regular_in_dir_nofollow(dir_fd: &File, name: &str, dt: u8) -> bool {
    dt == libc::DT_REG || (dt == libc::DT_UNKNOWN && c_store_leaf(name).and_then(|c| stat_in_dir_nofollow(dir_fd, &c)).is_ok_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFREG))
}

fn check_root_identity(path: &Path, pinned: &fs::Metadata) -> std::io::Result<()> {
    let current = fs::symlink_metadata(path)?;
    if !current.is_dir() || (current.dev(), current.ino()) != (pinned.dev(), pinned.ino()) {
        return Err(std::io::Error::other("worktree root replaced"));
    }
    Ok(())
}

// Resolve an existing workspace alias once. Create only missing components relative
// to the pinned ancestor, never by following the root pathname a second time.
fn anchor_worktree(path: &Path) -> std::io::Result<(PathBuf, File)> {
    let path = if path.as_os_str().is_empty() { Path::new(".") } else { path };
    match open_dir_fd(path, false) {
        Ok(fd) => {
            let root = path.canonicalize()?;
            check_root_identity(&root, &fd.metadata()?)?;
            Ok((root, fd))
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            let Some(name) = path.file_name() else { return Err(e) };
            let (base, parent) = anchor_worktree(path.parent().unwrap())?;
            let dir = child_directory(&parent, name, true)?;
            Ok((base.join(name), dir))
        }
        Err(e) => Err(e),
    }
}

pub(crate) fn child_directory(parent: &File, name: &std::ffi::OsStr, create: bool) -> std::io::Result<File> {
    use std::os::unix::{ffi::OsStrExt, io::FromRawFd};
    let b = name.as_bytes();
    if b.is_empty() || b == b"." || b == b".." || b.contains(&b'/') {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid child directory"));
    }
    let name = std::ffi::CString::new(b)?;
    let flags = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC;
    let open = || unsafe { libc::openat(parent.as_raw_fd(), name.as_ptr(), flags) };
    let mut fd = open();
    if fd < 0 && create && std::io::Error::last_os_error().kind() == std::io::ErrorKind::NotFound {
        if unsafe { libc::mkdirat(parent.as_raw_fd(), name.as_ptr(), 0o755) } != 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() != std::io::ErrorKind::AlreadyExists { return Err(err); }
        }
        fd = open();
    }
    if fd < 0 {
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() == Some(libc::ENOTDIR) && stat_in_dir_nofollow(parent, &name).is_ok_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFLNK) {
            return Err(std::io::Error::from_raw_os_error(libc::ELOOP));
        }
        return Err(err);
    }
    Ok(unsafe { File::from_raw_fd(fd) })
}

type ArtifactParent = (File, std::ffi::CString);

fn artifact_parent(path: &Path) -> std::io::Result<ArtifactParent> {
    use std::os::unix::ffi::OsStrExt;
    let leaf = path.file_name().ok_or_else(|| std::io::Error::other("missing artifact name"))?;
    let parent = path.parent().unwrap();
    let parent = if parent.as_os_str().is_empty() { Path::new(".") } else { parent };
    let dir = anchor_worktree(parent)?.1;
    Ok((dir, std::ffi::CString::new(leaf.as_bytes())?))
}

fn module_parent(root: &Path, path: &Path) -> std::io::Result<ArtifactParent> {
    let rel = path.strip_prefix(root).ok().and_then(Path::to_str).map(normalize_curdir_rel_path)
        .ok_or_else(|| std::io::Error::other("artifact outside package root"))?;
    open_rel_parent_dir_nofollow(&open_dir_fd(&root.canonicalize()?, true)?, &rel, false)
}

fn ignore_missing(result: std::io::Result<()>) -> std::io::Result<()> {
    match result {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

pub(crate) fn remove_artifact(root: &Path, path: impl AsRef<Path>) -> Result<()> {
    let path = path.as_ref();
    ignore_missing(module_parent(root, path).and_then(|(dir, leaf)| unlinkat_in_dir(&dir, &leaf)))
        .with_context(|| format!("removing module artifact {}", path.display()))
}

pub(crate) fn refresh_artifact(root: &Path, path: &Path, threshold: SystemTime) -> Result<()> {
    let (dir, leaf) = module_parent(root, path)?;
    let (file, meta) = open_regular_at_nofollow(dir.as_raw_fd(), &leaf)?;
    if meta.nlink() == 1 && meta.modified()? < threshold { file.set_modified(SystemTime::now())?; }
    Ok(())
}

fn open_rel_parent_dir_nofollow(root_fd: &File, rel_path: &str, create: bool) -> std::io::Result<ArtifactParent> {
    if !crate::materialize_plan::is_safe_rel_path(rel_path) {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "unsafe relative path"));
    }
    let mut segs = rel_path.split('/');
    let leaf = std::ffi::CString::new(segs.next_back().unwrap())?;
    let mut cur = root_fd.try_clone()?;
    for seg in segs {
        cur = child_directory(&cur, seg.as_ref(), create)?;
    }
    Ok((cur, leaf))
}

pub(crate) fn open_regular_at_nofollow(dir_fd: libc::c_int, name: &std::ffi::CStr) -> std::io::Result<(File, fs::Metadata)> {
    use std::os::unix::io::FromRawFd;
    let fd = unsafe { libc::openat(dir_fd, name.as_ptr(), libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC) };
    if fd < 0 { return Err(std::io::Error::last_os_error()); }
    let f = unsafe { File::from_raw_fd(fd) };
    let meta = f.metadata()?;
    if !meta.is_file() {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput, "opened descriptor is not a regular file"));
    }
    Ok((f, meta))
}

/// Open `path` without following symlinks (`O_NOFOLLOW`) and verify the opened descriptor is a
/// regular file (`S_ISREG` / `meta.is_file()`).
pub(crate) fn open_regular_nofollow(path: &Path) -> std::io::Result<(File, fs::Metadata)> {
    use std::os::unix::ffi::OsStrExt;
    let c = std::ffi::CString::new(path.as_os_str().as_bytes())
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL in path"))?;
    open_regular_at_nofollow(libc::AT_FDCWD, &c)
}

/// Read all bytes from `path` only if it resolves directly (`O_NOFOLLOW`) to a regular file.
pub(crate) fn read_regular_nofollow(path: &Path) -> Option<(Vec<u8>, fs::Metadata)> {
    let (mut f, meta) = open_regular_nofollow(path).ok()?;
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    f.read_to_end(&mut buf).ok()?;
    Some((buf, meta))
}

fn verify_fd_digest(f: &mut File, expected_hash: Option<&str>, expected_len: Option<u64>) -> std::io::Result<String> {
    let mut h = blake3::Hasher::new();
    let n = std::io::copy(f, &mut h)?;
    if expected_len.is_some_and(|exp| n != exp) {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "length mismatch"));
    }
    let dig = h.finalize().to_hex().to_string();
    if expected_hash.is_some_and(|eh| dig != eh) {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "digest mismatch"));
    }
    Ok(dig)
}

fn verified_cold_length(file: &mut File, expected_hash: &str) -> std::io::Result<Option<u64>> {
    use std::io::Seek;
    let mut bytes = Vec::new();
    file.rewind()?;
    file.read_to_end(&mut bytes)?;
    Ok(decompress_tlz1(&bytes)
        .filter(|raw| blake3::hash(raw).to_hex().as_str() == expected_hash)
        .map(|raw| raw.len() as u64))
}

fn verify_cas_source_or_evict_torn(store_root: &Path, src: &Path, expected_hash: &str, expected_len: u64) -> Result<fs::Metadata> {
    let anchor = Some(store_root);
    let (mut f, meta) = open_anchored_regular_nofollow(anchor, src)
        .with_context(|| format!("CAS blob {expected_hash} is missing or symlinked; refusing to link"))?;
    // A manifest controls the length claim, never the lifetime of a valid shared blob.
    if verify_fd_digest(&mut f, None, None)? == expected_hash {
        anyhow::ensure!(meta.len() == expected_len, "CAS manifest size mismatch for {expected_hash}");
        return Ok(meta);
    }
    // A concurrent cold rewrite may have replaced the raw body.
    if meta.len() >= 12 {
        if let Some(len) = verified_cold_length(&mut f, expected_hash)? {
            anyhow::ensure!(len == expected_len, "CAS manifest size mismatch for {expected_hash}");
            return Ok(meta);
        }
    }
    // Keep the descriptor pinned until unlink so the inode number cannot be reused.
    match cas_swap_locks_mode(src, false) {
        Ok(_locks) => {
            let (dev, ino) = (meta.dev(), meta.ino());
            if stat_anchored_nofollow(anchor, src).is_ok_and(|(mode, _, key)| {
                (mode & libc::S_IFMT) == libc::S_IFREG && key == (dev, ino)
            }) {
                unseal_cas_inode(dev, ino);
                let _ = unlink_anchored_nofollow(anchor, src);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
        Err(e) => return Err(e.into()),
    }
    anyhow::bail!("CAS blob {expected_hash} is missing or torn; refusing to link")
}

fn link_anchored_regular_nofollow_at(
    src_anchor: Option<&Path>,
    src: &Path,
    dst_dir_fd: libc::c_int,
    dst_c: &std::ffi::CStr,
) -> std::io::Result<()> {
    use std::os::unix::{ffi::OsStrExt, io::AsRawFd};
    if let Some(root) = src_anchor {
        let (src_dir, src_leaf) = open_anchored_parent_and_leaf(Some(root), src, false)?;
        open_regular_at_nofollow(src_dir.as_raw_fd(), &src_leaf)?;
        if unsafe { libc::linkat(src_dir.as_raw_fd(), src_leaf.as_ptr(), dst_dir_fd, dst_c.as_ptr(), 0) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        return Ok(());
    }
    open_regular_nofollow(src)?;
    let src_c = std::ffi::CString::new(src.as_os_str().as_bytes())
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL byte in source path"))?;
    if unsafe { libc::linkat(libc::AT_FDCWD, src_c.as_ptr(), dst_dir_fd, dst_c.as_ptr(), 0) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(())
}

fn link_anchored_regular_nofollow(
    src_anchor: Option<&Path>,
    dst_anchor: Option<&Path>,
    src: &Path,
    dst: &Path,
) -> std::io::Result<()> {
    use std::os::unix::io::AsRawFd;
    let src_anchor = src_anchor.or_else(|| cas_blob_store_root(src));
    let dst_anchor = dst_anchor.or_else(|| cas_blob_store_root(dst));
    let (dst_dir, dst_leaf) = open_anchored_parent_and_leaf(dst_anchor, dst, false)?;
    link_anchored_regular_nofollow_at(src_anchor, src, dst_dir.as_raw_fd(), &dst_leaf)
}

/// Create a hardlink at `dst` to `src` without following symlinks (`linkat(..., 0)`), rejecting
/// non-regular source inodes.
#[cfg(test)] pub(crate) fn link_regular_nofollow(src: &Path, dst: &Path) -> std::io::Result<()> {
    use std::os::unix::ffi::OsStrExt;
    let dst_c = std::ffi::CString::new(dst.as_os_str().as_bytes())
        .map_err(|_| std::io::Error::new(std::io::ErrorKind::InvalidInput, "NUL byte in dest path"))?;
    link_anchored_regular_nofollow_at(None, src, libc::AT_FDCWD, &dst_c)
}

pub(crate) fn unlinkat_in_dir(dir_fd: &File, name: &std::ffi::CStr) -> std::io::Result<()> {
    if unsafe { libc::unlinkat(dir_fd.as_raw_fd(), name.as_ptr(), 0) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(())
}

fn lock_sidecar_in_dir_fd(st_fd: &File, name: &str, create: bool) -> Option<File> {
    let lf = open_file_in_dir_nofollow(st_fd, name, create, true).ok()?;
    try_flock_fd(&lf, true).ok()?;
    let ok = c_store_leaf(name).and_then(|c| stat_in_dir_nofollow(st_fd, &c)).ok().map(|(_, _, k)| k) == lf.metadata().ok().map(|m| (m.dev(), m.ino()));
    if !ok { unlock_flock_fd(&lf); return None; }
    Some(lf)
}

fn remove_dir_tree_in_fd_nofollow(parent_fd: &File, name: &str) -> bool {
    let (Ok(leaf_c), Ok(sub_fd)) = (c_store_leaf(name), child_directory(parent_fd, std::ffi::OsStr::new(name), false)) else { return false };
    let _ = sub_fd.set_permissions(fs::Permissions::from_mode(0o700));
    let Ok(entries) = list_dir_entries_fd(&sub_fd) else { return false };
    for (cf, _) in entries {
        let Some((cn, cc)) = cf.to_str().and_then(|s| c_store_leaf(s).ok().map(|c| (s, c))) else { return false };
        let Ok((cm, _, _)) = stat_in_dir_nofollow(&sub_fd, &cc) else { continue };
        let ok = if (cm & libc::S_IFMT) == libc::S_IFDIR { remove_dir_tree_in_fd_nofollow(&sub_fd, cn) } else { unlinkat_in_dir(&sub_fd, &cc).is_ok() };
        if !ok { return false; }
    }
    drop(sub_fd);
    unsafe { libc::unlinkat(parent_fd.as_raw_fd(), leaf_c.as_ptr(), libc::AT_REMOVEDIR) == 0 }
}

fn sweep_staging_dir_fd(st_fd: &File, is_store_owned: bool, max_reclaimable_bytes: u64) -> (usize, u64) {
    struct FdUnlock<'a>(&'a File);
    impl Drop for FdUnlock<'_> { fn drop(&mut self) { unlock_flock_fd(self.0); } }
    let Ok(entries) = list_dir_entries_fd(st_fd) else { return (0, 0) };
    let (now, mut cleaned, mut freed) = (now_unix(), 0usize, 0u64);
    for (fname, _) in entries {
        let Some((name, leaf_c)) = fname.to_str().and_then(|s| c_store_leaf(s).ok().map(|c| (s, c))) else { continue };
        let mut st = unsafe { std::mem::zeroed::<libc::stat>() };
        if unsafe { libc::fstatat(st_fd.as_raw_fd(), leaf_c.as_ptr(), &mut st, libc::AT_SYMLINK_NOFOLLOW) } != 0 { continue; }
        let ts = if name.starts_with(".rb_") { st.st_ctime.max(st.st_mtime) } else { st.st_mtime };
        let (fmt, sz, age) = ((st.st_mode as libc::mode_t) & libc::S_IFMT, st.st_size.max(0) as u64, now.saturating_sub(ts).max(0) as u64);
        let old_enough = age >= 30 || (is_store_owned && max_reclaimable_bytes == 0);
        if name.ends_with(".lock") {
            if old_enough && fmt == libc::S_IFREG && try_flock_fd(st_fd, true).is_ok() {
                let _du = FdUnlock(st_fd);
                if let Some(lf) = lock_sidecar_in_dir_fd(st_fd, name, false) {
                    let live = name.strip_prefix('.').and_then(|s| s.strip_suffix(".lease.lock")).and_then(|o| c_store_leaf(o).ok()).is_some_and(|oc| stat_in_dir_nofollow(st_fd, &oc).is_ok());
                    if !live { let _ = unlinkat_in_dir(st_fd, &leaf_c); }
                    unlock_flock_fd(&lf);
                }
            }
            continue;
        }
        if ((name.starts_with('.') && name.ends_with(".stgtmp") || name.starts_with(".rb_")) && age < 30) || !old_enough || name == "zygote_lru_registry.json"
            || ["git_head_tree_", "project_stat_splits_", "project_splits_", "lake_env_v1_", "zygote_daemon."].iter().any(|p| name.starts_with(p)) { continue; }
        let is_scratch_dir = fmt == libc::S_IFDIR && (name.starts_with("turbo_audited_") || name.starts_with("standalone_recheck_"));
        if (fmt == libc::S_IFREG || is_scratch_dir) && try_flock_fd(st_fd, true).is_ok() {
            let (_du, sidecar) = (FdUnlock(st_fd), format!(".{name}.lease.lock"));
            if let Some(lf) = lock_sidecar_in_dir_fd(st_fd, &sidecar, true) {
                let removed = if is_scratch_dir { remove_dir_tree_in_fd_nofollow(st_fd, name) } else { unlinkat_in_dir(st_fd, &leaf_c).is_ok() };
                if matches!(stat_in_dir_nofollow(st_fd, &leaf_c), Err(e) if e.kind() == std::io::ErrorKind::NotFound) {
                    if let Ok(sc) = c_store_leaf(&sidecar) { let _ = unlinkat_in_dir(st_fd, &sc); }
                }
                unlock_flock_fd(&lf);
                if removed { cleaned += 1; if !is_scratch_dir { freed += sz; } }
            }
        }
    }
    (cleaned, freed)
}

#[cfg(unix)]
type ExclusivelyCreatedCasKey = (u64, u64);

#[cfg(target_os = "linux")]
#[derive(Clone, Copy, PartialEq, Eq)]
struct LinuxFileHandle {
    mnt_id: libc::c_int,
    handle_type: libc::c_int,
    len: u8,
    bytes: [u8; 128],
}

#[cfg(target_os = "linux")]
fn linux_file_handle(file: &File) -> Option<LinuxFileHandle> {
    use std::os::unix::io::AsRawFd;
    #[repr(C)]
    struct RawFileHandle { handle_bytes: libc::c_uint, handle_type: libc::c_int, f_handle: [u8; 128] }
    let mut raw = RawFileHandle { handle_bytes: 128, handle_type: 0, f_handle: [0u8; 128] };
    let mut mnt_id: libc::c_int = 0;
    let rc = unsafe {
        libc::syscall(
            libc::SYS_name_to_handle_at, file.as_raw_fd(), b"\0".as_ptr().cast::<libc::c_char>(),
            (&mut raw as *mut RawFileHandle).cast::<libc::c_void>(),
            &mut mnt_id as *mut libc::c_int, libc::AT_EMPTY_PATH,
        )
    };
    let n = raw.handle_bytes as usize;
    if rc != 0 || n == 0 || n > raw.f_handle.len() { return None; }
    raw.f_handle[n..].fill(0);
    Some(LinuxFileHandle { mnt_id, handle_type: raw.handle_type, len: n as u8, bytes: raw.f_handle })
}

#[cfg(unix)]
fn absolutize_anchor_path(p: &Path) -> PathBuf {
    if p.is_absolute() { p.to_path_buf() }
    else { std::env::current_dir().map(|c| c.join(p)).unwrap_or_else(|_| p.to_path_buf()) }
}

#[cfg(unix)]
struct ExclusivelyCreatedCasEntry {
    pinned_ro_fd: Option<File>,
    mtime: (i64, i64),
    size: u64,
    expected_hash: String,
    order_seq: u64,
    anchors: Vec<PathBuf>,
    committed: bool,
    #[cfg(target_os = "linux")]
    file_handle: Option<LinuxFileHandle>,
}

#[cfg(unix)]
struct ExclusivelyCreatedCasRegistry {
    pending: usize,
    pinned_fds: usize,
    entries: std::collections::HashMap<ExclusivelyCreatedCasKey, ExclusivelyCreatedCasEntry>,
    order: std::collections::VecDeque<(ExclusivelyCreatedCasKey, u64)>,
    next_seq: u64,
}

#[cfg(unix)]
fn exclusively_created_cas_registry_max_entries() -> usize {
    use std::sync::OnceLock;
    static CAP: OnceLock<usize> = OnceLock::new();
    *CAP.get_or_init(|| unsafe {
        let mut rlim: libc::rlimit = std::mem::zeroed();
        if libc::getrlimit(libc::RLIMIT_NOFILE, &mut rlim) == 0 && rlim.rlim_cur > 0 {
            let cur = usize::try_from(rlim.rlim_cur).unwrap_or(4096);
            (cur / 4).clamp(64, 4096)
        } else {
            512
        }
    })
}

#[cfg(unix)]
fn exclusively_created_cas_registry() -> &'static std::sync::Mutex<ExclusivelyCreatedCasRegistry> {
    static REGISTRY: std::sync::OnceLock<std::sync::Mutex<ExclusivelyCreatedCasRegistry>> =
        std::sync::OnceLock::new();
    REGISTRY.get_or_init(|| {
        std::sync::Mutex::new(ExclusivelyCreatedCasRegistry {
            pending: 0,
            pinned_fds: 0,
            entries: std::collections::HashMap::new(),
            order: std::collections::VecDeque::new(),
            next_seq: 1,
        })
    })
}

#[cfg(unix)]
fn open_pinned_readonly_cas_fd(store_anchor: Option<&Path>, f: &File, staging_path: &Path) -> std::io::Result<File> {
    use std::os::unix::fs::OpenOptionsExt;
    use std::os::unix::io::AsRawFd;
    let target = f.metadata()?;
    #[cfg(target_os = "linux")]
    if let Ok(ro) = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_CLOEXEC)
        .open(format!("/proc/self/fd/{}", f.as_raw_fd()))
    {
        if let Ok(m) = ro.metadata() {
            if m.dev() == target.dev()
                && m.ino() == target.ino()
                && unsafe { libc::fcntl(ro.as_raw_fd(), libc::F_GETFL) } & libc::O_ACCMODE
                    == libc::O_RDONLY
            {
                return Ok(ro);
            }
        }
    }
    let (ro, m) = open_anchored_regular_nofollow(store_anchor, staging_path)?;
    if m.dev() != target.dev()
        || m.ino() != target.ino()
        || unsafe { libc::fcntl(ro.as_raw_fd(), libc::F_GETFL) } & libc::O_ACCMODE != libc::O_RDONLY
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "pinned read-only descriptor did not match sealed staging inode",
        ));
    }
    Ok(ro)
}

#[cfg(unix)]
fn seal_exclusively_created_cas_inode_mode(
    store_anchor: Option<&Path>, f: &File, staging_path: &Path, mode: u32, expected_hash: &str, committed: bool,
) -> std::io::Result<ExclusivelyCreatedCasKey> {
    let mut perms = f.metadata()?.permissions();
    perms.set_mode(mode);
    f.set_permissions(perms)?;
    let pinned_ro_fd = open_pinned_readonly_cas_fd(store_anchor, f, staging_path)?;
    let meta = pinned_ro_fd.metadata()?;
    if !meta.is_file() || (meta.permissions().mode() & 0o222) != 0 {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "sealed CAS staging inode remained writable or non-regular"));
    }
    Ok(register_sealed_cas_inode_at(pinned_ro_fd, &meta, expected_hash, Some(staging_path), committed))
}

#[cfg(unix)]
fn seal_exclusively_created_cas_inode(
    store_anchor: Option<&Path>, f: &File, staging_path: &Path, mode: u32, expected_hash: &str,
) -> std::io::Result<ExclusivelyCreatedCasKey> {
    seal_exclusively_created_cas_inode_mode(store_anchor, f, staging_path, mode, expected_hash, true)
}

// Accept only an existing read-only pin obtained from our exclusive creation.
#[cfg(unix)]
fn register_sealed_cas_inode_at(
    pinned_ro_fd: File,
    meta: &fs::Metadata,
    expected_hash: &str,
    anchor: Option<&Path>,
    committed: bool,
) -> ExclusivelyCreatedCasKey {
    let key = (meta.dev(), meta.ino());
    #[cfg(target_os = "linux")]
    let file_handle = linux_file_handle(&pinned_ro_fd);
    let anchor_abs = anchor.map(absolutize_anchor_path);
    let fd_cap = exclusively_created_cas_registry_max_entries();
    let mut evicted_fds: Vec<File> = Vec::new();
    {
        let mut guard = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
        let reg = &mut *guard;
        let (mut anchors, mut was_committed) = (Vec::new(), false);
        if let Some(mut prev) = reg.entries.remove(&key) {
            if let Some(fd) = prev.pinned_ro_fd.take() {
                reg.pinned_fds = reg.pinned_fds.saturating_sub(1);
                evicted_fds.push(fd);
            }
            if (meta.mtime(), meta.mtime_nsec()) == prev.mtime
                && meta.len() == prev.size
                && prev.expected_hash == expected_hash
            {
                anchors = prev.anchors;
                was_committed = prev.committed;
            }
        }
        if let Some(a) = anchor_abs.filter(|a| !anchors.contains(a) && anchors.len() < 4) {
            anchors.push(a);
        }
        while reg.pinned_fds + reg.pending >= fd_cap {
            let Some((old_key, old_seq)) = reg.order.pop_front() else { break };
            let mut drop_unpinned = false;
            if let Some(e) = reg.entries.get_mut(&old_key) {
                if e.order_seq == old_seq {
                    if let Some(fd) = e.pinned_ro_fd.take() {
                        reg.pinned_fds = reg.pinned_fds.saturating_sub(1);
                        evicted_fds.push(fd);
                        #[cfg(target_os = "linux")]
                        { drop_unpinned = e.file_handle.is_none() || e.anchors.is_empty(); }
                        #[cfg(not(target_os = "linux"))]
                        { drop_unpinned = true; }
                    }
                }
            }
            if drop_unpinned { reg.entries.remove(&old_key); }
        }
        let seq = reg.next_seq;
        reg.next_seq = reg.next_seq.wrapping_add(1);
        let pinned_ro_fd = if reg.pinned_fds + reg.pending < fd_cap {
            reg.pinned_fds += 1;
            reg.order.push_back((key, seq));
            if reg.order.len() > reg.pinned_fds.saturating_mul(2).max(64) {
                let entries_ref = &reg.entries;
                reg.order.retain(|(k, s)| *k == key || entries_ref.get(k).is_some_and(|e| e.pinned_ro_fd.is_some() && e.order_seq == *s));
            }
            Some(pinned_ro_fd)
        } else {
            evicted_fds.push(pinned_ro_fd);
            None
        };
        reg.entries.insert(key, ExclusivelyCreatedCasEntry {
            pinned_ro_fd, mtime: (meta.mtime(), meta.mtime_nsec()), size: meta.len(),
            expected_hash: expected_hash.to_string(), order_seq: seq, anchors,
            committed: committed || was_committed,
            #[cfg(target_os = "linux")]
            file_handle,
        });
    }
    drop(evicted_fds);
    key
}

#[cfg(unix)]
fn mark_cas_inode_committed(key: ExclusivelyCreatedCasKey) {
    let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(entry) = reg.entries.get_mut(&key) { entry.committed = true; }
}

#[cfg(unix)]
fn unseal_uncommitted_cas_inode(dev: u64, ino: u64) {
    let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
    let removed = reg.entries.get(&(dev, ino)).is_some_and(|e| !e.committed).then(|| reg.entries.remove(&(dev, ino))).flatten();
    if removed.as_ref().is_some_and(|e| e.pinned_ro_fd.is_some()) { reg.pinned_fds = reg.pinned_fds.saturating_sub(1); }
    drop(reg);
    drop(removed);
}

#[cfg(unix)]
fn update_sealed_cas_anchor(key: ExclusivelyCreatedCasKey, remove: Option<&Path>, dest: &Path) {
    let rem_abs = remove.map(absolutize_anchor_path);
    let dest_abs = absolutize_anchor_path(dest);
    let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
    if let Some(entry) = reg.entries.get_mut(&key) {
        if let Some(ref r) = rem_abs {
            entry.anchors.retain(|p| p != r);
        }
        if !entry.anchors.contains(&dest_abs) && entry.anchors.len() < 4 {
            entry.anchors.push(dest_abs);
        }
    }
}

#[cfg(unix)]
pub(crate) fn unseal_cas_inode(dev: u64, ino: u64) {
    let removed = {
        let mut reg = exclusively_created_cas_registry()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let entry = reg.entries.remove(&(dev, ino));
        if entry.as_ref().is_some_and(|e| e.pinned_ro_fd.is_some()) {
            reg.pinned_fds = reg.pinned_fds.saturating_sub(1);
        }
        entry
    };
    drop(removed);
}

#[cfg(unix)]
pub(crate) fn is_exclusively_created_immutable_cas_inode(
    meta: &fs::Metadata,
    expected_hash: &str,
) -> bool {
    if !meta.is_file()
        || (meta.permissions().mode() & 0o222) != 0
        || expected_hash.is_empty()
        || expected_hash.len() > 128
    {
        return false;
    }
    let key = (meta.dev(), meta.ino());
    let mut stale_fd: Option<File> = None;
    #[cfg(target_os = "linux")]
    let mut unpinned_probe = None;
    let fast = {
        let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
        if let Some(entry) = reg.entries.get(&key) {
            if !entry.committed {
                Some(false)
            } else if let Some(ref pin_fd) = entry.pinned_ro_fd {
                match pin_fd.metadata() {
                    Ok(pin_meta)
                        if pin_meta.is_file()
                            && (pin_meta.permissions().mode() & 0o222) == 0
                            && (pin_meta.dev(), pin_meta.ino()) == key
                            && (pin_meta.mtime(), pin_meta.mtime_nsec()) == entry.mtime
                            && pin_meta.len() == entry.size
                            && (meta.mtime(), meta.mtime_nsec()) == entry.mtime
                            && meta.len() == entry.size =>
                    {
                        Some(entry.expected_hash == expected_hash)
                    }
                    _ => {
                        stale_fd = reg.entries.remove(&key).and_then(|mut e| {
                            reg.pinned_fds = reg.pinned_fds.saturating_sub(1);
                            e.pinned_ro_fd.take()
                        });
                        Some(false)
                    }
                }
            } else {
                #[cfg(target_os = "linux")]
                {
                    unpinned_probe = Some((entry.order_seq, entry.mtime, entry.size, entry.expected_hash == expected_hash, entry.file_handle, entry.anchors.clone()));
                    None
                }
                #[cfg(not(target_os = "linux"))]
                { let _ = reg.entries.remove(&key); Some(false) }
            }
        } else {
            Some(false)
        }
    };
    drop(stale_fd);
    if let Some(matched) = fast {
        return matched;
    }
    #[cfg(target_os = "linux")]
    if let Some((seq, mtime, size, hash_ok, maybe_handle, anchors)) = unpinned_probe {
        let anchor_alive = maybe_handle.is_some_and(|expected_handle| {
            anchors.iter().rev().any(|anchor| {
                open_cas_or_regular_nofollow(anchor).is_ok_and(|(af, am)| {
                    (am.dev(), am.ino()) == key
                        && (am.permissions().mode() & 0o222) == 0
                        && (am.mtime(), am.mtime_nsec()) == mtime
                        && am.len() == size
                        && linux_file_handle(&af) == Some(expected_handle)
                })
            })
        });
        if anchor_alive {
            return (meta.mtime(), meta.mtime_nsec()) == mtime && meta.len() == size && hash_ok;
        }
        let mut reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
        if reg.entries.get(&key).is_some_and(|e| e.order_seq == seq && e.pinned_ro_fd.is_none()) {
            reg.entries.remove(&key);
        }
    }
    false
}
fn reserve_unique_staging_path(store_anchor: Option<&Path>, dir: &Path, stem: &str) -> std::io::Result<PathBuf> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static LINK_SEQ: AtomicU64 = AtomicU64::new(0);
    let dfd = open_anchored_dir_fd(store_anchor, dir, false)?;
    for _ in 0..16u64 {
        let nanos = next_staging_nanos();
        let seq = LINK_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("{stem}.{}.{seq}.{nanos}.tmp", std::process::id());
        let c = c_store_leaf(&name)?;
        if matches!(stat_in_dir_nofollow(&dfd, &c), Err(e) if e.kind() == std::io::ErrorKind::NotFound) {
            return Ok(dir.join(name));
        }
    }
    Err(std::io::Error::new(
        std::io::ErrorKind::AlreadyExists,
        "could not allocate unique link staging path",
    ))
}

#[cfg(test)]
fn clone_or_copy_from_open_file(mut src_file: &File, dst_file: &mut File) -> std::io::Result<bool> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::io::AsRawFd;
        const FICLONE: libc::c_ulong = 0x40049409;
        if unsafe { libc::ioctl(dst_file.as_raw_fd(), FICLONE, src_file.as_raw_fd()) } == 0 {
            return Ok(true);
        }
    }
    use std::io::Seek;
    src_file.seek(std::io::SeekFrom::Start(0))?;
    std::io::copy(&mut src_file, dst_file)?;
    Ok(false)
}

/// Publish `src` at `dest` so the bytes are durable before the name exists: fsync `src` (`O_NOFOLLOW`,
/// regular file) and hardlink via `linkat(..., 0)` when the two share a device, or stage into a
/// private sibling file (reflink or copy from the open `src` descriptor, mode `0o444`, fsynced) and
/// atomically rename into place otherwise.
#[cfg(test)]
pub(crate) fn publish_durable_link(
    src: &Path,
    dest: &Path,
    created: &[PathBuf],
) -> std::io::Result<()> {
    let (src_file, src_meta) = open_regular_nofollow(src)?;
    durability_barrier(&src_file)?;
    if link_regular_nofollow(src, dest).is_ok() {
        if let Ok((_, dst_meta)) = open_regular_nofollow(dest) {
            if dst_meta.dev() == src_meta.dev() && dst_meta.ino() == src_meta.ino() {
                return sync_published_anchored(None, dest, created);
            }
        }
        let _ = fs::remove_file(dest);
    }
    stage_and_rename_durable(dest, "blob", 0o444, created, |dst_file| {
        let _ = clone_or_copy_from_open_file(&src_file, dst_file)?;
        Ok(())
    })
}

/// Publish a CAS blob from `src` to `dest`, binding BLAKE3 digest + byte-length verification to an
/// isolated store-owned inode before atomic publication at `dest`. Only a live inode proven
/// in-process to have been created exclusively by `turbo-lean` via `O_CREAT | O_EXCL` with a
/// private `0o600` initial mode (eliminating external writable opens for the same-UID adversary
/// until sealed `0o444` and pinned by a retained `O_RDONLY` descriptor in
/// `is_exclusively_created_immutable_cas_inode`; privileged `CAP_DAC_OVERRIDE` / same-UID `chmod`
/// or `/proc/<pid>/fd` tampering is outside this unprivileged process threat model) may use the
/// same-device hardlink fast path; externally supplied, unsealed, or prior-process inodes are
/// snapshotted into a fresh `O_CREAT | O_EXCL` staging inode (via verified `FICLONE` or verified
/// byte copy), `chmod 0o444`ed, fsynced, and atomically renamed onto `dest`. Returns the published
/// destination inode.
#[cfg(test)] pub(crate) fn publish_verified_durable_blob(src: &Path, dest: &Path, expected_hash: &str, expected_len: u64, created: &[PathBuf]) -> std::io::Result<i64> {
    publish_verified_durable_blob_anchored(None, None, src, dest, expected_hash, expected_len, created)
}

pub(crate) fn publish_verified_durable_blob_anchored(
    src_anchor: Option<&Path>, dst_anchor: Option<&Path>, src: &Path, dest: &Path, expected_hash: &str, expected_len: u64, created: &[PathBuf],
) -> std::io::Result<i64> {
    #[cfg(test)]
    if let Some(hook) = BEFORE_BLOB_INSTALL_HOOK.with(|h| h.borrow().clone()) {
        hook(src, dest);
    }
    let (src_anchor, dst_anchor) = (src_anchor.or_else(|| cas_blob_store_root(src)), dst_anchor.or_else(|| cas_blob_store_root(dest)));
    let parent = dest.parent().unwrap_or(dest);
    let stem = format!(".{}", dest.file_name().and_then(|s| s.to_str()).unwrap_or("blob"));
    #[cfg(unix)]
    if let Ok(staged_link) = reserve_unique_staging_path(dst_anchor, parent, &stem) {
        if link_anchored_regular_nofollow(src_anchor, dst_anchor, src, &staged_link).is_ok() {
            let link_ok = (|| -> std::io::Result<i64> {
                let (mut f, meta) = open_anchored_regular_nofollow(dst_anchor, &staged_link)?;
                if !is_exclusively_created_immutable_cas_inode(&meta, expected_hash) || meta.len() != expected_len {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "staged hardlink is not an exclusively created immutable CAS inode"));
                }
                let mut buf = Vec::with_capacity(expected_len.min(64 * 1024 * 1024) as usize);
                f.read_to_end(&mut buf)?;
                if buf.len() as u64 != expected_len || blake3::hash(&buf).to_hex().as_str() != expected_hash {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "staged hardlink digest mismatch"));
                }
                durability_barrier(&f)?;
                #[cfg(test)]
                if let Some(hook) = AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK.with(|h| h.borrow().clone()) { hook(src, dest); }
                let ino = meta.ino() as i64;
                drop(f);
                rename_cas_output_anchored(dst_anchor, &staged_link, dest)?;
                update_sealed_cas_anchor((meta.dev(), meta.ino()), None, dest);
                sync_published_anchored(dst_anchor, dest, created)?;
                Ok(ino)
            })();
            let _ = unlink_anchored_nofollow(dst_anchor, &staged_link);
            if let Ok(ino) = link_ok { return Ok(ino); }
        }
    }
    let src_open = open_anchored_regular_nofollow(src_anchor, src).ok();
    let mut raw_fallback: Option<Vec<u8>> = None;
    let bad_src = || std::io::Error::new(std::io::ErrorKind::InvalidData, format!("CAS source {} failed digest verification", src.display()));
    let get_verified_raw = |cache: &mut Option<Vec<u8>>| -> std::io::Result<Vec<u8>> {
        if let Some(b) = cache.take() { return Ok(b); }
        read_cas_blob_verified_anchored(src_anchor, src, expected_hash, Some(expected_len)).ok_or_else(bad_src)
    };
    if src_open.is_none() { raw_fallback = Some(get_verified_raw(&mut raw_fallback)?); }
    stage_and_publish_durable_ext(
        dst_anchor, parent, &stem, 0o444, Some(expected_hash), dest, created,
        |dst_file| {
            #[cfg(target_os = "linux")]
            if let Some((ref src_file, _)) = src_open {
                use std::{io::{Read, Seek}, os::unix::io::AsRawFd};
                const FICLONE: libc::c_ulong = 0x40049409;
                if unsafe { libc::ioctl(dst_file.as_raw_fd(), FICLONE, src_file.as_raw_fd()) } == 0 {
                    if dst_file.seek(std::io::SeekFrom::Start(0)).is_ok() {
                        let mut cloned = Vec::with_capacity(expected_len.min(64 * 1024 * 1024) as usize);
                        if dst_file.read_to_end(&mut cloned).is_ok() && cloned.len() as u64 == expected_len && blake3::hash(&cloned).to_hex().as_str() == expected_hash {
                            return Ok(());
                        }
                    }
                    dst_file.set_len(0)?;
                    dst_file.seek(std::io::SeekFrom::Start(0))?;
                }
            }
            let raw = if let Some((mut src_file, src_meta)) = src_open {
                let mut disk_bytes = Vec::with_capacity(src_meta.len().min(64 * 1024 * 1024) as usize);
                src_file.read_to_end(&mut disk_bytes)?;
                if disk_bytes.len() as u64 == expected_len && blake3::hash(&disk_bytes).to_hex().as_str() == expected_hash {
                    disk_bytes
                } else if disk_bytes.len() >= 12 && &disk_bytes[..4] == b"TLZ1" && u64::from_le_bytes(disk_bytes[4..12].try_into().unwrap()) == expected_len {
                    decompress_tlz1(&disk_bytes).filter(|r| r.len() as u64 == expected_len && blake3::hash(r).to_hex().as_str() == expected_hash).ok_or_else(bad_src)?
                } else {
                    return Err(bad_src());
                }
            } else {
                get_verified_raw(&mut raw_fallback)?
            };
            dst_file.write_all(&raw)
        },
        |f, staging, dst| {
            #[cfg(test)]
            if let Some(hook) = AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK.with(|h| h.borrow().clone()) { hook(src, dst); }
            let ino = f.metadata()?.ino() as i64;
            rename_cas_output_anchored(dst_anchor, staging, dst)?;
            Ok(ino)
        },
    )
}

/// Write `bytes` to `dest` through a unique staging file next to it: the file is fsynced before
/// the name exists, and `created` (directories this call created) plus the destination directory
/// are fsynced after.
pub(crate) fn write_bytes_durable(
    dest: &Path,
    bytes: &[u8],
    created: &[PathBuf],
) -> std::io::Result<()> {
    stage_and_rename_durable(dest, "file", 0o644, created, |f| f.write_all(bytes))
}

fn sync_published_anchored(store_anchor: Option<&Path>, dest: &Path, created: &[PathBuf]) -> std::io::Result<()> {
    if let Some(parent) = dest.parent() {
        let f = open_anchored_dir_fd(store_anchor, parent, false)?;
        durability_barrier(&f)?;
    }
    for dir in created {
        let f = open_anchored_dir_fd(store_anchor, dir, false)?;
        durability_barrier(&f)?;
    }
    Ok(())
}

/// Ensure `dir` exists under `stop_at`, creating missing components top-down and returning the
/// ancestor directories from `dir.parent()` up to `stop_at` (deepest first) so every successful
/// publication syncs its ancestor chain even when a concurrent peer created `dir` first without
/// yet syncing its parent.
pub(crate) fn ensure_dir_tracking(dir: &Path, stop_at: &Path) -> Result<Vec<PathBuf>> {
    let norm_dir = normalize_lexical_path(dir);
    let norm_stop = normalize_lexical_path(stop_at);
    if let Ok(rel) = rel_inside_store(stop_at, dir) {
        if !rel.as_os_str().is_empty() && rel != Path::new(".") {
            let _ = open_store_dir_fd(stop_at, dir, true)?;
        }
    } else if norm_dir != norm_stop {
        fs::create_dir_all(dir)?;
    }
    #[cfg(unix)]
    let stop_ino = {
        use std::os::unix::fs::MetadataExt;
        fs::metadata(stop_at).ok().map(|m| (m.dev(), m.ino()))
    };
    let is_stop = |p: &Path| -> bool {
        if p == stop_at || normalize_lexical_path(p) == norm_stop {
            return true;
        }
        #[cfg(unix)]
        if let Some(target_key) = stop_ino {
            use std::os::unix::fs::MetadataExt;
            if fs::metadata(p).is_ok_and(|m| (m.dev(), m.ino()) == target_key) {
                return true;
            }
        }
        false
    };
    if is_stop(dir) || (!norm_stop.as_os_str().is_empty() && !norm_dir.starts_with(&norm_stop)) {
        return Ok(Vec::new());
    }

    let mut sync_parents = Vec::new();
    let mut anc = dir.parent();
    while let Some(p) = anc {
        if p.as_os_str().is_empty() {
            break;
        }
        sync_parents.push(p.to_path_buf());
        if is_stop(p) {
            break;
        }
        anc = p.parent();
    }
    Ok(sync_parents)
}

/// On-disk state of a CAS blob file relative to its expected raw size.
pub(crate) enum BlobDisk {
    Missing,
    Intact,
    /// Present but not the expected size (a partial write left by an older writer or a crash).
    Torn,
}

/// Read a CAS blob (raw or `TLZ1`-compressed) from a regular non-symlink file and verify its
/// uncompressed length (when supplied) and BLAKE3 digest against `expected_hash`.
pub(crate) fn read_cas_blob_verified(path: &Path, expected_hash: &str, expected_len: Option<u64>) -> Option<Vec<u8>> {
    read_cas_blob_verified_anchored(None, path, expected_hash, expected_len)
}

pub(crate) fn read_cas_blob_verified_anchored(store_anchor: Option<&Path>, path: &Path, expected_hash: &str, expected_len: Option<u64>) -> Option<Vec<u8>> {
    let (mut f, meta) = open_anchored_regular_nofollow(store_anchor.or_else(|| cas_blob_store_root(path)), path).ok()?;
    let mut disk_bytes = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    f.read_to_end(&mut disk_bytes).ok()?;
    if let Some(exp) = expected_len {
        if disk_bytes.len() as u64 == exp
            && blake3::hash(&disk_bytes).to_hex().as_str() == expected_hash
        {
            return Some(disk_bytes);
        }
    } else if blake3::hash(&disk_bytes).to_hex().as_str() == expected_hash {
        return Some(disk_bytes);
    }
    if disk_bytes.len() >= 12 && &disk_bytes[..4] == b"TLZ1" {
        let hdr_len = u64::from_le_bytes(disk_bytes[4..12].try_into().ok()?);
        if expected_len.is_some_and(|exp| hdr_len != exp) {
            return None;
        }
        let raw = decompress_tlz1(&disk_bytes)?;
        if raw.len() as u64 == hdr_len && blake3::hash(&raw).to_hex().as_str() == expected_hash {
            return Some(raw);
        }
    }
    None
}

/// Classify the CAS file at `path` (`O_NOFOLLOW`, regular file only) by verifying both its
/// uncompressed length (`expected_len`) and its BLAKE3 digest (`expected_hash`), transparently
/// decompressing cold `TLZ1` blobs.
pub(crate) fn probe_blob_digest(path: &Path, expected_hash: &str, expected_len: u64) -> BlobDisk {
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active();
    let read_started_ns = crate::zygote::wall_clock_ns();
    let (mut f, meta) = match open_cas_or_regular_nofollow(path) {
        Ok(pair) => pair,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return BlobDisk::Missing,
        Err(_) => return BlobDisk::Torn,
    };
    #[cfg(unix)]
    if (meta.permissions().mode() & 0o222) != 0 {
        return BlobDisk::Torn;
    }
    if meta.len() == expected_len {
        let cur_sig = crate::zygote::OleanFileStatSig::from_meta(&meta);
        if let Some(hit) = crate::module_builder::lookup_cached_artifact_file_hash(
            path, cur_sig, false, allow_shm,
        ) {
            if blake3::Hash::from(hit.blake3).to_hex().as_str() == expected_hash {
                return BlobDisk::Intact;
            }
        }
    }
    let fd_pre = crate::zygote::OleanFileStatSig::from_meta(&meta);
    let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
    if f.read_to_end(&mut buf).is_err() {
        return BlobDisk::Torn;
    }
    if buf.len() as u64 == expected_len {
        let digest = blake3::hash(&buf);
        if digest.to_hex().as_str() == expected_hash {
            if let Ok(post_meta) = f.metadata() {
                let fd_post = crate::zygote::OleanFileStatSig::from_meta(&post_meta);
                if fd_pre == fd_post {
                    if let Some(canon_bytes) = crate::module_builder::canon_artifact_path_bytes(path)
                    {
                        crate::module_builder::store_cached_artifact_file_hash(
                            path,
                            crate::module_builder::CachedArtifactFileHash {
                                canon_path_bytes: canon_bytes,
                                stat: fd_post,
                                blake3: *digest.as_bytes(),
                                lake_hash: 0,
                                olean_magic_ok: buf.len() >= 32 && buf.starts_with(b"olean"),
                                olean_imports: None,
                                sample_key: Some(
                                    crate::module_builder::compute_single_file_sample_key_bytes(
                                        &buf,
                                    ),
                                ),
                                epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                            },
                            read_started_ns,
                            allow_shm,
                        );
                    }
                }
            }
            return BlobDisk::Intact;
        }
    }
    if buf.len() >= 12 && &buf[..4] == b"TLZ1" {
        let hdr_len = u64::from_le_bytes(buf[4..12].try_into().unwrap());
        if hdr_len == expected_len
            && decompress_tlz1(&buf)
                .is_some_and(|raw| blake3::hash(&raw).to_hex().as_str() == expected_hash)
        {
            return BlobDisk::Intact;
        }
    }
    BlobDisk::Torn
}

fn verify_blob_payload_matches_hash(hash: &str, bytes: &[u8]) -> Result<u64> {
    if blake3::hash(bytes).to_hex().as_str() == hash {
        return Ok(bytes.len() as u64);
    }
    if bytes.len() >= 12 && &bytes[..4] == b"TLZ1" {
        let raw_len = u64::from_le_bytes(bytes[4..12].try_into().unwrap());
        if let Some(raw) = decompress_tlz1(bytes) {
            if raw.len() as u64 == raw_len && blake3::hash(&raw).to_hex().as_str() == hash {
                return Ok(raw_len);
            }
        }
    }
    anyhow::bail!(
        "Refusing to publish CAS blob {}: payload digest does not match supplied hash",
        hash
    )
}

pub(crate) fn write_blob_bytes_checked(
    store_root: &Path,
    dest: &Path,
    hash: &str,
    bytes: &[u8],
    replace: bool,
) -> Result<i64> {
    let expected_raw_len = verify_blob_payload_matches_hash(hash, bytes)?;
    let staging_dir = store_root.join("staging");
    let staging_dirs = ensure_dir_tracking(&staging_dir, store_root)?;
    let mut created_dirs = match dest.parent() {
        Some(parent) => ensure_dir_tracking(parent, store_root)?,
        None => Vec::new(),
    };
    created_dirs.extend(staging_dirs);
    let ino = stage_and_publish_durable_ext(
        Some(store_root),
        &staging_dir,
        hash,
        0o444,
        Some(hash),
        dest,
        &created_dirs,
        |f| f.write_all(bytes),
        |f, staging_path, dst| {
            let staged_ino = f.metadata()?.ino() as i64;
            if replace {
                rename_cas_output_anchored(Some(store_root), staging_path, dst)?;
                return Ok(staged_ino);
            }
            match link_anchored_regular_nofollow(Some(store_root), Some(store_root), staging_path, dst) {
                Ok(()) => Ok(staged_ino),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    // Lost a race (or a pre-fix writer left a partial/corrupt/unstamped file): keep
                    // only a store-owned immutable `0o444` digest-verified blob (and still sync its
                    // bytes before `sync_published` syncs its directory chain), otherwise replace it
                    // with our freshly staged private inode.
                    if let Ok((mut peer_f, m)) = open_store_regular_nofollow(store_root, dst) {
                        let peer_owned = {
                            #[cfg(unix)]
                            {
                                is_exclusively_created_immutable_cas_inode(&m, hash)
                            }
                            #[cfg(not(unix))]
                            {
                                true
                            }
                        };
                        if peer_owned {
                            let mut peer_buf =
                                Vec::with_capacity(m.len().min(64 * 1024 * 1024) as usize);
                            if peer_f.read_to_end(&mut peer_buf).is_ok()
                                && verify_blob_payload_matches_hash(hash, &peer_buf)
                                    .is_ok_and(|l| l == expected_raw_len)
                            {
                                durability_barrier(&peer_f)?;
                                return Ok(m.ino() as i64);
                            }
                        }
                    }
                    rename_cas_output_anchored(Some(store_root), staging_path, dst)?;
                    Ok(staged_ino)
                }
                Err(e) => Err(e),
            }
        },
    )?;
    Ok(ino)
}

/// Atomically publish raw `bytes` (whose BLAKE3 digest MUST equal `hash`) as the CAS blob `dest`
/// through a unique staging file under `<store_root>/staging`, so neither a partially written nor
/// a hash-mismatched final blob is ever observable. A missing `dest` is created with `link` (never
/// clobbering a concurrent digest-verified writer); `replace` swaps a torn/corrupt file out with
/// `rename`. Returns the inode of the published file.
pub(crate) fn write_blob_atomic(
    store_root: &Path,
    dest: &Path,
    hash: &str,
    bytes: &[u8],
    replace: bool,
) -> Result<i64> {
    if blake3::hash(bytes).to_hex().as_str() != hash {
        anyhow::bail!(
            "Refusing to publish CAS blob {}: raw payload digest does not match supplied hash",
            hash
        );
    }
    write_blob_bytes_checked(store_root, dest, hash, bytes, replace)
}

/// Ensure `dest` holds a complete, digest-verified, crash-durable copy of raw `bytes` (whose
/// BLAKE3 digest MUST equal `hash`): write it when missing, rewrite it when torn/corrupt, and sync
/// its containing directory + ancestor chain up to `store_root` when an existing verified copy is
/// reused.
pub(crate) fn ensure_blob_file(
    store_root: &Path,
    dest: &Path,
    hash: &str,
    bytes: &[u8],
    known_missing: bool,
) -> Result<(i64, i64)> {
    if blake3::hash(bytes).to_hex().as_str() != hash {
        anyhow::bail!(
            "Refusing to publish CAS blob {}: raw payload digest does not match supplied hash",
            hash
        );
    }
    let len = bytes.len() as u64;
    if !known_missing {
        if let Ok((mut f, meta)) = open_store_regular_nofollow(store_root, dest) {
            let owned_immutable = {
                #[cfg(unix)]
                {
                    is_exclusively_created_immutable_cas_inode(&meta, hash)
                }
                #[cfg(not(unix))]
                {
                    true
                }
            };
            let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
            let verified = owned_immutable
                && f.read_to_end(&mut buf).is_ok()
                && ((buf.len() as u64 == len && blake3::hash(&buf).to_hex().as_str() == hash)
                    || (buf.len() >= 12
                        && &buf[..4] == b"TLZ1"
                        && u64::from_le_bytes(buf[4..12].try_into().unwrap()) == len
                        && decompress_tlz1(&buf)
                            .is_some_and(|raw| blake3::hash(&raw).to_hex().as_str() == hash)));
            if verified {
                durability_barrier(&f)?;
                if let Some(parent) = dest.parent() {
                    let ancestors = ensure_dir_tracking(parent, store_root)?;
                    sync_store_dir(store_root, parent)?;
                    for dir in ancestors {
                        sync_store_dir(store_root, &dir)?;
                    }
                }
                return Ok((meta.ino() as i64, len as i64));
            }
            return Ok((
                write_blob_atomic(store_root, dest, hash, bytes, true)?,
                len as i64,
            ));
        }
    }
    let state = if known_missing {
        BlobDisk::Missing
    } else {
        match stat_store_nofollow(store_root, dest) {
            Ok((mode, _, _)) if (mode & libc::S_IFMT) == libc::S_IFREG => BlobDisk::Torn,
            Ok(_) => anyhow::bail!("Refusing non-regular CAS destination {}", dest.display()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => BlobDisk::Missing,
            Err(e) => return Err(e.into()),
        }
    };
    match state {
        BlobDisk::Intact => unreachable!(),
        BlobDisk::Missing => Ok((
            write_blob_atomic(store_root, dest, hash, bytes, false)?,
            len as i64,
        )),
        BlobDisk::Torn => Ok((
            write_blob_atomic(store_root, dest, hash, bytes, true)?,
            len as i64,
        )),
    }
}

pub fn prestage_theorem_shard_blobs_at(
    store_root: &Path,
    items: &[(String, String, Vec<u8>, i64)],
) -> Result<()> {
    if items.is_empty() {
        return Ok(());
    }
    let _pub_guard = acquire_cas_publication_guard(store_root)?;
    let mut seen_blobs = std::collections::HashSet::with_capacity(items.len());
    let mut seen_prefix = [false; 256];
    let mut created_parents = std::collections::HashSet::new();

    for (_action_key, _decl_name, receipt_bytes, _dur_ms) in items {
        let hash = blake3::hash(receipt_bytes).to_hex().to_string();
        if !seen_blobs.insert(hash.clone()) {
            continue;
        }
        let prefix = if hash.len() >= 2 { &hash[..2] } else { "00" };
        let dest = store_root.join("blobs").join(prefix).join(&hash);
        let p_idx = u8::from_str_radix(prefix, 16).unwrap_or(0) as usize;
        if !seen_prefix[p_idx] {
            seen_prefix[p_idx] = true;
            if let Some(parent) = dest.parent() {
                created_parents.extend(ensure_dir_tracking(parent, store_root)?);
            }
        }
        if let Err(e) = ensure_blob_file(store_root, &dest, &hash, receipt_bytes, false) {
            let mut dirs: Vec<PathBuf> = created_parents.into_iter().collect();
            dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
            for dir in dirs {
                let _ = sync_store_dir(store_root, &dir);
            }
            return Err(e);
        }
    }
    let mut dirs: Vec<PathBuf> = created_parents.into_iter().collect();
    dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
    for dir in dirs {
        sync_store_dir(store_root, &dir)?;
    }
    Ok(())
}

fn normalize_curdir_rel_path(rel: &str) -> String {
    if rel.starts_with("thm:") || rel.contains(['\\', '\0']) { return rel.to_string(); }
    let mut segs = Vec::new();
    for c in Path::new(rel).components() {
        match c { std::path::Component::Normal(s) => segs.push(s.to_string_lossy()), std::path::Component::CurDir => {} _ => return rel.to_string() }
    }
    if segs.is_empty() { rel.to_string() } else { segs.join("/") }
}

pub(crate) fn is_non_package_lake_build_path(p: &Path) -> bool {
    let comps = p.components().fold(Vec::new(), |mut v, c| {
        match c {
            std::path::Component::Normal(os) => v.push(os),
            std::path::Component::ParentDir if v.last().is_some_and(|&x| x != "..") => { v.pop(); }
            std::path::Component::ParentDir => v.push(std::ffi::OsStr::new("..")),
            _ => {}
        }
        v
    });
    (0..comps.len().saturating_sub(1)).any(|i| comps[i] == ".lake" && comps[i + 1] == "build" && !(i >= 2 && comps[..i].windows(2).any(|w| w[0] == ".lake" && w[1] == "packages")))
}

fn is_under_root_lake_packages(rel_p: &Path) -> bool {
    let Ok(comps) = rel_p.components().filter(|c| !matches!(c, std::path::Component::CurDir))
        .map(|c| match c { std::path::Component::Normal(os) => Ok(os), _ => Err(()) }).collect::<std::result::Result<Vec<_>, _>>() else { return false };
    comps.len() >= 3 && comps[0] == ".lake" && comps[1] == "packages"
}

pub(crate) fn is_detached_worktree_rel_path(rel_p: &Path, is_exe_bin: bool) -> bool {
    is_mutable_sidecar_dest(rel_p, is_exe_bin) || !is_under_root_lake_packages(rel_p)
}

pub(crate) fn is_lake_build_bin_executable_path(p: &Path) -> bool {
    let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if fname.is_empty()
        || fname.starts_with('.')
        || fname.ends_with(".hash")
        || fname.ends_with(".trace")
        || fname.ends_with(".rsp")
    {
        return false;
    }
    let mut comps: Vec<&str> = Vec::new();
    for c in p.components() {
        if let std::path::Component::Normal(os) = c {
            if let Some(s) = os.to_str() {
                comps.push(s);
            }
        }
    }
    for i in 0..comps.len().saturating_sub(2) {
        if comps[i] == ".lake" && comps[i + 1] == "build" && comps[i + 2] == "bin" {
            return true;
        }
    }
    false
}

/// Install a CAS blob `src` at `dst`, binding BLAKE3 digest (`expected_hash`) and byte length
/// (`expected_len`) verification to the exact private staged inode/descriptor before atomic rename.
#[cfg(test)] pub(crate) fn install_verified_blob_to_path(src: &Path, dst: &Path, expected_hash: &str, expected_len: u64) -> Result<&'static str> {
    install_blob_to_path_checked(None, src, dst, Some(expected_hash), Some(expected_len), false)
}

pub(crate) fn install_verified_store_blob_to_path(store_root: &Path, src: &Path, dst: &Path, expected_hash: &str, expected_len: u64) -> Result<&'static str> {
    install_blob_to_path_checked(Some(store_root), src, dst, Some(expected_hash), Some(expected_len), false)
}

#[cfg(test)]
pub(crate) fn try_reflink_or_hardlink(
    src: &Path,
    dst: &Path,
    expected_len: Option<u64>,
) -> Result<&'static str> {
    install_blob_to_path_checked(None, src, dst, None, expected_len, false)
}

fn is_lake_native_object(path: &Path) -> bool {
    path.file_name().and_then(|s| s.to_str()).is_some_and(|name| {
        let b = name.strip_suffix(".hash").or_else(|| name.strip_suffix(".trace")).unwrap_or(name);
        [".c.o.export", ".c.o.noexport", ".c.o", ".o", ".a", ".lib", ".so", ".dylib", ".dll", ".bc", ".ltar"].iter().any(|s| b.ends_with(s))
    })
}

fn is_mutable_sidecar_dest(dst: &Path, is_exe_bin: bool) -> bool {
    let fname = dst.file_name().and_then(|s| s.to_str()).unwrap_or("");
    is_exe_bin
        || fname == ".turbo_verified_sources.json"
        || fname.ends_with(".trace")
        || fname.ends_with(".hash")
        || fname.ends_with(".c")
        || fname.ends_with(".rsp")
        || fname.ends_with(".setup.json")
        || is_lake_native_object(dst)
        || is_non_package_lake_build_path(dst)
}

fn install_blob_to_path_checked(
    src_anchor: Option<&Path>,
    src: &Path,
    dst: &Path,
    expected_hash: Option<&str>,
    expected_len: Option<u64>,
    force_executable: bool,
) -> Result<&'static str> {
    let (parent_fd, leaf_c) = artifact_parent(dst)?;
    install_blob_in_dir_checked(src_anchor, src, &parent_fd, &leaf_c, dst, expected_hash, expected_len, force_executable, false, None)
}

#[allow(clippy::too_many_arguments)]
fn install_blob_in_dir_checked(
    src_anchor: Option<&Path>,
    src: &Path,
    parent_fd: &File,
    leaf_c: &std::ffi::CStr,
    dst: &Path,
    expected_hash: Option<&str>,
    expected_len: Option<u64>,
    force_executable: bool,
    force_detached: bool,
    requested: Option<crate::materialize_plan::MaterializeMode>,
) -> Result<&'static str> {
    use crate::materialize_plan::MaterializeMode;
    #[cfg(test)]
    if let Some(hook) = BEFORE_BLOB_INSTALL_HOOK.with(|h| h.borrow().clone()) {
        hook(src, dst);
    }
    let is_exe_bin = force_executable || is_lake_build_bin_executable_path(dst);
    let detached = force_detached || is_mutable_sidecar_dest(dst, is_exe_bin);
    anyhow::ensure!(requested != Some(MaterializeMode::SkipExistingVerified), "skip requires revalidation");
    let parent = parent_fd.as_raw_fd();
    let nanos = next_staging_nanos();
    let mut attempt = 0u32;
    let (name, dir) = loop {
        let name = format!(".tl_tmp.{}.{nanos}.{attempt}", std::process::id());
        let dir = std::ffi::CString::new(name.as_str())?;
        if unsafe { libc::mkdirat(parent, dir.as_ptr(), 0o700) } == 0 { break (name, dir); }
        let err = std::io::Error::last_os_error();
        if err.kind() != std::io::ErrorKind::AlreadyExists || attempt >= 63 {
            return Err(err.into());
        }
        attempt += 1;
    };
    let install = || -> Result<&'static str> {
        let (stage, link) = open_rel_parent_dir_nofollow(parent_fd, &format!("{name}/link"), false)?;
        let meta = stage.metadata()?;
        anyhow::ensure!(meta.uid() == unsafe { libc::geteuid() } && meta.mode() & 0o777 == 0o700, "unsafe staging directory");
        let stage_fd = stage.as_raw_fd();
        let publish = |file: &File, tmp: &std::ffi::CStr, digest: &str| -> Result<()> {
            #[cfg(test)]
            if let Some(hook) = AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK.with(|h| h.borrow().clone()) {
                hook(src, dst);
            }
            let verified = file.metadata()?;
            let (mut staged, actual) = open_regular_at_nofollow(stage_fd, tmp)?;
            anyhow::ensure!((actual.dev(), actual.ino()) == (verified.dev(), verified.ino()),
                "artifact replaced during publication");
            verify_fd_digest(&mut staged, Some(digest), expected_len)?;
            let (_, final_meta) = open_regular_at_nofollow(stage_fd, tmp)?;
            anyhow::ensure!((final_meta.dev(), final_meta.ino()) == (verified.dev(), verified.ino()),
                "artifact replaced while verifying staged bytes");
            if tmp == link.as_c_str() {
                anyhow::ensure!(final_meta.mode() & 0o777 == 0o444, "unsafe hardlink permissions");
            }
            if unsafe { libc::renameat(stage_fd, tmp.as_ptr(), parent, leaf_c.as_ptr()) } != 0 {
                return Err(std::io::Error::last_os_error().into());
            }
            // A concurrent installer may already own the destination.
            Ok(())
        };
        let verify_bytes = |bytes: &[u8]| -> Result<()> {
            if expected_len.is_some_and(|n| bytes.len() as u64 != n) {
                anyhow::bail!("CAS blob changed while linking into {}", dst.display());
            }
            if expected_hash.is_some_and(|h| blake3::hash(bytes).to_hex().as_str() != h) {
                anyhow::bail!("CAS blob digest mismatch while installing into {}", dst.display());
            }
            Ok(())
        };
        let try_ficlone = |dst_file: &mut File, src_file: &File, expected_cap: usize| -> std::io::Result<bool> {
            #[cfg(target_os = "linux")]
            {
                use std::io::Seek;
                const FICLONE: libc::c_ulong = 0x40049409;
                if unsafe { libc::ioctl(dst_file.as_raw_fd(), FICLONE, src_file.as_raw_fd()) } == 0 {
                    if dst_file.seek(std::io::SeekFrom::Start(0)).is_ok() {
                        let mut cloned_buf = Vec::with_capacity(expected_cap);
                        if dst_file.read_to_end(&mut cloned_buf).is_ok() && verify_bytes(&cloned_buf).is_ok() {
                            return Ok(true);
                        }
                    }
                    dst_file.set_len(0)?;
                    dst_file.seek(std::io::SeekFrom::Start(0))?;
                }
            }
            let _ = (dst_file, src_file, expected_cap);
            Ok(false)
        };

        let eff_anchor = src_anchor.or_else(|| cas_blob_store_root(src));
        if requested != Some(MaterializeMode::Copy)
            && !detached
            && link_anchored_regular_nofollow_at(eff_anchor, src, stage_fd, &link).is_ok()
        {
            let attempt = || -> Result<bool> {
                let (mut file, meta) = open_regular_at_nofollow(stage_fd, &link)?;
                let digest = verify_fd_digest(&mut file, expected_hash, expected_len)
                    .with_context(|| format!("CAS blob digest mismatch while installing into {}", dst.display()))?;
                if !is_exclusively_created_immutable_cas_inode(&meta, &digest) { return Ok(false); }
                publish(&file, &link, &digest)?;
                #[cfg(unix)]
                update_sealed_cas_anchor((meta.dev(), meta.ino()), None, dst);
                Ok(true)
            };
            let linked = attempt();
            ignore_missing(unlinkat_in_dir(&stage, &link))?;
            if linked? { return Ok("hardlink"); }
        }

        anyhow::ensure!(requested != Some(MaterializeMode::Hardlink), "verified hardlink unavailable");

        // Read and verify the regular source descriptor once; never re-open `src` by pathname afterward.
        let (src_bytes, src_file, effective_hash) = {
            let (mut f, meta) = open_anchored_regular_nofollow(eff_anchor, src)
                .with_context(|| format!("CAS source {} is not a regular file", src.display()))?;
            let mut b = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
            f.read_to_end(&mut b)?;
            verify_bytes(&b)?;
            let h = expected_hash.map(str::to_string).unwrap_or_else(|| blake3::hash(&b).to_hex().to_string());
            (b, f, h)
        };

        if requested.is_none() && !detached {
            if let Ok((mut file, meta)) = open_regular_at_nofollow(parent, leaf_c) {
                if is_exclusively_created_immutable_cas_inode(&meta, &effective_hash)
                    && verify_fd_digest(&mut file, Some(&effective_hash), Some(src_bytes.len() as u64)).is_ok()
                { return Ok("hardlink"); }
            }
        }
        let perm = if is_exe_bin { 0o755 } else if detached { 0o644 } else { 0o600 };
        let (mut dst_file, tmp_name) = open_unique_staging_file_at(stage_fd, "copy", perm)?;
        let mut sealed_key: Option<ExclusivelyCreatedCasKey> = None;
        let install_res = (|| -> Result<&'static str> {
            let mode = if try_ficlone(&mut dst_file, &src_file, src_bytes.len())? {
                "reflink"
            } else {
                dst_file.write_all(&src_bytes)?;
                "copy"
            };
            if !detached {
                let hint = dst.with_file_name(&name).join(tmp_name.to_string_lossy().as_ref());
                sealed_key = Some(seal_exclusively_created_cas_inode(None, &dst_file, &hint, 0o444, &effective_hash)?);
            }
            publish(&dst_file, &tmp_name, &effective_hash)?;
            #[cfg(unix)]
            if let Some(sk) = sealed_key {
                let hint = dst.with_file_name(&name).join(tmp_name.to_string_lossy().as_ref());
                if open_regular_at_nofollow(parent, leaf_c).is_ok_and(|(_, dm)| (dm.dev(), dm.ino()) == sk) {
                    update_sealed_cas_anchor(sk, Some(&hint), dst);
                }
            }
            Ok(mode)
        })();
        ignore_missing(unlinkat_in_dir(&stage, &tmp_name))?;
        if let (Err(_), Some((dev, ino))) = (&install_res, sealed_key) { unseal_cas_inode(dev, ino); }
        install_res
    };
    let result = install();
    unsafe { libc::unlinkat(parent, dir.as_ptr(), libc::AT_REMOVEDIR); }
    result
}

/// Environment variable supplying colon-separated external read-only uncompressed CAS roots.
pub const RO_CAS_DIR_ENV: &str = "TURBO_LEAN_RO_CAS_DIR";
/// Minimum `.olean` size (`2 MiB`) eligible for best-effort `MADV_COLLAPSE` / `MADV_HUGEPAGE`.
pub const OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES: usize = 2 * 1024 * 1024;
/// Linux `MADV_COLLAPSE` advice constant (`include/uapi/asm-generic/mman-common.h`).
pub const LINUX_MADV_COLLAPSE: libc::c_int = 25;

/// Parse `TURBO_LEAN_RO_CAS_DIR` (colon-separated read-only external CAS directories).
pub fn parse_ro_cas_dirs_from(raw: Option<&std::ffi::OsStr>) -> Vec<PathBuf> {
    let Some(raw) = raw else { return Vec::new() };
    std::env::split_paths(raw)
        .filter(|p| !p.as_os_str().is_empty())
        .collect()
}

pub fn parse_ro_cas_dirs() -> Vec<PathBuf> {
    parse_ro_cas_dirs_from(std::env::var_os(RO_CAS_DIR_ENV).as_deref())
}

/// Open and BLAKE3-verify a raw uncompressed CAS blob from external read-only `roots`
/// (`<dir>/<h[0..2]>/<h>` first, then `<dir>/<h>`), opening every directory and file strictly with
/// `O_RDONLY | O_NOFOLLOW`. Any symlink or digest mismatch fails closed immediately.
pub fn try_open_verified_ro_cas_blob_in(
    roots: &[PathBuf],
    hash: &str,
    expected_size: Option<u64>,
) -> Result<Option<(File, Vec<u8>)>> {
    anyhow::ensure!(canonical_digest(hash), "Invalid CAS blob digest `{hash}`");
    validate_cas_digest_gate(hash)?;
    if roots.is_empty() {
        return Ok(None);
    }
    let leaf = c_store_leaf(hash)?;
    let shard = std::ffi::OsStr::new(&hash[..2]);
    for root in roots {
        let dir_fd = match open_dir_fd(root, true) {
            Ok(fd) => fd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlinked or non-directory TURBO_LEAN_RO_CAS_DIR root `{}` (O_NOFOLLOW): {e}",
                    root.display()
                );
            }
        };
        let verify_opened = |mut f: File, meta: fs::Metadata, loc: &Path| -> Result<(File, Vec<u8>)> {
            if let Some(exp) = expected_size {
                anyhow::ensure!(
                    meta.len() == exp,
                    "Size mismatch in TURBO_LEAN_RO_CAS_DIR blob `{}`: got {} bytes, expected {exp}",
                    loc.display(),
                    meta.len()
                );
            }
            let mut buf = Vec::with_capacity(meta.len().min(64 * 1024 * 1024) as usize);
            f.read_to_end(&mut buf)?;
            if let Some(exp) = expected_size {
                anyhow::ensure!(
                    buf.len() as u64 == exp,
                    "Size changed while reading TURBO_LEAN_RO_CAS_DIR blob `{}`",
                    loc.display()
                );
            }
            let actual = blake3::hash(&buf).to_hex().to_string();
            anyhow::ensure!(
                actual == hash,
                "BLAKE3 integrity mismatch in TURBO_LEAN_RO_CAS_DIR blob `{}`: expected {hash}, got {actual}",
                loc.display()
            );
            Ok((f, buf))
        };
        match child_directory(&dir_fd, shard, false) {
            Ok(shard_fd) => match open_regular_at_nofollow(shard_fd.as_raw_fd(), &leaf) {
                Ok((f, meta)) => {
                    return verify_opened(f, meta, &root.join(&hash[..2]).join(hash)).map(Some);
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    anyhow::bail!(
                        "Refusing symlink or non-regular blob in TURBO_LEAN_RO_CAS_DIR `{}` (O_NOFOLLOW): {e}",
                        root.join(&hash[..2]).join(hash).display()
                    );
                }
            },
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlinked or invalid shard directory in TURBO_LEAN_RO_CAS_DIR `{}` (O_NOFOLLOW): {e}",
                    root.join(&hash[..2]).display()
                );
            }
        }
        match open_regular_at_nofollow(dir_fd.as_raw_fd(), &leaf) {
            Ok((f, meta)) => return verify_opened(f, meta, &root.join(hash)).map(Some),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => {
                anyhow::bail!(
                    "Refusing symlink or non-regular blob in TURBO_LEAN_RO_CAS_DIR `{}` (O_NOFOLLOW): {e}",
                    root.join(hash).display()
                );
            }
        }
    }
    Ok(None)
}

pub fn try_open_verified_ro_cas_blob(
    hash: &str,
    expected_size: Option<u64>,
) -> Result<Option<(File, Vec<u8>)>> {
    try_open_verified_ro_cas_blob_in(&parse_ro_cas_dirs(), hash, expected_size)
}

/// Materialize a verified blob from `roots` (`TURBO_LEAN_RO_CAS_DIR`) into `dest` as a fresh
/// regular file (using `FICLONE` reflink when supported by the filesystem, else direct verified
/// page-cache bytes — never placing symlinks into staging or `~/.cache/turbo-lean`).
pub fn try_materialize_ro_cas_blob_to_path_in(
    roots: &[PathBuf],
    hash: &str,
    expected_size: Option<u64>,
    dest: &Path,
) -> Result<bool> {
    let Some((src_file, bytes)) = try_open_verified_ro_cas_blob_in(roots, hash, expected_size)?
    else {
        return Ok(false);
    };
    let parent = dest.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let leaf_os = dest
        .file_name()
        .with_context(|| format!("Destination `{}` has no filename", dest.display()))?;
    let leaf_c = std::ffi::CString::new(leaf_os.as_encoded_bytes()).context("NUL in dest leaf")?;
    let dir_fd = open_dir_fd(parent, true).with_context(|| {
        format!("Refusing symlinked or missing destination parent `{}`", parent.display())
    })?;
    let (mut dst_file, tmp_name) = open_unique_staging_file_at(dir_fd.as_raw_fd(), ".rocas", 0o600)?;
    let res = (|| -> Result<()> {
        let mut cloned = false;
        #[cfg(target_os = "linux")]
        {
            use std::io::Seek;
            const FICLONE: libc::c_ulong = 0x40049409;
            if unsafe { libc::ioctl(dst_file.as_raw_fd(), FICLONE, src_file.as_raw_fd()) } == 0 {
                if dst_file.seek(std::io::SeekFrom::Start(0)).is_ok()
                    && verify_fd_digest(&mut dst_file, Some(hash), Some(bytes.len() as u64)).is_ok()
                {
                    cloned = true;
                } else {
                    dst_file.set_len(0)?;
                    dst_file.seek(std::io::SeekFrom::Start(0))?;
                }
            }
        }
        let _ = &src_file;
        if !cloned {
            dst_file.write_all(&bytes)?;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            dst_file.set_permissions(fs::Permissions::from_mode(0o644))?;
        }
        if unsafe {
            libc::renameat(dir_fd.as_raw_fd(), tmp_name.as_ptr(), dir_fd.as_raw_fd(), leaf_c.as_ptr())
        } != 0
        {
            return Err(std::io::Error::last_os_error().into());
        }
        Ok(())
    })();
    if res.is_err() {
        let _ = unlinkat_in_dir(&dir_fd, &tmp_name);
    }
    res?;
    Ok(true)
}

#[allow(dead_code)]
pub fn try_materialize_ro_cas_blob_to_path(
    hash: &str,
    expected_size: Option<u64>,
    dest: &Path,
) -> Result<bool> {
    try_materialize_ro_cas_blob_to_path_in(&parse_ro_cas_dirs(), hash, expected_size, dest)
}

/// Best-effort 2 MiB THP page-cache collapse (`MADV_COLLAPSE` with `MADV_HUGEPAGE` fallback) for
/// mapped `.olean` regions `>= 2 MiB`. Never called on SQLite DB files (`R-01` `mmap_size=0`).
pub fn advise_olean_hugepage_collapse(ptr: *mut libc::c_void, len: usize) {
    if ptr.is_null() || ptr == libc::MAP_FAILED || len < OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES {
        return;
    }
    #[cfg(target_os = "linux")]
    unsafe {
        if libc::madvise(ptr, len, LINUX_MADV_COLLAPSE) != 0 {
            let _ = libc::madvise(ptr, len, libc::MADV_HUGEPAGE);
        }
    }
}

/// Best-effort 2 MiB hugepage collapse on a regular `.olean` file `>= 2 MiB` (strictly refusing
/// non-`.olean` / SQLite `.db` files so `R-01` `mmap_size=0` is preserved unconditionally).
pub fn collapse_olean_file_hugepages(path: &Path) -> bool {
    if path.extension().and_then(|s| s.to_str()) != Some("olean") {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        let Ok((f, meta)) = open_regular_nofollow(path) else {
            return false;
        };
        let Ok(len) = usize::try_from(meta.len()) else {
            return false;
        };
        if len < OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES {
            return false;
        }
        unsafe {
            let ptr = libc::mmap(
                std::ptr::null_mut(),
                len,
                libc::PROT_READ,
                libc::MAP_SHARED,
                f.as_raw_fd(),
                0,
            );
            if ptr == libc::MAP_FAILED || ptr.is_null() {
                return false;
            }
            advise_olean_hugepage_collapse(ptr, len);
            let _ = libc::munmap(ptr, len);
        }
        true
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn shared_db_burst() -> Result<()> {
        const WORKERS: usize = 16;
        let root = std::env::temp_dir().join(format!("tl-burst-{}", crate::pack::next_tmp_id()));
        let db = root.join("state.db");
        for phase in ["fresh", "warm", "migration", "interrupted"] {
            if phase == "migration" {
                Connection::open(&db)?.execute_batch("PRAGMA user_version = 7;")?;
            } else if phase == "interrupted" {
                fs::remove_dir_all(&root)?;
                fs::create_dir_all(&root)?;
                Connection::open(&db)?.execute_batch("PRAGMA journal_mode = WAL;")?;
            }
            let barrier = std::sync::Barrier::new(WORKERS);
            std::thread::scope(|scope| {
                for worker in 0..WORKERS {
                    let root = &root;
                    let barrier = &barrier;
                    scope.spawn(move || {
                        barrier.wait();
                        let mut store = TurboStore::open(Some(root)).unwrap();
                        for round in 0..4 {
                            let key = format!("{phase}-{worker}-{round}");
                            let keys = std::slice::from_ref(&key);
                            assert!(store
                                .batch_get_theorem_shards_readonly(keys, "trusted")
                                .unwrap()
                                .is_empty());
                            store
                                .put_theorem_shard("tc", &key, &key, key.as_bytes(), 1)
                                .unwrap();
                            assert!(store
                                .batch_get_theorem_shards_readonly(keys, "trusted")
                                .unwrap()
                                .contains_key(&key));
                        }
                    });
                }
            });
            let store = TurboStore::open(Some(&root))?;
            let count: usize = store
                .conn
                .query_row("SELECT count(*) FROM actions", [], |row| row.get(0))?;
            assert_eq!(count, WORKERS * 4 * if phase == "warm" { 2 } else { 1 });
            let _writer = write_tx(&store.conn)?;
            let reader = TurboStore::open(Some(&root))?;
            reader.conn.execute_batch("PRAGMA query_only = ON;")?;
            assert_eq!(
                reader
                    .batch_get_theorem_shards_readonly(&[format!("{phase}-0-0")], "trusted")?
                    .len(),
                1
            );
        }
        fs::remove_dir_all(root)?;
        Ok(())
    }

    fn tmp_store(name: &str) -> Result<(PathBuf, TurboStore)> {
        let dir = std::env::temp_dir().join(format!("turbo_lean_{}_{}", name, std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let store = TurboStore::open(Some(&dir))?;
        Ok((dir, store))
    }

    #[test]
    fn null_trace_orphan_rejected_before_publication_and_restore() -> Result<()> {
        let (dir, mut store) = tmp_store("trace_orphan")?;
        let root = dir.join("project");
        let entry = |path: &str, kind: &str, bytes: &[u8]| -> Result<BlobEntry> {
            Ok(BlobEntry {
                rel_path: format!(".lake/build/{path}"),
                blob_hash: store.store_immutable_blob(bytes, kind, "trusted", 0)?,
                kind: kind.into(),
                size_bytes: bytes.len() as u64,
            })
        };
        let trace = entry("lib/lean/Sub/M.trace", "trace", br#"{"outputs":null}"#)?;
        let other = entry("lib/lean/Sub/M.trace", "trace", b"{}")?;
        let hash = entry("ir/Sub/M.c.hash", "hash", b"hash")?;
        let c = entry("ir/Sub/M.c", "c", b"code")?;
        let pair = [hash.clone(), trace.clone()];
        let dst = root.join(&hash.rel_path);
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::write(&dst, b"sentinel")?;
        let restore = store.materialize_into_worktree(&root, "proj", &pair);
        let publish = store.publish_ingested_worktree_action(
            None, "orphan", "tc", "module_full", &root, "proj", &[], &pair,
            1, "trusted", 0, None, None,
        );
        assert!(restore.is_err() && publish.is_err(), "{restore:?}, {publish:?}");
        assert_eq!(fs::read(&dst)?, b"sentinel");
        assert!(!root.join(&trace.rel_path).exists());
        for table in ["actions", "worktree_installations", "worktree_file_blobs"] {
            let count: i64 = store.conn.query_row(&format!("SELECT count(*) FROM {table}"), [], |r| r.get(0))?;
            assert_eq!(count, 0, "{table}");
        }

        // A missing outputs field does not request cleanup. A listed C protects both files.
        store.materialize_into_worktree(&root, "proj", &[other, hash.clone()])?;
        assert_eq!(fs::read(&dst)?, b"hash");
        store.materialize_into_worktree(&root, "proj", &[trace.clone(), hash, c.clone()])?;
        assert_eq!(fs::read(root.join(&c.rel_path))?, b"code");
        assert_eq!(fs::read(&dst)?, b"hash");
        assert!(reuse_worktree_outputs(&root, &pair).is_err());
        assert!(crate::lake_build::stage_lake_build_outputs(&store, &root, None, None, None, true, None).is_ok());
        fs::remove_file(root.join(&c.rel_path))?;
        assert!(crate::lake_build::stage_lake_build_outputs(&store, &root, None, None, None, true, None).is_err());
        fs::write(root.join(&c.rel_path), b"stale")?;
        store.materialize_into_worktree(&root, "proj", &[trace])?;
        assert!(!dst.exists() && !root.join(&c.rel_path).exists());
        Ok(())
    }

    #[test]
    fn materialize_alias_parent_and_root_swap() -> Result<()> {
        use std::os::unix::fs::symlink;
        let (dir, mut store) = tmp_store("alias_swap")?;
        let real = dir.join("private");
        let alias = dir.join("var");
        fs::create_dir_all(real.join("pkg"))?;
        symlink(&real, &alias)?;
        let pkg = alias.join("pkg");
        let dst = pkg.join("lib/out.olean");
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        store.restore_blob_to_path(&hash, &alias.join("./pkg/../pkg/lib/out.olean"))?;
        refresh_artifact(&pkg, &dst, SystemTime::now())?;
        remove_artifact(&pkg, &dst)?;
        remove_artifact(&pkg, &dst)?;
        assert!(!dst.exists());
        assert!(remove_artifact(&pkg, pkg.join("lib")).is_err());
        let outside = dir.join("outside");
        fs::create_dir(&outside)?;
        let target = outside.clone();
        let entry = BlobEntry { blob_hash: hash, kind: "olean".into(), size_bytes: 4, rel_path: "out.olean".into() };
        set_before_materialize_exec_hook(Some(std::sync::Arc::new(move |root| {
            fs::rename(root, root.with_extension("old")).unwrap();
            symlink(&target, root).unwrap();
        })));
        let result = store.materialize_into_worktree(&pkg.join("new"), "proj", &[entry]);
        set_before_materialize_exec_hook(None);
        assert!(result.is_err() && !outside.join("out.olean").exists());
        Ok(())
    }

    #[test]
    fn materialize_manifest_size_writable_source_and_duplicate_rows() -> Result<()> {
        let (dir, mut store) = tmp_store("manifest_size")?;
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        let src = store.blob_path(&hash);
        let mut entry = BlobEntry { blob_hash: hash, kind: "olean".into(), size_bytes: 5,
            rel_path: ".lake/build/lib/Foo.olean".into() };
        assert!(store.materialize_into_worktree(&dir, "proj", &[entry.clone()]).is_err());
        assert_eq!(fs::read(&src)?, b"good");
        entry.size_bytes = 4;
        fs::set_permissions(&src, fs::Permissions::from_mode(0o644))?;
        let ino = src.metadata()?.ino();
        for _ in 0..2 {
            assert_eq!(store.materialize_into_worktree(&dir, "proj", &[entry.clone(), entry.clone()])?, 1);
            assert_eq!(src.metadata()?.ino(), ino);
            assert_eq!(src.metadata()?.mode() & 0o777, 0o644);
            assert_eq!(fs::read(dir.join(&entry.rel_path))?, b"good");
        }
        Ok(())
    }

    #[test]
    fn materialize_skip_from_cached_pack_without_loose_blob() -> Result<()> {
        let (dir, mut store) = tmp_store("skip_pack")?;
        let bytes = format!("packed-{}", std::process::id());
        let hash = store.store_immutable_blob(bytes.as_bytes(), "olean", "trusted", 0)?;
        let entry = BlobEntry { blob_hash: hash.clone(), kind: "olean".into(),
            size_bytes: bytes.len() as u64, rel_path: ".lake/build/lib/lean/Foo.olean".into() };
        let SingleflightOutcome::Leader(lease) = store.acquire_singleflight("pack", "tc", "olean", "trusted")?
            else { panic!("expected leader") };
        let rows = std::slice::from_ref(&entry);
        store.publish_action(&lease, rows, 5, 0, 0, "trusted")?;
        drop(lease);
        let empty = std::collections::HashSet::new();
        let (_, count, _, _) = crate::pack::export_pack_filtered_bytes(&store, false, &empty, &empty)?;
        assert_eq!(count, 1);
        store.materialize_into_worktree(&dir, "proj", rows)?;
        let dst = dir.join(&entry.rel_path);
        let original = File::open(&dst)?;
        fs::remove_file(store.blob_path(&hash))?;
        assert_eq!(store.materialize_into_worktree(&dir, "proj", rows)?, 1);
        assert_eq!(dst.metadata()?.ino(), original.metadata()?.ino());
        assert_eq!(store.read_blob_verified(&hash)?, bytes.as_bytes());
        Ok(())
    }

    #[test]
    fn materialize_copy_retries_stage_collision_and_detects_in_place_write() -> Result<()> {
        let (dir, store) = tmp_store("copy_stage")?;
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        let src = store.blob_path(&hash);
        let dst = dir.join("pkg.olean");
        let (parent, leaf) = artifact_parent(&dst)?;
        let leftover = dir.join(format!(".tl_tmp.{}.0.0", std::process::id()));
        fs::create_dir(&leftover)?;
        STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = Some(0));
        let result = install_blob_in_dir_checked(Some(&store.root), &src, &parent, &leaf, &dst, Some(&hash), Some(4),
            false, false, Some(crate::materialize_plan::MaterializeMode::Copy));
        STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = None);
        assert_ne!(result?, "hardlink");
        assert_ne!(dst.metadata()?.ino(), src.metadata()?.ino());
        assert_eq!(fs::read(&dst)?, b"good");
        fs::remove_dir(leftover)?;
        let mutable = dir.join("foo.c");
        fs::write(&mutable, b"prev")?;
        set_after_blob_verify_before_rename_hook(std::sync::Arc::new(move |_, dst| {
            let stage = fs::read_dir(dst.parent().unwrap()).unwrap().flatten()
                .find(|e| e.file_name().to_string_lossy().starts_with(".tl_tmp.")).unwrap();
            let temp = fs::read_dir(stage.path()).unwrap().next().unwrap().unwrap();
            fs::write(temp.path(), b"evil").unwrap();
        }));
        let result = install_verified_blob_to_path(&src, &mutable, &hash, 4);
        clear_after_blob_verify_before_rename_hook();
        assert!(result.is_err());
        assert_eq!(fs::read(mutable)?, b"prev");
        Ok(())
    }

    #[test]
    fn materialize_concurrent_identical_copies() -> Result<()> {
        let (dir, store) = tmp_store("concurrent_publish")?;
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        let src = store.blob_path(&hash);
        let dst = dir.join("same.c");
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    for _ in 0..8 {
                        install_verified_blob_to_path(&src, &dst, &hash, 4).unwrap();
                        assert_eq!(fs::read(&dst).unwrap(), b"good");
                    }
                });
            }
        });
        Ok(())
    }

    #[test]
    fn materialize_rejects_truncated_cold_reread() -> Result<()> {
        let (dir, _store) = tmp_store("cold_reread")?;
        let mut file = File::create_new(dir.join("cold"))?;
        file.write_all(&compress_tlz1(b"good"))?;
        let hash = blake3::hash(b"good").to_hex();
        assert_eq!(verified_cold_length(&mut file, &hash)?, Some(4));
        for len in (0..12).rev() {
            file.set_len(len)?;
            assert_eq!(verified_cold_length(&mut file, &hash)?, None);
        }
        Ok(())
    }

    #[test]
    fn materialize_rejects_stage_substitution() -> Result<()> {
        let (dir, store) = tmp_store("stage_swap")?;
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        let cas = store.blob_path(&hash);
        let raw = dir.join("raw");
        fs::write(&raw, b"good")?;
        for (src, leaf, hardlink) in [(&cas, "pkg.olean", true), (&cas, "foo.c", false), (&raw, "copy.olean", false)] {
            let dst = dir.join(leaf);
            fs::write(&dst, b"prior")?;
            set_after_blob_verify_before_rename_hook(std::sync::Arc::new(move |_, dst| {
                let stage = fs::read_dir(dst.parent().unwrap()).unwrap().flatten()
                    .find(|entry| entry.file_name().to_string_lossy().starts_with(".tl_tmp.")).unwrap();
                let entry = fs::read_dir(stage.path()).unwrap().next().unwrap().unwrap();
                assert_eq!(entry.file_name() == "link", hardlink);
                fs::remove_file(entry.path()).unwrap();
                fs::write(entry.path(), b"evil").unwrap();
            }));
            let result = install_verified_blob_to_path(src, &dst, &hash, 4);
            clear_after_blob_verify_before_rename_hook();
            assert!(result.unwrap_err().to_string().contains("replaced"));
            assert_eq!(fs::read(dst)?, b"prior");
        }
        Ok(())
    }

    #[test]
    fn materialize_rejects_escaping_paths_and_digests() -> Result<()> {
        let (dir, mut store) = tmp_store("materialize_escape")?;
        let victim = dir.join("victim");
        fs::write(&victim, b"safe")?;
        let before = victim.metadata()?.modified()?;
        let alias = dir.join("alias");
        std::os::unix::fs::symlink(&dir, &alias)?;
        let dst = alias.join("victim");
        assert!(remove_artifact(&dir, &dst).is_err());
        assert!(refresh_artifact(&dir, &dst, before + std::time::Duration::from_secs(60)).is_err());
        let hash = store.store_immutable_blob(b"good", "olean", "trusted", 0)?;
        store.restore_blob_to_path(&hash, &alias.join("new/file"))?;
        assert_eq!(fs::read(dir.join("new/file"))?, b"good");
        for blob_hash in [victim.display().to_string(), "../victim".into(), "aé".into(), "A".repeat(64), "a".repeat(63), "z".repeat(64)] {
            assert!(store.blob_path(&blob_hash).as_os_str().is_empty());
            let entry = BlobEntry { blob_hash, rel_path: "out".into(), kind: "olean".into(), size_bytes: 4 };
            assert!(store.materialize_into_worktree(&dir, "proj", &[entry]).is_err());
        }
        assert_eq!(victim.metadata()?.modified()?, before);
        assert_eq!(fs::read(victim)?, b"safe");
        Ok(())
    }

    /// Simulate the leftover of a pre-fix writer that died mid `write_all`.
    fn tear_blob(path: &Path, keep: usize) -> Result<()> {
        let bytes = fs::read(path)?;
        fs::remove_file(path)?;
        fs::write(path, &bytes[..keep])?;
        Ok(())
    }

    #[test]
    fn test_torn_cas_blob_is_detected_rewritten_and_never_linked() -> Result<()> {
        let (dir, mut store) = tmp_store("torn_blob")?;
        let payload = b"0123456789abcdef-receipt-payload".to_vec();
        let bh = store.store_immutable_blob(&payload, "olean", "trusted", 1)?;
        let path = store.blob_path(&bh);

        // Torn blob: never a cache hit, never hard-linked into a worktree.
        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: payload.len() as u64,
            rel_path: "A.olean".to_string(),
        };
        {
            let lease = match store.acquire_singleflight("torn_key", "tc", "olean", "trusted")? {
                SingleflightOutcome::Leader(l) => l,
                _ => panic!("expected leader"),
            };
            store.publish_action(&lease, &[entry], 5, 0, 0, "trusted")?;
        }
        assert!(store.get_cached_action("torn_key", "trusted")?.is_some());
        tear_blob(&path, 7)?;
        assert!(store.get_cached_action("torn_key", "trusted")?.is_none());
        assert!(store
            .get_cached_action_no_hit_bump("torn_key", "trusted")?
            .is_none());
        let dst = dir.join("wt").join("A.olean");
        assert!(store.restore_blob_to_path(&bh, &dst).is_err());
        assert!(!dst.exists(), "unverified bytes must not be linked");

        // Writers repair the torn blob instead of treating existence as validity.
        assert!(!path.exists(), "restore unlinks the torn blob");
        fs::write(&path, &payload[..7])?;
        assert_eq!(
            store.store_immutable_blob(&payload, "olean", "trusted", 1)?,
            bh
        );
        assert_eq!(fs::read(&path)?, payload);
        let size: i64 = store.conn.query_row(
            "SELECT size_bytes FROM blobs WHERE blob_hash = ?1",
            params![bh],
            |r| r.get(0),
        )?;
        assert_eq!(size, payload.len() as i64);

        let items = vec![("k".to_string(), "d".to_string(), payload.clone(), 1i64)];
        tear_blob(&path, 3)?;
        prestage_theorem_shard_blobs_at(&dir, &items)?;
        assert_eq!(fs::read(&path)?, payload);
        tear_blob(&path, 3)?;
        store.begin_inflight_publish_theorem_shards("tc", "trusted", &items)?;
        assert_eq!(fs::read(&path)?, payload);
        assert_eq!(store.restore_blob_to_path(&bh, &dst)?, "hardlink");
        assert_eq!(fs::read(&dst)?, payload);

        // No staging leftovers from the atomic writer.
        let leftovers = fs::read_dir(dir.join("staging"))?.flatten().count();
        assert_eq!(leftovers, 0);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_gc_eviction_removes_done_but_keeps_lock_inode_stable() -> Result<()> {
        let (dir, mut store) = tmp_store("evicted_done")?;
        let payload = b"pinned output survives eviction".to_vec();
        let bh = store.store_immutable_blob(&payload, "olean", "trusted", 1)?;
        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: payload.len() as u64,
            rel_path: "B.olean".to_string(),
        };
        let lease = match store.acquire_singleflight("evict_key", "tc", "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        let lock_ino_before = lease.lock_file.metadata()?.ino();
        store.publish_action(&lease, std::slice::from_ref(&entry), 5, 0, 0, "trusted")?;
        drop(lease);
        store.write_singleflight_done("evict_key", std::slice::from_ref(&entry))?;
        // An unpinned action makes the store reclaimable so GC step B actually runs.
        let filler =
            store.store_immutable_blob(b"unpinned filler output", "olean", "trusted", 0)?;
        let lease = match store.acquire_singleflight("filler_key", "tc", "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        let filler_entry = BlobEntry {
            blob_hash: filler,
            kind: "olean".to_string(),
            size_bytes: 22,
            rel_path: "C.olean".to_string(),
        };
        store.publish_action(&lease, &[filler_entry], 5, 0, 0, "trusted")?;
        drop(lease);
        let locks = dir.join("locks");
        assert!(locks.join("evict_key.done").exists() && locks.join("evict_key.lock").exists());

        let report = store.run_gc(0, 7 * 86400, true)?;
        assert_eq!(report.evicted_actions, 2);
        assert!(store.blob_path(&bh).exists(), "pinned blob survives");
        assert!(!locks.join("evict_key.done").exists());
        assert!(
            locks.join("evict_key.lock").exists(),
            "lock file must never be unlinked by GC"
        );
        assert_eq!(
            fs::metadata(locks.join("evict_key.lock"))?.ino(),
            lock_ino_before
        );

        // Even a stale marker (e.g. written by a racing leader) cannot fake a hit.
        store.write_singleflight_done("evict_key", &[entry])?;
        match store.acquire_singleflight("evict_key", "tc", "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => {
                assert_eq!(l.lock_file.metadata()?.ino(), lock_ino_before);
            }
            SingleflightOutcome::CacheHit { .. } => panic!("hit for action missing from DB"),
        }
        let hits: i64 = store
            .conn
            .query_row("SELECT COUNT(*) FROM actions", [], |r| r.get(0))?;
        assert_eq!(hits, 0);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_cold_blob_probe_materialize_and_lock_races() -> Result<()> {
        let (dir, mut store) = tmp_store("cold_and_locks")?;
        let payload = b"olean-bytes-".repeat(200);
        let bh = store.store_immutable_blob(&payload, "olean", "trusted", 1)?;
        let path = store.blob_path(&bh);
        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: payload.len() as u64,
            rel_path: "D.olean".to_string(),
        };

        // A cold TLZ1 blob is intact by its decompressed digest, and writers report the raw size.
        assert!(store.run_gc(u64::MAX, 7 * 86400, true)?.compressed_blobs >= 1);
        assert!(fs::metadata(&path)?.len() < payload.len() as u64);
        assert!(matches!(
            probe_blob_digest(&path, &bh, payload.len() as u64),
            BlobDisk::Intact
        ));
        let (_, sz) = ensure_blob_file(&dir, &path, &bh, &payload, false)?;
        assert_eq!(sz, payload.len() as i64);
        assert!(matches!(
            probe_blob_digest(&path, &bh, payload.len() as u64 + 1),
            BlobDisk::Torn
        ));

        // materialize re-promotes the cold blob but refuses a torn one.
        let wt = dir.join("wt");
        assert_eq!(
            store.materialize_into_worktree(&wt, "P", std::slice::from_ref(&entry))?,
            1
        );
        assert_eq!(fs::read(wt.join("D.olean"))?, payload);
        tear_blob(&path, 5)?;
        let wt2 = dir.join("wt2");
        assert!(store
            .materialize_into_worktree(&wt2, "P", std::slice::from_ref(&entry))
            .is_err());
        assert!(!wt2.join("D.olean").exists());

        // Cold body truncated behind an intact header: restore fails once and unlinks it, then a
        // writer repairs it.
        ensure_blob_file(&dir, &path, &bh, &payload, false)?;
        assert!(store.run_gc(u64::MAX, 7 * 86400, true)?.compressed_blobs >= 1);
        let cold = fs::read(&path)?;
        fs::remove_file(&path)?;
        fs::write(&path, &cold[..cold.len() - 3])?;
        assert!(store.ensure_blob_uncompressed(&bh).is_err());
        assert!(!path.exists());
        ensure_blob_file(&dir, &path, &bh, &payload, false)?;
        assert_eq!(fs::read(&path)?, payload);

        // A pre-fix row holding a torn size is refreshed by the next writer, and a torn file
        // that wins the link race is replaced rather than accepted.
        store.conn.execute(
            "UPDATE blobs SET size_bytes = 7 WHERE blob_hash = ?1",
            params![bh],
        )?;
        store.store_immutable_blob(&payload, "olean", "trusted", 1)?;
        let row: i64 = store.conn.query_row(
            "SELECT size_bytes FROM blobs WHERE blob_hash = ?1",
            params![bh],
            |r| r.get(0),
        )?;
        assert_eq!(row, payload.len() as i64);
        tear_blob(&path, 4)?;
        write_blob_atomic(&dir, &path, &bh, &payload, false)?;
        assert_eq!(fs::read(&path)?, payload);

        // A blob whose length differs from the expected one (e.g. re-compressed by GC after the
        // probe) is never published into a worktree, not even transiently.
        let guarded = dir.join("wt3").join("D.olean");
        fs::create_dir_all(guarded.parent().unwrap())?;
        assert!(try_reflink_or_hardlink(&path, &guarded, Some(payload.len() as u64 + 1)).is_err());
        assert!(!guarded.exists());
        assert_eq!(fs::read_dir(guarded.parent().unwrap())?.count(), 0);
        assert_eq!(
            try_reflink_or_hardlink(&path, &guarded, Some(payload.len() as u64))?,
            "hardlink"
        );

        // `remove_singleflight_markers` never unlinks `.lock` (whether contended or idle).
        let locks = dir.join("locks");
        fs::create_dir_all(&locks)?;
        let held = locks.join("live.lock");
        let f = OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&held)?;
        let orig_ino = f.metadata()?.ino();
        assert_eq!(
            unsafe { libc::flock(std::os::unix::io::AsRawFd::as_raw_fd(&f), libc::LOCK_EX) },
            0
        );
        store.remove_singleflight_markers("live");
        assert!(held.exists());
        drop(f);
        store.remove_singleflight_markers("live");
        assert!(held.exists());
        assert_eq!(fs::metadata(&held)?.ino(), orig_ino);
        match store.acquire_singleflight("live", "tc", "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => {
                let a = fs::metadata(&held)?.ino();
                let b = l.lock_file.metadata()?.ino();
                assert_eq!(a, orig_ino);
                assert_eq!(a, b, "leader holds the lock file currently on disk");
            }
            SingleflightOutcome::CacheHit { .. } => panic!("unexpected hit"),
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_lake_env_cache_roundtrip_and_invalidation() -> Result<()> {
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_lean_db_test_{}", std::process::id()));
        let proj_dir = tmp_dir.join("proj");
        fs::create_dir_all(&proj_dir)?;
        fs::write(
            proj_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )?;
        fs::write(proj_dir.join("lakefile.lean"), "import Lake\n")?;
        fs::write(proj_dir.join("lake-manifest.json"), "{}\n")?;

        let store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
        let key1 = TurboStore::compute_lake_env_key(&proj_dir);
        assert!(store.get_lake_env(&key1)?.is_none());
        store.put_lake_env(
            &key1,
            &HashMap::from([("LEAN_PATH".to_string(), "/tmp/test/lib".to_string())]),
        )?;
        assert_eq!(
            store
                .get_lake_env(&key1)?
                .and_then(|m| m.get("LEAN_PATH").cloned()),
            Some("/tmp/test/lib".to_string())
        );

        fs::write(proj_dir.join("lakefile.lean"), "import Lake\n-- modified\n")?;
        let key2 = TurboStore::compute_lake_env_key(&proj_dir);
        assert!(key1 != key2 && store.get_lake_env(&key2)?.is_none());
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_batch_get_theorem_shards_and_hit_count() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_batch_shards_test_{}",
            std::process::id()
        ));
        let mut store = TurboStore::open(Some(&tmp_dir))?;
        let items = vec![
            (
                "shard_key_alpha".to_string(),
                "thm_alpha".to_string(),
                b"{\"decl\":\"thm_alpha\"}".to_vec(),
                12i64,
            ),
            (
                "shard_key_beta".to_string(),
                "thm_beta".to_string(),
                b"{\"decl\":\"thm_beta\"}".to_vec(),
                15i64,
            ),
        ];
        store.batch_publish_theorem_shards("leanprover/lean4:v4.36.0", "trusted", &items)?;

        let query_keys = vec![
            "shard_key_alpha".to_string(),
            "shard_key_beta".to_string(),
            "shard_key_missing".to_string(),
        ];
        let hits1 = store.batch_get_theorem_shards(&query_keys, "trusted")?;
        assert!(
            hits1.len() == 2
                && hits1.contains_key("shard_key_alpha")
                && hits1.contains_key("shard_key_beta")
                && !hits1.contains_key("shard_key_missing")
        );
        assert_eq!(
            store
                .batch_get_theorem_shards(&query_keys, "trusted")?
                .len(),
            2
        );
        let hit_count = |k: &str| {
            store.conn.query_row(
                "SELECT hit_count FROM actions WHERE action_key = ?1",
                [k],
                |r| r.get::<_, i64>(0),
            )
        };
        assert_eq!(hit_count("shard_key_alpha")?, 2);

        let completed_keys = store.batch_completed_action_keys(&query_keys, "trusted")?;
        assert!(
            completed_keys.len() == 2
                && completed_keys.contains("shard_key_alpha")
                && completed_keys.contains("shard_key_beta")
                && !completed_keys.contains("shard_key_missing")
        );
        assert_eq!(hit_count("shard_key_alpha")?, 3);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    const HIT_FAIL_ROOT: &str = "TURBO_TEST_HIT_FAIL_ROOT";
    const HIT_FAIL_PATH: &str = "TURBO_TEST_HIT_FAIL_PATH";
    const HIT_FAIL_ACTION: &str = "cached_hit_action";

    fn hit_row_fail_keys() -> Vec<String> {
        ["shard_key_alpha", "shard_key_beta", "shard_key_gamma"]
            .map(String::from)
            .to_vec()
    }

    fn hit_reports(stderr: &str) -> Vec<&str> {
        stderr
            .lines()
            .filter(|l| l.contains("hit-count update"))
            .collect()
    }

    /// libtest captures `eprintln!` in-process, so a test cannot read its own diagnostics: run one
    /// hit-count path of the store in `dir` in a `--nocapture` child process and return its stderr.
    #[cfg(unix)]
    fn hit_failure_stderr(dir: &Path, path: &str) -> Result<String> {
        use crate::worktree_test_support::TestChild;
        let _ = fs::remove_file(dir.join("done"));
        let out = TestChild::command("db::tests::test_hit_count_failure_child")?
            .env(HIT_FAIL_ROOT, dir)
            .env(HIT_FAIL_PATH, path)
            .output()?;
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(
            out.status.success() && dir.join("done").exists(),
            "{path} child failed: {stderr}"
        );
        Ok(stderr)
    }

    #[cfg(unix)]
    #[test]
    fn test_batch_increment_action_hits_reports_failed_row_and_continues() -> Result<()> {
        let (dir, mut store) = tmp_store("hit_row_failure")?;
        let keys = hit_row_fail_keys();
        let items: Vec<_> = keys
            .iter()
            .map(|k| {
                let receipt = format!("{{\"decl\":\"thm_{k}\"}}");
                (k.clone(), format!("thm_{k}"), receipt.into_bytes(), 1i64)
            })
            .collect();
        store.batch_publish_theorem_shards("leanprover/lean4:v4.36.0", "trusted", &items)?;
        let counts = || -> rusqlite::Result<Vec<i64>> {
            keys.iter()
                .map(|k| {
                    store.conn.query_row(
                        "SELECT hit_count FROM actions WHERE action_key = ?1",
                        params![k],
                        |r| r.get::<_, i64>(0),
                    )
                })
                .collect()
        };

        // Control: with every row updatable nothing is reported and every row is bumped.
        let before = counts()?;
        let stderr = hit_failure_stderr(&dir, "batch")?;
        assert!(hit_reports(&stderr).is_empty(), "{stderr}");
        let bumped: Vec<i64> = before.iter().map(|n| n + 1).collect();
        assert_eq!(counts()?, bumped);

        // Fail only the middle row's UPDATE: BEGIN, the other rows and COMMIT still succeed.
        let bad = &keys[1];
        store.conn.execute_batch(&format!(
            "CREATE TRIGGER reject_hit_count BEFORE UPDATE OF hit_count ON actions
             WHEN NEW.action_key = '{bad}'
             BEGIN SELECT RAISE(ABORT, 'hit_count update rejected'); END;"
        ))?;
        let stderr = hit_failure_stderr(&dir, "batch")?;
        let expected =
            format!("Action hit-count update for {bad} failed: hit_count update rejected");
        assert_eq!(hit_reports(&stderr), [expected], "{stderr}");
        // The child's `batch_increment_action_hits(..)?` returned Ok, and the row after the
        // failed one was still bumped.
        assert_eq!(counts()?, [bumped[0] + 1, bumped[1], bumped[2] + 1]);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_cached_action_hit_count_failure_is_reported_on_each_hit_path() -> Result<()> {
        let (dir, mut store) = tmp_store("hit_cached_failure")?;
        let payload = b"cached output".to_vec();
        let entry = BlobEntry {
            blob_hash: store.store_immutable_blob(&payload, "olean", "trusted", 1)?,
            kind: "olean".to_string(),
            size_bytes: payload.len() as u64,
            rel_path: "A.olean".to_string(),
        };
        let lease = match store.acquire_singleflight(HIT_FAIL_ACTION, "tc", "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(&lease, &[entry], 5, 0, 0, "trusted")?;
        drop(lease);
        let hits = || {
            store.conn.query_row(
                "SELECT hit_count FROM actions WHERE action_key = ?1",
                params![HIT_FAIL_ACTION],
                |r| r.get::<_, i64>(0),
            )
        };
        // `get_cached_action`, and the `.done` marker fast path of `acquire_singleflight`.
        let paths = [
            ("cache_hit", "cache hit"),
            ("done_marker", "singleflight done marker"),
        ];

        // Control: with an updatable row each path bumps hit_count and reports nothing.
        for (path, _) in paths {
            let before = hits()?;
            let stderr = hit_failure_stderr(&dir, path)?;
            assert!(hit_reports(&stderr).is_empty(), "{path}: {stderr}");
            assert_eq!(hits()?, before + 1, "{path}");
        }

        // A rejected bump is reported on its own path; the child asserts the lookup still hits.
        store.conn.execute_batch(&format!(
            "CREATE TRIGGER reject_hit_count BEFORE UPDATE OF hit_count ON actions
             WHEN NEW.action_key = '{HIT_FAIL_ACTION}'
             BEGIN SELECT RAISE(ABORT, 'hit_count update rejected'); END;"
        ))?;
        for (path, label) in paths {
            let before = hits()?;
            let stderr = hit_failure_stderr(&dir, path)?;
            let expected = format!(
                "Action hit-count update on {label} for {HIT_FAIL_ACTION} failed: hit_count update rejected"
            );
            assert_eq!(hit_reports(&stderr), [expected], "{path}: {stderr}");
            assert_eq!(hits()?, before, "{path}");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_hit_count_failure_child() -> Result<()> {
        let Some(root) = std::env::var_os(HIT_FAIL_ROOT).map(PathBuf::from) else {
            return Ok(());
        };
        let mut store = TurboStore::open(Some(&root))?;
        match std::env::var(HIT_FAIL_PATH)?.as_str() {
            "batch" => store.batch_increment_action_hits(&hit_row_fail_keys())?,
            "cache_hit" => {
                let hit = store.get_cached_action(HIT_FAIL_ACTION, "trusted")?;
                assert!(hit.is_some());
            }
            "done_marker" => {
                let outcome =
                    store.acquire_singleflight(HIT_FAIL_ACTION, "tc", "olean", "trusted")?;
                assert!(matches!(outcome, SingleflightOutcome::CacheHit { .. }));
            }
            other => panic!("unknown hit-count path {other}"),
        }
        fs::write(root.join("done"), b"")?;
        Ok(())
    }

    #[test]
    fn test_file_split_cache_batch_roundtrip_and_invalidation() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_file_split_cache_test_{}",
            std::process::id()
        ));
        let store = TurboStore::open(Some(&tmp_dir))?;
        let src1 = "namespace Demo\ntheorem t1 : 1 = 1 := rfl\nend Demo\n";
        let src2 = "namespace Demo\ntheorem t2 : 2 = 2 := rfl\nend Demo\n";
        let (h1, h2) = (
            TurboStore::compute_file_split_key(src1.as_bytes()),
            TurboStore::compute_file_split_key(src2.as_bytes()),
        );
        let (sp1, sp2) = (
            crate::splitter::split_lean_source(src1, &[]),
            crate::splitter::split_lean_source(src2, &[]),
        );
        store.batch_put_file_splits(&[(h1.clone(), &sp1), (h2.clone(), &sp2)])?;

        let hits = store.batch_get_file_splits(&[h1.clone(), h2.clone(), "missing".to_string()])?;
        assert!(
            h1 != h2
                && hits.len() == 2
                && hits[&h1].interface_hash == sp1.interface_hash
                && hits[&h1].shards.len() == 1
        );
        assert_eq!(hits[&h1].shards[0].name, "t1");
        assert_eq!(hits[&h2].shards[0].name, "t2");
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    /// Block until `want` followers are queued behind the leader of `action_key`, or panic after
    /// 10 s.
    ///
    /// A follower that loses the non-blocking `.lock` attempt appends one `1` byte to
    /// `locks/<action_key>.waiters` (under an exclusive flock) just before it blocks on the
    /// leader, and the seal in `publish_action` counts those bytes. Publishing only once `want`
    /// bytes are there means every follower is already past its up-front cache check, so none can
    /// be scheduled after the publish and return `coalesced: false`, and the seal counts all of
    /// them. The poll reads under a shared flock, so it never sees a registration or the seal half
    /// done.
    fn wait_for_singleflight_waiters(root: &Path, action_key: &str, want: usize) {
        let waiters_path = root.join("locks").join(format!("{}.waiters", action_key));
        let registered = || -> usize {
            let mut buf = Vec::new();
            if let Ok(mut f) = File::open(&waiters_path) {
                let fd = std::os::unix::io::AsRawFd::as_raw_fd(&f);
                if unsafe { libc::flock(fd, libc::LOCK_SH) } == 0 {
                    let _ = f.read_to_end(&mut buf);
                }
            }
            buf.iter().filter(|&&b| b == b'1').count()
        };
        let timeout = std::time::Duration::from_secs(10);
        let deadline = std::time::Instant::now() + timeout;
        loop {
            let n = registered();
            if n >= want {
                return;
            }
            assert!(
                std::time::Instant::now() < deadline,
                "only {n} of {want} followers registered as singleflight waiters within {timeout:?}"
            );
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    }

    #[test]
    fn test_multi_agent_singleflight_and_saved_compute_telemetry() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_singleflight_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let mut store_leader = TurboStore::open(Some(&tmp_dir))?;
        let action_key = "thm_singleflight_key_1";
        let tc = "leanprover/lean4:v4.36.0";
        let lease =
            match store_leader.acquire_singleflight(action_key, tc, "theorem_shard", "trusted")? {
                SingleflightOutcome::Leader(l) => l,
                SingleflightOutcome::CacheHit { .. } => panic!("expected Leader for first caller"),
            };

        let mut handles = Vec::new();
        for _ in 0..3 {
            let dir_clone = tmp_dir.clone();
            handles.push(std::thread::spawn(move || -> Result<bool> {
                let mut follower_store = TurboStore::open(Some(&dir_clone))?;
                Ok(matches!(
                    follower_store.acquire_singleflight(
                        action_key,
                        tc,
                        "theorem_shard",
                        "trusted"
                    )?,
                    SingleflightOutcome::CacheHit {
                        coalesced: true,
                        ..
                    }
                ))
            }));
        }
        // Publish only after all three followers are queued behind the lock. Sleeping a fixed 40 ms
        // assumed every follower thread runs within that time; one that does not finds the finished
        // action in its up-front cache check (`coalesced: false`) and is missing from the seal's
        // waiter count.
        wait_for_singleflight_waiters(&tmp_dir, action_key, handles.len());

        let receipt = b"{\"decl\":\"test_decl\"}";
        let bh = store_leader.store_immutable_blob(receipt, "expr_shard", "trusted", 0)?;
        store_leader.publish_action(
            &lease,
            &[BlobEntry {
                blob_hash: bh,
                kind: "expr_shard".to_string(),
                size_bytes: receipt.len() as u64,
                rel_path: "thm:test_decl".to_string(),
            }],
            250,
            0,
            0,
            "trusted",
        )?;
        drop(lease);

        for h in handles {
            assert!(
                h.join().expect("thread panicked")?,
                "Follower should observe AlreadyCached after leader publishes"
            );
        }
        let st = store_leader.storage_status()?;
        assert!(st.total_shard_hits >= 3 && st.saved_compute_ms >= 750);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_materialize_into_worktree_zero_unlink_and_self_healing() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_materialize_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let (cache_dir, wt_dir) = (tmp_dir.join("cache"), tmp_dir.join("worktree"));
        fs::create_dir_all(&wt_dir)?;
        let mut store = TurboStore::open(Some(&cache_dir))?;
        let batch_items = vec![
            (
                String::new(),
                b"olean_payload_1".to_vec(),
                "olean".to_string(),
                ".lake/build/lib/lean/Demo.olean".to_string(),
                15u64,
            ),
            (
                String::new(),
                b"ilean_payload_1".to_vec(),
                "ilean".to_string(),
                ".lake/build/lib/lean/Demo.ilean".to_string(),
                15u64,
            ),
        ];
        let entries = store.batch_store_immutable_blobs(&batch_items, "trusted", 0)?;
        assert!(
            entries.len() == 2
                && store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)? == 2
        );

        let olean_dst = wt_dir.join(".lake/build/lib/lean/Demo.olean");
        let cas_path = store.blob_path(&entries[1].blob_hash);
        let cas_ino = fs::metadata(&cas_path)?.ino();
        let meta1 = fs::metadata(&olean_dst)?;
        let ino1 = meta1.ino();
        assert!(
            ino1 != cas_ino
                && meta1.nlink() == 1
                && (meta1.permissions().mode() & 0o200) != 0,
            "materialized .lake/build artifact must be detached (`ino != cas_ino`, `nlink == 1`, writable `0o644`)"
        );
        assert!(
            store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)? == 2
                && fs::metadata(&olean_dst)?.ino() == ino1
        );

        // In-place overwrite (e.g. `lean -o` / `lake build`) must NEVER corrupt the CAS blob!
        fs::write(&olean_dst, b"corrupted_in_place_by_lake")?;
        assert_eq!(fs::read(&cas_path)?, b"olean_payload_1");
        assert!(store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)? == 2);
        let meta2 = fs::metadata(&olean_dst)?;
        assert!(
            meta2.ino() != cas_ino
                && meta2.nlink() == 1
                && fs::read(&olean_dst)? == b"olean_payload_1"
                && fs::read(&cas_path)? == b"olean_payload_1"
        );
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn materialize_skips_verified_unchanged_outputs_without_reading_cas() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_materialize_skip_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let (cache_dir, wt_dir) = (tmp_dir.join("cache"), tmp_dir.join("worktree"));
        fs::create_dir_all(&wt_dir)?;
        let mut store = TurboStore::open(Some(&cache_dir))?;
        let item = |body: &[u8], kind: &str, rel: &str| {
            (String::new(), body.to_vec(), kind.to_string(), rel.to_string(), body.len() as u64)
        };
        let entries = store.batch_store_immutable_blobs(
            &[
                item(b"olean_payload_1", "olean", ".lake/build/lib/lean/Demo.olean"),
                item(b"ilean_payload_1", "ilean", ".lake/build/lib/lean/Demo.ilean"),
            ],
            "trusted",
            0,
        )?;
        assert_eq!(store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)?, 2);
        let olean_dst = wt_dir.join(".lake/build/lib/lean/Demo.olean");
        let stat = |p: &Path| fs::symlink_metadata(p).map(|m| (m.ino(), m.mtime_nsec(), m.ctime_nsec()));
        let before = (stat(&olean_dst)?, stat(&wt_dir.join(".lake/build/lib/lean/Demo.ilean"))?);
        // Past the stat trust window, unchanged outputs are skipped on their stat signature: the
        // CAS blobs are not even opened for reading (they are moved away here).
        std::thread::sleep(std::time::Duration::from_millis(2_200));
        let blobs: Vec<PathBuf> = entries.iter().map(|e| store.blob_path(&e.blob_hash)).collect();
        for b in &blobs {
            fs::rename(b, b.with_extension("away"))?;
        }
        assert_eq!(store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)?, 2);
        assert_eq!((stat(&olean_dst)?, stat(&wt_dir.join(".lake/build/lib/lean/Demo.ilean"))?), before);
        for b in &blobs {
            fs::rename(b.with_extension("away"), b)?;
        }
        // A same-size in-place edit changes the stat signature, so the output is restored.
        fs::write(&olean_dst, b"olean_payload_2")?;
        assert_eq!(store.materialize_into_worktree(&wt_dir, "DemoProj", &entries)?, 2);
        assert_eq!(fs::read(&olean_dst)?, b"olean_payload_1");
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_file_stat_cache_zero_read_hit_and_invalidation() -> Result<()> {
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_lean_stat_cache_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir)?;
        let store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
        let lean_file = tmp_dir.join("Sample.lean");
        let src1 = "theorem t1 : 1 = 1 := rfl\n";
        fs::write(&lean_file, src1)?;

        let (ms1, mn1, sz1) = TurboStore::extract_file_stat_tuple(&fs::metadata(&lean_file)?);
        let pk = lean_file.to_string_lossy().to_string();
        assert!(store
            .batch_get_file_splits_by_stat(&[(pk.clone(), ms1, mn1, sz1)])?
            .is_empty());

        let sk1 = TurboStore::compute_file_split_key(src1.as_bytes());
        let split1 = crate::splitter::split_lean_source(src1, &[]);
        store.batch_put_file_splits(&[(sk1.clone(), &split1)])?;
        store.batch_put_file_stats(&[(pk.clone(), ms1, mn1, sz1, sk1.clone())])?;

        let hit_map = store.batch_get_file_splits_by_stat(&[(pk.clone(), ms1, mn1, sz1)])?;
        let (got_sk, got_split) = hit_map.get(&pk).expect("stat hit");
        assert!(
            got_sk == &sk1
                && got_split.interface_hash == split1.interface_hash
                && got_split.shards.len() == 1
        );

        let src2 = "theorem t1 : 1 = 1 := rfl\ntheorem t2 : 2 = 2 := rfl\n";
        fs::write(&lean_file, src2)?;
        let (ms2, mn2, sz2) = TurboStore::extract_file_stat_tuple(&fs::metadata(&lean_file)?);
        assert!(store
            .batch_get_file_splits_by_stat(&[(pk.clone(), ms2, mn2, sz2)])?
            .is_empty());
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_worktree_lease_supersession_gc_protects_concurrent_agent_and_evicts_superseded(
    ) -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_wt_supersession_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let (wt_a, wt_b) = (tmp_dir.join("wt_a"), tmp_dir.join("wt_b"));
        fs::create_dir_all(&wt_a)?;
        fs::create_dir_all(&wt_b)?;
        let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;

        let blob_v1 =
            store.store_immutable_blob(b"agent_a_draft_v1_olean", "olean", "trusted", 0)?;
        assert_eq!(
            store.update_worktree_lease(
                &wt_a,
                "HEAD",
                &[(
                    ".lake/build/lib/lean/Foo.olean".to_string(),
                    blob_v1.clone()
                )]
            )?,
            0
        );
        let blob_shared =
            store.store_immutable_blob(b"agent_b_active_shared_olean", "olean", "trusted", 0)?;
        assert_eq!(
            store.update_worktree_lease(
                &wt_b,
                "HEAD",
                &[(
                    ".lake/build/lib/lean/Shared.olean".to_string(),
                    blob_shared.clone()
                )]
            )?,
            0
        );
        let blob_v2 =
            store.store_immutable_blob(b"agent_a_draft_v2_olean", "olean", "trusted", 0)?;
        assert_eq!(
            store.update_worktree_lease(
                &wt_a,
                "HEAD",
                &[(
                    ".lake/build/lib/lean/Foo.olean".to_string(),
                    blob_v2.clone()
                )]
            )?,
            1
        );

        let report = store.gc_gdsf(10 * 1024 * 1024)?;
        assert!(
            report.superseded_evicted >= 1
                && !store.blob_path(&blob_v1).exists()
                && store.blob_path(&blob_v2).exists()
                && store.blob_path(&blob_shared).exists()
        );
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_tlz1_cold_blob_compression_and_hot_repromotion_roundtrip() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_tlz1_roundtrip_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let mut store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
        let mut raw_olean = Vec::with_capacity(4096);
        for i in 0..128u32 {
            raw_olean.extend_from_slice(b"OLEAN_HEADER_SECTION_LEAN4_");
            raw_olean.extend_from_slice(&(i % 4).to_le_bytes());
            raw_olean.push(b'\n');
        }
        let bh = store.store_immutable_blob(&raw_olean, "olean", "trusted", 0)?;
        let blob_file = store.blob_path(&bh);
        assert!(
            raw_olean.len() == 4096
                && fs::metadata(&blob_file)?.nlink() == 1
                && fs::metadata(&blob_file)?.len() == 4096
        );

        let report = store.gc_gdsf(10 * 1024 * 1024)?;
        let on_disk_compressed = fs::read(&blob_file)?;
        assert!(
            report.compressed_blobs >= 1
                && on_disk_compressed.starts_with(b"TLZ1")
                && on_disk_compressed.len() < 4096
        );

        let restored_path = tmp_dir.join("restored").join("Foo.olean");
        assert_eq!(store.restore_blob_to_path(&bh, &restored_path)?, "hardlink");
        assert!(
            fs::read(&restored_path)? == raw_olean
                && fs::metadata(&blob_file)?.ino() == fs::metadata(&restored_path)?.ino()
        );
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_leansys_sst_lazy_positional_splits_roundtrip() -> Result<()> {
        let tmp_dir =
            std::env::temp_dir().join(format!("turbo_lean_sst_lazy_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        let store = TurboStore::open(Some(&tmp_dir.join("cache")))?;
        store.leansys_sst_write_splits(&[
            ("hash_a".to_string(), "{\"mod\":\"A\"}".to_string()),
            ("hash_b".to_string(), "{\"mod\":\"B\"}".to_string()),
        ])?;
        store.leansys_sst_write_splits(&[("hash_c".to_string(), "{\"mod\":\"C\"}".to_string())])?;
        let found = store.leansys_sst_lookup_splits(&[
            "hash_a".to_string(),
            "hash_c".to_string(),
            "hash_missing".to_string(),
        ]);
        assert_eq!(
            found.get("hash_a").map(String::as_str),
            Some("{\"mod\":\"A\"}")
        );
        assert_eq!(
            found.get("hash_c").map(String::as_str),
            Some("{\"mod\":\"C\"}")
        );
        assert!(!found.contains_key("hash_missing"));
        assert!(store
            .leansys_sst_write_splits(&[("".to_string(), "{\"bad\":1}".to_string())])
            .is_err());
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_inflight_publish_does_not_hold_sqlite_write_lock_during_remote_call() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_inflight_lock_scope_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");

        let client_store = TurboStore::open(Some(&cache_dir))?;
        let mut concurrent_writer = TurboStore::open(Some(&cache_dir))?;
        concurrent_writer
            .conn
            .busy_timeout(std::time::Duration::from_millis(50))?;

        let inflight_items = vec![(
            "inflight_key_1".to_string(),
            "thm_inflight_1".to_string(),
            b"{\"decl\":\"thm_inflight_1\",\"ok\":true}".to_vec(),
            7i64,
        )];
        client_store.prestage_theorem_shard_blobs(&inflight_items)?;
        client_store.begin_inflight_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &inflight_items,
        )?;

        // Simulate a concurrent writer (e.g. local serve handler or sibling worker) writing while
        // the HTTP request is still in flight; with a 50ms busy_timeout this would fail immediately
        // if `begin_inflight_publish_theorem_shards` held `BEGIN IMMEDIATE`.
        let writer_items = vec![(
            "concurrent_key_1".to_string(),
            "thm_concurrent_1".to_string(),
            b"{\"decl\":\"thm_concurrent_1\",\"ok\":true}".to_vec(),
            3i64,
        )];
        concurrent_writer.batch_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &writer_items,
        )?;
        assert!(concurrent_writer.has_cached_action_readonly("concurrent_key_1", "trusted")?);
        assert!(!concurrent_writer.has_cached_action_readonly("inflight_key_1", "trusted")?);

        // Verify rollback drops staged items without publishing them.
        let rollback_store = TurboStore::open(Some(&cache_dir))?;
        let rollback_items = vec![(
            "rollback_key_1".to_string(),
            "thm_rollback_1".to_string(),
            b"{\"decl\":\"thm_rollback_1\",\"ok\":false}".to_vec(),
            2i64,
        )];
        rollback_store.begin_inflight_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &rollback_items,
        )?;
        rollback_store.rollback_inflight_publish();
        rollback_store.commit_inflight_publish()?;
        assert!(!concurrent_writer.has_cached_action_readonly("rollback_key_1", "trusted")?);

        // Now complete the inflight publish and verify atomic visibility + `.done` marker on lease commit.
        client_store.commit_inflight_publish_for_lease("inflight_key_1")?;
        assert!(concurrent_writer.has_cached_action_readonly("inflight_key_1", "trusted")?);
        assert!(cache_dir.join("locks").join("inflight_key_1.done").exists());

        // Verify commit failure after an automatic SQLite transaction rollback still restores pragmas.
        client_store.conn.execute_batch(
            "CREATE TEMP TRIGGER abort_inflight_test BEFORE INSERT ON actions \
             WHEN NEW.action_key = 'auto_rollback_key_1' \
             BEGIN SELECT RAISE(ROLLBACK, 'simulated_auto_rollback'); END;",
        )?;
        let auto_rollback_items = vec![(
            "auto_rollback_key_1".to_string(),
            "thm_auto_rollback_1".to_string(),
            b"{\"decl\":\"thm_auto_rollback_1\",\"ok\":true}".to_vec(),
            5i64,
        )];
        client_store.begin_inflight_publish_theorem_shards(
            "leanprover/lean4:v4.36.0",
            "trusted",
            &auto_rollback_items,
        )?;
        assert!(client_store
            .commit_inflight_publish_for_lease("auto_rollback_key_1")
            .is_err());
        let sync_mode: i64 = client_store
            .conn
            .query_row("PRAGMA synchronous;", [], |r| r.get(0))?;
        let fk_mode: i64 = client_store
            .conn
            .query_row("PRAGMA foreign_keys;", [], |r| r.get(0))?;
        assert_eq!(sync_mode, 1);
        assert_eq!(fk_mode, 1);
        assert!(!cache_dir
            .join("locks")
            .join("auto_rollback_key_1.done")
            .exists());
        client_store
            .conn
            .execute_batch("DROP TRIGGER temp.abort_inflight_test;")?;

        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn sync_budget_drains_saturated_wave_and_expands_at_tail() -> Result<()> {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let (dir, store) = tmp_store("sync_budget")?;
        let busy = AtomicUsize::new(16);
        let budget = SyncBudget { cores: 16, compiles: &busy };
        let wave = || (0..6).map(|i| File::create(dir.join(format!("stage{i}")))).collect::<std::io::Result<Vec<_>>>();
        let lanes = || SYNC_LANES.with(|pool| pool.borrow().0.len());
        for (load, expected) in [(16, 0), (15, 0), (14, 2), (0, 4)] {
            busy.store(load, Ordering::Relaxed);
            sync_stages(wave()?, Some(&budget))?;
            assert_eq!(lanes(), expected);
        }
        busy.store(16, Ordering::Relaxed);
        let mut files = wave()?;
        let (socket, _) = std::os::unix::net::UnixStream::pair()?;
        files[5] = File::from(std::os::fd::OwnedFd::from(socket));
        assert!(sync_stages(files, Some(&budget)).is_err());
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn grouped_sync_failure_drains_all_lanes_before_reuse() -> Result<()> {
        let (dir, store) = tmp_store("sync_lanes")?;
        let wave = || (0..6).map(|i| File::create(dir.join(format!("stage{i}")))).collect::<std::io::Result<Vec<_>>>();
        let mut files = wave()?;
        // A socket cannot be fsynced. The other replies must not leak into
        // the next wave, including when a later lane fails too.
        for i in [0, 5] {
            let (reader, _) = std::os::unix::net::UnixStream::pair()?;
            files[i] = File::from(std::os::fd::OwnedFd::from(reader));
        }
        let mut pool = SyncPool::default();
        assert!(pool.sync(files, 4).is_err());
        let ids = |pool: &SyncPool| pool.0.iter().map(|lane| lane.worker.thread().id()).collect::<Vec<_>>();
        let workers = ids(&pool);
        assert_eq!(workers.len(), 4);
        pool.sync(wave()?, 2)?;
        pool.sync(wave()?, 4)?;
        assert_eq!(ids(&pool), workers);
        drop(pool);
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn grouped_module_barriers_and_atomic_failure() -> Result<()> {
        let (dir, mut store) = tmp_store("group_commit")?;
        let log = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let jobs = || (0..3).map(|i| {
            let bytes = format!("payload-{i}").into_bytes();
            (format!("group-{i}"), i, vec![
                (String::new(), bytes, "olean".into(), format!("M{i}.olean"), 9),
                (String::new(), b"shared".to_vec(), "ir".into(), format!("M{i}.ir"), 6),
            ])
        }).collect::<Vec<_>>();
        let hashes: std::collections::BTreeSet<_> = jobs().iter().flat_map(|j| j.2.iter().map(|b| blake3::hash(&b.1).to_hex().to_string())).collect();
        let mut oversized = jobs();
        let item = oversized[0].2[0].clone();
        oversized[0].2.resize(125, item);
        assert!(store.publish_module_group(oversized, "tc", "trusted", 1).unwrap_err().to_string().contains("file limit"));
        let rows = |store: &TurboStore| store.conn.query_row(
            "SELECT (SELECT count(*) FROM actions), (SELECT count(*) FROM blobs), (SELECT count(*) FROM action_outputs)",
            [], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, i64>(1)?, r.get::<_, i64>(2)?)));
        for fault in [Some("file:"), Some("dir:blobs"), None] {
            if fault.is_none() {
                store.conn.execute_batch("CREATE TEMP TRIGGER reject_last BEFORE INSERT ON actions WHEN NEW.action_key='group-2' BEGIN SELECT RAISE(ABORT,'last action rejected'); END;")?;
            }
            set_durability_recorder_with_fault(log.clone(), fault);
            let result = store.publish_module_group(jobs(), "tc", "trusted", 1);
            clear_durability_recorder();
            let msg = format!("{:#}", result.unwrap_err());
            assert!(msg.contains(if fault.is_some() { "injected durability" } else { "last action rejected" }), "{msg}");
            assert_eq!(rows(&store)?, (0,0,0));
            assert!(hashes.iter().all(|h| !store.blob_path(h).exists()));
            assert!(jobs().iter().all(|j| !dir.join(format!("locks/{}.done", j.0)).exists()));
        }
        store.conn.execute_batch("DROP TRIGGER reject_last")?;
        BEFORE_UNIT_COMMIT.with(|h| h.set(Some(Box::new(|| panic!("injected precommit panic")))));
        let err = store.publish_module_group(jobs(), "tc", "trusted", 1).unwrap_err();
        assert!(err.to_string().contains("transaction panicked"));
        assert_eq!(rows(&store)?, (0,0,0));
        assert!(hashes.iter().all(|h| !store.blob_path(h).exists()));
        log.lock().unwrap().clear();
        set_durability_recorder(log.clone());
        let result = store.publish_module_group(jobs(), "tc", "trusted", 1);
        clear_durability_recorder();
        result?;
        assert_eq!(rows(&store)?, (3,4,6));
        let events = log.lock().unwrap();
        let root = format!("dir:{}", dir.file_name().unwrap().to_string_lossy());
        let end = events.iter().position(|v| v == "dir:blobs").unwrap();
        assert_eq!(events[end + 1], root);
        let prefixes: std::collections::BTreeSet<_> = hashes.iter().map(|h| format!("dir:{}", &h[..2])).collect();
        let start = end - prefixes.len();
        assert_eq!(events[start..end].iter().cloned().collect::<std::collections::BTreeSet<_>>(), prefixes);
        assert!(events[start-4..start].iter().all(|v| v.starts_with("file:")), "{events:?}");
        assert!(hashes.iter().all(|h| fs::metadata(store.blob_path(h)).unwrap().mode() & 0o777 == 0o444));
        assert!(jobs().iter().all(|j| dir.join(format!("locks/{}.done", j.0)).exists()));
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn test_durability_barrier_order_across_cas_done_markers_and_stamps() -> Result<()> {
        let (dir, store) = tmp_store("durability_order")?;
        let log = std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
        set_durability_recorder(log.clone());

        let take_log = || -> Vec<String> { std::mem::take(&mut *log.lock().unwrap()) };

        let fresh_root = dir.join("fresh_store");
        fs::create_dir_all(&fresh_root)?;
        let payload = b"durable-cas-blob-payload";
        let bh = blake3::hash(payload).to_hex().to_string();
        let prefix = &bh[..2];
        let dest = fresh_root.join("blobs").join(prefix).join(&bh);
        write_blob_atomic(&fresh_root, &dest, &bh, payload, false)?;
        let evs = take_log();
        assert_eq!(fs::read(&dest)?, payload);
        assert!(
            evs.first().is_some_and(|s| s.starts_with("file:")),
            "staged file bytes must be synced before publication: {evs:?}"
        );
        let pos = |needle: &str| evs.iter().position(|s| s == needle);
        let file_pos = 0usize;
        let shard_pos = pos(&format!("dir:{prefix}")).expect("shard dir synced");
        let blobs_pos = pos("dir:blobs").expect("parent blobs dir synced");
        let root_pos = pos("dir:fresh_store").expect("store root synced for new subdirs");
        assert!(
            file_pos < shard_pos && shard_pos < blobs_pos && blobs_pos < root_pos,
            "expected file -> shard dir -> blobs -> store_root order, got {evs:?}"
        );

        // Reusing an already-present Intact blob (and AlreadyExists race fallback) must still
        // barrier the blob bytes, containing shard directory, and ancestor chain up to store_root.
        ensure_blob_file(&fresh_root, &dest, &bh, payload, false)?;
        let evs = take_log();
        let reuse_file = evs
            .iter()
            .position(|s| *s == format!("file:{bh}"))
            .expect("reused intact blob synced");
        let reuse_shard = evs
            .iter()
            .position(|s| *s == format!("dir:{prefix}"))
            .expect("reused shard dir synced");
        let reuse_blobs = evs
            .iter()
            .position(|s| s == "dir:blobs")
            .expect("reused blobs dir synced");
        let reuse_root = evs
            .iter()
            .position(|s| s == "dir:fresh_store")
            .expect("reused store root synced");
        assert!(
            reuse_file < reuse_shard && reuse_shard < reuse_blobs && reuse_blobs < reuse_root,
            "expected reused blob -> shard -> blobs -> store_root order, got {evs:?}"
        );

        write_blob_atomic(&fresh_root, &dest, &bh, payload, false)?;
        let evs = take_log();
        assert!(
            evs.iter().any(|s| *s == format!("file:{bh}"))
                && evs.iter().any(|s| *s == format!("dir:{prefix}"))
                && evs.iter().any(|s| s == "dir:blobs")
                && evs.iter().any(|s| s == "dir:fresh_store"),
            "AlreadyExists Intact path must sync peer file + ancestor chain: {evs:?}"
        );

        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: payload.len() as u64,
            rel_path: "A.olean".to_string(),
        };
        store.write_singleflight_done("durable_act", &[entry])?;
        let evs = take_log();
        let done_pos = evs
            .iter()
            .position(|s| s.starts_with("file:.durable_act.done."))
            .expect(".done staging file synced before rename");
        let locks_after_done = evs[done_pos..]
            .iter()
            .position(|s| s == "dir:locks")
            .expect("locks synced after .done rename");
        assert!(locks_after_done > 0, "{evs:?}");

        assert!(crate::pack::stage_deferred_pack_record(
            &fresh_root,
            "trusted",
            b"v3-payload"
        ));
        let evs = take_log();
        assert!(
            evs.iter().any(|s| s == "dir:fresh_store"),
            "newly created locks dir must sync store_root: {evs:?}"
        );
        let spool_pos = evs
            .iter()
            .position(|s| s.starts_with("file:.deferred_pack_v4."))
            .expect("spool file synced");
        let locks_after_spool = evs[spool_pos..]
            .iter()
            .position(|s| s == "dir:locks")
            .expect("locks synced after spool publish");
        assert!(locks_after_spool > 0, "{evs:?}");

        // Cold-store lock initialization into a previously nonexistent store root (with a missing
        // intermediate parent) must durably sync every newly created ancestor, including the parent
        // directory naming `brand_new_store` itself.
        let cold_parent = dir.join("missing_cold_parent");
        let cold_store_root = cold_parent.join("brand_new_store");
        assert!(!cold_parent.exists());
        let cold_guard = acquire_cas_publication_guard(&cold_store_root)?;
        drop(cold_guard);
        let evs = take_log();
        let p_store = evs
            .iter()
            .position(|s| s == "dir:brand_new_store")
            .expect("brand_new_store synced for locks/");
        let p_parent = evs
            .iter()
            .position(|s| s == "dir:missing_cold_parent")
            .expect("missing_cold_parent synced for brand_new_store");
        let dir_fname = dir.file_name().unwrap().to_string_lossy().to_string();
        let p_outer = evs
            .iter()
            .position(|s| *s == format!("dir:{dir_fname}"))
            .expect("outer parent synced for missing_cold_parent");
        assert!(
            p_store < p_parent && p_parent < p_outer,
            "expected bottom-up ancestor sync brand_new_store -> missing_cold_parent -> outer dir, got {evs:?}"
        );
        assert!(cold_store_root
            .join("locks")
            .join(STORE_TREE_DURABLE_MARKER)
            .exists());

        // Racing peer case: if a concurrent process already created `raced_parent/raced_store/locks`
        // on disk via `create_dir_all` (without yet completing parent-directory fsyncs or writing
        // `store_tree_durable.v1`), a second caller MUST still sync `raced_store`, `raced_parent`,
        // and the outer parent directory before returning.
        let raced_parent = dir.join("raced_unpersisted_parent");
        let raced_store = raced_parent.join("raced_store");
        fs::create_dir_all(raced_store.join("locks"))?;
        let _ = take_log();
        let raced_guard = acquire_cas_publication_guard(&raced_store)?;
        drop(raced_guard);
        let evs = take_log();
        let r_store = evs
            .iter()
            .position(|s| s == "dir:raced_store")
            .expect("peer must sync raced_store when durable marker absent");
        let r_parent = evs
            .iter()
            .position(|s| s == "dir:raced_unpersisted_parent")
            .expect("peer must sync raced_unpersisted_parent when durable marker absent");
        let r_outer = evs
            .iter()
            .position(|s| *s == format!("dir:{dir_fname}"))
            .expect("peer must sync outer parent when durable marker absent");
        assert!(
            r_store < r_parent && r_parent < r_outer,
            "expected bottom-up ancestor sync on raced pre-created dirs, got {evs:?}"
        );
        assert!(raced_store
            .join("locks")
            .join(STORE_TREE_DURABLE_MARKER)
            .exists());

        // Partially created racing-peer ancestry: a peer created the intermediate directory
        // `partial_unpersisted_parent` inside `dir`, then paused BEFORE creating `partial_store`
        // or `locks/` and BEFORE syncing `dir`. A second initializer sees `partial_unpersisted_parent`
        // as the deepest pre-existing ancestor while `locks/` is still absent (`locks_preexisted == false`),
        // and MUST still repair and sync the outer `dir` before publishing `store_tree_durable.v1`.
        let partial_parent = dir.join("partial_unpersisted_parent");
        let partial_store = partial_parent.join("partial_store");
        fs::create_dir_all(&partial_parent)?;
        assert!(!partial_store.exists());
        let _ = take_log();
        let partial_guard = acquire_cas_publication_guard(&partial_store)?;
        drop(partial_guard);
        let evs = take_log();
        let pp_store = evs
            .iter()
            .position(|s| s == "dir:partial_store")
            .expect("peer must sync newly created partial_store");
        let pp_parent = evs
            .iter()
            .position(|s| s == "dir:partial_unpersisted_parent")
            .expect("peer must sync partial_unpersisted_parent");
        let pp_outer = evs
            .iter()
            .position(|s| *s == format!("dir:{dir_fname}"))
            .expect("peer must sync outer workspace dir for partially created intermediate");
        assert!(
            pp_store < pp_parent && pp_parent < pp_outer,
            "expected bottom-up sync partial_store -> partial_unpersisted_parent -> outer dir, got {evs:?}"
        );
        assert!(partial_store
            .join("locks")
            .join(STORE_TREE_DURABLE_MARKER)
            .exists());

        // Relative `--cache-dir` store roots (whose lexical `Path::parent()` is `Some("")`) must
        // resolve against `current_dir()` and durably sync the current working directory naming the
        // relative top-level entry.
        let rel_cwd = dir.join("rel_cwd_anchor");
        fs::create_dir_all(&rel_cwd)?;
        let prev_cwd = std::env::current_dir()?;
        std::env::set_current_dir(&rel_cwd)?;
        let _ = take_log();
        let rel_res = acquire_cas_publication_guard(Path::new("rel_cache_store"));
        std::env::set_current_dir(&prev_cwd)?;
        let rel_guard = rel_res?;
        drop(rel_guard);
        let evs = take_log();
        let rel_store_pos = evs
            .iter()
            .position(|s| s == "dir:rel_cache_store")
            .expect("relative store root synced");
        let rel_cwd_pos = evs
            .iter()
            .position(|s| s == "dir:rel_cwd_anchor")
            .expect("current working directory synced for relative store root");
        assert!(
            rel_store_pos < rel_cwd_pos,
            "expected relative store root -> current directory sync order, got {evs:?}"
        );

        // Symlink followed by `..` (`/dir/ws_parent/link_to_vol/../sym_cache`): OS traversal resolves
        // `link_to_vol/..` to `vol_root`, NOT `ws_parent`. Initialization must create and sync
        // `vol_root/sym_cache` (and `vol_root`), leaving `ws_parent/sym_cache` untouched.
        let ws_parent = dir.join("ws_parent");
        let vol_project = dir.join("vol_root").join("project");
        fs::create_dir_all(&ws_parent)?;
        fs::create_dir_all(&vol_project)?;
        std::os::unix::fs::symlink(&vol_project, ws_parent.join("link_to_vol"))?;
        let sym_dotdot_root = ws_parent.join("link_to_vol").join("..").join("sym_cache");
        let _ = take_log();
        let sym_guard = acquire_cas_publication_guard(&sym_dotdot_root)?;
        drop(sym_guard);
        let evs = take_log();
        assert!(
            dir.join("vol_root")
                .join("sym_cache")
                .join("locks")
                .join(STORE_TREE_DURABLE_MARKER)
                .exists(),
            "marker must be written in real resolved target store"
        );
        assert!(
            !ws_parent.join("sym_cache").exists(),
            "lexical `..` must not create sibling store under symlink's lexical parent"
        );
        let sym_store_pos = evs
            .iter()
            .position(|s| s == "dir:sym_cache")
            .expect("real sym_cache synced");
        let vol_root_pos = evs
            .iter()
            .position(|s| s == "dir:vol_root")
            .expect("real vol_root parent synced");
        assert!(sym_store_pos < vol_root_pos, "{evs:?}");

        // Fail-closed ancestor barrier: if an ancestor directory barrier fails (e.g., `PermissionDenied`
        // on an upper ancestor), `ensure_store_locks_dir_durable` must return `Err` and MUST NOT
        // write `store_tree_durable.v1`.
        let denied_anc = dir.join("denied_ancestor");
        let denied_store = denied_anc.join("job_dir").join("store_under_denied");
        DURABILITY_HOOK.with(|h| {
            *h.borrow_mut() = Some(std::sync::Arc::new(move |f| {
                use std::os::unix::io::AsRawFd;
                let fname = fs::read_link(format!("/proc/self/fd/{}", f.as_raw_fd()))
                    .ok()
                    .and_then(|p| p.file_name().map(|s| s.to_string_lossy().into_owned()))
                    .unwrap_or_default();
                if fname == "denied_ancestor" {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        "simulated execute-only ancestor open/fsync failure",
                    ));
                }
                Ok(())
            }));
        });
        assert!(acquire_cas_publication_guard(&denied_store).is_err());
        assert!(
            !denied_store
                .join("locks")
                .join(STORE_TREE_DURABLE_MARKER)
                .exists(),
            "failed ancestor barrier must never publish store_tree_durable.v1"
        );
        set_durability_recorder(log.clone());

        // Missing intermediate component followed by `..` (`/existing/missing_mid/../target_cache`):
        // must NOT discard `target_cache` and create/lock `/existing/locks`! Instead, `create_dir_all`
        // performs real OS component-by-component creation (creating `missing_mid`, traversing `..`
        // back to `existing`, and creating `existing/target_cache/locks`), so cold lock acquisition
        // and subsequent warm/GC lock acquisition agree on the exact same `target_cache/locks` inode.
        let dotdot_base = dir.join("dotdot_existing");
        fs::create_dir_all(&dotdot_base)?;
        let missing_dotdot_root = dotdot_base
            .join("missing_intermediate")
            .join("..")
            .join("target_cache");
        let _ = take_log();
        let cold_dd_locks = ensure_store_locks_dir_durable(&missing_dotdot_root)?;
        let evs_dd = take_log();
        assert!(
            evs_dd.iter().any(|s| s == "dir:missing_intermediate")
                && evs_dd.iter().any(|s| s == "dir:target_cache")
                && evs_dd.iter().any(|s| s == "dir:dotdot_existing"),
            "missing intermediate followed by `..` must sync missing_intermediate + target_cache + dotdot_existing: {evs_dd:?}"
        );
        let warm_dd_locks = ensure_store_locks_dir_durable(&dotdot_base.join("target_cache"))?;
        assert_eq!(cold_dd_locks, warm_dd_locks);
        assert!(
            !dotdot_base.join("locks").exists(),
            "missing intermediate followed by `..` must never misdirect locks into parent `/existing/locks`"
        );
        {
            use std::os::unix::fs::MetadataExt;
            let g_cold = acquire_cas_publication_guard(&missing_dotdot_root)?;
            let g_warm = acquire_cas_publication_guard(&dotdot_base.join("target_cache"))?;
            assert_eq!(
                g_cold.file.metadata()?.ino(),
                g_warm.file.metadata()?.ino(),
                "cold and warm callers must lock the exact same gc_publish.lock inode"
            );
        }
        let _ = take_log();

        // Standard multi-user execute-only (`0111` for owner / `0711` for other users) upper host
        // ancestor above a writable workspace directory: cold store initialization (`TurboStore::open`
        // and `acquire_cas_publication_guard`) must succeed without trying `O_RDONLY` `File::open`
        // on the execute-only outer ancestor, while still syncing `locks/`, the newly created store
        // chain, and the immediate writable parent directory.
        #[cfg(unix)]
        if unsafe { libc::geteuid() } != 0 {
            use std::os::unix::fs::PermissionsExt;
            let exec_only_outer = dir.join("exec_only_0711_host_anc");
            let writable_ws = exec_only_outer.join("user_workspace");
            fs::create_dir_all(&writable_ws)?;
            fs::set_permissions(&exec_only_outer, fs::Permissions::from_mode(0o111))?;
            assert!(
                File::open(&exec_only_outer).is_err(),
                "execute-only directory must reject O_RDONLY File::open for non-root user"
            );
            let _ = take_log();
            let cold_under_0711 = writable_ws.join("nested_new").join("cold_store_ok");
            let init_res = (|| -> Result<Vec<String>> {
                let opened = TurboStore::open(Some(&cold_under_0711))?;
                let _g = acquire_cas_publication_guard(&opened.root)?;
                let mut logs = take_log();
                // Racing-peer recovery (`locks/` pre-created without `store_tree_durable.v1`)
                // under the same `0711` outer ancestor must also succeed cleanly.
                let raced_under_0711 = writable_ws.join("raced_mid").join("raced_store_ok");
                fs::create_dir_all(raced_under_0711.join("locks"))?;
                let _ = take_log();
                let _rg = acquire_cas_publication_guard(&raced_under_0711)?;
                let raced_logs = take_log();
                assert!(
                    raced_under_0711
                        .join("locks")
                        .join(STORE_TREE_DURABLE_MARKER)
                        .exists(),
                    "raced store under 0711 upper ancestor must durably initialize"
                );
                assert!(
                    raced_logs.iter().any(|s| s == "dir:raced_store_ok")
                        && raced_logs.iter().any(|s| s == "dir:raced_mid")
                        && raced_logs.iter().any(|s| s == "dir:user_workspace")
                        && !raced_logs.iter().any(|s| s == "dir:exec_only_0711_host_anc"),
                    "raced recovery must sync through user_workspace and stop cleanly at 0711 boundary: {raced_logs:?}"
                );
                // When `dir == stop_at` (as in `leansys_sst_write_splits` publishing
                // `<root>/file_splits.sst` under an execute-only outer host ancestor),
                // `ensure_dir_tracking` must return empty immediately without walking above
                // `stop_at` into `exec_only_0711_host_anc` or `/`.
                assert!(
                    ensure_dir_tracking(&opened.root, &opened.root)?.is_empty(),
                    "ensure_dir_tracking(root, root) must return empty ancestor list"
                );
                assert!(
                    ensure_dir_tracking(&opened.root.join("."), &opened.root)?.is_empty(),
                    "ensure_dir_tracking(root/., root) must return empty ancestor list"
                );
                let _ = take_log();
                opened.leansys_sst_write_splits(&[(
                    blake3::hash(b"sst-split-key").to_hex().to_string(),
                    r#"{"decls":[]}"#.to_string(),
                )])?;
                let sst_logs = take_log();
                assert!(
                    sst_logs.iter().any(|s| s == "dir:cold_store_ok")
                        && !sst_logs.iter().any(|s| s == "dir:nested_new")
                        && !sst_logs.iter().any(|s| s == "dir:exec_only_0711_host_anc"),
                    "leansys_sst_write_splits must sync only store root and never walk above stop_at: {sst_logs:?}"
                );
                logs.shrink_to_fit();
                Ok(logs)
            })();
            let _ = fs::set_permissions(&exec_only_outer, fs::Permissions::from_mode(0o755));
            let evs_0711 = init_res?;
            assert!(
                cold_under_0711
                    .join("locks")
                    .join(STORE_TREE_DURABLE_MARKER)
                    .exists(),
                "cold store under 0711 upper ancestor must durably initialize"
            );
            let p_locks = evs_0711
                .iter()
                .position(|s| s == "dir:locks")
                .expect("locks/ synced");
            let p_store = evs_0711
                .iter()
                .position(|s| s == "dir:cold_store_ok")
                .expect("cold_store_ok synced");
            let p_nested = evs_0711
                .iter()
                .position(|s| s == "dir:nested_new")
                .expect("nested_new synced");
            let p_ws = evs_0711
                .iter()
                .position(|s| s == "dir:user_workspace")
                .expect("writable parent user_workspace synced");
            assert!(
                p_locks < p_store && p_store < p_nested && p_nested < p_ws,
                "expected locks -> cold_store_ok -> nested_new -> user_workspace order, got {evs_0711:?}"
            );
            assert!(
                !evs_0711.iter().any(|s| s == "dir:exec_only_0711_host_anc"),
                "must not walk above pre-existing parent into 0711 host ancestor: {evs_0711:?}"
            );
        }

        let created = ensure_dir_tracking(&fresh_root.join("nested/stamp_dir"), &fresh_root)?;
        write_bytes_durable(
            &fresh_root.join("nested/stamp_dir/last_import_stamp"),
            b"stamp:1:1:trusted",
            &created,
        )?;
        let evs = take_log();
        assert!(
            evs.first()
                .is_some_and(|s| s.starts_with("file:.last_import_stamp.")),
            "{evs:?}"
        );
        let d1 = evs.iter().position(|s| s == "dir:stamp_dir").unwrap();
        let d2 = evs.iter().position(|s| s == "dir:nested").unwrap();
        let d3 = evs.iter().position(|s| s == "dir:fresh_store").unwrap();
        assert!(d1 < d2 && d2 < d3, "{evs:?}");

        let link_created = ensure_dir_tracking(&fresh_root.join("shared_cas/ab"), &fresh_root)?;
        publish_durable_link(
            &dest,
            &fresh_root.join("shared_cas/ab").join(&bh),
            &link_created,
        )?;
        let evs = take_log();
        let s0 = evs.iter().position(|s| *s == format!("file:{bh}")).unwrap();
        let s1 = evs.iter().position(|s| s == "dir:ab").unwrap();
        let s2 = evs.iter().position(|s| s == "dir:shared_cas").unwrap();
        let s3 = evs.iter().position(|s| s == "dir:fresh_store").unwrap();
        assert!(s0 < s1 && s1 < s2 && s2 < s3, "{evs:?}");

        // Shared-CAS prestaging must fail closed (never reporting success or writing a stamp) if a
        // directory durability barrier fails.
        let fail_store = dir.join("fail_prestage_store");
        fs::create_dir_all(&fail_store)?;
        let shared_for_fail = crate::pack::shared_cas_blobs_dir_for_store(&fail_store);
        let shared_blob = shared_for_fail.join(prefix).join(&bh);
        fs::create_dir_all(shared_blob.parent().unwrap())?;
        fs::write(&shared_blob, payload)?;
        let manifest = crate::pack::PackManifest {
            format_version: 2,
            host_arch: std::env::consts::ARCH.to_string(),
            created_at: 1,
            actions: Vec::new(),
            blobs: vec![crate::pack::PackedBlob {
                blob_hash: bh.clone(),
                kind: "olean".to_string(),
                size_bytes: payload.len() as u64,
                portable: true,
                data_hex_or_base64: Vec::new(),
            }],
            ed25519_pubkey: None,
            ed25519_signature: None,
            replayed_oleans: Vec::new(),
            base_attestation: None,
        };
        DURABILITY_HOOK.with(|h| {
            *h.borrow_mut() = Some(std::sync::Arc::new(|f| {
                if f.metadata().is_ok_and(|m| m.is_dir()) {
                    return Err(std::io::Error::other("simulated dir fsync failure"));
                }
                Ok(())
            }));
        });
        assert!(
            crate::pack::prestage_blobs_from_shared_cas(&fail_store, &manifest).is_none(),
            "prestage_blobs_from_shared_cas must reject failed directory barriers"
        );
        clear_durability_recorder();

        // Stateless prestaging onto a brand-new (non-existent) `store_root` must create the root,
        // hardlink/stage from shared CAS, and sync `blobs/<prefix>`, `blobs`, `store_root`, and its
        // parent directory.
        set_durability_recorder(log.clone());
        let _ = take_log();
        let cold_uncreated_root = dir.join("cold_uncreated_store");
        assert!(!cold_uncreated_root.exists());
        let (staged_cold, newly_cold) =
            crate::pack::prestage_blobs_from_shared_cas(&cold_uncreated_root, &manifest)
                .expect("fresh non-existent store_root must prestage from shared CAS");
        assert_eq!(staged_cold.len(), 1);
        assert_eq!(newly_cold, 1);
        assert_eq!(
            fs::read(cold_uncreated_root.join("blobs").join(prefix).join(&bh))?,
            payload
        );
        let evs = take_log();
        assert!(
            evs.iter().any(|s| *s == format!("dir:{prefix}"))
                && evs.iter().any(|s| s == "dir:blobs")
                && evs.iter().any(|s| s == "dir:cold_uncreated_store"),
            "cold prestage on fresh root must sync shard + blobs + store_root: {evs:?}"
        );
        let _ = fs::remove_file(&shared_blob);

        clear_durability_recorder();
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_staging_collision_retries_and_preserves_preexisting_leftovers() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_staging_collision_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let staging = dir.join("staging");
        fs::create_dir_all(&staging)?;
        let pid = std::process::id();
        let payload = b"collision-resilient-blob";
        let bh = blake3::hash(payload).to_hex().to_string();
        let leftover = staging.join(format!("{bh}.{pid}.0.0.tmp"));
        fs::write(&leftover, b"crashed-writer-leftover")?;

        STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = Some(0));
        let dest = dir.join("blobs").join(&bh[..2]).join(&bh);
        write_blob_atomic(&dir, &dest, &bh, payload, false)?;
        assert_eq!(fs::read(&dest)?, payload);
        assert_eq!(fs::read(&leftover)?, b"crashed-writer-leftover");

        let stamp_dir = dir.join("locks");
        fs::create_dir_all(&stamp_dir)?;
        let stamp_leftover = stamp_dir.join(format!(".stamp.{pid}.0.0.tmp"));
        fs::write(&stamp_leftover, b"old")?;
        write_bytes_durable(&stamp_dir.join("stamp"), b"new-stamp", &[])?;
        assert_eq!(fs::read(stamp_dir.join("stamp"))?, b"new-stamp");
        assert_eq!(fs::read(&stamp_leftover)?, b"old");
        STAGING_NANOS_HOOK.with(|h| *h.borrow_mut() = None);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_gc_skips_held_singleflight_lease_and_concurrent_open_flock_shares_inode() -> Result<()>
    {
        // Isolate `TURBO_LEAN_STAGING_DIR` under `env_test_lock()` so `run_gc` neither sweeps
        // >=30s-old files / `eval_shm_cache` entries written by parallel tests into shared
        // `/dev/shm/turbo-lean-staging-*` (which would inflate `rep_dup.freed_reclaimable_bytes`
        // beyond 2048) nor deletes another test's active staging files, while keeping
        // `fast_staging_dir()` distinct from `<store>/staging` (`shared_fast_separate == true`).
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct StagingEnvGuard(Option<std::ffi::OsString>);
        impl Drop for StagingEnvGuard {
            fn drop(&mut self) {
                match self.0.take() {
                    Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
                    None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
                }
            }
        }
        let (dir, mut store) = tmp_store("gc_lease_and_open_flock")?;
        let isolated_fast_staging = dir.join("isolated_fast_staging");
        let _staging_guard = StagingEnvGuard(std::env::var_os("TURBO_LEAN_STAGING_DIR"));
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &isolated_fast_staging);
        let tc = "leanprover/lean4:v4.36.0";

        // 1. Completed action whose singleflight lock is currently held by a peer (e.g. follower
        // upgrading or publisher re-running): GC must skip evicting both the row and its blobs,
        // and must skip Step C TLZ1 re-compression while the lock is held.
        let compressible = b"held-lease-olean-".repeat(80);
        let bh_held = store.store_immutable_blob(&compressible, "olean", "trusted", 0)?;
        let entry_held = BlobEntry {
            blob_hash: bh_held.clone(),
            kind: "olean".to_string(),
            size_bytes: compressible.len() as u64,
            rel_path: "Held.olean".to_string(),
        };
        let lease1 = match store.acquire_singleflight("held_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(
            &lease1,
            std::slice::from_ref(&entry_held),
            5,
            0,
            0,
            "trusted",
        )?;
        store.write_singleflight_done("held_act", std::slice::from_ref(&entry_held))?;
        // Keep `lease1` alive while a second handle runs GC(0) (aggressive eviction + Step C).
        let mut gc_store = TurboStore::open(Some(&dir))?;
        let rep = gc_store.run_gc(0, 7 * 86400, true)?;
        assert_eq!(rep.evicted_actions, 0);
        assert_eq!(rep.compressed_blobs, 0);
        assert_eq!(fs::read(store.blob_path(&bh_held))?, compressible);
        assert!(dir.join("locks/held_act.done").exists());
        assert!(store.get_cached_action("held_act", "trusted")?.is_some());

        // Step A (superseded blob `pin_level < 0`) also skips while its referencing action's lock
        // is held, then evicts cleanly once the lease drops.
        store.conn.execute(
            "UPDATE blobs SET pin_level = -1 WHERE blob_hash = ?1",
            params![bh_held],
        )?;
        let rep_a_held = gc_store.run_gc(u64::MAX, 7 * 86400, true)?;
        assert_eq!(rep_a_held.superseded_evicted, 0);
        assert!(store.blob_path(&bh_held).exists());
        let lock_ino = lease1.lock_file.metadata()?.ino();
        drop(lease1);

        let rep_after = gc_store.run_gc(u64::MAX, 7 * 86400, true)?;
        assert_eq!(rep_after.superseded_evicted, 1);
        assert!(!store.blob_path(&bh_held).exists());
        assert!(!dir.join("locks/held_act.done").exists());
        assert_eq!(
            fs::metadata(dir.join("locks/held_act.lock"))?.ino(),
            lock_ino,
            "lock inode must remain identical across supersession eviction"
        );

        // 2. Simulate the exact Codex race: Peer A has `open()`ed `race.lock` BEFORE `flock()`,
        // then GC evicts `race` in the middle, then Peer B calls `acquire_singleflight("race")`,
        // and Peer A proceeds to `flock(LOCK_EX | LOCK_NB)`. Because `.lock` is never unlinked,
        // Peer A and Peer B contend on the exact same kernel inode — never split-brain leaders.
        let race_bytes = b"race-output-bytes";
        let bh_race = store.store_immutable_blob(race_bytes, "olean", "trusted", 0)?;
        let race_entry = BlobEntry {
            blob_hash: bh_race.clone(),
            kind: "olean".to_string(),
            size_bytes: race_bytes.len() as u64,
            rel_path: "Race.olean".to_string(),
        };
        let l_race = match store.acquire_singleflight("race_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        let race_lock_path = dir.join("locks/race_act.lock");
        let race_ino = l_race.lock_file.metadata()?.ino();
        store.publish_action(
            &l_race,
            std::slice::from_ref(&race_entry),
            5,
            0,
            0,
            "trusted",
        )?;
        drop(l_race);

        // Peer A opens `race_act.lock` BEFORE GC runs, pausing before `flock`.
        let preopened_peer_a = OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(&race_lock_path)?;
        assert_eq!(preopened_peer_a.metadata()?.ino(), race_ino);

        // GC evicts `race_act` completely.
        let rep_race = gc_store.run_gc(0, 7 * 86400, true)?;
        assert_eq!(rep_race.evicted_actions, 1);
        assert!(!store.blob_path(&bh_race).exists());
        assert_eq!(fs::metadata(&race_lock_path)?.ino(), race_ino);

        // Peer B acquires `SingleflightOutcome::Leader` after GC eviction.
        let peer_b_lease = match store.acquire_singleflight("race_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader after GC eviction"),
        };
        assert_eq!(peer_b_lease.lock_file.metadata()?.ino(), race_ino);

        // Peer A now attempts `flock(LOCK_EX | LOCK_NB)` on its pre-GC fd: MUST fail with EWOULDBLOCK!
        let rc = unsafe {
            libc::flock(
                std::os::unix::io::AsRawFd::as_raw_fd(&preopened_peer_a),
                libc::LOCK_EX | libc::LOCK_NB,
            )
        };
        assert_ne!(
            rc, 0,
            "pre-opened fd must contend on the same lock inode held by post-GC leader"
        );
        drop(peer_b_lease);
        let rc_after = unsafe {
            libc::flock(
                std::os::unix::io::AsRawFd::as_raw_fd(&preopened_peer_a),
                libc::LOCK_EX | libc::LOCK_NB,
            )
        };
        assert_eq!(rc_after, 0);
        drop(preopened_peer_a);

        // 3. Re-pinning and newly referencing action under lock_blob_referencers:
        //    - Promoting a superseded (`pin_level = -1`) blob via `batch_publish_theorem_shards`
        //      raises `pin_level` to `0` (`MAX(blobs.pin_level, excluded.pin_level)`), so Step A
        //      never evicts it.
        //    - If a second action references a superseded blob and holds its singleflight lock,
        //      `lock_blob_referencers` sees the held lock and preserves BOTH actions and the blob.
        let shared_payload = b"repinned-and-co-referenced-olean".repeat(25);
        let bh_shared = store.store_immutable_blob(&shared_payload, "olean", "trusted", 0)?;
        store.conn.execute(
            "UPDATE blobs SET pin_level = -1 WHERE blob_hash = ?1",
            params![bh_shared],
        )?;
        let e_shared = BlobEntry {
            blob_hash: bh_shared.clone(),
            kind: "olean".to_string(),
            size_bytes: shared_payload.len() as u64,
            rel_path: "Shared.olean".to_string(),
        };
        let l_old = match store.acquire_singleflight("old_ref_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(&l_old, std::slice::from_ref(&e_shared), 5, 0, 0, "trusted")?;
        drop(l_old);
        let l_new = match store.acquire_singleflight("new_ref_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(&l_new, std::slice::from_ref(&e_shared), 5, 0, 0, "trusted")?;
        // Keep `l_new` held: Step A and Step C must skip `bh_shared` and keep `old_ref_act` intact.
        let rep_co = gc_store.run_gc(u64::MAX, 7 * 86400, true)?;
        assert_eq!(rep_co.superseded_evicted, 0);
        assert_eq!(rep_co.compressed_blobs, 0);
        assert!(store.blob_path(&bh_shared).exists());
        assert!(store.get_cached_action("old_ref_act", "trusted")?.is_some());
        assert!(store.get_cached_action("new_ref_act", "trusted")?.is_some());
        drop(l_new);

        // Re-publishing via `store_immutable_blob(..., pin_level = 0)` clamps `pin_level` from -1 -> 0.
        store.store_immutable_blob(&shared_payload, "olean", "trusted", 0)?;
        let pinned_after: i64 = store.conn.query_row(
            "SELECT pin_level FROM blobs WHERE blob_hash = ?1",
            params![bh_shared],
            |r| r.get(0),
        )?;
        assert_eq!(pinned_after, 0);
        let rep_repinned = gc_store.run_gc(u64::MAX, 7 * 86400, true)?;
        assert_eq!(rep_repinned.superseded_evicted, 0);
        assert!(store.blob_path(&bh_shared).exists());

        // 4. Duplicate output paths pointing at the same blob within one action must not
        //    double-count `unlinked_blobs` / `freed_bytes` or under-evict remaining candidates.
        let dup_dir = dir.join("dup_gc_store");
        let mut dup_store = TurboStore::open(Some(&dup_dir))?;
        let dup_bytes = vec![b'd'; 1024];
        let bh_dup = dup_store.store_immutable_blob(&dup_bytes, "olean", "trusted", 0)?;
        let dup_entries = vec![
            BlobEntry {
                blob_hash: bh_dup.clone(),
                kind: "olean".to_string(),
                size_bytes: 1024,
                rel_path: "DupA.olean".to_string(),
            },
            BlobEntry {
                blob_hash: bh_dup.clone(),
                kind: "olean".to_string(),
                size_bytes: 1024,
                rel_path: "DupB.olean".to_string(),
            },
        ];
        let l_dup = match dup_store.acquire_singleflight("dup_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        dup_store.publish_action(&l_dup, &dup_entries, 1, 0, 0, "trusted")?;
        drop(l_dup);
        dup_store.conn.execute(
            "UPDATE actions SET updated_at = 1 WHERE action_key = 'dup_act'",
            [],
        )?;

        let tail_bytes = vec![b't'; 1024];
        let bh_tail = dup_store.store_immutable_blob(&tail_bytes, "olean", "trusted", 0)?;
        let tail_entry = BlobEntry {
            blob_hash: bh_tail.clone(),
            kind: "olean".to_string(),
            size_bytes: 1024,
            rel_path: "Tail.olean".to_string(),
        };
        let l_tail = match dup_store.acquire_singleflight("tail_act", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        dup_store.publish_action(&l_tail, &[tail_entry], 10_000, 0, 0, "trusted")?;
        drop(l_tail);

        // Total reclaimable = 2048 bytes (`bh_dup` + `bh_tail`). Quota = 512 bytes requires
        // evicting BOTH actions; if `dup_act` double-subtracted `bh_dup` (2 * 1024 = 2048),
        // `current_reclaimable` would drop to 0 early and leave `tail_act` (1024 > 512) behind.
        let rep_dup = dup_store.run_gc(512, 7 * 86400, true)?;
        assert_eq!(rep_dup.evicted_actions, 2);
        assert_eq!(rep_dup.unlinked_blobs, 2);
        assert_eq!(rep_dup.freed_reclaimable_bytes, 2048);
        assert!(!dup_store.blob_path(&bh_dup).exists());
        assert!(!dup_store.blob_path(&bh_tail).exists());

        // 5. Unpublished staging + GC race: while a publisher holds `CasPublicationGuard`
        //    (between staging blobs and committing `action_outputs`), `run_gc` must skip CAS
        //    blob eviction/compression instead of unlinking staged blobs as unreferenced orphans,
        //    AND `publish_action` must fail closed if an output blob is missing/torn on disk.
        let stage_race_dir = dir.join("stage_race_store");
        let mut pub_store = TurboStore::open(Some(&stage_race_dir))?;
        let mut conc_gc = TurboStore::open(Some(&stage_race_dir))?;
        let evict_seed =
            pub_store.store_immutable_blob(&vec![b'e'; 1024], "olean", "trusted", 0)?;
        let l_seed =
            match pub_store.acquire_singleflight("seed_evict_act", tc, "olean", "trusted")? {
                SingleflightOutcome::Leader(l) => l,
                _ => panic!("expected leader"),
            };
        pub_store.publish_action(
            &l_seed,
            &[BlobEntry {
                blob_hash: evict_seed.clone(),
                kind: "olean".to_string(),
                size_bytes: 1024,
                rel_path: "Seed.olean".to_string(),
            }],
            1,
            0,
            0,
            "trusted",
        )?;
        drop(l_seed);

        let staged_bytes = vec![b'p'; 1024];
        let pub_guard = acquire_cas_publication_guard(&pub_store.root)?;
        let staged_entries = pub_store.batch_store_immutable_blobs(
            &[(
                String::new(),
                staged_bytes.clone(),
                "olean".to_string(),
                "Staged.olean".to_string(),
                1024u64,
            )],
            "trusted",
            0,
        )?;
        let staged_entry = staged_entries[0].clone();
        let staged_bh = staged_entry.blob_hash.clone();
        // `staged_bh` is in `blobs` with zero `action_outputs` rows right now; without
        // `CasPublicationGuard` vs `try_acquire_cas_gc_guard`, `conc_gc.run_gc(0, ...)` would
        // evict `seed_evict_act` and then sweep `staged_bh` as an unreferenced orphan.
        // Likewise, active 0-second `.tmp` staging files in `<store>/staging` and shared
        // `fast_staging_dir()` (`import_*.tlpack.zst`) MUST NOT be unlinked by `run_gc(0, ...)`
        // while `CasPublicationGuard` is held.
        let active_store_tmp = pub_store.root.join("staging").join("inflight_publish.tmp");
        fs::create_dir_all(active_store_tmp.parent().unwrap())?;
        fs::write(&active_store_tmp, b"in-flight-cas-staging-payload")?;
        let active_fast_tmp = pub_store.fast_staging_dir().join(format!(
            "import_test_{}_{}.tlpack.zst",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::write(&active_fast_tmp, b"in-flight-pack-import-zst")?;

        let rep_while_publishing = conc_gc.run_gc(0, 7 * 86400, true)?;
        assert_eq!(rep_while_publishing.evicted_actions, 0);
        assert_eq!(rep_while_publishing.unlinked_blobs, 0);
        assert!(pub_store.blob_path(&staged_bh).exists());
        assert!(
            active_store_tmp.exists(),
            "run_gc(0) must not unlink active <store>/staging/*.tmp while CasPublicationGuard is held"
        );
        assert!(
            active_fast_tmp.exists(),
            "run_gc(0) must not unlink active fast_staging_dir() temp file while CasPublicationGuard is held"
        );

        let l_staged =
            match pub_store.acquire_singleflight("staged_pub_act", tc, "olean", "trusted")? {
                SingleflightOutcome::Leader(l) => l,
                _ => panic!("expected leader"),
            };
        pub_store.publish_action(
            &l_staged,
            std::slice::from_ref(&staged_entry),
            10,
            0,
            0,
            "trusted",
        )?;
        drop(l_staged);
        drop(pub_guard);
        assert!(pub_store.blob_path(&staged_bh).exists());
        assert!(pub_store
            .get_cached_action("staged_pub_act", "trusted")?
            .is_some());

        // Once `CasPublicationGuard` is released, `run_gc(0, ...)` acquires `CasExclusiveGcGuard`
        // and reaps orphaned `<store>/staging/*.tmp` files, while leaving fresh (<30s) files in a
        // shared `/dev/shm` `fast_staging_dir()` untouched so cross-store processes cannot break each other.
        let shared_fast_separate = !same_dir_inode(
            &pub_store.root.join("staging"),
            &pub_store.fast_staging_dir(),
        );
        let rep_after_drop = conc_gc.run_gc(0, 7 * 86400, true)?;
        assert!(
            !active_store_tmp.exists(),
            "run_gc(0) must reap orphaned <store>/staging/*.tmp once CasExclusiveGcGuard is acquired"
        );
        assert!(rep_after_drop.cleaned_staging_files >= 1);
        if shared_fast_separate {
            assert!(
                active_fast_tmp.exists(),
                "run_gc(0) on one store must not reap 0-second files in shared /dev/shm fast_staging_dir"
            );
        }
        let _ = fs::remove_file(&active_fast_tmp);

        // Fail-closed publish check: if a staged blob file is missing on disk before `publish_action`,
        // `publish_action` must return `Err` and leave no completed action row in SQLite.
        let missing_bh = blake3::hash(b"missing-on-disk-payload")
            .to_hex()
            .to_string();
        let l_missing =
            match pub_store.acquire_singleflight("missing_blob_act", tc, "olean", "trusted")? {
                SingleflightOutcome::Leader(l) => l,
                _ => panic!("expected leader"),
            };
        let missing_res = pub_store.publish_action(
            &l_missing,
            &[BlobEntry {
                blob_hash: missing_bh,
                kind: "olean".to_string(),
                size_bytes: 23,
                rel_path: "Missing.olean".to_string(),
            }],
            1,
            0,
            0,
            "trusted",
        );
        assert!(missing_res.is_err());
        drop(l_missing);
        assert!(pub_store
            .get_cached_action("missing_blob_act", "trusted")?
            .is_none());

        // 6. Fail-closed GC on SQLite error: if a reachability query encounters a SQLite error
        //    (e.g., corrupted/dropped `worktree_leases` table), `run_gc` must return `Err` and
        //    preserve CAS blob files on disk instead of treating query failure as `unreachable`.
        let err_gc_dir = dir.join("err_gc_store");
        let mut err_store = TurboStore::open(Some(&err_gc_dir))?;
        let live_bytes = vec![b'z'; 1024];
        let live_bh = err_store.store_immutable_blob(&live_bytes, "olean", "trusted", -1)?;
        assert!(err_store.blob_path(&live_bh).exists());
        err_store
            .conn
            .execute_batch("DROP TABLE worktree_leases;")?;
        assert!(err_store.run_gc(0, 7 * 86400, true).is_err());
        assert!(
            err_store.blob_path(&live_bh).exists(),
            "GC must fail closed on SQLite reachability errors without unlinking CAS blobs"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_action_and_shard_cache_hits_verify_blob_digest_and_reject_mismatched_writes(
    ) -> Result<()> {
        let (dir, mut store) = tmp_store("digest_gate_and_checked_write")?;
        let tc = "leanprover/lean4:v4.36.0";

        // 1. `write_blob_atomic` and `ensure_blob_file` reject payloads whose BLAKE3 digest
        //    does not match `hash`, without leaving a file at `dest`.
        let valid_payload = b"verified-olean-payload-".repeat(40);
        let valid_bh = blake3::hash(&valid_payload).to_hex().to_string();
        let wrong_dest = store.blob_path(&valid_bh);
        assert!(write_blob_atomic(&dir, &wrong_dest, &valid_bh, b"wrong-bytes", false).is_err());
        assert!(!wrong_dest.exists());
        assert!(ensure_blob_file(&dir, &wrong_dest, &valid_bh, b"wrong-bytes", false).is_err());
        assert!(!wrong_dest.exists());

        // 2. Publish a valid action + `.done` marker and a theorem shard receipt.
        let bh = store.store_immutable_blob(&valid_payload, "olean", "trusted", 1)?;
        let blob_path = store.blob_path(&bh);
        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: valid_payload.len() as u64,
            rel_path: "DigestChecked.olean".to_string(),
        };
        let lease = match store.acquire_singleflight("act_digest", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(&lease, std::slice::from_ref(&entry), 3, 0, 0, "trusted")?;
        store.write_singleflight_done("act_digest", std::slice::from_ref(&entry))?;
        drop(lease);

        let shard_bytes = b"{\"decl\":\"thm_digest\",\"lean_args_digest\":\"\"}".to_vec();
        let shard_bh = blake3::hash(&shard_bytes).to_hex().to_string();
        store.batch_publish_theorem_shards(
            tc,
            "trusted",
            &[(
                "shard_digest".to_string(),
                "thm_digest".to_string(),
                shard_bytes.clone(),
                2,
            )],
        )?;
        let shard_path = store.blob_path(&shard_bh);

        let all_keys = vec!["act_digest".to_string(), "shard_digest".to_string()];
        assert_eq!(
            store
                .batch_completed_action_keys(&all_keys, "trusted")?
                .len(),
            2
        );
        assert!(store.has_cached_action_readonly("act_digest", "trusted")?);
        assert!(store.get_cached_action("act_digest", "trusted")?.is_some());
        assert_eq!(
            store
                .batch_get_theorem_shards(&["shard_digest".to_string()], "trusted")?
                .len(),
            1
        );
        assert_eq!(
            store
                .batch_get_theorem_shards_readonly(&["shard_digest".to_string()], "trusted")?
                .len(),
            1
        );

        // 3. Same-size payload corruption on disk must miss EVERY cache query (`.done` fast path,
        //    `get_cached_action`, `has_cached_action_readonly`, `batch_completed_action_keys`,
        //    `batch_get_theorem_shards`, and `batch_get_theorem_shards_readonly`) without bumping `hit_count`.
        let mut corrupt_olean = valid_payload.clone();
        corrupt_olean[0] ^= 0xFF;
        assert_eq!(corrupt_olean.len(), valid_payload.len());
        fs::remove_file(&blob_path)?;
        fs::write(&blob_path, &corrupt_olean)?;

        let mut corrupt_shard = shard_bytes.clone();
        corrupt_shard[0] ^= 0xFF;
        assert_eq!(corrupt_shard.len(), shard_bytes.len());
        fs::remove_file(&shard_path)?;
        fs::write(&shard_path, &corrupt_shard)?;

        let hits_before: i64 = store.conn.query_row(
            "SELECT hit_count FROM actions WHERE action_key = 'shard_digest'",
            [],
            |r| r.get(0),
        )?;
        assert!(store.get_cached_action("act_digest", "trusted")?.is_none());
        assert!(store
            .get_cached_action_no_hit_bump("act_digest", "trusted")?
            .is_none());
        assert!(!store.has_cached_action_readonly("act_digest", "trusted")?);
        assert!(store
            .batch_completed_action_keys(&all_keys, "trusted")?
            .is_empty());
        assert!(store
            .batch_get_theorem_shards(&["shard_digest".to_string()], "trusted")?
            .is_empty());
        assert!(store
            .batch_get_theorem_shards_readonly(&["shard_digest".to_string()], "trusted")?
            .is_empty());
        let hits_after: i64 = store.conn.query_row(
            "SELECT hit_count FROM actions WHERE action_key = 'shard_digest'",
            [],
            |r| r.get(0),
        )?;
        assert_eq!(
            hits_after, hits_before,
            "corrupt shard must not bump hit_count"
        );
        match store.acquire_singleflight("act_digest", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => drop(l),
            SingleflightOutcome::CacheHit { .. } => {
                panic!("corrupt blob behind .done marker must not produce CacheHit")
            }
        }

        // 4. Same-uncompressed-length forged `TLZ1` cold blob (valid TLZ1 stream of different bytes
        //    decompressing to `valid_payload.len()`) must also be rejected as Torn by `probe_blob_digest`
        //    and repaired by `ensure_blob_file`.
        let forged_raw = vec![b'X'; valid_payload.len()];
        let forged_tlz1 = compress_tlz1(&forged_raw);
        fs::remove_file(&blob_path)?;
        fs::write(&blob_path, &forged_tlz1)?;
        assert!(matches!(
            probe_blob_digest(&blob_path, &bh, valid_payload.len() as u64),
            BlobDisk::Torn
        ));
        assert!(store.get_cached_action("act_digest", "trusted")?.is_none());
        assert!(store.ensure_blob_uncompressed(&bh).is_err());
        assert!(
            !blob_path.exists(),
            "corrupt TLZ1 blob must be unlinked for self-healing"
        );

        ensure_blob_file(&dir, &blob_path, &bh, &valid_payload, false)?;
        ensure_blob_file(&dir, &shard_path, &shard_bh, &shard_bytes, false)?;
        assert_eq!(
            store
                .batch_completed_action_keys(&all_keys, "trusted")?
                .len(),
            2
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn test_cross_device_materialize_and_fd_bound_install_reject_symlinks_and_races() -> Result<()>
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        let (dir, mut store) = tmp_store("cross_dev_and_fd_bound_install")?;
        let tc = "leanprover/lean4:v4.36.0";

        let valid_bytes = b"cross-device-and-fd-bound-olean-payload-".repeat(32);
        let bh = store.store_immutable_blob(&valid_bytes, "olean", "trusted", 0)?;
        let cas_path = store.blob_path(&bh);
        let entry = BlobEntry {
            blob_hash: bh.clone(),
            kind: "olean".to_string(),
            size_bytes: valid_bytes.len() as u64,
            rel_path: ".lake/packages/dep/.lake/build/lib/lean/CrossDev.olean".to_string(),
        };
        let lease = match store.acquire_singleflight("act_xdev", tc, "olean", "trusted")? {
            SingleflightOutcome::Leader(l) => l,
            _ => panic!("expected leader"),
        };
        store.publish_action(&lease, std::slice::from_ref(&entry), 5, 0, 0, "trusted")?;
        drop(lease);

        // 1. P1 #1: Cross-filesystem (`st_dev` mismatch via `/dev/shm` vs `temp_dir()`) destination
        //    with the EXACT same byte length and mode `0o444`, but corrupt bytes, MUST NOT be
        //    accepted by `already_valid_in_place` in `materialize_into_worktree`.
        let shm_root = PathBuf::from("/dev/shm").join(format!(
            "turbo_lean_xdev_wt_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&shm_root);
        let xdev_wt = if fs::create_dir_all(&shm_root).is_ok()
            && fs::metadata(&shm_root)
                .ok()
                .zip(fs::metadata(&dir).ok())
                .is_some_and(|(m1, m2)| m1.dev() != m2.dev())
        {
            shm_root.clone()
        } else {
            dir.join("fallback_wt")
        };
        let dst_rel = xdev_wt.join(&entry.rel_path);
        fs::create_dir_all(dst_rel.parent().unwrap())?;
        let mut corrupt_same_len = valid_bytes.clone();
        corrupt_same_len[0] ^= 0xAA;
        fs::write(&dst_rel, &corrupt_same_len)?;
        let mut p444 = fs::metadata(&dst_rel)?.permissions();
        p444.set_mode(0o444);
        fs::set_permissions(&dst_rel, p444)?;
        if xdev_wt == shm_root {
            assert_ne!(
                fs::metadata(&dst_rel)?.dev(),
                fs::metadata(&cas_path)?.dev(),
                "expected distinct st_dev between /dev/shm worktree and CAS store"
            );
        }

        let n_mat =
            store.materialize_into_worktree(&xdev_wt, "xdev_proj", std::slice::from_ref(&entry))?;
        assert_eq!(n_mat, 1);
        assert_eq!(
            fs::read(&dst_rel)?,
            valid_bytes,
            "materialize_into_worktree must overwrite same-length 0o444 corrupt cross-device destination"
        );
        assert_eq!(
            fs::symlink_metadata(&dst_rel)?.permissions().mode() & 0o222,
            0
        );

        // Plant a symlink at the destination pointing at a valid-looking decoy file:
        // `materialize_into_worktree` must replace the symlink with a regular file without
        // mutating or trusting the symlink.
        let decoy = dir.join("decoy_target.olean");
        fs::write(&decoy, &corrupt_same_len)?;
        let mut p_decoy = fs::metadata(&decoy)?.permissions();
        p_decoy.set_mode(0o444);
        fs::set_permissions(&decoy, p_decoy)?;
        fs::remove_file(&dst_rel)?;
        std::os::unix::fs::symlink(&decoy, &dst_rel)?;
        store.materialize_into_worktree(&xdev_wt, "xdev_proj", std::slice::from_ref(&entry))?;
        assert!(
            fs::symlink_metadata(&dst_rel)?.file_type().is_file(),
            "destination symlink must be replaced by a regular file"
        );
        assert_eq!(fs::read(&dst_rel)?, valid_bytes);
        assert_eq!(fs::read(&decoy)?, corrupt_same_len);

        // 2. P1 #2 (symlink rejection across CAS probes/reads/materialization):
        //    Replace the CAS entry with a relative symlink pointing to an intact file; all CAS
        //    digest probes, reads, and worktree materialization must reject the symlinked CAS entry.
        let real_copy = dir.join("real_cas_copy.bin");
        fs::write(&real_copy, &valid_bytes)?;
        let mut p_real = fs::metadata(&real_copy)?.permissions();
        p_real.set_mode(0o444);
        fs::set_permissions(&real_copy, p_real)?;
        fs::remove_file(&cas_path)?;
        std::os::unix::fs::symlink(&real_copy, &cas_path)?;
        assert!(matches!(
            probe_blob_digest(&cas_path, &bh, valid_bytes.len() as u64),
            BlobDisk::Torn
        ));
        assert!(read_cas_blob_verified(&cas_path, &bh, Some(valid_bytes.len() as u64)).is_none());
        let sym_wt = dir.join("sym_wt");
        assert!(
            store
                .materialize_into_worktree(&sym_wt, "xdev_proj", std::slice::from_ref(&entry))
                .is_err(),
            "symlinked CAS entry must never materialize into worktree"
        );
        assert!(
            store.get_cached_action("act_xdev", "trusted")?.is_none(),
            "symlinked CAS entry must never validate as a cache hit"
        );
        // Restore genuine regular CAS entry.
        fs::remove_file(&cas_path)?;
        ensure_blob_file(&dir, &cas_path, &bh, &valid_bytes, false)?;

        // 3. P1 #2 (deterministic replacement between outer verification and blob install/publish):
        //    Use `set_before_blob_install_hook` to swap `cas_path` with a same-length `0o444`
        //    corrupted file right before `install_verified_blob_to_path` / `publish_verified_durable_blob`
        //    stages the link. Both must fail closed without publishing corrupt bytes.
        let race_dst = dir.join("race_wt/lib/lean/CrossDev.olean");
        let corrupt_for_hook = corrupt_same_len.clone();
        set_before_blob_install_hook(std::sync::Arc::new(move |src, _dst| {
            let _ = fs::remove_file(src);
            if fs::write(src, &corrupt_for_hook).is_ok() {
                if let Ok(m) = fs::metadata(src) {
                    let mut p = m.permissions();
                    p.set_mode(0o444);
                    let _ = fs::set_permissions(src, p);
                }
            }
        }));
        let mat_race_res = store.restore_blob_to_path(&bh, &race_dst);
        clear_before_blob_install_hook();
        assert!(
            mat_race_res.is_err(),
            "same-length replacement right before install must fail closed"
        );
        assert!(
            !race_dst.exists(),
            "corrupted replacement must never be installed at destination"
        );

        // Restore genuine CAS entry and test `publish_verified_durable_blob` under the same hook.
        fs::remove_file(&cas_path)?;
        ensure_blob_file(&dir, &cas_path, &bh, &valid_bytes, false)?;
        let pub_dst = dir.join("shared_pub").join(&bh);
        fs::create_dir_all(pub_dst.parent().unwrap())?;
        let corrupt_for_pub = corrupt_same_len.clone();
        set_before_blob_install_hook(std::sync::Arc::new(move |src, _dst| {
            let _ = fs::remove_file(src);
            if fs::write(src, &corrupt_for_pub).is_ok() {
                if let Ok(m) = fs::metadata(src) {
                    let mut p = m.permissions();
                    p.set_mode(0o444);
                    let _ = fs::set_permissions(src, p);
                }
            }
        }));
        let pub_race_res =
            publish_verified_durable_blob(&cas_path, &pub_dst, &bh, valid_bytes.len() as u64, &[]);
        clear_before_blob_install_hook();
        assert!(
            pub_race_res.is_err(),
            "publish_verified_durable_blob must reject same-length replacement before staging"
        );
        assert!(!pub_dst.exists());

        // 4. P1 retained-writable-descriptor isolation across verification-to-rename AND after return:
        //    Hold an already-open writable descriptor on an externally supplied `0o444` source file
        //    (and even forge `user.*` xattrs or test `ensure_blob_file` reuse), mutate same-length
        //    bytes BOTH inside `AFTER_BLOB_VERIFY_BEFORE_RENAME_HOOK` (after verification, before
        //    rename) AND again after successful return. Neither `publish_verified_durable_blob`,
        //    `install_verified_blob_to_path`, nor `ensure_blob_file` may expose the destination to
        //    mutations through that retained writable fd.
        {
            use std::io::{Seek, Write};
            let orig_b = b"verified-immutable-payload-0001".to_vec();
            let mut mutated_b1 = orig_b.clone();
            mutated_b1[0] ^= 0x55;
            let mut mutated_b2 = orig_b.clone();
            mutated_b2[1] ^= 0xAA;
            let orig_hash = blake3::hash(&orig_b).to_hex().to_string();

            let forge_xattr_and_ro = |f: &File, p: &Path, h: &str| -> Result<()> {
                #[cfg(target_os = "linux")]
                unsafe {
                    use std::os::unix::io::AsRawFd;
                    const FORGED_XATTR: &[u8] = b"user.turbo_lean.cas_immutable\0";
                    let _ = libc::fsetxattr(
                        f.as_raw_fd(),
                        FORGED_XATTR.as_ptr().cast(),
                        h.as_bytes().as_ptr().cast(),
                        h.len(),
                        0,
                    );
                }
                #[cfg(target_os = "macos")]
                unsafe {
                    use std::os::unix::io::AsRawFd;
                    const FORGED_XATTR: &[u8] = b"user.turbo_lean.cas_immutable\0";
                    let _ = libc::fsetxattr(
                        f.as_raw_fd(),
                        FORGED_XATTR.as_ptr().cast(),
                        h.as_bytes().as_ptr().cast(),
                        h.len(),
                        0,
                        0,
                    );
                }
                let mut ro = fs::metadata(p)?.permissions();
                ro.set_mode(0o444);
                fs::set_permissions(p, ro)?;
                Ok(())
            };

            // 4a. `publish_verified_durable_blob`: external `0o444` source carrying forged
            //     `user.turbo_lean.cas_immutable` xattr + retained writable fd.
            let ext_src = dir.join("external_shared_src.olean");
            let retained_fd = std::sync::Arc::new(std::sync::Mutex::new(
                OpenOptions::new()
                    .create(true)
                    .truncate(true)
                    .read(true)
                    .write(true)
                    .open(&ext_src)?,
            ));
            {
                let mut f = retained_fd.lock().unwrap();
                f.write_all(&orig_b)?;
                forge_xattr_and_ro(&f, &ext_src, &orig_hash)?;
            }

            let fd_in_hook = std::sync::Arc::clone(&retained_fd);
            let m1_for_hook = mutated_b1.clone();
            set_after_blob_verify_before_rename_hook(std::sync::Arc::new(move |_s, _d| {
                if let Ok(mut f) = fd_in_hook.lock() {
                    let _ = f.seek(std::io::SeekFrom::Start(0));
                    let _ = f.write_all(&m1_for_hook);
                }
            }));
            let isolated_cas_dst = dir.join("isolated_cas_dst").join(&orig_hash);
            fs::create_dir_all(isolated_cas_dst.parent().unwrap())?;
            let pub_ino = publish_verified_durable_blob(
                &ext_src,
                &isolated_cas_dst,
                &orig_hash,
                orig_b.len() as u64,
                &[],
            )?;
            clear_after_blob_verify_before_rename_hook();
            assert_ne!(
                pub_ino as u64,
                fs::metadata(&ext_src)?.ino(),
                "publish_verified_durable_blob must allocate an independent inode even when external 0o444 source carries forged xattr"
            );
            assert_eq!(
                fs::read(&isolated_cas_dst)?,
                orig_b,
                "mutation between verification and rename via retained writable fd must not affect published CAS blob"
            );
            {
                let mut f = retained_fd.lock().unwrap();
                f.seek(std::io::SeekFrom::Start(0))?;
                f.write_all(&mutated_b2)?;
            }
            assert_eq!(
                fs::read(&isolated_cas_dst)?,
                orig_b,
                "mutation after return via retained writable fd must not affect published CAS blob"
            );

            // 4b. `install_verified_blob_to_path`: external `0o444` source carrying forged
            //     `user.turbo_lean.cas_immutable` xattr + retained writable fd targeting a
            //     package/non-mutable destination path.
            let ext_pkg_src = dir.join("external_pkg_src.olean");
            let pkg_fd = std::sync::Arc::new(std::sync::Mutex::new(
                OpenOptions::new()
                    .create(true)
                    .truncate(true)
                    .read(true)
                    .write(true)
                    .open(&ext_pkg_src)?,
            ));
            {
                let mut f = pkg_fd.lock().unwrap();
                f.write_all(&orig_b)?;
                forge_xattr_and_ro(&f, &ext_pkg_src, &orig_hash)?;
            }

            let pkg_fd_hook = std::sync::Arc::clone(&pkg_fd);
            let m1_pkg = mutated_b1.clone();
            set_after_blob_verify_before_rename_hook(std::sync::Arc::new(move |_s, _d| {
                if let Ok(mut f) = pkg_fd_hook.lock() {
                    let _ = f.seek(std::io::SeekFrom::Start(0));
                    let _ = f.write_all(&m1_pkg);
                }
            }));
            let pkg_dst =
                dir.join("wt_pkg/.lake/packages/dep/.lake/build/lib/lean/Dep/Target.olean");
            fs::create_dir_all(pkg_dst.parent().unwrap())?;
            install_verified_blob_to_path(&ext_pkg_src, &pkg_dst, &orig_hash, orig_b.len() as u64)?;
            clear_after_blob_verify_before_rename_hook();
            assert_ne!(
                fs::metadata(&pkg_dst)?.ino(),
                fs::metadata(&ext_pkg_src)?.ino(),
                "install_verified_blob_to_path must isolate forged-xattr 0o444 source into a fresh inode"
            );
            assert_eq!(fs::read(&pkg_dst)?, orig_b);
            {
                let mut f = pkg_fd.lock().unwrap();
                f.seek(std::io::SeekFrom::Start(0))?;
                f.write_all(&mutated_b2)?;
            }
            assert_eq!(
                fs::read(&pkg_dst)?,
                orig_b,
                "post-install write through retained source fd must leave installed artifact intact"
            );

            // 4c. `ensure_blob_file`: pre-planted `0o444` destination carrying forged
            //     `user.turbo_lean.cas_immutable` xattr + retained writable fd must be replaced
            //     with a fresh store-owned inode rather than reused.
            let pre_dest = dir.join("blobs").join(&orig_hash[..2]).join(&orig_hash);
            fs::create_dir_all(pre_dest.parent().unwrap())?;
            let mut pre_rw = OpenOptions::new()
                .create(true)
                .truncate(true)
                .read(true)
                .write(true)
                .open(&pre_dest)?;
            pre_rw.write_all(&orig_b)?;
            forge_xattr_and_ro(&pre_rw, &pre_dest, &orig_hash)?;
            let pre_ino = pre_rw.metadata()?.ino();
            let (ensured_ino, _) = ensure_blob_file(&dir, &pre_dest, &orig_hash, &orig_b, false)?;
            assert_ne!(
                ensured_ino as u64, pre_ino,
                "ensure_blob_file must replace pre-planted 0o444 forged-xattr destination inode"
            );
            pre_rw.seek(std::io::SeekFrom::Start(0))?;
            pre_rw.write_all(&mutated_b2)?;
            assert_eq!(
                fs::read(&pre_dest)?,
                orig_b,
                "ensure_blob_file must isolate destination against retained writable fd even with forged xattr + 0o444"
            );

            // 4d. Sealed-then-failed staging unregistration + inode recycling defense:
            //     Verify that a live exclusively created inode keeps a pinned O_RDONLY fd in the
            //     registry (preventing kernel inode recycling while registered), and that failed
            //     publications in BOTH `stage_and_publish_durable_ext` and `install_blob_to_path_checked`
            //     explicitly `unseal_cas_inode`, so even if the kernel later recycles `(dev, ino)`
            //     with matching owner-controlled `(mtime, size, hash)` and a retained writable fd,
            //     `is_exclusively_created_immutable_cas_inode` returns false and hardlink
            //     publication, installation, and reuse are all refused.
            #[cfg(unix)]
            {
                let ensured_meta = fs::metadata(&pre_dest)?;
                assert!(
                    is_exclusively_created_immutable_cas_inode(&ensured_meta, &orig_hash),
                    "freshly published store-owned CAS blob must be registered with live pinned fd"
                );
                {
                    let reg = exclusively_created_cas_registry()
                        .lock()
                        .unwrap_or_else(|e| e.into_inner());
                    let entry = reg
                        .entries
                        .get(&(ensured_meta.dev(), ensured_meta.ino()))
                        .expect("pinned registry entry must exist for published CAS blob");
                    let pin_fd = entry
                        .pinned_ro_fd
                        .as_ref()
                        .expect("fresh entry must retain open read-only fd");
                    let pin_m = pin_fd.metadata()?;
                    assert_eq!(
                        (pin_m.dev(), pin_m.ino()),
                        (ensured_meta.dev(), ensured_meta.ino())
                    );
                    #[cfg(target_os = "linux")]
                    {
                        use std::os::unix::io::AsRawFd;
                        let fl = unsafe { libc::fcntl(pin_fd.as_raw_fd(), libc::F_GETFL) };
                        assert_eq!(fl & libc::O_ACCMODE, libc::O_RDONLY);
                    }
                }

                // Force `stage_and_publish_durable_ext` to seal the staging inode, capture its
                // `(dev, ino, mtime, size)`, and then fail publication (`dest` is an existing dir -> EISDIR).
                let fail_stage_dir = dir.join("fail_stage_unseal");
                fs::create_dir_all(&fail_stage_dir)?;
                let blocking_dest_dir = dir.join("blocking_dest_is_dir");
                fs::create_dir_all(&blocking_dest_dir)?;
                let mut captured_sealed: Option<fs::Metadata> = None;
                let stage_fail_res = stage_and_publish_durable_ext(
                    None,
                    &fail_stage_dir,
                    "unseal_probe",
                    0o444,
                    Some(&orig_hash),
                    &blocking_dest_dir,
                    &[],
                    |f| f.write_all(&orig_b),
                    |f, staging_p, dst_p| {
                        let m = f.metadata()?;
                        assert!(
                            is_exclusively_created_immutable_cas_inode(&m, &orig_hash),
                            "staging inode must be registered right after seal"
                        );
                        captured_sealed = Some(m);
                        fs::rename(staging_p, dst_p)
                    },
                );
                assert!(stage_fail_res.is_err(), "rename onto directory must fail");
                let old_meta = captured_sealed.expect("publish closure must have run after seal");
                assert!(
                    !is_exclusively_created_immutable_cas_inode(&old_meta, &orig_hash),
                    "failed stage_and_publish_durable_ext must unseal staging inode immediately"
                );
                assert!(
                    !exclusively_created_cas_registry()
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .entries
                        .contains_key(&(old_meta.dev(), old_meta.ino())),
                    "registry must drop failed staging entry and its pinned fd"
                );

                // Force `install_verified_blob_to_path` (stage-copy fallback from unstamped `ext_src`)
                // to seal `tmp_dst` and fail rename onto a directory, verifying `tmp_dst` is also unsealed.
                // The registry is process-global and tests run in parallel, so its total length moves
                // whenever another test seals or unseals an inode. Compare only the keys sealed for
                // `orig_hash`, a payload no other test uses.
                let blocking_install_dir =
                    dir.join("wt_pkg/.lake/packages/dep/.lake/build/lib/lean/Dep/DirDest.olean");
                fs::create_dir_all(&blocking_install_dir)?;
                let sealed_keys_for_orig_hash = || -> std::collections::HashSet<(u64, u64)> {
                    exclusively_created_cas_registry()
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .entries
                        .iter()
                        .filter(|(_, e)| e.expected_hash == orig_hash)
                        .map(|(k, _)| *k)
                        .collect()
                };
                let sealed_before = sealed_keys_for_orig_hash();
                {
                    let mut f = retained_fd.lock().unwrap();
                    f.seek(std::io::SeekFrom::Start(0))?;
                    f.write_all(&orig_b)?;
                }
                assert!(
                    install_verified_blob_to_path(
                        &ext_src,
                        &blocking_install_dir,
                        &orig_hash,
                        orig_b.len() as u64
                    )
                    .is_err(),
                    "install onto directory must fail"
                );
                let leaked: Vec<(u64, u64)> = sealed_keys_for_orig_hash()
                    .difference(&sealed_before)
                    .copied()
                    .collect();
                assert!(
                    leaked.is_empty(),
                    "failed install_blob_to_path_checked must unseal its temporary staged inode (leaked {leaked:?})"
                );

                // Attempt to recycle `old_meta.ino()` in the same filesystem (`fail_stage_dir`), or
                // test against the replacement candidate with forged identical `(mtime, size, hash)`
                // and a retained writable fd.
                let recycle_dir = dir.join("recycle_probe");
                fs::create_dir_all(&recycle_dir)?;
                let mut replacement_path = recycle_dir.join("candidate_0.olean");
                let mut replacement_rw: Option<File> = None;
                for idx in 0..256usize {
                    let cand = recycle_dir.join(format!("candidate_{idx}.olean"));
                    let mut rf = OpenOptions::new()
                        .create(true)
                        .truncate(true)
                        .read(true)
                        .write(true)
                        .open(&cand)?;
                    if rf.metadata()?.ino() == old_meta.ino() || idx == 255 {
                        rf.write_all(&orig_b)?;
                        forge_xattr_and_ro(&rf, &cand, &orig_hash)?;
                        unsafe {
                            use std::os::unix::io::AsRawFd;
                            let ts = [
                                libc::timespec {
                                    tv_sec: old_meta.atime(),
                                    tv_nsec: old_meta.atime_nsec() as _,
                                },
                                libc::timespec {
                                    tv_sec: old_meta.mtime(),
                                    tv_nsec: old_meta.mtime_nsec() as _,
                                },
                            ];
                            let _ = libc::futimens(rf.as_raw_fd(), ts.as_ptr());
                        }
                        replacement_path = cand;
                        replacement_rw = Some(rf);
                        break;
                    }
                    drop(rf);
                    let _ = fs::remove_file(&cand);
                }
                let mut rep_rw = replacement_rw.unwrap();
                let rep_meta = fs::metadata(&replacement_path)?;
                assert_eq!(rep_meta.len(), old_meta.len());
                assert!(
                    !is_exclusively_created_immutable_cas_inode(&rep_meta, &orig_hash),
                    "replacement file (even with recycled ino + matching mtime/size/hash + forged xattr) must be rejected"
                );

                // Hardlink publication, package installation, and `ensure_blob_file` reuse must all
                // refuse to share `replacement_path`'s inode, isolating against writes on `rep_rw`.
                let rec_pub_dst = dir.join("recycled_pub_dst").join(&orig_hash);
                fs::create_dir_all(rec_pub_dst.parent().unwrap())?;
                let rec_pub_ino = publish_verified_durable_blob(
                    &replacement_path,
                    &rec_pub_dst,
                    &orig_hash,
                    orig_b.len() as u64,
                    &[],
                )?;
                assert_ne!(rec_pub_ino as u64, rep_meta.ino());

                let rec_pkg_dst = dir
                    .join("wt_pkg/.lake/packages/dep/.lake/build/lib/lean/Dep/RecycledPkg.olean");
                install_verified_blob_to_path(
                    &replacement_path,
                    &rec_pkg_dst,
                    &orig_hash,
                    orig_b.len() as u64,
                )?;
                assert_ne!(fs::metadata(&rec_pkg_dst)?.ino(), rep_meta.ino());

                let rec_reuse_dst = dir.join("recycled_reuse_dst").join(&orig_hash);
                fs::create_dir_all(rec_reuse_dst.parent().unwrap())?;
                fs::hard_link(&replacement_path, &rec_reuse_dst)?;
                let (rec_ensured_ino, _) =
                    ensure_blob_file(&dir, &rec_reuse_dst, &orig_hash, &orig_b, false)?;
                assert_ne!(rec_ensured_ino as u64, rep_meta.ino());

                rep_rw.seek(std::io::SeekFrom::Start(0))?;
                rep_rw.write_all(&mutated_b2)?;
                assert_eq!(fs::read(&rec_pub_dst)?, orig_b);
                assert_eq!(fs::read(&rec_pkg_dst)?, orig_b);
                assert_eq!(fs::read(&rec_reuse_dst)?, orig_b);

                // Verify FD pin window stays bounded at `cap` while tracking all entries losslessly:
                use std::os::unix::fs::OpenOptionsExt;
                let cap = exclusively_created_cas_registry_max_entries();
                let evict_dir = dir.join("evict_cap_probe");
                fs::create_dir_all(&evict_dir)?;
                let mut evict_keys = Vec::with_capacity(cap + 4);
                let (mut oldest_meta, mut newest_meta) = (None, None);
                for idx in 0..(cap + 4) {
                    let p = evict_dir.join(format!("ev_{idx}.bin"));
                    let mut ef = OpenOptions::new().create_new(true).read(true).write(true).mode(0o600).open(&p)?;
                    ef.write_all(&orig_b)?;
                    evict_keys.push(seal_exclusively_created_cas_inode(None, &ef, &p, 0o444, &orig_hash)?);
                    if idx == 0 { oldest_meta = Some(ef.metadata()?); }
                    if idx == cap + 3 { newest_meta = Some(ef.metadata()?); }
                }
                let (pinned_fds, all_present) = {
                    let reg = exclusively_created_cas_registry().lock().unwrap_or_else(|e| e.into_inner());
                    (reg.pinned_fds, evict_keys.iter().all(|k| reg.entries.contains_key(k)))
                };
                assert!(pinned_fds <= cap, "open pinned FDs must remain bounded by cap");
                #[cfg(target_os = "linux")]
                {
                    assert!(all_present && is_exclusively_created_immutable_cas_inode(oldest_meta.as_ref().unwrap(), &orig_hash));
                }
                assert!(is_exclusively_created_immutable_cas_inode(newest_meta.as_ref().unwrap(), &orig_hash));
                for (d, i) in evict_keys { unseal_cas_inode(d, i); }
            }
        }

        let _ = fs::remove_dir_all(&shm_root);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_kernel_replayed_oleans_table_and_v2_migration() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_replay_authority_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");
        fs::create_dir_all(&cache_dir)?;

        // Simulate a v2 DB before `kernel_replayed_oleans` existed.
        {
            let conn = Connection::open(cache_dir.join("state.db"))?;
            conn.execute_batch(
                "PRAGMA journal_mode = WAL;
                 CREATE TABLE blobs (blob_hash TEXT PRIMARY KEY, size_bytes INTEGER NOT NULL, ref_count INTEGER NOT NULL DEFAULT 0, pin_level INTEGER NOT NULL DEFAULT 0, last_accessed INTEGER NOT NULL);
                 PRAGMA user_version = 2;",
            )?;
        }

        let store = TurboStore::open(Some(&cache_dir))?;
        let uv: i64 = store
            .conn
            .query_row("PRAGMA user_version;", [], |r| r.get(0))?;
        assert_eq!(uv, STATE_DB_SCHEMA_VERSION);
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc1", &[]));
        assert!(store
            .record_kernel_replayed_olean("", "env1", 2, "tc1", "M", &[])
            .is_err());
        assert!(store
            .record_kernel_replayed_olean("dig1", "", 2, "tc1", "M", &[])
            .is_err());
        assert!(store
            .record_kernel_replayed_olean("dig1", "env1", 0, "tc1", "M", &[])
            .is_err());
        assert!(store
            .record_kernel_replayed_olean("dig1", "env1", 2, "", "M", &[])
            .is_err());

        store.record_kernel_replayed_olean("dig1", "env1", 2, "tc1", "Dep.Good", &[])?;
        assert!(store.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc1", &[]));
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig2", "env1", 2, "tc1", &[]));
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig1", "env2", 2, "tc1", &[]));
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 1, "tc1", &[]));
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 3, "tc1", &[]));
        assert!(!store.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc2", &[]));

        // Raw SQLite row insertion into `kernel_replayed_oleans` OR `kernel_replayed_oleans_auth`
        // without the secret `.verifier_replay_hmac_key` MAC is never accepted.
        store.conn.execute(
            "INSERT INTO kernel_replayed_oleans (artifact_digest, replay_version, toolchain_hash, module_name, verified_at)
             VALUES ('raw_legacy_dig', 2, 'tc1', 'Forged', 1)",
            [],
        )?;
        assert!(!store.has_kernel_replayed_olean("Forged", "raw_legacy_dig", "env1", 2, "tc1", &[]));
        store.conn.execute(
            "INSERT INTO kernel_replayed_oleans_auth (artifact_digest, environment_digest, replay_version, toolchain_hash, module_name, replay_mac, verified_at)
             VALUES ('raw_forged_dig', 'env1', 2, 'tc1', 'Forged', '0000000000000000000000000000000000000000000000000000000000000000', 1)",
            [],
        )?;
        assert!(!store.has_kernel_replayed_olean("Forged", "raw_forged_dig", "env1", 2, "tc1", &[]));

        // Checkout-local / disallowed store root is never granted replay authority even with a valid MAC.
        assert!(!store.has_kernel_replayed_olean(
            "Dep.Good",
            "dig1",
            "env1",
            2,
            "tc1",
            std::slice::from_ref(&tmp_dir)
        ));

        let ro = TurboStore::open(Some(&cache_dir))?;
        assert!(ro.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc1", &[]));

        // Permissive key mode (`0644`) or missing key invalidates MAC verification and forces replay.
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let key_path = cache_dir.join(VERIFIER_REPLAY_HMAC_KEY_FILENAME);
            fs::set_permissions(&key_path, fs::Permissions::from_mode(0o644))?;
            assert!(!ro.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc1", &[]));
            fs::set_permissions(&key_path, fs::Permissions::from_mode(0o600))?;
            assert!(ro.has_kernel_replayed_olean("Dep.Good", "dig1", "env1", 2, "tc1", &[]));
        }

        let key = store.load_verified_replay_hmac_key(&[]).expect("hmac key");
        assert!(!store.has_kernel_audited_olean_with_key(&key, "Root.Good", "dig1", "env1", 2, "tc1", "pol1"));
        store.record_kernel_audited_olean("dig1", "env1", 2, "tc1", "pol1", "Root.Good", &[])?;
        assert!(store.has_kernel_audited_olean_with_key(&key, "Root.Good", "dig1", "env1", 2, "tc1", "pol1"));
        assert!(!store.has_kernel_audited_olean_with_key(&key, "Root.Good", "dig1", "env1", 2, "tc1", "pol2"));
        store.conn.execute(
            "INSERT INTO kernel_audited_oleans_auth (artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest, module_name, audit_mac, verified_at)
             VALUES ('forged_aud', 'env1', 2, 'tc1', 'pol1', 'Forged', '0000000000000000000000000000000000000000000000000000000000000000', 1)",
            [],
        )?;
        assert!(!store.has_kernel_audited_olean_with_key(
            &key,
            "Forged",
            "forged_aud",
            "env1",
            2,
            "tc1",
            "pol1"
        ));

        drop(ro);
        drop(store);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn authority_lookups_bulk_load_once_per_batch() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_authority_bulk_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let cache_dir = tmp_dir.join("cache");
        fs::create_dir_all(&cache_dir)?;
        let store = TurboStore::open(Some(&cache_dir))?;
        const N: usize = 500;
        for i in 0..N {
            store.record_kernel_replayed_olean(&format!("d{i}"), "env", 2, "tc", &format!("M{i}"), &[])?;
            if i % 2 == 0 {
                store.record_kernel_audited_olean(&format!("d{i}"), "env", 2, "tc", "pol", "M", &[])?;
            }
        }
        let key = store.load_verified_replay_hmac_key(&[]).expect("hmac key");
        store.reset_authority_snapshot();
        let q0 = store.authority_sql_queries();
        for i in 0..N {
            let d = format!("d{i}");
            assert!(store.has_kernel_replayed_olean_with_key(&key, &format!("M{i}"), &d, "env", 2, "tc"));
            assert!(!store.has_kernel_replayed_olean_with_key(&key, &format!("M{i}"), &d, "env2", 2, "tc"));
            assert_eq!(store.has_kernel_audited_olean_with_key(&key, "M", &d, "env", 2, "tc", "pol"), i % 2 == 0);
            assert!(!store.has_kernel_audited_olean_with_key(&key, "M", &d, "env", 2, "tc", "pol2"));
        }
        // N = 500 modules, 4 lookups each: the threshold's single-row SELECTs plus one bulk load.
        let bulk = u64::from(AUTHORITY_SNAPSHOT_THRESHOLD) + 2;
        assert_eq!(store.authority_sql_queries() - q0, bulk);
        // Rows are filtered by version and toolchain, and a wrong key matches no MAC.
        assert!(!store.has_kernel_replayed_olean_with_key(&key, "M1", "d1", "env", 3, "tc"));
        assert!(!store.has_kernel_replayed_olean_with_key(&[7u8; 32], "M1", "d1", "env", 2, "tc"));
        // A row this process records in the batch is seen without another query.
        let q1 = store.authority_sql_queries();
        store.record_kernel_replayed_olean("new", "env", 2, "tc", "New", &[])?;
        store.record_kernel_audited_olean("new", "env", 2, "tc", "pol", "New", &[])?;
        assert!(store.has_kernel_replayed_olean_with_key(&key, "New", "new", "env", 2, "tc"));
        assert!(store.has_kernel_audited_olean_with_key(&key, "New", "new", "env", 2, "tc", "pol"));
        assert_eq!(store.authority_sql_queries(), q1);
        // A forged row is loaded by the next batch but its MAC is refused.
        store.conn.execute(
            "INSERT INTO kernel_replayed_oleans_auth (artifact_digest, environment_digest, replay_version, toolchain_hash, module_name, replay_mac, verified_at)
             VALUES ('forged', 'env', 2, 'tc', 'F', '00', 1)",
            [],
        )?;
        store.reset_authority_snapshot();
        for i in 0..=AUTHORITY_SNAPSHOT_THRESHOLD as usize {
            assert!(store.has_kernel_replayed_olean_with_key(&key, &format!("M{i}"), &format!("d{i}"), "env", 2, "tc"));
        }
        assert!(!store.has_kernel_replayed_olean_with_key(&key, "F", "forged", "env", 2, "tc"));
        assert_eq!(store.authority_sql_queries() - q1, bulk);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    /// H-C3a-01: authority rows are keyed and MAC-bound by module name.
    #[test]
    fn authority_rows_bind_module_name() -> Result<()> {
        let (dir, store) = tmp_store("authority_name_binding")?;
        let (a, e, v, tc) = ("11".repeat(32), "22".repeat(32), 2u32, "tc");
        assert!(store.record_kernel_replayed_olean(&a, &e, v, tc, "A.M", &[])?);
        assert!(store.record_kernel_audited_olean(&a, &e, v, tc, "pol", "A.M", &[])?);
        let key = store.load_verified_replay_hmac_key(&[]).expect("hmac key");
        let replayed = |s: &TurboStore, m: &str| s.has_kernel_replayed_olean_with_key(&key, m, &a, &e, v, tc);
        let audited = |s: &TurboStore, m: &str| s.has_kernel_audited_olean_with_key(&key, m, &a, &e, v, tc, "pol");
        // Identical digest tuple, different name: no authority, through single-row SELECTs and
        // through the bulk-loaded batch snapshot alike.
        for _ in 0..=AUTHORITY_SNAPSHOT_THRESHOLD {
            assert!(replayed(&store, "A.M") && audited(&store, "A.M"));
            assert!(!replayed(&store, "B.M") && !audited(&store, "B.M"));
        }
        // Recording the second name adds a row instead of overwriting the first name's.
        assert!(store.record_kernel_replayed_olean(&a, &e, v, tc, "B.M", &[])?);
        assert!(store.record_kernel_audited_olean(&a, &e, v, tc, "pol", "B.M", &[])?);
        store.reset_authority_snapshot();
        assert!(replayed(&store, "A.M") && audited(&store, "A.M"));
        assert!(replayed(&store, "B.M") && audited(&store, "B.M"));
        let count = |t: &str| -> i64 {
            store.conn.query_row(&format!("SELECT COUNT(*) FROM {t}"), [], |r| r.get(0)).unwrap()
        };
        assert_eq!((count("kernel_replayed_oleans_auth"), count("kernel_audited_oleans_auth")), (2, 2));
        // Changing only the stored name invalidates the row under both names.
        for t in ["kernel_replayed_oleans_auth", "kernel_audited_oleans_auth"] {
            store.conn.execute(&format!("UPDATE {t} SET module_name = 'C.M' WHERE module_name = 'A.M'"), [])?;
        }
        store.reset_authority_snapshot();
        assert!(!replayed(&store, "A.M") && !audited(&store, "A.M"));
        assert!(!replayed(&store, "C.M") && !audited(&store, "C.M"));
        assert!(replayed(&store, "B.M") && audited(&store, "B.M"));
        // A legacy (v2, digest-tuple-only) MAC made with the real key is not trusted either.
        let mut msg = b"turbo-lean-verifier-replay-mac-v2\n".to_vec();
        for part in [crate::TURBO_LEAN_BUILD_EPOCH, &a, &e] {
            msg.extend_from_slice(&(part.len() as u64).to_le_bytes());
            msg.extend_from_slice(part.as_bytes());
        }
        msg.extend_from_slice(&v.to_le_bytes());
        msg.extend_from_slice(&(tc.len() as u64).to_le_bytes());
        msg.extend_from_slice(tc.as_bytes());
        let legacy_mac = blake3::keyed_hash(&key, &msg).to_hex().to_string();
        store.conn.execute(
            "INSERT INTO kernel_replayed_oleans_auth (module_name, artifact_digest, environment_digest, replay_version, toolchain_hash, replay_mac, verified_at)
             VALUES ('L.M', ?1, ?2, ?3, ?4, ?5, 1)",
            params![a, e, i64::from(v), tc, legacy_mac],
        )?;
        store.reset_authority_snapshot();
        assert!(!replayed(&store, "L.M"));
        // Export carries exactly the rows whose name-bound MAC verifies.
        let names = |rows: Vec<crate::pack::AttestedOleanReplay>| -> Vec<String> {
            rows.into_iter().map(|r| r.module_name).collect()
        };
        assert_eq!(names(store.export_verified_kernel_replayed_oleans(&[])?), ["B.M"]);
        let audit_rows = store.export_verified_kernel_audited_oleans(tc, v, &[])?;
        assert_eq!(audit_rows.iter().map(|r| r.0.as_str()).collect::<Vec<_>>(), ["B.M"]);
        // An attested import binds the attested name only.
        let (dst_dir, mut dst) = tmp_store("authority_name_binding_dst")?;
        let att = crate::pack::AttestedOleanReplay {
            artifact_digest: "33".repeat(32),
            environment_digest: "44".repeat(32),
            replay_version: crate::zygote::ZYGOTE_REPLAY_VERSION,
            toolchain_hash: "tc_ok".into(),
            module_name: "Dep.X".into(),
        };
        let unnamed = crate::pack::AttestedOleanReplay { module_name: String::new(), ..att.clone() };
        let allowed = std::collections::HashSet::from(["tc_ok".to_string()]);
        assert_eq!(dst.import_attested_replayed_oleans(&[att.clone(), unnamed], "trusted", &allowed, &[])?, 1);
        let has = |m: &str| dst.has_kernel_replayed_olean(m, &att.artifact_digest, &att.environment_digest, att.replay_version, "tc_ok", &[]);
        assert!(has("Dep.X") && !has("Dep.Y") && !has(""));
        drop((store, dst));
        fs::remove_dir_all(dir)?;
        fs::remove_dir_all(dst_dir)?;
        Ok(())
    }

    /// H-C3a-06: a batch is published whole or not at all, and a declining store reports it.
    #[test]
    fn install_authority_rows_is_all_or_nothing() -> Result<()> {
        let (dir, store) = tmp_store("authority_install_atomic")?;
        let row = |m: &'static str, p: Option<&'static str>| AuthorityRow {
            module_name: m,
            artifact_digest: "aa",
            environment_digest: "ee",
            replay_version: 2,
            toolchain_hash: "tc",
            policy_digest: p,
        };
        let rows = [row("M.A", None), row("M.A", Some("pol")), row("M.B", None), row("M.B", Some(""))];
        let count = |t: &str| -> i64 {
            store.conn.query_row(&format!("SELECT COUNT(*) FROM {t}"), [], |r| r.get(0)).unwrap()
        };
        let counts = || (count("kernel_replayed_oleans_auth"), count("kernel_audited_oleans_auth"));
        // A malformed (unnamed) row fails the whole batch before anything is written.
        let mut bad = rows;
        bad[3].module_name = "";
        assert!(store.install_authority_rows(&bad, &[]).is_err());
        assert_eq!(counts(), (0, 0));
        // A store inside a disallowed root declines: nothing written, `None` reported.
        let inside = std::slice::from_ref(&dir);
        assert_eq!(store.install_authority_rows(&rows, inside)?, None);
        assert!(!store.record_kernel_replayed_olean("aa", "ee", 2, "tc", "M.A", inside)?);
        assert!(!store.record_kernel_audited_olean("aa", "ee", 2, "tc", "pol", "M.A", inside)?);
        assert_eq!(counts(), (0, 0));
        // Interrupted after a replay row and before the audit rows: rolled back entirely.
        for after in [1, 3] {
            AUTHORITY_INSTALL_FAULT.with(|f| f.set(Some(AuthorityInstallFault::FailAfter(after))));
            let res = store.install_authority_rows(&rows, &[]);
            AUTHORITY_INSTALL_FAULT.with(|f| f.set(None));
            assert!(res.is_err());
            assert_eq!(counts(), (0, 0), "fault after {after} rows");
        }
        // Success counts the rows actually written; a repeat refreshes the same rows.
        assert_eq!(store.install_authority_rows(&rows, &[])?, Some((2, 2)));
        assert_eq!(store.install_authority_rows(&rows, &[])?, Some((2, 2)));
        assert_eq!(counts(), (2, 2));
        let key = store.load_verified_replay_hmac_key(&[]).unwrap();
        assert!(rows.iter().all(|r| store.has_authority_row_with_key(&key, r)));
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    /// H-C3a-01 migration: v8 authority tables (no name in key or MAC) are dropped and recreated;
    /// the rest of the store is kept.
    #[test]
    fn sqlite_v8_to_v9_migration_drops_unnamed_authority_rows_only() -> Result<()> {
        let (dir, store) = tmp_store("authority_v8_v9")?;
        store.put_lake_env("proj_v8", &HashMap::from([("LEAN_PATH".to_string(), "kept".to_string())]))?;
        store.record_kernel_replayed_olean("aa", "ee", 2, "tc", "Old.M", &[])?;
        store.conn.execute_batch(
            "DROP TABLE kernel_replayed_oleans_auth;
             DROP TABLE kernel_audited_oleans_auth;
             CREATE TABLE kernel_replayed_oleans_auth (
                 artifact_digest TEXT NOT NULL, environment_digest TEXT NOT NULL, replay_version INTEGER NOT NULL,
                 toolchain_hash TEXT NOT NULL, module_name TEXT NOT NULL DEFAULT '', replay_mac TEXT NOT NULL,
                 verified_at INTEGER NOT NULL, PRIMARY KEY (artifact_digest, environment_digest, replay_version, toolchain_hash));
             CREATE TABLE kernel_audited_oleans_auth (
                 artifact_digest TEXT NOT NULL, environment_digest TEXT NOT NULL, replay_version INTEGER NOT NULL,
                 toolchain_hash TEXT NOT NULL, policy_digest TEXT NOT NULL, module_name TEXT NOT NULL DEFAULT '',
                 audit_mac TEXT NOT NULL, verified_at INTEGER NOT NULL,
                 PRIMARY KEY (artifact_digest, environment_digest, replay_version, toolchain_hash, policy_digest));
             INSERT INTO kernel_replayed_oleans_auth VALUES ('aa', 'ee', 2, 'tc', 'Old.M', 'mac', 1);
             PRAGMA user_version = 8;",
        )?;
        drop(store);
        let migrated = TurboStore::open(Some(&dir))?;
        let uv: i64 = migrated.conn.query_row("PRAGMA user_version;", [], |r| r.get(0))?;
        assert_eq!(uv, STATE_DB_SCHEMA_VERSION);
        assert!(migrated.get_lake_env("proj_v8")?.is_some(), "v8 -> v9 keeps non-authority caches");
        let n: i64 = migrated.conn.query_row("SELECT COUNT(*) FROM kernel_replayed_oleans_auth", [], |r| r.get(0))?;
        assert_eq!(n, 0);
        assert!(!migrated.has_kernel_replayed_olean("Old.M", "aa", "ee", 2, "tc", &[]));
        // The new key admits one digest tuple under two names.
        assert!(migrated.record_kernel_replayed_olean("aa", "ee", 2, "tc", "One.M", &[])?);
        assert!(migrated.record_kernel_replayed_olean("aa", "ee", 2, "tc", "Two.M", &[])?);
        assert!(migrated.has_kernel_replayed_olean("One.M", "aa", "ee", 2, "tc", &[]));
        assert!(migrated.has_kernel_replayed_olean("Two.M", "aa", "ee", 2, "tc", &[]));
        drop(migrated);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn remote_fs_pragmas_disable_mmap_and_grow_page_cache() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_fs_pragmas_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let read = |remote: bool| -> Result<(i64, i64)> {
            let c = Connection::open(dir.join(format!("{remote}.db")))?;
            c.execute_batch(sqlite_tuning_pragmas(remote))?;
            let get = |p: &str| c.query_row(&format!("PRAGMA {p}"), [], |r| r.get::<_, i64>(0));
            Ok((get("mmap_size")?, get("cache_size")?))
        };
        assert_eq!(read(true)?, (0, -262144));
        assert_eq!(read(false)?, (268435456, -65536));
        assert_eq!(remote_fs_kind(Path::new("/proc")), None);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn test_sqlite_v7_to_v8_migration_clears_stale_epoch_state_and_binds_keys() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_v8_epoch_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");
        fs::create_dir_all(&cache_dir)?;

        let store = TurboStore::open(Some(&cache_dir))?;
        store.put_lake_env(
            "proj_v7",
            &HashMap::from([("LEAN_PATH".to_string(), "stale".to_string())]),
        )?;
        let sp = crate::splitter::split_lean_source("theorem t : 1 = 1 := rfl\n", &[]);
        store.batch_put_file_splits(&[("split_v7".to_string(), &sp)])?;
        store.record_kernel_replayed_olean("dig_v7", "env_v7", 2, "tc_v7", "Stale.Mod", &[])?;
        store.record_kernel_audited_olean(
            "dig_v7",
            "env_v7",
            2,
            "tc_v7",
            "pol_v7",
            "Stale.Mod",
            &[],
        )?;
        fs::write(cache_dir.join("file_splits.sst"), b"stale-sst")?;
        store.conn.execute_batch("PRAGMA user_version = 7;")?;
        drop(store);

        let migrated = TurboStore::open(Some(&cache_dir))?;
        let uv: i64 = migrated
            .conn
            .query_row("PRAGMA user_version;", [], |r| r.get(0))?;
        assert_eq!(uv, STATE_DB_SCHEMA_VERSION);
        assert!(migrated.get_lake_env("proj_v7")?.is_none());
        assert!(migrated
            .batch_get_file_splits(&["split_v7".to_string()])?
            .is_empty());
        assert!(!migrated.has_kernel_replayed_olean("Stale.Mod", "dig_v7", "env_v7", 2, "tc_v7", &[]));
        let key = migrated
            .load_verified_replay_hmac_key(&[])
            .expect("hmac key");
        assert!(!migrated
            .has_kernel_audited_olean_with_key(&key, "Stale.Mod", "dig_v7", "env_v7", 2, "tc_v7", "pol_v7"));
        assert!(!cache_dir.join("file_splits.sst").exists());
        assert!(cache_dir.join("staging").is_dir());
        assert!(template_shm_path()
            .0
            .to_string_lossy()
            .contains(crate::build_epoch_short()));
        drop(migrated);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn pre_panic_guard_decl_receipts_are_cache_misses() -> Result<()> {
        use crate::zygote::{ZYGOTE_REPLAY_VERSION as R, ZYGOTE_SCANNER_VERSION as S};

        let (dir, mut store) = tmp_store("panic_guard_receipts")?;
        let hash = "ab".repeat(32);
        for (scanner, replay, accepted) in [
            (5, 3, false),
            (5, R, false),
            (S, 3, false),
            (S, R, true),
        ] {
            let key = format!("receipt-{scanner}-{replay}");
            let bytes = serde_json::to_vec(&serde_json::json!({
                "decl": "App.t", "kernel_type_hash": hash,
                "scanner_version": scanner, "replay_version": replay,
            }))?;
            store.put_theorem_shard("tc", &key, "App.t", &bytes, 1)?;
            assert!(store.get_cached_action_no_hit_bump(&key, "trusted")?.is_some());
            assert_eq!(
                store.has_attested_decl_receipt(&key, "trusted", "App.t", &hash),
                accepted,
                "{key}"
            );
        }
        drop(store);
        fs::remove_dir_all(dir)?;
        Ok(())
    }

    #[test]
    fn pre_panic_guard_olean_authority_is_stale_locally_and_on_import() -> Result<()> {
        use crate::zygote::ZYGOTE_REPLAY_VERSION as CURRENT;

        let (src_dir, src) = tmp_store("panic_guard_src")?;
        let (dst_dir, mut dst) = tmp_store("panic_guard_dst")?;
        let art = "11".repeat(32);
        let env = "22".repeat(32);
        let tc = "ab".repeat(20);
        let allowed = std::collections::HashSet::from([tc.clone()]);
        let record = |version| -> Result<()> {
            src.record_kernel_replayed_olean(&art, &env, version, &tc, "Dep.M", &[])?;
            src.record_kernel_audited_olean(&art, &env, version, &tc, "policy", "Dep.M", &[])?;
            Ok(())
        };
        // Genuine v3 MACs over identical inputs must confer no current authority.
        record(3)?;
        let key = src.load_verified_replay_hmac_key(&[]).unwrap();
        let audited = |version| {
            src.has_kernel_audited_olean_with_key(&key, "Dep.M", &art, &env, version, &tc, "policy")
        };
        assert!(audited(3));
        assert!(src.has_kernel_replayed_olean("Dep.M", &art, &env, 3, &tc, &[]));
        let old = src.export_verified_kernel_replayed_oleans(&[])?;
        assert_eq!(old.len(), 1);
        assert_eq!(old[0].replay_version, 3);
        assert_eq!(dst.import_attested_replayed_oleans(&old, "trusted", &allowed, &[])?, 0);
        assert!(!dst.has_kernel_replayed_olean("Dep.M", &art, &env, 3, &tc, &[]));
        assert!(!dst.has_kernel_replayed_olean("Dep.M", &art, &env, CURRENT, &tc, &[]));
        assert!(!audited(CURRENT));
        assert!(!src.has_kernel_replayed_olean("Dep.M", &art, &env, CURRENT, &tc, &[]));

        record(CURRENT)?;
        assert!(audited(CURRENT));
        assert!(src.has_kernel_replayed_olean("Dep.M", &art, &env, CURRENT, &tc, &[]));
        let mixed = src.export_verified_kernel_replayed_oleans(&[])?;
        assert_eq!(mixed.len(), 2);
        assert_eq!(dst.import_attested_replayed_oleans(&mixed, "trusted", &allowed, &[])?, 1);
        assert!(dst.has_kernel_replayed_olean("Dep.M", &art, &env, CURRENT, &tc, &[]));
        assert!(!dst.has_kernel_replayed_olean("Dep.M", &art, &env, 3, &tc, &[]));
        drop((src, dst));
        fs::remove_dir_all(src_dir)?;
        fs::remove_dir_all(dst_dir)?;
        Ok(())
    }

    #[test]
    fn test_import_attested_replayed_oleans_names_the_entries_it_skips() -> Result<()> {
        use crate::pack::AttestedOleanReplay;
        use std::collections::HashSet;

        let current = crate::zygote::ZYGOTE_REPLAY_VERSION;
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_replay_skip_note_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");
        fs::create_dir_all(&cache_dir)?;
        let mut store = TurboStore::open(Some(&cache_dir))?;
        let allowed: HashSet<String> = HashSet::from(["tc_ok".to_string()]);
        let entry = |digest: &str, version: u32, toolchain: &str| AttestedOleanReplay {
            artifact_digest: digest.into(),
            environment_digest: "env".into(),
            replay_version: version,
            toolchain_hash: toolchain.into(),
            module_name: format!("Dep.{digest}"),
        };
        let _ = take_replay_skip_notes_for_test();

        // Every entry eligible: all install and there is nothing to say.
        let good = entry("good", current, "tc_ok");
        assert_eq!(
            store.import_attested_replayed_oleans(
                std::slice::from_ref(&good),
                "trusted",
                &allowed,
                &[]
            )?,
            1
        );
        assert!(store.has_kernel_replayed_olean("Dep.good", "good", "env", current, "tc_ok", &[]));
        assert!(take_replay_skip_notes_for_test().is_empty());

        // A mixed list: the eligible entry still installs, every other entry is named by reason.
        let empty_artifact = AttestedOleanReplay {
            artifact_digest: String::new(),
            ..entry("unused", current, "tc_ok")
        };
        let mixed = vec![
            good,
            entry("older", current - 1, "tc_ok"),
            entry("newer", current + 1, "tc_ok"),
            entry("foreign", current, "tc_foreign_0123456789abcdef"),
            entry("both", current + 1, "tc_foreign_fedcba9876543210"),
            empty_artifact,
        ];
        assert_eq!(
            store.import_attested_replayed_oleans(&mixed, "trusted", &allowed, &[])?,
            1
        );
        for (digest, version, toolchain) in [
            ("older", current - 1, "tc_ok"),
            ("newer", current + 1, "tc_ok"),
            ("foreign", current, "tc_foreign_0123456789abcdef"),
            ("both", current + 1, "tc_foreign_fedcba9876543210"),
            ("", current, "tc_ok"),
        ] {
            assert!(
                !store.has_kernel_replayed_olean(&format!("Dep.{digest}"), digest, "env", version, toolchain, &[]),
                "`{digest}` must not be installed"
            );
        }
        let notes = take_replay_skip_notes_for_test();
        assert_eq!(notes.len(), 1, "{notes:?}");
        let note = &notes[0];
        assert!(!note.contains('\n'), "{note}");
        assert!(
            note.contains("skipped 5 of 6 kernel-replay attestation(s)"),
            "{note}"
        );
        assert!(
            note.contains(&format!(
                "3 with replay_version {}, {} (this build accepts {current})",
                current - 1,
                current + 1
            )),
            "{note}"
        );
        assert!(
            note.contains(
                "2 with toolchain tc_foreign_0, tc_foreign_f (not installed on this host)"
            ),
            "{note}"
        );
        assert!(
            note.contains("1 with an empty digest or toolchain field"),
            "{note}"
        );

        // No Lean toolchain on the host: every entry is skipped through the same toolchain check.
        let none_installed: HashSet<String> = HashSet::new();
        assert_eq!(
            store.import_attested_replayed_oleans(&mixed[..1], "trusted", &none_installed, &[])?,
            0
        );
        let notes = take_replay_skip_notes_for_test();
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(
            notes[0].contains("skipped 1 of 1 kernel-replay attestation(s)"),
            "{}",
            notes[0]
        );
        assert!(
            notes[0].contains("1 with toolchain tc_ok (not installed on this host)"),
            "{}",
            notes[0]
        );

        // The note stays one line of printable text even when an attestation field is hostile.
        let hostile = entry("hostile", current, "evil\n\u{1b}[31mforged");
        assert_eq!(
            store.import_attested_replayed_oleans(
                std::slice::from_ref(&hostile),
                "trusted",
                &allowed,
                &[]
            )?,
            0
        );
        let notes = take_replay_skip_notes_for_test();
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(!notes[0].contains(['\n', '\u{1b}']), "{:?}", notes[0]);
        assert!(notes[0].contains("evil\\n\\u{1b}[31mfo"), "{:?}", notes[0]);

        drop(store);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }

    #[test]
    fn test_import_attested_replayed_oleans_note_fires_exactly_for_skipped_entries() -> Result<()> {
        use crate::pack::AttestedOleanReplay;
        use std::collections::HashSet;

        let current = crate::zygote::ZYGOTE_REPLAY_VERSION;
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_db_replay_skip_grid_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        let cache_dir = tmp_dir.join("cache");
        fs::create_dir_all(&cache_dir)?;
        let mut store = TurboStore::open(Some(&cache_dir))?;
        let installed: HashSet<String> = HashSet::from(["tc_ok".to_string()]);
        let none_installed: HashSet<String> = HashSet::new();
        let _ = take_replay_skip_notes_for_test();

        // One entry at a time over every combination of the fields the eligibility rule reads:
        // what installs must match the rule this import has always applied, and a note must be
        // printed for exactly the entries that do not install.
        let mut cases = 0usize;
        for allowed in [&installed, &none_installed] {
            for artifact_digest in ["", "art"] {
                for environment_digest in ["", "env"] {
                    for toolchain_hash in ["", "tc_ok", "tc_other"] {
                        for replay_version in [0, current - 1, current, current + 1] {
                            let entry = AttestedOleanReplay {
                                artifact_digest: artifact_digest.into(),
                                environment_digest: environment_digest.into(),
                                replay_version,
                                toolchain_hash: toolchain_hash.into(),
                                module_name: "Dep.Grid".into(),
                            };
                            let eligible = !entry.artifact_digest.is_empty()
                                && !entry.environment_digest.is_empty()
                                && entry.replay_version == current
                                && !entry.toolchain_hash.is_empty()
                                && allowed.contains(&entry.toolchain_hash);
                            let installed_count = store.import_attested_replayed_oleans(
                                std::slice::from_ref(&entry),
                                "trusted",
                                allowed,
                                &[],
                            )?;
                            let notes = take_replay_skip_notes_for_test();
                            assert_eq!(installed_count, usize::from(eligible), "{entry:?}");
                            assert_eq!(notes.len(), usize::from(!eligible), "{entry:?}: {notes:?}");
                            cases += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(cases, 2 * 2 * 2 * 3 * 4);

        drop(store);
        let _ = fs::remove_dir_all(&tmp_dir);
        Ok(())
    }
}
#[cfg(test)]
mod sealpolicy {
    use super::*;

    const DATA: &[u8] = b"private synthetic output";

    fn store(label: &str) -> Result<TurboStore> {
        let path = std::env::temp_dir().join(format!("sealpolicy-{label}-{}", std::process::id()));
        fs::create_dir(&path)?;
        TurboStore::open(Some(&path))
    }

    fn entry() -> BlobEntry {
        BlobEntry {
            blob_hash: blake3::hash(DATA).to_hex().to_string(),
            size_bytes: DATA.len() as u64,
            kind: "ir_sig".into(),
            rel_path: "out.ir.sig".into(),
        }
    }

    // Install test-only DB state and a file with no process-local ownership.
    fn fixture(s: &TurboStore, e: &BlobEntry, kind: &str, pin: i64, data: &[u8]) -> Result<u64> {
        let dest = s.blob_path(&e.blob_hash);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::write(&dest, data)?;
        fs::set_permissions(&dest, fs::Permissions::from_mode(0o444))?;
        let ino = dest.metadata()?.ino();
        s.conn.execute(
            "INSERT INTO blobs VALUES (?1,?2,?3,?4,0,0,?5,'trusted')",
            params![e.blob_hash, e.kind, e.size_bytes, ino, pin],
        )?;
        s.conn.execute(
            "INSERT INTO actions(action_key,toolchain_githash,kind,status,fencing_token,updated_at)
                        VALUES ('seed','test',?1,'completed',1,0)",
            [kind],
        )?;
        s.conn.execute(
            "INSERT INTO action_outputs VALUES ('seed',?1,?2)",
            params![e.rel_path, e.blob_hash],
        )?;
        Ok(ino)
    }

    fn full(s: &mut TurboStore, e: &BlobEntry) -> Result<()> {
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let mut batch = PreparedNativeBatch::default();
        batch.prepare(s, e, DATA)?;
        commit(s, e, batch)
    }

    fn commit(s: &mut TurboStore, e: &BlobEntry, batch: PreparedNativeBatch) -> Result<()> {
        let guard = s.native_ingest_guard()?;
        let mut rows = Vec::new();
        batch.publish(s, &guard, &mut rows)?;
        finish(s, e, &rows)
    }

    fn finish(s: &mut TurboStore, e: &BlobEntry, rows: &[(String,String,i64,i64)]) -> Result<()> {
        let project = s.root.join("fixture");
        fs::create_dir_all(&project)?;
        fs::write(project.join(&e.rel_path), DATA)?;
        s.publish_ingested_worktree_action(
            None,
            "full",
            "test",
            "module_full",
            &project,
            "fixture",
            rows,
            std::slice::from_ref(e),
            0,
            "trusted",
            1,
            None,
            Some(("turbo-lean-ci-gate", "test", &[], None)),
        )?;
        Ok(())
    }

    #[test]
    fn eligibility() -> Result<()> {
        for case in [
            "eligible",
            "foreign",
            "mode",
            "corrupt",
            "short",
            "compressed",
            "unattested",
            "zero",
            "superseded",
            "untrusted",
            "unfinished",
        ] {
            let mut s = store(case)?;
            let e = entry();
            let dest = s.blob_path(&e.blob_hash);
            let kind = if case == "unattested" {
                "module_full"
            } else {
                "module_unit"
            };
            let pin = match case {
                "zero" => 0,
                "superseded" => -1,
                _ => 1,
            };
            let data = match case {
                "corrupt" => vec![42; DATA.len()],
                "short" => DATA[..3].to_vec(),
                "compressed" => compress_tlz1(DATA),
                _ => DATA.to_vec(),
            };
            let old = fixture(&s, &e, kind, pin, &data)?;
            match case {
                "foreign" => s.conn.execute("UPDATE blobs SET inode=0", [])?,
                "mode" => {
                    fs::set_permissions(&dest, fs::Permissions::from_mode(0o644))?;
                    1
                }
                "untrusted" => s
                    .conn
                    .execute("UPDATE actions SET trust_domain='untrusted:test'", [])?,
                "unfinished" => s.conn.execute("UPDATE actions SET status='failed'", [])?,
                _ => 1,
            };
            let peer = File::open(&dest)?;
            let eligible = case == "eligible";
            assert_eq!(
                s.reference_native_blob(&e.blob_hash, &e.kind, &e.rel_path, DATA, None)?,
                eligible
            );
            full(&mut s, &e)?;
            let m = dest.metadata()?;
            assert_eq!(m.ino() == old, eligible);
            assert_eq!(m.mode() & 0o7777, 0o444);
            assert_eq!(fs::read(&dest)?, DATA);
            assert!(!is_exclusively_created_immutable_cas_inode(
                &peer.metadata()?,
                &e.blob_hash
            ));
            assert_eq!(
                is_exclusively_created_immutable_cas_inode(&m, &e.blob_hash),
                !eligible
            );
            assert_eq!(
                s.conn
                    .query_row("SELECT inode,pin_level FROM blobs", [], |r| Ok((
                        r.get::<_, u64>(0)?,
                        r.get::<_, i64>(1)?
                    )))?,
                (m.ino(), 1)
            );
            assert!(s.root.join("staging").read_dir()?.next().is_none());
            println!("{case} old={old} final={} borrowed={eligible}", m.ino());
        }
        Ok(())
    }

    fn unit_lease(s: &mut TurboStore, kind: &str) -> Result<SingleflightLease> {
        match s.acquire_singleflight("unitkey", "test", kind, "trusted")? {
            SingleflightOutcome::Leader(lease) => Ok(lease),
            _ => anyhow::bail!("unexpected unit hit"),
        }
    }

    fn unit_input(csimp: bool) -> BlobEntry {
        let mut e = entry();
        if csimp {
            e.kind = "csimp_posture".into();
            e.rel_path = "thm:csimp_posture".into();
        }
        e
    }

    #[test]
    fn unit_transitions() -> Result<()> {
        for csimp in [false, true] {
            let kind = if csimp { "csimp_obs" } else { "module_unit" };
            let tag = if csimp { "cs" } else { "mu" };
            let e = unit_input(csimp);
            let items = [(
                e.blob_hash.clone(),
                DATA.to_vec(),
                e.kind.clone(),
                e.rel_path.clone(),
                e.size_bytes,
            )];
            for case in [
                "local", "trusted", "fresh", "pin", "action", "busy", "abort", "active", "zero",
                "legacy", "reg",
            ] {
                let name = format!("{tag}{case}");
                let mut s = store(&name)?;
                let mut lease = unit_lease(&mut s, kind)?;
                let _gc = acquire_cas_publication_guard(&s.root)?;
                let dest = s.blob_path(&e.blob_hash);
                let pin = if csimp || case == "zero" { 0 } else { 1 };
                let borrow = !matches!(case, "fresh" | "zero" | "legacy" | "reg");
                if borrow {
                    fixture(&s, &e, kind, pin, DATA)?;
                }
                let guard = s.native_ingest_guard()?;
                let legacy = case == "legacy";
                let mut entries = if legacy {
                    s.batch_store_immutable_blobs(&items, "trusted", pin)?
                } else {
                    s.stage_blob_batch(&items, "trusted", pin, Some((&guard, &mut lease)))?
                };
                assert_eq!(lease.unit_stage.is_some(), !legacy);
                assert_eq!(
                    lease
                        .unit_stage
                        .as_ref()
                        .is_some_and(|p| p.borrowed.contains(&e.blob_hash)),
                    borrow
                );
                let first = File::open(&dest)?;
                let before = first.metadata()?.ino();
                let mut held = None;
                let ran = std::rc::Rc::new(std::cell::Cell::new(false));
                let reason = match case {
                    "local" | "trusted" => {
                        s.store_immutable_blob(DATA, &e.kind, if case == "local" { "local_unaudited" } else { "trusted" }, 0)?;
                        assert_eq!(before, dest.metadata()?.ino());
                        ""
                    }
                    "fresh" => {
                        write_blob_atomic(&s.root, &dest, &e.blob_hash, DATA, true)?;
                        assert_ne!(before, dest.metadata()?.ino());
                        "Unit staged inode changed"
                    }
                    "legacy" => "Unit stage missing",
                    "reg" => {
                        s.conn.execute("UPDATE blobs SET pin_level=?1", [pin - 1])?;
                        "Unit CAS registration changed"
                    }
                    "pin" => {
                        s.conn.execute("UPDATE blobs SET pin_level=?1", [pin - 1])?;
                        "Unit reference lost eligibility"
                    }
                    "action" => {
                        s.conn
                            .execute("UPDATE actions SET trust_domain='local_unaudited'", [])?;
                        "Unit reference lost eligibility"
                    }
                    "busy" => {
                        held = cas_swap_locks(&dest)?;
                        "Unit CAS shard busy"
                    }
                    "abort" => {
                        s.conn.execute_batch("CREATE TEMP TRIGGER fail_unit BEFORE INSERT ON action_outputs WHEN NEW.action_key='unitkey' BEGIN SELECT RAISE(ABORT,'unit rollback'); END;")?;
                        "unit rollback"
                    }
                    "active" => {
                        let root = s.root.clone();
                        let marker = ran.clone();
                        let mut paths = Vec::new();
                        for payload in [DATA, b"other282", b"other"] {
                            let hash = blake3::hash(payload).to_hex().to_string();
                            let path = s.blob_path(&hash);
                            if payload != DATA {
                                write_blob_atomic(&root, &path, &hash, payload, false)?;
                            }
                            paths.push((payload, hash, path));
                        }
                        held = cas_swap_locks(&paths[2].2)?;
                        BEFORE_UNIT_COMMIT.with(|h| {
                            h.set(Some(Box::new(move || {
                                for (payload, hash, path) in paths {
                                    let old = File::open(&path).unwrap();
                                    let result = write_blob_atomic(&root, &path, &hash, payload, true);
                                    if payload == b"other" {
                                        result.unwrap();
                                        assert_ne!(
                                            path.metadata().unwrap().ino(),
                                            old.metadata().unwrap().ino()
                                        );
                                    } else {
                                        assert_eq!(
                                            result
                                                .unwrap_err()
                                                .downcast_ref::<std::io::Error>()
                                                .unwrap()
                                                .kind(),
                                            std::io::ErrorKind::WouldBlock
                                        );
                                        assert_eq!(
                                            path.metadata().unwrap().ino(),
                                            old.metadata().unwrap().ino()
                                        );
                                    }
                                }
                                marker.set(true);
                            })))
                        });
                        ""
                    }
                    _ => "",
                };
                let observed = dest.metadata()?.ino();
                let result = s.publish_action(&lease, &entries, 0, 0, 0, "trusted");
                drop(held);
                assert_eq!(ran.get(), case == "active");
                if reason.is_empty() {
                    result?;
                } else {
                    let err = result.unwrap_err();
                    assert!(format!("{err:#}").contains(reason), "{err:#}");
                    assert!(s.conn.is_autocommit());
                    for table in ["actions", "action_outputs"] {
                        assert_eq!(
                            s.conn.query_row(
                                &format!("SELECT count(*) FROM {table} WHERE action_key='unitkey'"),
                                [],
                                |r| r.get::<_, i64>(0)
                            )?,
                            0
                        );
                    }
                    assert!(!s.root.join("locks/unitkey.done").exists());
                    assert_eq!(dest.metadata()?.ino(), observed);
                    for key in ["foreign_keys", "synchronous"] {
                        assert_eq!(
                            s.conn
                                .query_row(&format!("PRAGMA {key}"), [], |r| r.get::<_, i64>(0))?,
                            1
                        );
                    }
                    println!("unit refusal {name} flags=1,1 reason={reason}");
                    // Writer controls run in this process and therefore retain
                    // real exclusive-creation pins. Restaging must recheck bytes.
                    if matches!(case, "fresh" | "legacy" | "reg") {
                        assert!(is_exclusively_created_immutable_cas_inode(&dest.metadata()?, &e.blob_hash));
                    }
                    if case == "abort" {
                        s.conn.execute_batch("DROP TRIGGER fail_unit")?;
                    }
                    entries = s.stage_blob_batch(&items, "trusted", pin, Some((&guard, &mut lease)))?;
                    s.publish_action(&lease, &entries, 0, 0, 0, "trusted")?;
                }
                let end = dest.metadata()?.ino();
                assert_eq!(
                    observed == end,
                    matches!(
                        case,
                        "active"
                            | "zero"
                            | "abort"
                            | "busy"
                            | "fresh"
                            | "legacy"
                            | "reg"
                            | "local"
                            | "trusted"
                    )
                );
                assert_eq!(fs::read(&dest)?, DATA);
                assert_eq!(
                    s.conn
                        .query_row("SELECT inode,pin_level FROM blobs", [], |r| Ok((
                            r.get::<_, u64>(0)?,
                            r.get::<_, i64>(1)?
                        )))?,
                    (end, pin)
                );
                assert!(s.root.join("locks/unitkey.done").is_file());
                println!("unit final {name} before={before} observed={observed} end={end} pin={pin} active={}",ran.get());
            }
        }
        Ok(())
    }

    #[test]
    fn unit_csimp_obs_migration() -> Result<()> {
        let e = unit_input(true);
        let action_key = crate::zygote::csimp_observation_cache_action_key("unitobs");
        for case in ["borrow", "swap", "demote", "gc"] {
            let name = format!("csobs{case}");
            let mut s = store(&name)?;
            let dest = s.blob_path(&e.blob_hash);
            let before = if matches!(case, "borrow" | "demote") {
                fixture(&s, &e, "csimp_obs", 0, DATA)?
            } else {
                0
            };
            if case == "gc" {
                let mut seed_e = entry();
                let seed_bytes = b"gcseed";
                seed_e.blob_hash = blake3::hash(seed_bytes).to_hex().to_string();
                seed_e.size_bytes = seed_bytes.len() as u64;
                seed_e.rel_path = "seed.ir.sig".into();
                fixture(&s, &seed_e, "olean", 0, seed_bytes)?;
                assert!(s.storage_status()?.reclaimable_bytes > 0);
            }
            let root = s.root.clone();
            let dest_cl = dest.clone();
            let ran = std::rc::Rc::new(std::cell::Cell::new(false));
            let marker = ran.clone();
            let swapped_ino = std::rc::Rc::new(std::cell::Cell::new(0u64));
            let swapped_cl = swapped_ino.clone();
            let expected_err = match case {
                "swap" => {
                    let hash_cl = e.blob_hash.clone();
                    AFTER_UNIT_STAGE.with(|h| {
                        h.set(Some(Box::new(move || {
                            let prev = dest_cl.metadata().unwrap().ino();
                            write_blob_atomic(&root, &dest_cl, &hash_cl, DATA, true).unwrap();
                            let next = dest_cl.metadata().unwrap().ino();
                            assert_ne!(prev, next);
                            swapped_cl.set(next);
                            marker.set(true);
                        })))
                    });
                    "Unit staged inode changed"
                }
                "demote" => {
                    AFTER_UNIT_STAGE.with(|h| {
                        h.set(Some(Box::new(move || {
                            let writer = TurboStore::open(Some(&root)).unwrap();
                            writer
                                .conn
                                .execute("UPDATE blobs SET pin_level=-1", [])
                                .unwrap();
                            swapped_cl.set(dest_cl.metadata().unwrap().ino());
                            marker.set(true);
                        })))
                    });
                    "Unit reference lost eligibility"
                }
                "gc" => {
                    AFTER_UNIT_STAGE.with(|h| {
                        h.set(Some(Box::new(move || {
                            assert!(try_acquire_cas_gc_guard(&root).unwrap().is_none());
                            let mut gc_store = TurboStore::open(Some(&root)).unwrap();
                            let rep = gc_store.run_gc(0, 3600, true).unwrap();
                            assert_eq!(rep.evicted_actions, 0);
                            assert_eq!(rep.unlinked_blobs, 0);
                            swapped_cl.set(dest_cl.metadata().unwrap().ino());
                            marker.set(true);
                        })))
                    });
                    ""
                }
                _ => "",
            };
            let res = crate::module_builder::store_csimp_observation_bytes(
                &mut s,
                "test",
                "unitobs",
                DATA,
                "trusted",
            );
            assert_eq!(ran.get(), case != "borrow");
            if expected_err.is_empty() {
                res?;
            } else {
                let err = res.unwrap_err();
                assert!(format!("{err:#}").contains(expected_err), "{err:#}");
                assert!(s.conn.is_autocommit());
                assert_eq!(
                    s.conn.query_row(
                        "SELECT count(*) FROM actions WHERE action_key=?1",
                        [&action_key],
                        |r| r.get::<_, i64>(0)
                    )?,
                    0
                );
                assert!(!s.root.join("locks").join(format!("{action_key}.done")).exists());
                for key in ["foreign_keys", "synchronous"] {
                    assert_eq!(
                        s.conn
                            .query_row(&format!("PRAGMA {key}"), [], |r| r.get::<_, i64>(0))?,
                        1
                    );
                }
                println!("csobs refusal {name} reason={expected_err}");
                crate::module_builder::store_csimp_observation_bytes(
                    &mut s,
                    "test",
                    "unitobs",
                    DATA,
                    "trusted",
                )?;
            }
            if case == "gc" {
                assert!(try_acquire_cas_gc_guard(&s.root)?.is_some());
            }
            let end = dest.metadata()?.ino();
            match case {
                "borrow" => {
                    assert_eq!(before, end);
                    assert!(!is_exclusively_created_immutable_cas_inode(
                        &dest.metadata()?,
                        &e.blob_hash
                    ));
                }
                "swap" => assert_eq!(end, swapped_ino.get()),
                "demote" => assert_ne!(before, end),
                "gc" => assert_eq!(end, swapped_ino.get()),
                _ => unreachable!(),
            }
            assert_eq!(fs::read(&dest)?, DATA);
            assert_eq!(
                s.conn.query_row(
                    "SELECT inode,pin_level,trust_domain FROM blobs WHERE blob_hash=?1",
                    [&e.blob_hash],
                    |r| Ok((r.get::<_, u64>(0)?, r.get::<_, i64>(1)?, r.get::<_, String>(2)?))
                )?,
                (end, 0, "trusted".to_string())
            );
            assert!(s.root.join("locks").join(format!("{action_key}.done")).is_file());
            println!("csobs final {name} before={before} mid={} end={end}", swapped_ino.get());
        }
        Ok(())
    }

    #[test]
    fn unit_corrupt_tlz1_unlink_fenced() -> Result<()> {
        use std::os::unix::fs::OpenOptionsExt;
        let mut s = store("tlz1fence")?;
        let e = unit_input(false);
        let items = [(
            e.blob_hash.clone(),
            DATA.to_vec(),
            e.kind.clone(),
            e.rel_path.clone(),
            e.size_bytes,
        )];
        let corrupt_hash = blake3::hash(b"other282").to_hex().to_string();
        let corrupt_path = s.blob_path(&corrupt_hash);
        assert_eq!(
            corrupt_path.parent(),
            s.blob_path(&e.blob_hash).parent(),
            "corrupt TLZ1 probe must share the active 8c shard"
        );
        fs::create_dir_all(corrupt_path.parent().unwrap())?;
        let mut cf = OpenOptions::new()
            .create_new(true)
            .read(true)
            .write(true)
            .mode(0o600)
            .open(&corrupt_path)?;
        cf.write_all(b"TLZ1\x08\x00\x00\x00\x00\x00\x00\x00corrupt!")?;
        seal_exclusively_created_cas_inode(cas_blob_store_root(&corrupt_path), &cf, &corrupt_path, 0o444, &corrupt_hash)?;
        drop(cf);
        let corrupt_meta = corrupt_path.metadata()?;
        let corrupt_ino = corrupt_meta.ino();
        assert!(is_exclusively_created_immutable_cas_inode(
            &corrupt_meta,
            &corrupt_hash
        ));

        // 1. Direct shard LOCK_EX blocks opportunistic corrupt-TLZ1 unlink.
        {
            let shard_lock = open_dir_fd(corrupt_path.parent().unwrap(), true)?;
            shard_lock.try_lock()?;
            let err = s.ensure_blob_uncompressed(&corrupt_hash).unwrap_err();
            assert!(
                format!("{err:#}").contains("Failed to decompress or verify TLZ1 blob"),
                "{err:#}"
            );
            assert_eq!(corrupt_path.metadata()?.ino(), corrupt_ino);
            assert!(is_exclusively_created_immutable_cas_inode(
                &corrupt_path.metadata()?,
                &corrupt_hash
            ));
        }

        // 2. Direct root LOCK_EX blocks opportunistic corrupt-TLZ1 unlink.
        {
            let root_lock = open_dir_fd(&s.root, false)?;
            root_lock.try_lock()?;
            let err = s.ensure_blob_uncompressed(&corrupt_hash).unwrap_err();
            assert!(
                format!("{err:#}").contains("Failed to decompress or verify TLZ1 blob"),
                "{err:#}"
            );
            assert_eq!(corrupt_path.metadata()?.ino(), corrupt_ino);
        }

        // 3. Active checked unit commit holding shard LOCK_EX blocks concurrent corrupt-TLZ1 unlink.
        let mut lease = unit_lease(&mut s, "module_unit")?;
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let guard = s.native_ingest_guard()?;
        let entries = s.stage_blob_batch(&items, "trusted", 1, Some((&guard, &mut lease)))?;
        let root = s.root.clone();
        let chash = corrupt_hash.clone();
        let cpath = corrupt_path.clone();
        let ran = std::rc::Rc::new(std::cell::Cell::new(false));
        let marker = ran.clone();
        BEFORE_UNIT_COMMIT.with(|h| {
            h.set(Some(Box::new(move || {
                let reader = TurboStore::open(Some(&root)).unwrap();
                let err = reader.ensure_blob_uncompressed(&chash).unwrap_err();
                assert!(
                    format!("{err:#}").contains("Failed to decompress or verify TLZ1 blob"),
                    "{err:#}"
                );
                assert_eq!(cpath.metadata().unwrap().ino(), corrupt_ino);
                marker.set(true);
            })))
        });
        s.publish_action(&lease, &entries, 0, 0, 0, "trusted")?;
        assert!(ran.get());
        assert_eq!(corrupt_path.metadata()?.ino(), corrupt_ino);

        // 4. Once shard/root LOCK_EX is released, self-heal unseals and unlinks the corrupt file.
        let err = s.ensure_blob_uncompressed(&corrupt_hash).unwrap_err();
        assert!(
            format!("{err:#}").contains("Failed to decompress or verify TLZ1 blob"),
            "{err:#}"
        );
        assert!(!corrupt_path.exists());
        assert!(!is_exclusively_created_immutable_cas_inode(
            &corrupt_meta,
            &corrupt_hash
        ));
        let final_ino = s.blob_path(&e.blob_hash).metadata()?.ino();
        println!("tlz1fence blocked_ino={corrupt_ino} final_ino={final_ino} healed=true");
        Ok(())
    }

    #[test]
    fn unit_pragma_restore_and_enforce() -> Result<()> {
        let mut s = store("pragmaleak")?;
        let e = unit_input(false);
        let items = [(
            e.blob_hash.clone(),
            DATA.to_vec(),
            e.kind.clone(),
            e.rel_path.clone(),
            e.size_bytes,
        )];
        let unchecked_entries = s.batch_store_immutable_blobs(&items, "trusted", 0)?;
        s.conn.execute_batch(
            "CREATE TEMP TRIGGER fail_unchecked BEFORE INSERT ON action_outputs
             WHEN NEW.action_key LIKE 'unchecked%'
             BEGIN SELECT RAISE(ABORT,'unchecked abort'); END;",
        )?;

        // 1. Failed !checked publish_action restores (foreign_keys=1, synchronous>=1) for both NORMAL (1) and FULL (2).
        for (idx, target_sync) in [(1, 1i64), (2, 2i64)] {
            s.conn.execute_batch(&format!(
                "PRAGMA foreign_keys = ON; PRAGMA synchronous = {target_sync};"
            ))?;
            let SingleflightOutcome::Leader(ulease) = s.acquire_singleflight(
                &format!("unchecked{idx}"),
                "test",
                "standalone_stmt_olean",
                "trusted",
            )?
            else {
                anyhow::bail!("unexpected hit");
            };
            let err = s
                .publish_action(&ulease, &unchecked_entries, 0, 0, 0, "trusted")
                .unwrap_err();
            assert!(format!("{err:#}").contains("unchecked abort"), "{err:#}");
            assert!(s.conn.is_autocommit());
            let fk: i64 = s.conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
            let sync: i64 = s.conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
            assert_eq!((fk, sync), (1, target_sync));
        }

        // 2. Checked publish_action on the same connection actively repairs & enforces foreign_keys=1
        //    and synchronous>=1 inside its write transaction, even after explicit (0, 0) poisoning
        //    or a preceding failed !checked call.
        let mut lease = unit_lease(&mut s, "module_unit")?;
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let guard = s.native_ingest_guard()?;
        let entries = s.stage_blob_batch(&items, "trusted", 1, Some((&guard, &mut lease)))?;

        s.conn
            .execute_batch("PRAGMA foreign_keys = OFF; PRAGMA synchronous = OFF;")?;
        s.conn.execute_batch(
            "CREATE TEMP TRIGGER check_fk_active BEFORE INSERT ON action_outputs
             WHEN NEW.action_key='unitkey'
             BEGIN INSERT INTO attestations VALUES ('missing_action','c','v','[]',NULL,0); END;",
        )?;
        let fk_err = s
            .publish_action(&lease, &entries, 0, 0, 0, "trusted")
            .unwrap_err();
        assert!(
            format!("{fk_err:#}").contains("FOREIGN KEY constraint failed"),
            "{fk_err:#}"
        );
        assert!(s.conn.is_autocommit());
        let fk_repaired: i64 = s.conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
        let sync_repaired: i64 = s.conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
        assert_eq!((fk_repaired, sync_repaired), (1, 1));
        s.conn.execute_batch("DROP TRIGGER check_fk_active;")?;

        // 3. Direct sequence: failed !checked publish_action (with synchronous=FULL=2) followed
        //    immediately on the same connection by checked publish_action.
        s.conn.execute_batch("PRAGMA synchronous = FULL;")?;
        let SingleflightOutcome::Leader(ulease3) =
            s.acquire_singleflight("unchecked3", "test", "standalone_stmt_olean", "trusted")?
        else {
            anyhow::bail!("unexpected hit");
        };
        let err3 = s
            .publish_action(&ulease3, &unchecked_entries, 0, 0, 0, "trusted")
            .unwrap_err();
        assert!(format!("{err3:#}").contains("unchecked abort"), "{err3:#}");
        s.conn.execute_batch("DROP TRIGGER fail_unchecked;")?;

        s.publish_action(&lease, &entries, 0, 0, 0, "trusted")?;
        let fk_final: i64 = s.conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
        let sync_final: i64 = s.conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
        assert_eq!((fk_final, sync_final), (1, 2));
        let final_ino = s.blob_path(&e.blob_hash).metadata()?.ino();
        println!(
            "pragmaleak restored=1,1 full_preserved={fk_final},{sync_final} fk_enforced=true final_ino={final_ino}"
        );
        Ok(())
    }

    #[test]
    fn unit_low_pin() -> Result<()> {
        for metadata in [false, true] {
            let mut s = store(if metadata { "trace" } else { "unit" })?;
            let mut e = entry();
            if metadata {
                e.rel_path = "thm:trace_log".into();
                e.kind = "trace_log".into();
            }
            let old = fixture(&s, &e, "module_unit", 0, DATA)?;
            let _gc = acquire_cas_publication_guard(&s.root)?;
            let guard = s.native_ingest_guard()?;
            let items = [(
                e.blob_hash.clone(),
                DATA.to_vec(),
                e.kind.clone(),
                e.rel_path.clone(),
                e.size_bytes,
            )];
            let mut lease = unit_lease(&mut s, "module_unit")?;
            let entries = s.stage_blob_batch(&items, "trusted", 0, Some((&guard, &mut lease)))?;
            assert_eq!(entries[0].blob_hash, e.blob_hash);
            let m = s.blob_path(&e.blob_hash).metadata()?;
            assert_ne!(old, m.ino());
            assert_eq!(
                s.conn
                    .query_row("SELECT pin_level FROM blobs", [], |r| r.get::<_, i64>(0))?,
                0
            );
            println!("{} old={old} final={} pin=0", e.rel_path, m.ino());
        }
        Ok(())
    }

    #[test]
    fn orphan_after_rollback() -> Result<()> {
        let mut s = store("rollback")?;
        let root = s.root.clone();
        let e = entry();
        let dest = s.blob_path(&e.blob_hash);
        s.conn.execute_batch(
            "CREATE TEMP TRIGGER fail_gate BEFORE INSERT ON attestations
                              BEGIN SELECT RAISE(ABORT,'gate rollback control'); END;",
        )?;
        let err = full(&mut s, &e).unwrap_err();
        assert!(format!("{err:#}").contains("gate rollback control"));
        for table in [
            "actions",
            "blobs",
            "action_outputs",
            "attestations",
            "worktree_installations",
        ] {
            assert_eq!(
                s.conn
                    .query_row(&format!("SELECT count(*) FROM {table}"), [], |r| r
                        .get::<_, i64>(0))?,
                0
            );
        }
        assert!(!dest.exists() && s.root.join("staging").read_dir()?.next().is_none());
        s.conn.execute_batch("CREATE TEMP TRIGGER fail_blobs BEFORE INSERT ON blobs BEGIN SELECT RAISE(ABORT,'blob rollback control'); END;")?;
        assert!(s.store_immutable_blob(DATA, &e.kind, "trusted", 0).is_err() && !dest.exists());
        let item = [(e.blob_hash.clone(), DATA.to_vec(), e.kind.clone(), e.rel_path.clone(), e.size_bytes)];
        assert!(s.batch_store_immutable_blobs(&item, "trusted", 0).is_err() && !dest.exists());
        {
            let (mut ulease, _ugc, ug) = (unit_lease(&mut s, "module_unit")?, acquire_cas_publication_guard(&s.root)?, s.native_ingest_guard()?);
            assert!(s.stage_blob_batch(&item, "trusted", 1, Some((&ug, &mut ulease))).is_err() && !dest.exists());
            assert!(s.publish_action_with_blob(&ulease, DATA, &e.kind, &e.rel_path, 1, "trusted").is_err() && !dest.exists());
        }
        assert!(s.root.join("staging").read_dir()?.next().is_none());
        drop(s);
        let mut next = TurboStore::open(Some(&root))?;
        full(&mut next, &e)?;
        let repaired = dest.metadata()?.ino();
        assert_eq!(next.conn.query_row("SELECT inode FROM blobs", [], |r| r.get::<_, u64>(0))?, repaired);
        full(&mut next, &e)?;
        assert_eq!(dest.metadata()?.ino(), repaired);
        println!("rollback orphan=0 repaired={repaired} repeat preserved");
        Ok(())
    }

    #[test]
    fn preflight() -> Result<()> {
        if let Some(probe_root) = std::env::var_os("TURBO_SEALPOLICY_CLOEXEC_CHILD") {
            let probe = PathBuf::from(probe_root);
            for target in fs::read_dir("/proc/self/fd")?.flatten().filter_map(|e| fs::read_link(e.path()).ok()) {
                let ts = target.to_string_lossy();
                anyhow::ensure!(!target.starts_with(&probe) && !ts.ends_with(".lock"), "inherited fd -> {ts}");
            }
            println!("CLOEXEC_OK");
            std::io::stdout().flush()?;
            let _ = std::io::stdin().read(&mut [0u8; 1]);
            return Ok(());
        }
        let s = store("refusal")?;
        let e = entry();
        let old = fixture(&s, &e, "module_unit", 1, DATA)?;
        let mut batch = PreparedNativeBatch::default();
        assert!(batch.prepare(&s, &e, b"wrong").is_err());
        let mut conflict = e.clone();
        conflict.kind = "hash".into();
        assert!(batch.prepare(&s, &conflict, DATA).is_err());
        assert!(batch.entries.is_empty());
        batch.prepare(&s, &e, DATA)?;
        assert!(matches!(batch.entries[0].1, NativeSource::Backup(0)));
        // Losing eligibility alone is recoverable. A damaged fallback is not.
        use std::os::unix::fs::FileExt;
        batch.backup.as_ref().unwrap().write_all_at(b"X", 0)?;
        s.conn.execute("UPDATE blobs SET pin_level=0", [])?;
        let guard = s.native_ingest_guard()?;
        let mut rows = Vec::new();
        let err = batch.publish(&s, &guard, &mut rows).unwrap_err();
        assert!(err.to_string().contains("Native local backup changed"));
        assert!(rows.is_empty());
        assert_eq!(s.blob_path(&e.blob_hash).metadata()?.ino(), old);
        Ok(())
    }

    #[test]
    fn saturation_control() -> Result<()> {
        let s = store("saturated")?;
        let cap = exclusively_created_cas_registry_max_entries();
        let mut cold = Vec::with_capacity(cap);
        for n in 0..cap {
            let bytes = format!("cold-{n}");
            let hash = blake3::hash(bytes.as_bytes()).to_hex().to_string();
            let (ino, _) =
                ensure_blob_file(&s.root, &s.blob_path(&hash), &hash, bytes.as_bytes(), true)?;
            cold.push((hash, bytes, ino as u64));
        }
        let e = entry();
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let mut batch = PreparedNativeBatch::default();
        batch.prepare(&s, &e, DATA)?;
        let NativeSource::Staged(stage) = &batch.entries[0].1 else { panic!("expected stage") };
        assert!(stage.pin.is_none());
        let staged_ino = stage.path.metadata()?.ino();
        let guard = s.native_ingest_guard()?;
        let mut rows = Vec::new();
        batch.publish(&s, &guard, &mut rows)?;
        let dest = s.blob_path(&e.blob_hash);
        assert_eq!(fs::read(&dest)?, DATA);
        assert_eq!(dest.metadata()?.ino(), staged_ino);
        let dm = dest.metadata()?;
        assert!(!is_exclusively_created_immutable_cas_inode(&dm, &e.blob_hash)
            && exclusively_created_cas_registry().lock().unwrap().entries.get(&(dm.dev(), staged_ino)).is_some_and(|en| !en.committed));
        for (hash, bytes, ino) in &cold {
            let p = s.blob_path(hash);
            assert!(is_exclusively_created_immutable_cas_inode(&p.metadata()?, hash));
            let (reused, _) = ensure_blob_file(&s.root, &p, hash, bytes.as_bytes(), false)?;
            assert_eq!(reused as u64, *ino);
        }
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].3, staged_ino as i64);
        println!("cap={cap}, saturation preserved single inode={staged_ino} lossless={}", cap + 1);
        Ok(())
    }

    fn refused(s: &TurboStore) -> Result<()> {
        assert!(s.conn.is_autocommit());
        for name in ["foreign_keys", "synchronous"] {
            let v: i64 = s
                .conn
                .query_row(&format!("PRAGMA {name}"), [], |r| r.get(0))?;
            assert_eq!(v, 1);
        }
        for table in [
            "attestations",
            "worktree_installations",
            "actions WHERE action_key='full'",
            "action_outputs WHERE action_key='full'",
        ] {
            let count: i64 = s
                .conn
                .query_row(&format!("SELECT count(*) FROM {table}"), [], |r| r.get(0))?;
            assert_eq!(count, 0);
        }
        Ok(())
    }

    #[test]
    fn after_snapshot_before_transaction() -> Result<()> {
        for case in [
            "swapLocal",
            "swapTrusted",
            "swapFresh",
            "lostPin",
            "lostAction",
            "busy",
            "stable",
        ] {
            let mut s = store(case)?;
            let e = entry();
            let dst = s.blob_path(&e.blob_hash);
            let seed = fixture(&s, &e, "module_unit", 1, DATA)?;
            let _gc = acquire_cas_publication_guard(&s.root)?;
            let batch = hot(&s, &e)?;
            if case == "swapFresh" {
                s.conn.execute("UPDATE blobs SET pin_level=0", [])?;
            }
            let guard = s.native_ingest_guard()?;
            let mut rows = Vec::new();
            batch.publish(&s, &guard, &mut rows)?;
            assert_eq!(rows.len(), usize::from(case == "swapFresh"));
            let first = File::open(&dst)?;
            let before = first.metadata()?.ino();
            let mut held = None;
            match case {
                "swapLocal" | "swapTrusted" => {
                    let domain = if case == "swapLocal" { "local_unaudited" } else { "trusted" };
                    s.store_immutable_blob(DATA, &e.kind, domain, 0)?;
                    assert_eq!(before, dst.metadata()?.ino());
                    let ledger: (u64, i64) = s.conn.query_row("SELECT inode,pin_level FROM blobs", [], |r| Ok((r.get(0)?, r.get(1)?)))?;
                    assert_eq!(ledger, (seed, 1));
                }
                "swapFresh" => {
                    write_blob_atomic(&s.root, &dst, &e.blob_hash, DATA, true)?;
                    assert_ne!(before, dst.metadata()?.ino());
                }
                "lostPin" => {
                    s.conn.execute("UPDATE blobs SET pin_level=0", [])?;
                }
                "lostAction" => {
                    s.conn
                        .execute("UPDATE actions SET trust_domain='local_unaudited'", [])?;
                }
                "busy" => {
                    let f = open_dir_fd(&s.root, false)?;
                    f.try_lock_shared()?;
                    held = Some(f);
                }
                "stable" => {}
                _ => unreachable!(),
            }
            let observed = dst.metadata()?.ino();
            assert!(matches!(
                probe_blob_digest(&dst, &e.blob_hash, e.size_bytes),
                BlobDisk::Intact
            ));
            let ok_case = matches!(case, "stable" | "swapLocal" | "swapTrusted");
            if !ok_case {
                let err = finish(&mut s, &e, &rows).unwrap_err();
                let reason = match case {
                    "busy" => "CAS replacement active",
                    "swapFresh" => "Native CI registration changed",
                    _ => "Native CI reference changed",
                };
                assert!(err.to_string().contains(reason), "{err:#}");
                refused(&s)?;
                assert_eq!(observed, dst.metadata()?.ino());
                println!("refused {case} before={before} observed={observed} reason={err}");
            } else {
                finish(&mut s, &e, &rows)?;
            }
            drop(held);
            drop(guard);
            if !ok_case { full(&mut s, &e)?; }
            let end = dst.metadata()?.ino();
            assert_eq!(end == observed, ok_case || case == "busy");
            assert_eq!(fs::read(&dst)?, DATA);
            println!("postcheck {case} observed={observed} end={end}");
        }
        Ok(())
    }

    #[test]
    fn guarded_commit_denies_both_physical_writers() -> Result<()> {
        let mut s = store("during")?;
        let e = entry();
        let dst = s.blob_path(&e.blob_hash);
        let ino = fixture(&s, &e, "module_unit", 1, DATA)?;
        let dir = s.root.clone();
        let hash = e.blob_hash.clone();
        let path = dst.clone();
        let called = std::rc::Rc::new(std::cell::Cell::new(false));
        let marker = called.clone();
        BEFORE_CI_COMMIT.with(|h| {
            h.set(Some(Box::new(move || {
                let err = write_blob_atomic(&dir, &path, &hash, DATA, true).unwrap_err();
                assert_eq!(
                    err.downcast_ref::<std::io::Error>().unwrap().kind(),
                    std::io::ErrorKind::WouldBlock
                );
                let source = dir.join("fixture/out.ir.sig");
                let err = publish_verified_durable_blob(&source, &path, &hash, DATA.len() as u64, &[])
                    .unwrap_err();
                assert_eq!(err.kind(), std::io::ErrorKind::WouldBlock);
                assert_eq!(path.metadata().unwrap().ino(), ino);
                marker.set(true);
            })))
        });
        full(&mut s, &e)?;
        assert!(called.get());
        assert_eq!(dst.metadata()?.ino(), ino);
        let f = open_dir_fd(&s.root, false)?;
        f.try_lock_shared()?;
        println!("during both physical swaps refused, fence released, inode={ino}");
        Ok(())
    }

    fn hot(s: &TurboStore, e: &BlobEntry) -> Result<PreparedNativeBatch> {
        let mut batch = PreparedNativeBatch::default();
        batch.prepare(s, e, DATA)?;
        assert!(matches!(batch.entries[0].1, NativeSource::Backup(0)));
        assert_eq!(batch.backup.as_ref().unwrap().metadata()?.nlink(), 0);
        Ok(batch)
    }

    #[test]
    fn drift_between_prepare_and_guard() -> Result<()> {
        for case in [
            "localWriter",
            "trustedWriter",
            "registeredWriter",
            "localAction",
            "pinLoss",
            "removed",
            "changed",
        ] {
            let mut s = store(case)?;
            let e = entry();
            let dest = s.blob_path(&e.blob_hash);
            let first = fixture(&s, &e, "module_unit", 1, DATA)?;
            let _gc = acquire_cas_publication_guard(&s.root)?;
            let original = File::open(&dest)?;
            let batch = hot(&s, &e)?;
            match case {
                "localWriter" | "trustedWriter" => {
                    let domain = if case == "localWriter" { "local_unaudited" } else { "trusted" };
                    s.store_immutable_blob(DATA, &e.kind, domain, 0)?;
                    assert_eq!(dest.metadata()?.ino(), first);
                }
                "registeredWriter" => {
                    fs::remove_file(&dest)?;
                    s.store_immutable_blob(DATA, &e.kind, "trusted", 1)?;
                    assert_ne!(dest.metadata()?.ino(), first);
                }
                "pinLoss" => {
                    s.conn.execute("UPDATE blobs SET pin_level=-1", [])?;
                }
                "localAction" => {
                    s.conn
                        .execute("UPDATE actions SET trust_domain='local_unaudited'", [])?;
                }
                "removed" => fs::remove_file(&dest)?,
                "changed" => {
                    let other = dest.with_extension("other");
                    fs::write(&other, vec![b'X'; DATA.len()])?;
                    fs::set_permissions(&other, fs::Permissions::from_mode(0o444))?;
                    fs::rename(other, &dest)?;
                }
                _ => unreachable!(),
            }
            let peer = File::open(&dest).ok();
            let prior = peer
                .as_ref()
                .map(|f| f.metadata().unwrap().ino())
                .unwrap_or(0);
            let eligible = matches!(case, "localWriter" | "trustedWriter" | "registeredWriter");
            let observed = s.inspect_native_peer(&e.blob_hash, &e.kind, &e.rel_path, e.size_bytes)?;
            assert_eq!(matches!(observed, NativePeer::Eligible), eligible);
            assert_eq!(matches!(observed, NativePeer::Missing), case == "removed");
            commit(&mut s, &e, batch)?;
            let new = dest.metadata()?.ino();
            assert_eq!(prior == new, eligible);
            assert_eq!(new == original.metadata()?.ino(), matches!(case, "localWriter" | "trustedWriter"));
            assert_eq!(fs::read(&dest)?, DATA);
            assert_eq!(
                s.conn
                    .query_row("SELECT inode FROM blobs", [], |r| r.get::<_, u64>(0))?,
                new
            );
            assert!(s.root.join("staging").read_dir()?.next().is_none());
            println!("drift {case} first={first} prior={prior} final={new} borrowed={eligible}");
        }
        Ok(())
    }

    #[test]
    fn refuse_corrupt_second_range_before_replacing_first() -> Result<()> {
        use std::os::unix::fs::FileExt;
        let s = store("range")?;
        let e = entry();
        let old = fixture(&s, &e, "module_unit", 1, DATA)?;
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let mut batch = hot(&s, &e)?;
        let bytes = b"second";
        let mut other = e.clone();
        other.rel_path = "second.ir.sig".into();
        other.blob_hash = blake3::hash(bytes).to_hex().to_string();
        other.size_bytes = bytes.len() as u64;
        let dest = s.blob_path(&other.blob_hash);
        fs::create_dir_all(dest.parent().unwrap())?;
        fs::write(&dest, bytes)?;
        fs::set_permissions(&dest, fs::Permissions::from_mode(0o444))?;
        let second = dest.metadata()?.ino();
        s.conn.execute(
            "INSERT INTO blobs VALUES (?1,?2,?3,?4,0,0,1,'trusted')",
            params![other.blob_hash, other.kind, other.size_bytes, second],
        )?;
        s.conn.execute(
            "INSERT INTO action_outputs VALUES ('seed',?1,?2)",
            params![other.rel_path, other.blob_hash],
        )?;
        batch.prepare(&s, &other, bytes)?;
        let NativeSource::Backup(offset) = batch.entries[1].1 else {
            panic!("expected local range")
        };
        assert_eq!(offset, DATA.len() as u64);
        assert_eq!(
            PreparedNativeBatch::load_local(batch.backup.as_ref(), offset, &other)?,
            bytes
        );
        batch.backup.as_ref().unwrap().write_all_at(b"X", offset)?;
        s.conn.execute("UPDATE blobs SET pin_level=0", [])?;
        let guard = s.native_ingest_guard()?;
        let mut rows = Vec::new();
        let err = batch.publish(&s, &guard, &mut rows).unwrap_err();
        assert!(err.to_string().contains("Native local backup changed"));
        assert!(rows.is_empty());
        assert_eq!(s.blob_path(&e.blob_hash).metadata()?.ino(), old);
        assert_eq!(dest.metadata()?.ino(), second);
        println!("invalid second range refused, both original inodes preserved");
        Ok(())
    }

    #[test]
    fn drift_rollback_leaves_stale_row_until_republication() -> Result<()> {
        let mut s = store("stale")?;
        let e = entry();
        let root = s.root.clone();
        let dest = s.blob_path(&e.blob_hash);
        let old = fixture(&s, &e, "module_unit", 1, DATA)?;
        let _gc = acquire_cas_publication_guard(&s.root)?;
        let batch = hot(&s, &e)?;
        s.conn.execute("UPDATE blobs SET pin_level=0", [])?;
        s.conn.execute_batch(
            "CREATE TEMP TRIGGER fail_gate BEFORE INSERT ON attestations
                                 BEGIN SELECT RAISE(ABORT,'drift rollback control'); END;",
        )?;
        let err = commit(&mut s, &e, batch).unwrap_err();
        assert!(format!("{err:#}").contains("drift rollback control"));
        let restored = dest.metadata()?.ino();
        assert_eq!(restored, old);
        assert_eq!(fs::read(&dest)?, DATA);
        assert!(s.root.join("staging").read_dir()?.next().is_none());
        assert_eq!(s.conn.query_row("SELECT inode,pin_level FROM blobs", [], |r| Ok((r.get::<_, u64>(0)?, r.get::<_, i64>(1)?)))?, (old, 0));
        for table in ["attestations", "worktree_installations"] {
            assert_eq!(s.conn.query_row(&format!("SELECT count(*) FROM {table}"), [], |r| r.get::<_, i64>(0))?, 0);
        }
        assert_eq!(s.conn.query_row("SELECT count(*) FROM actions WHERE action_key='full'", [], |r| r.get::<_, i64>(0))?, 0);
        let fk: i64 = s.conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
        let sync: i64 = s.conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
        assert_eq!((fk, sync), (1, 1));
        assert!(s.conn.is_autocommit());
        assert!(matches!(s.inspect_native_peer(&e.blob_hash, &e.kind, &e.rel_path, e.size_bytes)?, NativePeer::LocalCopy(_)));

        let mk_cold = |tag: &[u8], rel: &str| BlobEntry {
            blob_hash: blake3::hash(tag).to_hex().to_string(), size_bytes: tag.len() as u64, kind: "ir_sig".into(), rel_path: rel.into(),
        };
        let (c1, c2) = (mk_cold(b"midbatch-cold-1", "mb1.ir.sig"), mk_cold(b"midbatch-cold-2", "mb2.ir.sig"));
        let mut mid = PreparedNativeBatch::default();
        for (ce, cb) in [(&e, DATA), (&c1, b"midbatch-cold-1".as_slice()), (&c2, b"midbatch-cold-2".as_slice())] { mid.prepare(&s, ce, cb)?; }
        if let NativeSource::Staged(st2) = &mut mid.entries[2].1 { st2.pin = Some(File::open(&dest)?); }
        let (mguard, mut mrows) = (s.native_ingest_guard()?, Vec::new());
        assert!(mid.publish(&s, &mguard, &mut mrows).is_err() && mrows.is_empty());
        drop(mguard);
        assert!(dest.metadata()?.ino() == old && !s.blob_path(&c1.blob_hash).exists() && !s.blob_path(&c2.blob_hash).exists());
        assert!(s.root.join("staging").read_dir()?.next().is_none());

        {
            let (ds, mut dbatch) = (TurboStore::open(Some(&root))?, PreparedNativeBatch::default());
            dbatch.prepare(&ds, &e, DATA)?;
            dbatch.prepare(&ds, &c1, b"midbatch-cold-1")?;
            let (dguard, mut drows) = (ds.native_ingest_guard()?, Vec::new());
            dbatch.publish(&ds, &dguard, &mut drows)?;
            assert!(dest.metadata()?.ino() != old && ds.blob_path(&c1.blob_hash).exists());
        }
        assert!(dest.metadata()?.ino() == old && !s.blob_path(&c1.blob_hash).exists() && s.root.join("staging").read_dir()?.next().is_none());

        let pdir = std::env::temp_dir().join(format!("prb2-drop-{}", std::process::id()));
        {
            let ps = TurboStore::open(Some(&pdir))?;
            let _ = fixture(&ps, &e, "module_unit", 0, DATA)?;
            let (ds, s2, mut dbatch) = (TurboStore::open(Some(&pdir))?, TurboStore::open(Some(&pdir))?, PreparedNativeBatch::default());
            dbatch.prepare(&ds, &e, DATA)?;
            dbatch.prepare(&ds, &c1, b"midbatch-cold-1")?;
            let (dguard, mut drows) = (ds.native_ingest_guard()?, Vec::new());
            dbatch.publish(&ds, &dguard, &mut drows)?;
            drop(dguard);
            let (ds_e, ds_c1) = (ds.blob_path(&e.blob_hash).metadata()?.ino(), ds.blob_path(&c1.blob_hash).metadata()?.ino());
            assert!(!is_exclusively_created_immutable_cas_inode(&ds.blob_path(&c1.blob_hash).metadata()?, &c1.blob_hash));
            let _ = (s2.store_immutable_blob(b"midbatch-cold-1", &c1.kind, "trusted", 1)?, s2.conn.execute("UPDATE blobs SET inode = 0 WHERE blob_hash = ?1", [&e.blob_hash])?);
            s2.store_immutable_blob(DATA, &e.kind, "trusted", 1)?;
            let (s2_e, s2_c1) = (s2.blob_path(&e.blob_hash).metadata()?.ino(), s2.blob_path(&c1.blob_hash).metadata()?.ino());
            assert!(s2_c1 != ds_c1 && s2_e != ds_e);
            drop(ds);
            assert!(s2.blob_path(&c1.blob_hash).metadata()?.ino() == s2_c1 && s2.blob_path(&e.blob_hash).metadata()?.ino() == s2_e);
            for (h, exp) in [(&c1.blob_hash, s2_c1), (&e.blob_hash, s2_e)] {
                assert_eq!(s2.conn.query_row("SELECT inode FROM blobs WHERE blob_hash=?1", [h], |r| r.get::<_, u64>(0))?, exp);
            }
            rollback_cas_entries_at(&pdir, None, vec![CasRollbackEntry::UnlinkCreated {
                hash: c1.blob_hash.clone(), dest: s2.blob_path(&c1.blob_hash), created_key: (pdir.metadata()?.dev(), s2_c1),
            }], false);
            assert!(s2.blob_path(&c1.blob_hash).metadata()?.ino() == s2_c1 && pdir.join("staging").read_dir()?.next().is_none());
        }
        fs::remove_dir_all(&pdir)?;

        s.conn.execute_batch("DROP TRIGGER fail_gate")?;
        full(&mut s, &e)?;
        let same_connection = dest.metadata()?.ino();
        assert_ne!(same_connection, old);
        println!("same connection recovered={same_connection}");
        drop(s);
        let mut reopened = TurboStore::open(Some(&root))?;
        full(&mut reopened, &e)?;
        let recovered = dest.metadata()?.ino();
        assert_eq!(same_connection, recovered);
        assert_ne!(recovered, old);
        assert_eq!(reopened.conn.query_row("SELECT inode FROM blobs", [], |r| r.get::<_, u64>(0))?, recovered);
        println!("rollback ledger={old} disk={restored} foreign_keys={fk} synchronous={sync} recovered={recovered}");
        Ok(())
    }

    #[test]
    fn trace_orphan_rejection_rolls_back_cas_journal() -> Result<()> {
        let (mut s, mut batch, mut rows) = (store("traceorphan")?, PreparedNativeBatch::default(), Vec::new());
        let specs: Vec<(BlobEntry, Vec<u8>)> = [("lib/lean/Sub/M.trace", "trace", &br#"{"outputs":null}"#[..]), ("ir/Sub/M.c.hash", "hash", b"orphan-c-hash")].into_iter()
            .map(|(rel, kind, b)| (BlobEntry { blob_hash: blake3::hash(b).to_hex().to_string(), size_bytes: b.len() as u64, kind: kind.into(), rel_path: format!(".lake/build/{rel}") }, b.to_vec())).collect();
        let (entries, _gc, project) = (specs.iter().map(|(e, _)| e.clone()).collect::<Vec<_>>(), acquire_cas_publication_guard(&s.root)?, s.root.join("fixture"));
        for (e, b) in &specs { batch.prepare(&s, e, b)?; let p = project.join(&e.rel_path); fs::create_dir_all(p.parent().unwrap())?; fs::write(p, b)?; }
        let guard = s.native_ingest_guard()?;
        batch.publish(&s, &guard, &mut rows)?;
        assert!(rows.len() == 2 && !s.cas_rollback_journal.borrow().is_empty());
        let err = s.publish_ingested_worktree_action(None, "orphan", "test", "module_full", &project, "fixture", &rows, &entries, 0, "trusted", 1, None, None).unwrap_err();
        // The rejected publication rolls the journal back now, not when the store drops.
        assert!(format!("{err:#}").contains("Refusing orphan") && s.conn.is_autocommit() && s.cas_rollback_journal.borrow().is_empty(), "{err:#}");
        assert!(specs.iter().all(|(e, _)| !s.blob_path(&e.blob_hash).exists()) && s.root.join("staging").read_dir()?.next().is_none());
        assert_eq!(s.conn.query_row("SELECT (SELECT count(*) FROM blobs) + (SELECT count(*) FROM actions)", [], |r| r.get::<_, i64>(0))?, 0);
        Ok(())
    }

    #[test]
    fn batch_saturation_lossless_and_rollback() -> Result<()> {
        let cap = exclusively_created_cas_registry_max_entries();
        for n in [96usize, 160usize] {
            let mut s = store(&format!("sat{n}"))?;
            s.conn.execute_batch("PRAGMA synchronous = FULL;")?;
            let specs: Vec<(BlobEntry, Vec<u8>)> = (0..n).map(|i| {
                if i == 0 { return (entry(), DATA.to_vec()); }
                let b = format!("sat-{n}-{i}").into_bytes();
                let h = blake3::hash(&b).to_hex().to_string();
                (BlobEntry { blob_hash: h, size_bytes: b.len() as u64, kind: "ir_sig".into(), rel_path: format!("out_{i}.ir.sig") }, b)
            }).collect();
            let entries: Vec<BlobEntry> = specs.iter().map(|(e, _)| e.clone()).collect();
            let _gc = acquire_cas_publication_guard(&s.root)?;

            let mut bad = PreparedNativeBatch::default();
            for (e, b) in &specs { bad.prepare(&s, e, b)?; }
            assert!(exclusively_created_cas_registry().lock().unwrap().pinned_fds <= cap);
            if let NativeSource::Staged(st) = &bad.entries[n - 1].1 { fs::remove_file(&st.path)?; }
            let guard = s.native_ingest_guard()?;
            let mut bad_rows = Vec::new();
            assert!(bad.publish(&s, &guard, &mut bad_rows).is_err());
            assert!(bad_rows.is_empty() && s.root.join("staging").read_dir()?.next().is_none());
            assert_eq!(exclusively_created_cas_registry().lock().unwrap().pending, 0);
            drop(guard);

            let mut b1 = PreparedNativeBatch::default();
            for (e, b) in &specs { b1.prepare(&s, e, b)?; }
            let staged_inos: Vec<u64> = b1.entries.iter().map(|(_, src)| match src {
                NativeSource::Staged(st) => Ok(st.path.metadata()?.ino()),
                _ => anyhow::bail!("expected cold stage"),
            }).collect::<Result<_>>()?;
            let guard = s.native_ingest_guard()?;
            let mut rows = Vec::new();
            b1.publish(&s, &guard, &mut rows)?;
            assert_eq!(rows.len(), n);
            let dev = s.root.metadata()?.dev();
            for (i, (e, _)) in specs.iter().enumerate() {
                let m = s.blob_path(&e.blob_hash).metadata()?;
                assert_eq!(m.ino(), staged_inos[i]);
                assert!(!is_exclusively_created_immutable_cas_inode(&m, &e.blob_hash)
                    && exclusively_created_cas_registry().lock().unwrap().entries.get(&(dev, staged_inos[i])).is_some_and(|en| !en.committed));
            }
            let project = s.root.join("fixture");
            fs::create_dir_all(&project)?;
            for (e, b) in &specs { fs::write(project.join(&e.rel_path), b)?; }
            s.conn.execute_batch("CREATE TEMP TRIGGER fail_sat BEFORE INSERT ON attestations BEGIN SELECT RAISE(ABORT,'sat rollback'); END;")?;
            let err = s.publish_ingested_worktree_action(
                None, "full", "test", "module_full", &project, "fixture", &rows, &entries,
                0, "trusted", 1, None, Some(("turbo-lean-ci-gate", "test", &[], None)),
            ).unwrap_err();
            assert!(format!("{err:#}").contains("sat rollback") && s.conn.is_autocommit());
            drop(guard);
            for (i, (e, _)) in specs.iter().enumerate() {
                assert!(!s.blob_path(&e.blob_hash).exists());
                assert!(!exclusively_created_cas_registry().lock().unwrap().entries.get(&(dev, staged_inos[i])).is_some_and(|en| en.expected_hash == e.blob_hash));
            }
            assert!(s.root.join("staging").read_dir()?.next().is_none());
            assert_eq!(s.conn.query_row("SELECT count(*) FROM blobs", [], |r| r.get::<_, i64>(0))?, 0);
            assert_eq!(
                (s.conn.query_row("PRAGMA foreign_keys", [], |r| r.get::<_, i64>(0))?,
                 s.conn.query_row("PRAGMA synchronous", [], |r| r.get::<_, i64>(0))?),
                (1, 2)
            );
            open_dir_fd(&s.root, false)?.try_lock_shared()?;
            s.conn.execute_batch("DROP TRIGGER fail_sat;")?;

            let mut b2 = PreparedNativeBatch::default();
            for (e, b) in &specs { b2.prepare(&s, e, b)?; }
            let b2_inos: Vec<u64> = b2.entries.iter().map(|(_, src)| match src {
                NativeSource::Staged(st) => Ok(st.path.metadata()?.ino()),
                _ => anyhow::bail!("expected cold stage"),
            }).collect::<Result<_>>()?;
            let guard = s.native_ingest_guard()?;
            let mut rows2 = Vec::new();
            b2.publish(&s, &guard, &mut rows2)?;
            s.publish_ingested_worktree_action(
                None, "full", "test", "module_full", &project, "fixture", &rows2, &entries,
                0, "trusted", 1, None, Some(("turbo-lean-ci-gate", "test", &[], None)),
            )?;
            drop(guard);
            for (i, (e, b)) in specs.iter().enumerate() {
                let p = s.blob_path(&e.blob_hash);
                let ino = p.metadata()?.ino();
                assert_eq!(ino, b2_inos[i]);
                assert!(is_exclusively_created_immutable_cas_inode(&p.metadata()?, &e.blob_hash));
                assert_eq!(ensure_blob_file(&s.root, &p, &e.blob_hash, b, false)?.0 as u64, ino);
                s.ensure_blob_uncompressed(&e.blob_hash)?;
                assert_eq!(p.metadata()?.ino(), ino);
            }
            println!("satfull sat{n} count={n} single_stage=true lossless=true sync=2");

            let mut us = store(&format!("unit{n}"))?;
            us.conn.execute_batch("PRAGMA synchronous = FULL;")?;
            let items: Vec<(String, Vec<u8>, String, String, u64)> = (0..n).map(|i| {
                let (b, rel) = if i == 0 { (DATA.to_vec(), "out.ir.sig".into()) }
                    else { (format!("unit-{n}-{i}").into_bytes(), format!("unit_{i}.ir.sig")) };
                let h = blake3::hash(&b).to_hex().to_string();
                let sz = b.len() as u64;
                (h, b, "ir_sig".into(), rel, sz)
            }).collect();
            let mut lease = unit_lease(&mut us, "module_unit")?;
            let _ugc = acquire_cas_publication_guard(&us.root)?;
            let uguard = us.native_ingest_guard()?;
            let staged = us.stage_blob_batch(&items, "trusted", 1, Some((&uguard, &mut lease)))?;
            let unit_inos: Vec<u64> = items.iter().map(|(h, _, _, _, _)| {
                let m = us.blob_path(h).metadata()?;
                assert!(is_exclusively_created_immutable_cas_inode(&m, h));
                Ok(m.ino())
            }).collect::<Result<_>>()?;
            us.conn.execute_batch("CREATE TEMP TRIGGER fail_usat BEFORE INSERT ON action_outputs BEGIN SELECT RAISE(ABORT,'unit sat rollback'); END;")?;
            let uerr = us.publish_action(&lease, &staged, 0, 0, 0, "trusted").unwrap_err();
            assert!(format!("{uerr:#}").contains("unit sat rollback") && us.conn.is_autocommit());
            assert_eq!(
                (us.conn.query_row("PRAGMA foreign_keys", [], |r| r.get::<_, i64>(0))?,
                 us.conn.query_row("PRAGMA synchronous", [], |r| r.get::<_, i64>(0))?),
                (1, 2)
            );
            us.conn.execute_batch("DROP TRIGGER fail_usat;")?;
            let staged2 = us.stage_blob_batch(&items, "trusted", 1, Some((&uguard, &mut lease)))?;
            us.publish_action(&lease, &staged2, 0, 0, 0, "trusted")?;
            let probe = us.root.join("pkg_probe/.lake/packages/dep/.lake/build/lib/lean/Dep");
            fs::create_dir_all(&probe)?;
            for (i, (h, _, _, _, sz)) in items.iter().enumerate() {
                let p = us.blob_path(h);
                assert_eq!(p.metadata()?.ino(), unit_inos[i]);
                let dst = probe.join(format!("M_{i}.olean"));
                assert_eq!(install_verified_blob_to_path(&p, &dst, h, *sz)?, "hardlink");
                assert_eq!(dst.metadata()?.ino(), unit_inos[i]);
            }
            fs::remove_dir_all(us.root.join("pkg_probe"))?;
            println!("satunit unit{n} count={n} preserved_inos=true hardlinked={n} sync=2");
        }
        Ok(())
    }

    #[test]
    fn bulk_write_pragma_preservation() -> Result<()> {
        let mut s = store("bulkpragma")?;
        let e = entry();
        let check_pragmas = |conn: &Connection, exp_sync: i64| -> Result<()> {
            assert!(conn.is_autocommit());
            let fk: i64 = conn.query_row("PRAGMA foreign_keys", [], |r| r.get(0))?;
            let sync: i64 = conn.query_row("PRAGMA synchronous", [], |r| r.get(0))?;
            assert_eq!((fk, sync), (1, exp_sync));
            let fk_err = conn.execute("INSERT INTO attestations VALUES ('missing_act','c','v','[]',NULL,0)", []).unwrap_err();
            assert!(format!("{fk_err:#}").contains("FOREIGN KEY constraint failed"));
            Ok(())
        };
        let mk_act = |key: String| ActionRecord {
            action_key: key, toolchain_githash: "test".into(), kind: "olean".into(),
            status: "completed".into(), fencing_token: 1, output_manifest_hash: "m".into(),
            duration_ms: 1, peak_pss_bytes: 0, heartbeats: 0, trust_domain: "trusted".into(),
            outputs: vec![e.clone()],
        };
        for target_sync in [1i64, 2i64] {
            for mode in ["ABORT", "ROLLBACK"] {
                s.conn.execute_batch(&format!(
                    "PRAGMA foreign_keys = OFF; PRAGMA synchronous = {target_sync};
                     CREATE TEMP TRIGGER fail_bulk BEFORE INSERT ON action_outputs
                     BEGIN SELECT RAISE({mode},'bulk {mode}'); END;"
                ))?;
                let thm = [(format!("thm_fail_{target_sync}_{mode}"), "d".into(), DATA.to_vec(), 1)];
                assert!(s.batch_publish_theorem_shards("test", "trusted", &thm).is_err());
                check_pragmas(&s.conn, target_sync)?;

                let SingleflightOutcome::Leader(lease) = s.acquire_singleflight(
                    &format!("act_fail_{target_sync}_{mode}"), "test", "olean", "trusted",
                )? else { anyhow::bail!("unexpected hit") };
                assert!(s.publish_action_with_blob(&lease, DATA, &e.kind, &e.rel_path, 1, "trusted").is_err());
                check_pragmas(&s.conn, target_sync)?;

                let ino = s.blob_path(&e.blob_hash).metadata()?.ino() as i64;
                assert!(batch_import_pack_metadata_with_domain(
                    &s.conn, &[(e.blob_hash.clone(), e.kind.clone(), e.size_bytes as i64, ino)],
                    &[mk_act(format!("pack_fail_{target_sync}_{mode}"))], "trusted",
                ).is_err());
                check_pragmas(&s.conn, target_sync)?;
                s.conn.execute_batch("DROP TRIGGER fail_bulk;")?;
            }
        }
        s.conn.execute_batch("PRAGMA foreign_keys = ON; PRAGMA synchronous = FULL;")?;
        let SingleflightOutcome::Leader(lease_ok) =
            s.acquire_singleflight("act_bulk_ok", "test", "olean", "trusted")?
        else { anyhow::bail!("unexpected hit") };
        s.publish_action_with_blob(&lease_ok, DATA, &e.kind, &e.rel_path, 1, "trusted")?;
        check_pragmas(&s.conn, 2)?;
        s.batch_publish_theorem_shards("test", "trusted", &[("thm_bulk_ok".into(), "decl_ok".into(), DATA.to_vec(), 1)])?;
        check_pragmas(&s.conn, 2)?;
        let ino = s.blob_path(&e.blob_hash).metadata()?.ino() as i64;
        assert_eq!(batch_import_pack_metadata_with_domain(
            &s.conn, &[(e.blob_hash.clone(), e.kind.clone(), e.size_bytes as i64, ino)],
            &[mk_act("pack_bulk_ok".into())], "trusted",
        )?, (1, 1));
        check_pragmas(&s.conn, 2)?;
        s.sync_sqlite_durable()?;
        check_pragmas(&s.conn, 2)?;
        println!("bulkpragma paths=3 modes=ABORT,ROLLBACK sync_preserved=1,2 final_ino={ino}");
        Ok(())
    }

    fn all_256_shard_specs(tag: &str) -> Vec<(BlobEntry, Vec<u8>)> {
        let (e0, p0) = (entry(), u8::from_str_radix(&entry().blob_hash[..2], 16).unwrap());
        (0u16..256).map(|p| {
            let pb = p as u8;
            if pb == p0 { return (e0.clone(), DATA.to_vec()); }
            (0u32..).find_map(|k| {
                let b = format!("{tag}-{pb:02x}-{k}").into_bytes();
                let h = blake3::hash(&b);
                (h.as_bytes()[0] == pb).then(|| (BlobEntry { blob_hash: h.to_hex().to_string(), size_bytes: b.len() as u64, kind: "ir_sig".into(), rel_path: format!("s_{pb:02x}.ir.sig") }, b))
            }).unwrap()
        }).collect()
    }
    fn snap_outside_tree(root: &Path) -> Result<Vec<(PathBuf, u64, Vec<u8>)>> {
        let (mut out, mut stack) = (Vec::new(), vec![root.to_path_buf()]);
        while let Some(d) = stack.pop() {
            for ent in fs::read_dir(d)? {
                let p = ent?.path();
                let m = p.symlink_metadata()?;
                if m.is_dir() { stack.push(p); } else { out.push((p.clone(), m.ino(), if m.is_file() { fs::read(&p)? } else { Vec::new() })); }
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(out)
    }
    fn publish_unit_one(st: &mut TurboStore, e: &BlobEntry) -> Result<()> {
        let (mut lease, _gc, g) = (unit_lease(st, "module_unit")?, acquire_cas_publication_guard(&st.root)?, st.native_ingest_guard()?);
        let ents = st.stage_blob_batch(&[(e.blob_hash.clone(), DATA.to_vec(), e.kind.clone(), e.rel_path.clone(), e.size_bytes)], "trusted", 1, Some((&g, &mut lease)))?;
        st.publish_action(&lease, &ents, 0, 0, 0, "trusted").map(|_| ())
    }

    #[test]
    fn all_256_shards_under_rlimit_256_no_emfile() -> Result<()> {
        // The registry cap is fixed per process at first use and the lowered fd limit
        // would leak into later tests, so the body runs in a private child process.
        const CHILD: &str = "TURBO_SEALPOLICY_ALL256_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let out = std::process::Command::new(std::env::current_exe()?)
                .args(["--exact", "db::sealpolicy::all_256_shards_under_rlimit_256_no_emfile", "--test-threads=1", "--nocapture"])
                .env(CHILD, "1").output()?;
            print!("{}", String::from_utf8_lossy(&out.stdout));
            assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("emfile=0"), "{}", String::from_utf8_lossy(&out.stderr));
            return Ok(());
        }
        let mut rl = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
        assert_eq!(unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut rl) }, 0);
        if rl.rlim_cur > 256 { rl.rlim_cur = 256; assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &rl) }, 0); }
        let cap = exclusively_created_cas_registry_max_entries();
        assert_eq!(cap, 64);
        let (mut us, unit_specs) = (store("all256unit")?, all_256_shard_specs("u256"));
        for (e, b) in unit_specs.iter().take(cap) { ensure_blob_file(&us.root, &us.blob_path(&e.blob_hash), &e.blob_hash, b, true)?; }
        assert_eq!(exclusively_created_cas_registry().lock().unwrap().pinned_fds, cap);
        let items: Vec<_> = unit_specs.iter().map(|(e, b)| (e.blob_hash.clone(), b.clone(), e.kind.clone(), e.rel_path.clone(), e.size_bytes)).collect();
        let (mut lease, _ugc, uguard) = (unit_lease(&mut us, "module_unit")?, acquire_cas_publication_guard(&us.root)?, us.native_ingest_guard()?);
        let staged = us.stage_blob_batch(&items, "trusted", 1, Some((&uguard, &mut lease)))?;
        assert!(staged.len() == 256 && fs::read_dir("/proc/self/fd")?.count() < 256);
        us.publish_action(&lease, &staged, 0, 0, 0, "trusted")?;
        drop((uguard, _ugc, lease));
        let probe = us.root.join("pkg_probe/.lake/packages/dep/.lake/build/lib/lean/Dep");
        fs::create_dir_all(&probe)?;
        for (i, (e, _)) in unit_specs.iter().enumerate() {
            let p = us.blob_path(&e.blob_hash);
            assert!(is_exclusively_created_immutable_cas_inode(&p.metadata()?, &e.blob_hash));
            assert_eq!(install_verified_blob_to_path(&p, &probe.join(format!("U_{i}.olean")), &e.blob_hash, e.size_bytes)?, "hardlink");
        }
        fs::remove_dir_all(us.root.join("pkg_probe"))?;

        let (mut fs_store, full_specs) = (store("all256full")?, all_256_shard_specs("f256"));
        let (full_entries, _fgc, mut batch) = (full_specs.iter().map(|(e, _)| e.clone()).collect::<Vec<_>>(), acquire_cas_publication_guard(&fs_store.root)?, PreparedNativeBatch::default());
        for (e, b) in &full_specs { batch.prepare(&fs_store, e, b)?; }
        assert_eq!(exclusively_created_cas_registry().lock().unwrap().pinned_fds, cap);
        let (fguard, mut rows) = (fs_store.native_ingest_guard()?, Vec::new());
        batch.publish(&fs_store, &fguard, &mut rows)?;
        assert_eq!(rows.len(), 256);
        let project = fs_store.root.join("fixture");
        fs::create_dir_all(&project)?;
        for (e, b) in &full_specs { fs::write(project.join(&e.rel_path), b)?; }
        fs_store.publish_ingested_worktree_action(None, "full", "test", "module_full", &project, "fixture", &rows, &full_entries, 0, "trusted", 1, None, Some(("turbo-lean-ci-gate", "test", &[], None)))?;
        fs::remove_dir_all(&project)?;
        fs::create_dir(&project)?;
        fs::write(project.join("out.ir.sig"), DATA)?;
        println!("all256 unit=256 full=256 stripes={CAS_LOCK_STRIPES} pinned_cap={cap} emfile=0");
        Ok(())
    }

    #[test]
    fn cooperating_peer_contention_and_cloexec_hygiene() -> Result<()> {
        use std::{io::BufRead, os::unix::io::AsRawFd, process::{Command, Stdio}};
        let chk_ce = |fd: libc::c_int| assert!(unsafe { libc::fcntl(fd, libc::F_GETFD) } & libc::FD_CLOEXEC != 0);
        let probe_dir = std::env::temp_dir().join(format!("cloexec-probe-{}", std::process::id()));
        fs::create_dir_all(&probe_dir)?;
        {
            let (mut ps, ps2) = (TurboStore::open(Some(&probe_dir.join("s1")))?, TurboStore::open(Some(&probe_dir.join("s2")))?);
            let specs16: Vec<_> = all_256_shard_specs("ce").into_iter().take(16).map(|(e, _)| e).collect();
            let (gc_g, sf_l, ing_g, root_g) = (acquire_cas_publication_guard(&ps.root)?, unit_lease(&mut ps, "module_unit")?, ps.native_ingest_guard()?, open_dir_fd(&ps.root, false)?);
            try_flock_fd(&root_g, true)?;
            let stripe_gs = ps.lock_unit_shards(&specs16)?;
            assert_eq!(stripe_gs.len(), CAS_LOCK_STRIPES as usize);
            let (def_g, shm_path) = (crate::pack::acquire_deferred_pack_lock(&ps.root)?, probe_dir.join("shm.lock"));
            let (shm_g, e2) = (crate::shm_cache::acquire_flock(&shm_path, true, true)?.expect("shm lock"), entry());
            ensure_blob_file(&ps2.root, &ps2.blob_path(&e2.blob_hash), &e2.blob_hash, DATA, true)?;
            let swap_g = cas_swap_locks(&ps2.blob_path(&e2.blob_hash))?.expect("swap locks");
            for fd in [gc_g.file.as_raw_fd(), sf_l.lock_file.as_raw_fd(), ing_g.as_raw_fd(), root_g.as_raw_fd(), swap_g._root.as_raw_fd(), swap_g._stripe.as_raw_fd(), swap_g._shard.as_raw_fd()] { chk_ce(fd); }
            for f in &stripe_gs { chk_ce(f.as_raw_fd()); }
            let mut child = Command::new(std::env::current_exe()?).args(["--exact", "db::sealpolicy::preflight", "--nocapture"])
                .env("TURBO_SEALPOLICY_CLOEXEC_CHILD", &probe_dir).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
            let (mut rdr, mut line) = (std::io::BufReader::new(child.stdout.take().unwrap()), String::new());
            while !line.contains("CLOEXEC_OK") { line.clear(); assert!(rdr.read_line(&mut line)? > 0, "child exited without CLOEXEC_OK"); }
            drop((swap_g, shm_g, def_g, stripe_gs, root_g, ing_g, sf_l, gc_g));
            try_flock_fd(&open_dir_fd(&ps.root, false)?, true)?;
            drop(ps.lock_unit_shards(&specs16)?);
            try_flock_fd(&open_store_subdir_fd(&ps.root, "blobs", false)?, true)?;
            assert!(try_acquire_cas_gc_guard(&ps.root)?.is_some() && ps.try_lock_singleflight("unitkey").is_some() && crate::shm_cache::acquire_flock(&shm_path, true, true)?.is_some());
            drop(child.stdin.take());
            assert!(child.wait()?.success());
        }
        fs::remove_dir_all(&probe_dir)?;

        let (mut s, e0) = (store("peerlock")?, entry());
        full(&mut s, &e0)?;
        let root = s.root.clone();
        let same8c: Vec<_> = (0u32..).filter_map(|n| {
            let b = format!("same8c-{n}").into_bytes();
            let h = blake3::hash(&b);
            (h.as_bytes()[0] == 0x8c).then(|| (BlobEntry { blob_hash: h.to_hex().to_string(), size_bytes: b.len() as u64, kind: "ir_sig".into(), rel_path: format!("p8c_{n}.ir.sig") }, b))
        }).take(6).collect();
        let multi16: Vec<_> = all_256_shard_specs("mp").into_iter().take(16).collect();
        std::thread::scope(|scope| -> Result<()> {
            let (r1, r2, r3, r4) = (root.clone(), root.clone(), root.clone(), root.clone());
            let (s8c_a, s8c_b, e_full, m16) = (same8c[..3].to_vec(), same8c[3..].to_vec(), e0.clone(), multi16.clone());
            let t1 = scope.spawn(move || -> Result<()> {
                let st = TurboStore::open(Some(&r1))?;
                for round in 0..4 {
                    for (e, b) in &s8c_a {
                        st.store_immutable_blob(b, &e.kind, "trusted", 0)?;
                        let dst = st.blob_path(&e.blob_hash);
                        if round % 2 == 0 { let _h = cas_swap_locks(&dst)?; std::thread::sleep(std::time::Duration::from_millis(8)); }
                        write_blob_atomic(&r1, &dst, &e.blob_hash, b, true)?;
                    }
                }
                Ok(())
            });
            let t2 = scope.spawn(move || -> Result<()> {
                let mut st = TurboStore::open(Some(&r2))?;
                let items: Vec<_> = s8c_b.iter().map(|(e, b)| (e.blob_hash.clone(), b.clone(), e.kind.clone(), e.rel_path.clone(), e.size_bytes)).collect();
                for round in 0..4 {
                    let SingleflightOutcome::Leader(mut l) = st.acquire_singleflight(&format!("u8c_{round}"), "test", "module_unit", "trusted")? else { anyhow::bail!("hit") };
                    let (_gc, g) = (acquire_cas_publication_guard(&st.root)?, st.native_ingest_guard()?);
                    let ents = st.stage_blob_batch(&items, "trusted", 1, Some((&g, &mut l)))?;
                    st.publish_action(&l, &ents, 0, 0, 0, "trusted")?;
                }
                Ok(())
            });
            let t3 = scope.spawn(move || -> Result<()> {
                let mut st = TurboStore::open(Some(&r3))?;
                for _ in 0..4 { full(&mut st, &e_full)?; }
                Ok(())
            });
            let t4 = scope.spawn(move || -> Result<()> {
                let (mut st, (e1, b1)) = (TurboStore::open(Some(&r4))?, &m16[0]);
                let (items, all16) = ([(e1.blob_hash.clone(), b1.clone(), "csimp_posture".into(), "thm:csimp_posture".into(), e1.size_bytes)], m16.iter().map(|(e, _)| e.clone()).collect::<Vec<_>>());
                for round in 0..4 {
                    let SingleflightOutcome::Leader(mut l) = st.acquire_singleflight(&format!("cs16_{round}"), "test", "csimp_obs", "trusted")? else { anyhow::bail!("hit") };
                    let (_gc, g) = (acquire_cas_publication_guard(&st.root)?, st.native_ingest_guard()?);
                    let ents = st.stage_blob_batch(&items, "trusted", 0, Some((&g, &mut l)))?;
                    drop(st.lock_unit_shards(&all16)?);
                    st.publish_action(&l, &ents, 0, 0, 0, "trusted")?;
                }
                Ok(())
            });
            for t in [t1, t2, t3, t4] { t.join().unwrap()?; }
            Ok(())
        })?;
        for (e, b) in &same8c[..3] {
            s.conn.execute("UPDATE blobs SET inode=?1 WHERE blob_hash=?2", params![s.blob_path(&e.blob_hash).metadata()?.ino() as i64, e.blob_hash])?;
            assert_eq!(fs::read(s.blob_path(&e.blob_hash))?, *b);
        }
        println!("peerlock cloexec=true child_inherited=0 threads=4 aborts=0");
        Ok(())
    }

    #[test]
    fn symlinked_cas_and_lock_dirs_fail_closed() -> Result<()> {
        use std::os::unix::fs::symlink;
        let (scratch, e) = (std::env::temp_dir().join(format!("sym-probe-{}", std::process::id())), entry());
        let outside = scratch.join("outside");
        for sub in ["blobs/8c", "shard", "staging", "locks"] { fs::create_dir_all(outside.join(sub))?; }
        for (rel, body) in [(format!("blobs/8c/{}", e.blob_hash), b"ob".as_slice()), (format!("shard/{}", e.blob_hash), b"os"),
            ("staging/canary.tmp".into(), b"ost"), ("locks/store_tree_durable.v1".into(), b"1\n"),
            ("locks/gc_publish.lock".into(), b"ol"), ("locks/cas_stripe_0c.lock".into(), b"ostp"), ("locks/unitkey.lock".into(), b"osf")] { fs::write(outside.join(rel), body)?; }
        let baseline = snap_outside_tree(&outside)?;
        for sub in ["blobs", "staging", "locks"] {
            let cold = scratch.join(format!("cold_{sub}"));
            fs::create_dir_all(&cold)?;
            symlink(outside.join(sub), cold.join(sub))?;
            assert!(TurboStore::open(Some(&cold)).is_err());
        }
        for (rel, target) in [("blobs", "blobs"), ("blobs/8c", "shard")] {
            let mut sw = TurboStore::open(Some(&scratch.join(format!("w_{target}"))))?;
            fixture(&sw, &e, "olean", 0, DATA)?;
            fs::remove_dir_all(sw.root.join(rel))?;
            symlink(outside.join(target), sw.root.join(rel))?;
            let dst = sw.blob_path(&e.blob_hash);
            if rel == "blobs" { assert!(sw.native_ingest_guard().is_err()); }
            assert!(cas_swap_locks(&dst).is_err() && sw.lock_unit_shards(std::slice::from_ref(&e)).is_err());
            assert!(ensure_blob_file(&sw.root, &dst, &e.blob_hash, DATA, false).is_err() && write_blob_atomic(&sw.root, &dst, &e.blob_hash, DATA, true).is_err());
            assert!(matches!(probe_blob_digest(&dst, &e.blob_hash, e.size_bytes), BlobDisk::Torn) && read_cas_blob_verified(&dst, &e.blob_hash, Some(e.size_bytes)).is_none());
            assert!(sw.ensure_blob_uncompressed(&e.blob_hash).is_err() && verify_cas_source_or_evict_torn(&sw.root, &dst, &e.blob_hash, e.size_bytes).is_err() && sw.run_gc(0, 3600, false).is_err());
        }
        let mut st = TurboStore::open(Some(&scratch.join("w_stage")))?;
        fs::remove_dir_all(st.root.join("staging"))?;
        symlink(outside.join("staging"), st.root.join("staging"))?;
        assert!(PreparedNativeBatch::default().prepare(&st, &e, DATA).is_err() && write_blob_atomic(&st.root, &st.blob_path(&e.blob_hash), &e.blob_hash, DATA, false).is_err() && st.run_gc(0, 3600, false).is_err());

        let mut sl = TurboStore::open(Some(&scratch.join("w_locks")))?;
        fs::remove_dir_all(sl.root.join("locks"))?;
        symlink(outside.join("locks"), sl.root.join("locks"))?;
        assert!(ensure_store_locks_dir_durable(&sl.root).is_err() && acquire_cas_publication_guard(&sl.root).is_err() && crate::pack::acquire_deferred_pack_lock(&sl.root).is_err());
        assert!(sl.acquire_singleflight("unitkey", "test", "module_unit", "trusted").is_err() && sl.lock_unit_shards(std::slice::from_ref(&e)).is_err());

        let mut slf = TurboStore::open(Some(&scratch.join("w_lockfiles")))?;
        for lf in ["gc_publish.lock", "cas_stripe_0c.lock", "unitkey.lock"] { let p = slf.root.join("locks").join(lf); let _ = fs::remove_file(&p); symlink(outside.join("locks").join(lf), &p)?; }
        assert!(acquire_cas_publication_guard(&slf.root).is_err() && slf.acquire_singleflight("unitkey", "test", "module_unit", "trusted").is_err());
        assert!(slf.lock_unit_shards(std::slice::from_ref(&e)).is_err() && cas_swap_locks(&slf.blob_path(&e.blob_hash)).is_err());
        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        publish_unit_one(&mut store("symlinkguard")?, &e)?;
        println!("symlinkguard surfaces=4 outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn b1_b2_b3_symlink_escapes_fail_closed() -> Result<()> {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let _env_lock = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let (scratch, e, a64, b64) = (std::env::temp_dir().join(format!("b123-probe-{}", std::process::id())), entry(), "a".repeat(64), "b".repeat(64));
        let outside = scratch.join("outside");
        for sub in ["locks", "staging/eval_shm_cache", "shard", "blobs"] { fs::create_dir_all(outside.join(sub))?; }
        for (rel, body) in [("locks/deferred_pack_v3.domain", b"dom".as_slice()), ("locks/cached_portable_manifest.json", b"{\"version\":2}"),
            ("locks/last_full_export_0.bin", b"exp0"), ("locks/last_full_export_1.bin", b"exp1"), ("locks/imported_pack_attestations.json", b"{}"),
            ("locks/verifier_replay_hmac_key.lock", b"kl"), ("staging/eval_shm_cache/a.bin", &vec![b'a'; 1024 * 1024]), ("staging/eval_shm_cache/b.bin", &vec![b'b'; 1024 * 1024])] {
            fs::write(outside.join(rel), body)?;
        }
        fs::write(outside.join(format!("shard/{}", e.blob_hash)), DATA)?;
        let baseline = snap_outside_tree(&outside)?;

        let sl = TurboStore::open(Some(&scratch.join("b1_locks")))?;
        fs::remove_dir_all(sl.root.join("locks"))?;
        symlink(outside.join("locks"), sl.root.join("locks"))?;
        assert!(sl.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod", &[]).is_err() && sl.record_kernel_audited_olean(&a64, &b64, 1, "tc", "pol", "Mod", &[]).is_err());

        let sl_pre = TurboStore::open(Some(&scratch.join("b1_prekey")))?;
        sl_pre.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod", &[])?;
        assert!(sl_pre.has_kernel_replayed_olean("Mod", &a64, &b64, 1, "tc", &[]));
        fs::remove_dir_all(sl_pre.root.join("locks"))?;
        symlink(outside.join("locks"), sl_pre.root.join("locks"))?;
        assert!(!sl_pre.has_kernel_replayed_olean("Mod", &a64, &b64, 1, "tc", &[]) && sl_pre.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod2", &[]).is_err());

        let sl_lf = TurboStore::open(Some(&scratch.join("b1_lf")))?;
        symlink(outside.join("locks/verifier_replay_hmac_key.lock"), sl_lf.root.join("locks/verifier_replay_hmac_key.lock"))?;
        assert!(sl_lf.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod", &[]).is_err());
        fs::remove_file(sl_lf.root.join("locks/verifier_replay_hmac_key.lock"))?;
        symlink(outside.join("locks/deferred_pack_v3.domain"), sl_lf.root.join(VERIFIER_REPLAY_HMAC_KEY_FILENAME))?;
        assert!(sl_lf.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod", &[]).is_err());

        for sub in ["locks", "blobs", "staging"] {
            let warm = scratch.join(format!("b2_warm_{sub}"));
            drop(TurboStore::open(Some(&warm))?);
            fs::remove_dir_all(warm.join(sub))?;
            symlink(outside.join(sub), warm.join(sub))?;
            assert!(TurboStore::open(Some(&warm)).is_err());
        }
        let cold = scratch.join("b2_cold");
        fs::create_dir_all(&cold)?;
        symlink(outside.join("locks"), cold.join("locks"))?;
        assert!(!crate::pack::try_stateless_noop_pull_sync(&cold, "http://127.0.0.1:1") && crate::pack::try_stateless_push_sync(&cold, "http://127.0.0.1:1").is_none());
        assert!(crate::pack::purge_orphan_locks_sidecars_on_cold_db_durable(&cold).is_err());

        let pub755 = scratch.join("pub_stage_755");
        fs::create_dir_all(&pub755)?;
        fs::set_permissions(&pub755, fs::Permissions::from_mode(0o755))?;
        struct EnvRestore(Option<std::ffi::OsString>, Option<std::ffi::OsString>);
        impl Drop for EnvRestore {
            fn drop(&mut self) {
                match &self.0 { Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v), None => std::env::remove_var("TURBO_LEAN_STAGING_DIR") }
                match &self.1 { Some(v) => std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", v), None => std::env::remove_var("TURBO_LEAN_MAX_MEMORY_MB") }
            }
        }
        {
            let _env_g = EnvRestore(std::env::var_os("TURBO_LEAN_STAGING_DIR"), std::env::var_os("TURBO_LEAN_MAX_MEMORY_MB"));
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &pub755);
            std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "1");
            let mut st = TurboStore::open(Some(&scratch.join("b3_stage")))?;
            assert_eq!(st.fast_staging_dir(), st.root.join("staging"));
            fs::remove_dir_all(st.root.join("staging"))?;
            symlink(outside.join("staging"), st.root.join("staging"))?;
            assert!(st.fast_staging_dir() != st.root.join("staging") && fs::create_dir_all(st.fast_staging_dir()).is_err() && crate::shm_cache::enforce_shm_quota_lru(&st.fast_staging_dir().join("eval_shm_cache"), 1)? == (0, 0) && st.run_gc(0, 3600, false).is_err());
        }
        let (mut swt, wt_dir) = (TurboStore::open(Some(&scratch.join("b3_wt")))?, scratch.join("wt_live"));
        fs::create_dir_all(&wt_dir)?;
        let wt_file = wt_dir.join("out.ir.sig");
        fs::hard_link(outside.join(format!("shard/{}", e.blob_hash)), &wt_file)?;
        fixture(&swt, &e, "olean", 0, DATA)?;
        swt.conn.execute("INSERT INTO worktrees (worktree_id, root_path, project_name, last_seen) VALUES ('w1', ?1, 'p', 1)", params![wt_dir.to_string_lossy().to_string()])?;
        swt.conn.execute("INSERT INTO worktree_installations (worktree_id, rel_path, blob_hash, link_mode) VALUES ('w1', 'out.ir.sig', ?1, 'hardlink')", params![e.blob_hash])?;
        fs::remove_dir_all(swt.root.join("blobs/8c"))?;
        symlink(outside.join("shard"), swt.root.join("blobs/8c"))?;
        assert!(swt.run_gc(u64::MAX, 0, true).is_err() && wt_file.exists());
        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        publish_unit_one(&mut store("b123guard")?, &e)?;
        println!("b123guard b1=closed b2=closed b3=closed outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn b4_anchored_symlink_store_roots_and_project_blobs() -> Result<()> {
        use std::os::unix::fs::symlink;
        let (scratch, e, a64, b64) = (std::env::temp_dir().join(format!("b4-probe-{}", std::process::id())), entry(), "c".repeat(64), "d".repeat(64));
        fs::create_dir_all(scratch.join("sym"))?;
        let mut roots = Vec::new();
        for leaf in ["locks", "staging", "blobs"] {
            let (real, link) = (scratch.join(format!("real_{leaf}")), scratch.join("sym").join(leaf));
            fs::create_dir_all(&real)?;
            symlink(&real, &link)?;
            roots.push(link);
        }
        for rel in ["dir_root/blobs", "nested_blobs/blobs/cache"] { let p = scratch.join(rel); fs::create_dir_all(&p)?; roots.push(p); }
        for sr in &roots {
            {
                let mut st = TurboStore::open(Some(sr))?;
                sync_dir(sr)?;
                st.record_kernel_replayed_olean(&a64, &b64, 1, "tc", "Mod", &[])?;
                assert!(st.has_kernel_replayed_olean("Mod", &a64, &b64, 1, "tc", &[]));
                publish_unit_one(&mut st, &e)?;
                full(&mut st, &e)?;
                let _ = st.run_gc(u64::MAX, 3600, true)?;
            }
            let reopened = TurboStore::open(Some(sr))?;
            assert!(reopened.has_kernel_replayed_olean("Mod", &a64, &b64, 1, "tc", &[]) && reopened.read_blob_verified(&e.blob_hash)? == DATA);
        }
        let proj_art = scratch.join("proj/.lake/build/lib/lean/blobs/sub/Foo.olean");
        fs::create_dir_all(proj_art.parent().unwrap())?;
        write_bytes_durable(&proj_art, DATA, &[])?;
        sync_dir(proj_art.parent().unwrap())?;
        assert!(open_regular_nofollow(&proj_art)?.1.len() == DATA.len() as u64 && read_regular_nofollow(&proj_art).map(|(b, _)| b) == Some(DATA.to_vec()));

        let (real_retained, sym_locks_root) = (store("b4anchor")?.root.clone(), scratch.join("locks"));
        symlink(&real_retained, &sym_locks_root)?;
        {
            let mut via_locks = TurboStore::open(Some(&sym_locks_root))?;
            sync_dir(&sym_locks_root)?;
            publish_unit_one(&mut via_locks, &e)?;
            let dst_art = scratch.join("proj/.lake/build/lib/lean/blobs/sub/Installed.olean");
            assert!(install_verified_blob_to_path(&via_locks.blob_path(&e.blob_hash), &dst_art, &e.blob_hash, e.size_bytes).is_ok());
            assert_eq!(read_regular_nofollow(&dst_art).map(|(b, _)| b), Some(DATA.to_vec()));
        }
        fs::remove_dir_all(&scratch)?;
        println!("b4anchor roots=5 project_blobs_sub=ok via_locks_symlink=ok");
        Ok(())
    }

    fn is_eloop(err: &anyhow::Error) -> bool {
        err.chain().any(|c| c.downcast_ref::<std::io::Error>().is_some_and(|i| i.raw_os_error() == Some(libc::ELOOP)))
    }
    fn clean_tmp_shared_cas() {
        let p = std::env::temp_dir().join(format!("turbo_lean_shared_cas_blobs_{}", unsafe { libc::geteuid() }));
        if p.starts_with(std::env::temp_dir()) { let _ = fs::remove_dir_all(p); }
    }

    #[test]
    fn b2_b4_stateless_pack_and_caller_anchors_fail_closed() -> Result<()> {
        use std::os::unix::fs::symlink;
        let (scratch, e, empty) = (std::env::temp_dir().join(format!("b24-probe-{}", std::process::id())), entry(), std::collections::HashSet::new());
        let ep = BlobEntry { kind: "olean".into(), rel_path: "Mod.olean".into(), ..e.clone() };
        let src_st = TurboStore::open(Some(&scratch.join("src_pack")))?;
        fixture(&src_st, &ep, "olean", 1, DATA)?;
        let (acts, blobs, _, pack_bytes) = crate::pack::export_pack_filtered_with_mode(&src_st, true, &empty, &empty, false)?;
        assert_eq!((acts, blobs), (1, 1));
        let pack_file = scratch.join("seed.tlpack");
        fs::write(&pack_file, &pack_bytes)?;
        let mut imp_st = TurboStore::open(Some(&scratch.join("warm_imp")))?;
        assert_eq!(crate::pack::import_pack_with_policy(&mut imp_st, &pack_file, Some("trusted"), None, true)?, (1, 1));
        assert_eq!(crate::pack::try_stateless_warm_import_with_domain(&imp_st.root, &pack_file, Some("trusted"), None, true), Some((1, 1)));
        let (real_stamp, hlen) = (fs::read(imp_st.root.join("locks/last_import_stamp"))?, u64::from_le_bytes(pack_bytes[8..16].try_into().unwrap()) as usize);
        let manifest: crate::pack::PackManifest = serde_json::from_slice(&pack_bytes[16..16 + hlen])?;
        let (staged_blobs, _) = crate::pack::prestage_blobs_from_shared_cas(&imp_st.root, &manifest).context("prestage")?;

        let outside = scratch.join("outside");
        for sub in ["locks", "shard", "fastcheck_bins"] { fs::create_dir_all(outside.join(sub))?; }
        for (rel, body) in [("locks/last_import_stamp", real_stamp.as_slice()), ("locks/forged_stamp", real_stamp.as_slice()),
            ("locks/last_full_export_0.bin", b"out_exp0"), ("locks/last_full_export_1.bin", b"out_exp1"), ("fastcheck_bins/fc0", b"bin0")] { fs::write(outside.join(rel), body)?; }
        fs::write(outside.join(format!("shard/{}", e.blob_hash)), DATA)?;
        let (baseline, cold) = (snap_outside_tree(&outside)?, scratch.join("cold_stateless"));
        fs::create_dir_all(&cold)?;
        symlink(outside.join("locks"), cold.join("locks"))?;
        assert!(crate::pack::try_stateless_warm_import_with_domain(&cold, Path::new("/nonexistent"), None, None, false).is_none());
        assert!(crate::pack::try_stateless_warm_import_with_domain(&cold, &pack_file, Some("trusted"), None, true).is_none());

        fs::remove_file(imp_st.root.join("locks/last_import_stamp"))?;
        symlink(outside.join("locks/forged_stamp"), imp_st.root.join("locks/last_import_stamp"))?;
        assert!(crate::pack::try_stateless_warm_import_with_domain(&imp_st.root, &pack_file, Some("trusted"), None, true).is_none());
        for nw in [0usize, 1] { assert!(is_eloop(&crate::pack::finish_import_from_prestaged_shared_cas_inner(&mut imp_st, &manifest, &staged_blobs, nw, "trusted", None, true, None).unwrap_err())); }
        let _ = (fs::remove_dir_all(imp_st.fast_staging_dir()), fs::remove_file(imp_st.root.join("locks/last_full_export_0.bin")));
        symlink(outside.join("locks/last_full_export_0.bin"), imp_st.root.join("locks/last_full_export_0.bin"))?;
        assert!(is_eloop(&crate::pack::export_pack_filtered_with_mode(&imp_st, true, &empty, &empty, false).unwrap_err()));
        fs::remove_dir_all(imp_st.root.join("locks"))?;
        symlink(outside.join("locks"), imp_st.root.join("locks"))?;
        assert!(crate::pack::try_stateless_warm_import_with_domain(&imp_st.root, &pack_file, Some("trusted"), None, true).is_none());
        assert!(is_eloop(&crate::pack::finish_import_from_prestaged_shared_cas_inner(&mut imp_st, &manifest, &staged_blobs, 1, "trusted", None, true, None).unwrap_err()));
        assert!(is_eloop(&crate::pack::export_pack_filtered_with_mode(&imp_st, true, &empty, &empty, false).unwrap_err()));

        let mut sh_st = TurboStore::open(Some(&scratch.join("warm_shard")))?;
        fixture(&sh_st, &ep, "module_unit", 1, DATA)?;
        let (mut ulease, _ugc, ug) = (unit_lease(&mut sh_st, "module_unit")?, acquire_cas_publication_guard(&sh_st.root)?, sh_st.native_ingest_guard()?);
        fs::remove_dir_all(sh_st.root.join("blobs/8c"))?;
        symlink(outside.join("shard"), sh_st.root.join("blobs/8c"))?;
        assert!(sh_st.stage_blob_batch(&[(ep.blob_hash.clone(), DATA.to_vec(), ep.kind.clone(), ep.rel_path.clone(), ep.size_bytes)], "trusted", 1, Some((&ug, &mut ulease))).is_err());
        drop((ug, _ugc, ulease));
        assert!(sh_st.materialize_into_worktree(&scratch.join("wt_out"), "p", std::slice::from_ref(&ep)).is_err() && sh_st.storage_status().is_err());
        assert!(crate::pack::prestage_blobs_from_shared_cas(&sh_st.root, &manifest).is_none() && crate::pack::import_pack_bytes_with_policy(&mut sh_st, &pack_bytes, Some("trusted"), None, true).is_err());

        let fc_st = TurboStore::open(Some(&scratch.join("warm_fc")))?;
        symlink(outside.join("fastcheck_bins"), fc_st.root.join("fastcheck_bins"))?;
        assert!(fc_st.storage_status().is_err());

        let (lb_st, proj) = (TurboStore::open(Some(&scratch.join("warm_lb")))?, scratch.join("lake_proj"));
        let (lb_art, pkg_art) = (proj.join(".lake/build/lib/lean/Mod.olean"), proj.join(".lake/packages/dep/.lake/build/lib/lean/Dep.olean"));
        for p in [&lb_art, &pkg_art] { fs::create_dir_all(p.parent().unwrap())?; fs::write(p, DATA)?; }
        fs::create_dir_all(lb_st.root.join("pkg_cas"))?;
        symlink(outside.join("shard"), lb_st.root.join("blobs/8c"))?;
        symlink(outside.join("shard"), lb_st.root.join("pkg_cas/8c"))?;
        assert!(crate::lake_build::stage_lake_build_outputs(&lb_st, &proj, None, None, Some(std::slice::from_ref(&lb_art)), true, None).is_err());
        assert_eq!(crate::lake_build::dedup_worktree_packages(&lb_st, &proj)?["files_hardlinked"].as_u64(), Some(0));

        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        clean_tmp_shared_cas();
        publish_unit_one(&mut store("b24pack")?, &e)?;
        println!("b24pack d1=closed d2=closed outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn core_store_sqlite_spill_and_rss_anchors_fail_closed() -> Result<()> {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let _env_lock = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let (scratch, e, empty) = (std::env::temp_dir().join(format!("b4core-probe-{}", std::process::id())), entry(), std::collections::HashSet::new());
        let ep = BlobEntry { kind: "olean".into(), rel_path: "Mod.olean".into(), ..e.clone() };
        let (outside, empty_proj) = (scratch.join("outside"), scratch.join("empty_proj"));
        for sub in ["disk_spill", "peak_rss", "staging"] { fs::create_dir_all(outside.join(sub))?; }
        fs::create_dir_all(&empty_proj)?;
        for (rel, body) in [("state.db", vec![b'D'; 8192].as_slice()), ("state.db-wal", b"wal0"), ("state.db-shm", b"shm0"),
            ("file_splits.sst", b"sst0"), ("disk_spill/sp0.json", b"out_sp0"), ("forged_rss.json", b"{\"peak_rss_kib\":99999999}")] { fs::write(outside.join(rel), body)?; }
        let (baseline, src_st, pack_file) = (snap_outside_tree(&outside)?, TurboStore::open(Some(&scratch.join("src_pack")))?, scratch.join("seed.tlpack"));
        fixture(&src_st, &ep, "olean", 1, DATA)?;
        fs::write(&pack_file, crate::pack::export_pack_filtered_with_mode(&src_st, true, &empty, &empty, false)?.3)?;

        for sq in ["state.db", "state.db-wal", "state.db-shm"] {
            let (cold, wroot) = (scratch.join(format!("cold_{sq}")), scratch.join(format!("warm_{sq}")));
            fs::create_dir_all(&cold)?;
            symlink(outside.join(sq), cold.join(sq))?;
            assert!(is_eloop(&TurboStore::open(Some(&cold)).err().unwrap()));
            assert!(!crate::pack::try_stateless_noop_pull_sync(&cold, "http://127.0.0.1:1") && crate::pack::try_stateless_push_sync(&cold, "http://127.0.0.1:1").is_none());
            assert!(crate::pack::try_stateless_cold_pull_sync_with_domain(&cold, "http://127.0.0.1:1", None, None, true).is_none());
            assert!(crate::pack::try_stateless_cold_import_with_domain(&cold, &pack_file, Some("trusted"), None, true).is_none());
            assert!(crate::pack::try_stateless_warm_import_with_domain(&cold, &pack_file, Some("trusted"), None, true).is_none());
            assert!(is_eloop(&crate::lake_build::run_hydrate_traces_command_with_cache_root(false, empty_proj.clone(), Some(&cold)).unwrap_err()));

            let mut live = TurboStore::open(Some(&wroot))?;
            assert_eq!(crate::pack::import_pack_with_policy(&mut live, &pack_file, Some("trusted"), None, true)?, (1, 1));
            let _ = (crate::pack::export_pack_filtered_with_mode(&live, true, &empty, &empty, false)?, fs::remove_file(wroot.join(sq)));
            symlink(outside.join(sq), wroot.join(sq))?;
            assert!(is_eloop(&live.sync_sqlite_durable().unwrap_err()));
            drop(live);
            assert!(is_eloop(&TurboStore::open(Some(&wroot)).err().unwrap()));
            assert!(!crate::pack::try_stateless_noop_pull_sync(&wroot, "http://127.0.0.1:1") && crate::pack::try_stateless_push_sync(&wroot, "http://127.0.0.1:1").is_none());
            assert!(crate::pack::try_stateless_warm_import_with_domain(&wroot, &pack_file, Some("trusted"), None, true).is_none());
            assert!(is_eloop(&crate::lake_build::run_hydrate_traces_command_with_cache_root(false, empty_proj.clone(), Some(&wroot)).unwrap_err()));
        }
        let sst_st = TurboStore::open(Some(&scratch.join("sst_st")))?;
        symlink(outside.join("file_splits.sst"), sst_st.root.join("file_splits.sst"))?;
        assert!(is_eloop(&sst_st.leansys_sst_write_splits(&[("k1".into(), "v1".into())]).unwrap_err()) && sst_st.leansys_sst_lookup_splits(&["k1".into()]).is_empty());

        let (shm_src, sp_root) = (scratch.join("shm_src"), scratch.join("sp_store"));
        for d in [&shm_src, &sp_root] { fs::create_dir_all(d)?; }
        fs::set_permissions(&shm_src, fs::Permissions::from_mode(0o700))?;
        fs::write(shm_src.join("sp0.json"), [b'S'; 256])?;
        let sp_dir = sp_root.join("disk_spill");
        symlink(outside.join("disk_spill"), &sp_dir)?;
        assert_eq!(crate::shm_cache::spill_shm_to_disk_dir(&shm_src, &sp_dir, 0).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        assert!(crate::shm_cache::read_shm_or_disk_spill(&scratch.join("miss/sp0.json"), Some(&sp_dir)).is_none() && shm_src.join("sp0.json").is_file());
        fs::remove_file(&sp_dir)?;
        fs::create_dir_all(&sp_dir)?;
        symlink(outside.join("disk_spill/sp0.json"), sp_dir.join("sp0.json"))?;
        assert_eq!(crate::shm_cache::spill_shm_to_disk_dir(&shm_src, &sp_dir, 0).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        assert!(crate::shm_cache::read_shm_or_disk_spill(&scratch.join("miss/sp0.json"), Some(&sp_dir)).is_none());
        fs::remove_file(sp_dir.join("sp0.json"))?;
        assert_eq!(crate::shm_cache::spill_shm_to_disk_dir(&shm_src, &sp_dir, 0)?, (1, 256));
        assert_eq!(crate::shm_cache::read_shm_or_disk_spill(&shm_src.join("sp0.json"), Some(&sp_dir)).as_deref(), Some(&[b'S'; 256][..]));

        struct HomeRestore(Option<std::ffi::OsString>);
        impl Drop for HomeRestore { fn drop(&mut self) { match &self.0 { Some(v) => std::env::set_var("TURBO_LEAN_HOME", v), None => std::env::remove_var("TURBO_LEAN_HOME") } } }
        {
            let (_hg, rss_home, rss_proj) = (HomeRestore(std::env::var_os("TURBO_LEAN_HOME")), scratch.join("rss_home"), scratch.join("rss_proj"));
            for d in [&rss_home, &rss_proj] { fs::create_dir_all(d)?; }
            std::env::set_var("TURBO_LEAN_HOME", &rss_home);
            symlink(outside.join("peak_rss"), rss_home.join("peak_rss"))?;
            crate::shm_cache::record_project_peak_rss_kib(&rss_proj, 4096 * 1024);
            assert_eq!(crate::shm_cache::read_project_peak_rss_mb(&rss_proj), None);
            fs::remove_file(rss_home.join("peak_rss"))?;
            crate::shm_cache::record_project_peak_rss_kib(&rss_proj, 2048 * 1024);
            assert_eq!(crate::shm_cache::read_project_peak_rss_mb(&rss_proj), Some(2048));
            let rss_leaf = fs::read_dir(rss_home.join("peak_rss"))?.next().unwrap()?.path();
            fs::remove_file(&rss_leaf)?;
            symlink(outside.join("forged_rss.json"), &rss_leaf)?;
            assert_eq!(crate::shm_cache::read_project_peak_rss_mb(&rss_proj), None);
            crate::shm_cache::record_project_peak_rss_kib(&rss_proj, 65536 * 1024);
        }
        symlink(outside.join("staging"), sp_root.join("staging"))?;
        assert!(crate::shm_cache::ensure_private_dir_all(&sp_root.join("staging/sub")).is_err());

        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        clean_tmp_shared_cas();
        publish_unit_one(&mut store("b4core")?, &e)?;
        println!("b4core sqlite=closed spill=closed rss=closed outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn staging_chain_and_cas_caller_anchors_fail_closed() -> Result<()> {
        use std::os::unix::{ffi::OsStrExt, fs::{symlink, PermissionsExt}};
        let _env_lock = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let (scratch, e, empty) = (std::env::temp_dir().join(format!("b5core-probe-{}", std::process::id())), entry(), std::collections::HashSet::new());
        let ep = BlobEntry { kind: "olean".into(), rel_path: "Mod.olean".into(), ..e.clone() };
        let (outside, pub755, d1_root, sym_stop) = (scratch.join("outside"), scratch.join("pub755"), scratch.join("d1_root"), scratch.join("sym_stop"));
        for sub in ["staging/a", "splits", "shared_cas/8c", "blobs/8c", "aud_out"] { fs::create_dir_all(outside.join(sub))?; }
        for d in [&pub755, &d1_root] { fs::create_dir_all(d)?; }
        crate::shm_cache::register_store_root(&d1_root);
        fs::set_permissions(&pub755, fs::Permissions::from_mode(0o755))?;
        let d2_key = blake3::hash(b"Foo.bartheorem bar : True").to_hex();
        for (rel, body) in [("splits/st_forged.json", b"{\"forged\":1}".as_slice()), ("forged.json", b"[1,2,3]"),
            ("forged_hints.json", format!("{{\"{d2_key}\":[\"Forged.c\"]}}").as_bytes()),
            ("forged_nodes.json", format!("{{\"{d2_key}\":999}}").as_bytes()),
            ("forged_pack.bin", &[b'P'; 64]), ("aud_out/keep.txt", b"keep"), ("staging/canary.tmp", b"c0"),
            (format!("shared_cas/8c/{}", e.blob_hash).as_str(), DATA), (format!("shared_cas/{}", e.blob_hash).as_str(), DATA),
            (format!("blobs/8c/{}", e.blob_hash).as_str(), DATA)] { fs::write(outside.join(rel), body)?; }
        let fifo_path = outside.join("outside.fifo");
        assert_eq!(unsafe { libc::mkfifo(std::ffi::CString::new(fifo_path.as_os_str().as_bytes())?.as_ptr(), 0o600) }, 0);
        let baseline = snap_outside_tree(&outside)?;

        symlink(outside.join("staging"), d1_root.join("staging"))?;
        symlink(outside.join("staging"), &sym_stop)?;
        for p in [d1_root.join("staging"), d1_root.join("staging/sub"), d1_root.join("staging/a/b"), d1_root.join("staging/a/b/c"), sym_stop.join("missing/sub")] {
            assert_eq!(crate::shm_cache::ensure_private_dir_all(&p).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        }
        fs::remove_file(d1_root.join("staging"))?;
        crate::shm_cache::ensure_private_dir_all(&d1_root.join("staging/real_a/real_b"))?;
        let deep_leaf = d1_root.join("staging/real_a/real_b/deep.json");
        crate::shm_cache::atomic_write_shm(&deep_leaf, b"{\"ok\":true}")?;
        assert_eq!(crate::shm_cache::read_verified_private_file_at(&deep_leaf).as_deref(), Some(&b"{\"ok\":true}"[..]));
        symlink(outside.join("staging"), d1_root.join("staging/sym_a"))?;
        assert_eq!(crate::shm_cache::ensure_private_dir_all(&d1_root.join("staging/sym_a/b")).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        assert!(crate::shm_cache::atomic_write_shm(&d1_root.join("staging/sym_a/b/x.json"), b"{}").is_err());
        let moved_a = scratch.join("moved_real_a");
        fs::rename(d1_root.join("staging/real_a"), &moved_a)?;
        symlink(&moved_a, d1_root.join("staging/real_a"))?;
        assert!(crate::shm_cache::read_verified_private_file_at(&deep_leaf).is_none() && crate::shm_cache::atomic_write_shm(&deep_leaf, b"{}").is_err());
        fs::set_permissions(d1_root.join("staging"), fs::Permissions::from_mode(0o755))?;
        assert!(crate::shm_cache::ensure_private_dir_all(&d1_root.join("staging/sub755")).is_err());

        struct StagingEnvGuard(Option<std::ffi::OsString>);
        impl Drop for StagingEnvGuard { fn drop(&mut self) { match &self.0 { Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v), None => std::env::remove_var("TURBO_LEAN_STAGING_DIR") } } }
        {
            let (_eg, custom_sym) = (StagingEnvGuard(std::env::var_os("TURBO_LEAN_STAGING_DIR")), scratch.join("custom_shm_link"));
            symlink(outside.join("staging"), &custom_sym)?;
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &custom_sym);
            for rel in ["sub", "a/b"] { assert_eq!(crate::shm_cache::ensure_private_dir_all(&custom_sym.join(rel)).unwrap_err().raw_os_error(), Some(libc::ELOOP)); }

            std::env::set_var("TURBO_LEAN_STAGING_DIR", &pub755);
            crate::shm_cache::ensure_private_dir_all(&pub755.join("priv_sub"))?;
            assert!(crate::shm_cache::ensure_private_dir_all(&pub755).is_err() && (fs::symlink_metadata(&pub755)?.permissions().mode() & 0o777) == 0o755 && (fs::symlink_metadata(pub755.join("priv_sub"))?.permissions().mode() & 0o777) == 0o700);
            let mut st = TurboStore::open(Some(&scratch.join("d2_store")))?;
            fixture(&st, &ep, "olean", 1, DATA)?;
            let (fast_st, spill_dir) = (st.fast_staging_dir(), st.root.join("disk_spill"));
            assert_eq!(fast_st, st.root.join("staging"));
            fs::create_dir_all(&spill_dir)?;
            fs::write(spill_dir.join("st_forged.json"), b"spill_fallback")?;
            symlink(outside.join("splits"), fast_st.join("file_splits_v11"))?;
            let forged_p = fast_st.join("file_splits_v11/st_forged.json");
            assert!(crate::shm_cache::read_shm_or_disk_spill(&forged_p, Some(&spill_dir)).is_none() && crate::shm_cache::read_staging_nofollow(&forged_p).is_none() && !crate::shm_cache::staging_exists_nofollow(&forged_p));
            fs::remove_file(fast_st.join("file_splits_v11"))?;
            crate::shm_cache::ensure_private_dir_all(&fast_st.join("file_splits_v11"))?;
            for (leaf, tgt) in [("st_sym.json", outside.join("forged.json")), ("st_fifo.json", fifo_path.clone())] {
                let lp = fast_st.join("file_splits_v11").join(leaf);
                symlink(&tgt, &lp)?;
                assert!(crate::shm_cache::read_shm_or_disk_spill(&lp, Some(&spill_dir)).is_none() && crate::shm_cache::read_staging_nofollow(&lp).is_none() && !crate::shm_cache::staging_exists_nofollow(&lp));
            }
            let valid_st = fast_st.join("file_splits_v11/st_ok.json");
            crate::shm_cache::atomic_write_shm(&valid_st, b"ok_split")?;
            assert_eq!(crate::shm_cache::read_shm_or_disk_spill(&valid_st, Some(&spill_dir)).as_deref(), Some(&b"ok_split"[..]));
            assert_eq!(crate::shm_cache::read_shm_or_disk_spill(&forged_p, Some(&spill_dir)).as_deref(), Some(&b"spill_fallback"[..]));

            let (lproj, lfile, tfile) = (scratch.join("lproj"), scratch.join("lproj/Foo.lean"), scratch.join("lproj/.lake/build/lib/lean/Foo.trace"));
            fs::create_dir_all(tfile.parent().unwrap())?;
            fs::write(&lfile, "def foo : Nat := 1\n")?;
            fs::write(&tfile, "{}")?;
            assert_eq!(crate::lake_build::load_project_stat_summary_cached(&st, &lproj, std::slice::from_ref(&lfile))?.total_files, 1);
            let _ = crate::lake_build::stage_lake_build_outputs(&st, &lproj, None, None, Some(std::slice::from_ref(&tfile)), true, None)?;
            for dir in [&fast_st, &fast_st.join("file_splits_v11")] {
                for ent in fs::read_dir(dir)?.flatten() {
                    if ent.path().extension().and_then(|s| s.to_str()) == Some("json") { fs::remove_file(ent.path())?; symlink(&fifo_path, ent.path())?; }
                }
            }
            assert_eq!(crate::lake_build::load_project_stat_summary_cached(&st, &lproj, std::slice::from_ref(&lfile))?.total_files, 1);
            let _ = crate::lake_build::stage_lake_build_outputs(&st, &lproj, None, None, Some(std::slice::from_ref(&tfile)), true, None)?;

            let lock_dir = scratch.join("lock_json");
            fs::create_dir_all(&lock_dir)?;
            symlink(outside.join("forged.json"), lock_dir.join("state.json"))?;
            assert!(crate::shm_cache::update_locked_shm_json(&lock_dir.join("state.json"), &lock_dir.join("state.lock"), false, |v: &mut Vec<u8>| v.clone()).is_empty());

            let (_, _, _, pack_bytes) = crate::pack::export_pack_filtered_with_mode(&st, true, &empty, &empty, false)?;
            assert!(!pack_bytes.is_empty());
            let cached_bin = fs::read_dir(&fast_st)?.flatten().map(|e| e.path()).find(|p| p.file_name().and_then(|s| s.to_str()).is_some_and(|n| n.starts_with("pack_exp_v2_") && n.ends_with("_0.bin"))).unwrap();
            fs::remove_file(&cached_bin)?;
            symlink(outside.join("forged_pack.bin"), &cached_bin)?;
            assert!(crate::pack::recover_packed_blob(&st, &ep.blob_hash).is_some());
            let aud_dir = fast_st.join("turbo_audited_probe");
            fs::create_dir_all(&aud_dir)?;
            fs::write(fast_st.join("orphan.tmp"), b"reap_me")?;
            fs::write(aud_dir.join("inner.tmp"), b"x")?;
            symlink(outside.join("aud_out"), fast_st.join("turbo_audited_sym"))?;
            let rep = st.run_gc(0, 86400, false)?;
            assert!(rep.cleaned_staging_files >= 2 && !fast_st.join("orphan.tmp").exists() && !aud_dir.exists());
            let _ = crate::pack::export_pack_filtered_with_mode(&st, true, &empty, &empty, false)?;
            crate::shm_cache::assert_peerlock6_contracts(&scratch.join("pl6"), &outside, &fifo_path)?;
        }

        let cs_box = scratch.join("cs_box");
        fs::create_dir_all(&cs_box)?;
        let cs_st = TurboStore::open(Some(&cs_box.join("store")))?;
        fixture(&cs_st, &ep, "olean", 1, DATA)?;
        let shared_dir = crate::pack::shared_cas_blobs_dir_for_store(&cs_st.root);
        let _ = fs::remove_dir_all(&shared_dir);
        let cands_ok = crate::cache_sync::local_blob_candidates(&cs_st, &ep.blob_hash)?;
        assert_eq!(crate::cache_sync::read_local_blob(&cands_ok, &ep.blob_hash, ep.size_bytes)?, DATA);
        let store_blob = cs_st.blob_path(&ep.blob_hash);
        fs::set_permissions(&store_blob, fs::Permissions::from_mode(0o600))?;
        fs::write(&store_blob, b"corrupt-non-tlz1")?;
        symlink(outside.join("shared_cas"), &shared_dir)?;
        let cands_sym = crate::cache_sync::local_blob_candidates(&cs_st, &ep.blob_hash)?;
        assert!(crate::cache_sync::read_local_blob(&cands_sym, &ep.blob_hash, ep.size_bytes).is_err());
        fs::remove_file(&shared_dir)?;
        fs::create_dir_all(&shared_dir)?;
        symlink(outside.join("shared_cas/8c"), shared_dir.join("8c"))?;
        symlink(outside.join(format!("shared_cas/{}", ep.blob_hash)), shared_dir.join(&ep.blob_hash))?;
        assert!(crate::cache_sync::read_local_blob(&cands_sym, &ep.blob_hash, ep.size_bytes).is_err());
        let _ = (fs::remove_file(shared_dir.join("8c")), fs::remove_file(shared_dir.join(&ep.blob_hash)), fs::create_dir_all(shared_dir.join("8c")));
        symlink(&fifo_path, shared_dir.join("8c").join(&ep.blob_hash))?;
        symlink(&fifo_path, shared_dir.join(&ep.blob_hash))?;
        assert!(crate::cache_sync::read_local_blob(&cands_sym, &ep.blob_hash, ep.size_bytes).is_err());
        fs::remove_file(shared_dir.join("8c").join(&ep.blob_hash))?;
        fs::write(shared_dir.join("8c").join(&ep.blob_hash), DATA)?;
        assert_eq!(crate::cache_sync::read_local_blob(&cands_sym, &ep.blob_hash, ep.size_bytes)?, DATA);
        let _ = (fs::remove_dir_all(shared_dir.join("8c")), fs::remove_file(shared_dir.join(&ep.blob_hash)));
        fs::write(shared_dir.join(&ep.blob_hash), DATA)?;
        assert_eq!(crate::cache_sync::read_local_blob(&cands_sym, &ep.blob_hash, ep.size_bytes)?, DATA);
        let _ = (fs::remove_dir_all(&shared_dir), fs::remove_dir_all(cs_st.root.join("blobs/8c")));
        symlink(outside.join("blobs/8c"), cs_st.root.join("blobs/8c"))?;
        assert!(crate::cache_sync::local_blob_candidates(&cs_st, &ep.blob_hash).is_err() && crate::cache_sync::read_local_blob(&cands_ok, &ep.blob_hash, ep.size_bytes).is_err());

        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        clean_tmp_shared_cas();
        publish_unit_one(&mut store("b5core")?, &e)?;
        println!("b5core d1=closed d2=closed d3=closed outside_reads=0 outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn aux_caches_fastcheck_daemon_and_dep_cones_fail_closed() -> Result<()> {
        use std::os::unix::{ffi::OsStrExt, fs::{symlink, PermissionsExt}};
        let _env_lock = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let elan_roots = [std::env::var_os("ELAN_HOME").map(PathBuf::from), std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")), Some(PathBuf::from("/var/lib/sandboxed-node/caches/elan"))];
        let Some(tc_ro) = elan_roots.into_iter().flatten().map(|r| r.join("toolchains/leanprover--lean4---v4.36.0")).find(|t| t.join("bin/lean").is_file()) else {
            eprintln!("skipping: Lean v4.36.0 toolchain not installed");
            return Ok(());
        };
        let (scratch, e, empty_env) = (std::env::temp_dir().join(format!("b4aux-probe-{}", std::process::id())), entry(), std::collections::HashMap::new());
        let (outside, pub755) = (scratch.join("outside"), scratch.join("pub755"));
        for sub in ["fastcheck_bins", "staging/zygote_daemon_cas_deadbeef", "dep_cones", "dep_pinned", "dep_sub"] { fs::create_dir_all(outside.join(sub))?; }
        let _ = (fs::create_dir_all(&pub755)?, fs::set_permissions(&pub755, fs::Permissions::from_mode(0o755))?, fs::write(outside.join("victim.log"), vec![b'L'; 2 * 1024 * 1024])?);
        for (rel, body) in [("victim_bin", b"OUT_BIN".as_slice()), ("victim_out", b"OUT_OUT"), ("forged.out", b"1\nFORGED_FASTCHECK_OUT\n"),
            ("victim_failed", b"OUT_FAIL"), ("victim_lock", b"OUT_LOCK"), ("victim_seal", b"OUT_SEAL"), ("victim_daemon.json", b"{\"pid\":1}"),
            ("staging/zygote_daemon_cas_deadbeef/zygote_daemon.json", b"{\"pid\":2}"), ("forged_index.json", b"{\"schema\":1}"),
            ("victim.olean", b"OUT_OLEAN"), ("victim.ilean", b"OUT_ILEAN")] { fs::write(outside.join(rel), body)?; }
        let mk_fifo = |p: &Path| -> Result<()> {
            if let Some(par) = p.parent() { fs::create_dir_all(par)?; }
            assert_eq!(unsafe { libc::mkfifo(std::ffi::CString::new(p.as_os_str().as_bytes())?.as_ptr(), 0o600) }, 0);
            Ok(())
        };
        let ext_fifo = outside.join("outside.fifo");
        mk_fifo(&ext_fifo)?;
        let baseline = snap_outside_tree(&outside)?;

        let tc_ro = tc_ro.as_path();
        let (lean_ro, proj, rev, seed_bin) = (tc_ro.join("bin/lean"), scratch.join("proj"), "1".repeat(40), scratch.join("seed_worker"));
        fs::create_dir_all(proj.join(".lake/packages/dep_lint/DepLint"))?;
        let seed_script = b"#!/bin/sh\nprintf '[Perceus FBIP] Checked 1,000,000 256-bit states (checksum=42)\\n'\n";
        let _ = (fs::write(&seed_bin, seed_script)?, fs::set_permissions(&seed_bin, fs::Permissions::from_mode(0o755))?);
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(proj.join(".lake/packages/dep_lint/lakefile.toml"), "name = \"dep_lint\"\n[[lean_lib]]\nname = \"DepLint\"\n")?;
        fs::write(proj.join("lakefile.toml"), format!("name = \"app\"\n[[require]]\nname = \"dep_lint\"\ngit = \"file:///dep\"\nrev = \"{rev}\"\n[[lean_lib]]\nname = \"App\"\n"))?;
        fs::write(proj.join("lake-manifest.json"), format!("{{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{{\"type\":\"git\",\"scope\":\"\",\"name\":\"dep_lint\",\"manifestFile\":\"lake-manifest.json\",\"rev\":\"{rev}\",\"inherited\":false,\"configFile\":\"lakefile.toml\",\"inputRev\":\"{rev}\",\"url\":\"file:///dep\"}}]}}"))?;

        struct EnvGuard(Vec<(&'static str, Option<std::ffi::OsString>)>);
        impl Drop for EnvGuard { fn drop(&mut self) { for (k, v) in &self.0 { match v { Some(val) => std::env::set_var(k, val), None => std::env::remove_var(k) } } } }
        let elan_dir = scratch.join("elan_fake");
        let _ = (fs::create_dir_all(elan_dir.join("toolchains"))?, symlink(tc_ro, elan_dir.join("toolchains/leanprover--lean4---v4.36.0"))?);
        {
            let _eg = EnvGuard(vec![("ELAN_HOME", std::env::var_os("ELAN_HOME")), ("PATH", std::env::var_os("PATH")), ("TURBO_LEAN_HOME", std::env::var_os("TURBO_LEAN_HOME")), ("TURBO_LEAN_STAGING_DIR", std::env::var_os("TURBO_LEAN_STAGING_DIR"))]);
            std::env::set_var("ELAN_HOME", &elan_dir);
            std::env::set_var("PATH", format!("{}:/usr/bin:/bin", tc_ro.join("bin").display()));
            let pw_st = TurboStore::open(Some(&scratch.join("pw_store")))?;
            std::env::set_var("TURBO_LEAN_HOME", &pw_st.root);
            symlink(outside.join("fastcheck_bins"), pw_st.root.join("fastcheck_bins"))?;
            assert!(is_eloop(&crate::zygote::spawn_detached_prewarm(&proj, Some(&pw_st.root)).unwrap_err()));
            assert!(is_eloop(&crate::zygote::ensure_zygote_binary_at(&pw_st.root, &lean_ro, &empty_env).unwrap_err()));
            assert!(is_eloop(&crate::zygote::ensure_poison_gate_plugin_at(&pw_st.root, &lean_ro, &empty_env, false).unwrap_err()));
            fs::remove_file(pw_st.root.join("fastcheck_bins"))?;
            fs::create_dir_all(pw_st.root.join("fastcheck_bins"))?;
            let (wname, pkey) = (crate::zygote::worker_bin_name(&lean_ro, &empty_env), crate::zygote::compute_poison_gate_plugin_key(&lean_ro, None, false));
            for use_fifo in [false, true] {
                let plant = |dst: &Path, tgt: &Path| -> Result<()> { let _ = fs::remove_file(dst); if use_fifo { mk_fifo(dst) } else { Ok(symlink(tgt, dst)?) } };
                plant(&pw_st.root.join("fastcheck_bins/prewarm.log"), &outside.join("victim.log"))?;
                assert!(is_eloop(&crate::zygote::spawn_detached_prewarm(&proj, Some(&pw_st.root)).unwrap_err()));
                fs::remove_file(pw_st.root.join("fastcheck_bins/prewarm.log"))?;
                for k in [&wname, &pkey] {
                    let lk = pw_st.root.join("fastcheck_bins").join(format!(".{k}.lock"));
                    plant(&lk, &outside.join("victim_lock"))?;
                    assert_eq!(crate::zygote::acquire_zygote_lock_anchored(&pw_st.root, &lk, true, true).unwrap_err().raw_os_error(), Some(libc::ELOOP));
                }
                assert!(is_eloop(&crate::zygote::spawn_detached_prewarm(&proj, Some(&pw_st.root)).unwrap_err()));
                assert!(is_eloop(&crate::zygote::ensure_zygote_binary_at(&pw_st.root, &lean_ro, &empty_env).unwrap_err()));
                assert!(is_eloop(&crate::zygote::ensure_poison_gate_plugin_at(&pw_st.root, &lean_ro, &empty_env, false).unwrap_err()));
                for k in [&wname, &pkey] {
                    fs::remove_file(pw_st.root.join("fastcheck_bins").join(format!(".{k}.lock")))?;
                    plant(&pw_st.root.join("fastcheck_bins").join(format!(".{k}.failed")), &outside.join("victim_failed"))?;
                }
                assert!(is_eloop(&crate::zygote::ensure_zygote_binary_at(&pw_st.root, &lean_ro, &empty_env).unwrap_err()));
                assert!(is_eloop(&crate::zygote::ensure_poison_gate_plugin_at(&pw_st.root, &lean_ro, &empty_env, false).unwrap_err()));
                for k in [&wname, &pkey] { fs::remove_file(pw_st.root.join("fastcheck_bins").join(format!(".{k}.failed")))?; }
                let pub_dst = pw_st.root.join("fastcheck_bins/pub_target");
                plant(&pub_dst, &outside.join("victim_bin"))?;
                assert!(is_eloop(&crate::zygote::publish_sealed_anchored(Some(&pw_st.root), &seed_bin, &pub_dst).unwrap_err()));
                fs::remove_file(&pub_dst)?;
                plant(&pw_st.root.join("fastcheck_bins/pub_target.blake3"), &outside.join("victim_seal"))?;
                assert!(is_eloop(&crate::zygote::publish_sealed_anchored(Some(&pw_st.root), &seed_bin, &pub_dst).unwrap_err()));
                fs::remove_file(pw_st.root.join("fastcheck_bins/pub_target.blake3"))?;
            }
        }

        let fc_src = "def main : IO Unit := IO.println \"[Perceus FBIP] Checked 1,000,000 256-bit states (checksum=42)\"\n";
        let (fc_file, shared_stage) = (scratch.join("fc.lean"), scratch.join("fc_shared"));
        fs::write(&fc_file, fc_src)?;
        crate::pack::save_compiled_bin_to_shared(&shared_stage, fc_src, &seed_bin);
        let bin_key = crate::pack::compute_fastcheck_binary_key(false, fc_src);
        let fc_req = crate::pack::FastCheckHttpRequest { filename: "fc.lean".into(), source: fc_src.into(), gpu: false, precomputed_bin_key: String::new(), has_main: Some(true), local_path: String::new() };
        let mut fc_st = TurboStore::open(Some(&scratch.join("fc_store")))?;
        let chk_fc_eloop = |st: &mut TurboStore, chk_install: bool| {
            assert!(is_eloop(&crate::fast_check::run_fast_check_command(st, false, fc_file.clone(), None).unwrap_err()));
            assert!(is_eloop(&crate::server::execute_fastcheck_payload(st, &fc_req).unwrap_err()));
            assert!(is_eloop(&crate::pack::try_populate_cached_bin_from_shared(&shared_stage, fc_src, &st.root, &bin_key).unwrap_err()));
            if chk_install { assert!(is_eloop(&crate::pack::install_store_fastcheck_bin(&st.root, &bin_key, &seed_bin).unwrap_err())); }
            assert!(is_eloop(&crate::pack::run_or_read_cached_fastcheck_bin(&st.root, &bin_key).unwrap_err()));
        };
        symlink(outside.join("fastcheck_bins"), fc_st.root.join("fastcheck_bins"))?;
        chk_fc_eloop(&mut fc_st, true);
        fs::remove_file(fc_st.root.join("fastcheck_bins"))?;
        fs::create_dir_all(fc_st.root.join("fastcheck_bins"))?;
        let (fc_bin_p, fc_out_p) = (fc_st.root.join("fastcheck_bins").join(&bin_key), fc_st.root.join("fastcheck_bins").join(format!("{bin_key}.out")));
        for use_fifo in [false, true] {
            let _ = (fs::remove_file(&fc_bin_p), fs::remove_file(&fc_out_p));
            if use_fifo { mk_fifo(&fc_bin_p)?; } else { symlink(outside.join("victim_bin"), &fc_bin_p)?; }
            chk_fc_eloop(&mut fc_st, true);
            fs::remove_file(&fc_bin_p)?;
            if use_fifo { mk_fifo(&fc_out_p)?; } else { symlink(outside.join("forged.out"), &fc_out_p)?; }
            chk_fc_eloop(&mut fc_st, false);
            crate::pack::install_store_fastcheck_bin(&fc_st.root, &bin_key, &seed_bin)?;
            assert!(is_eloop(&crate::pack::run_or_read_cached_fastcheck_bin(&fc_st.root, &bin_key).unwrap_err()));
            let _ = (fs::remove_file(&fc_bin_p), fs::remove_file(&fc_out_p));
        }
        assert_eq!(crate::server::execute_fastcheck_payload(&fc_st, &fc_req)?["status"].as_str(), Some("ok"));

        let dm_st = TurboStore::open(Some(&scratch.join("dm_store")))?;
        let dm_json = dm_st.root.join("zygote_daemon.json");
        let chk_dm_eloop = |root: &Path, p: &Path| {
            assert_eq!(crate::zygote::write_daemon_state_file_private(Some(root), p, b"{\"pid\":9}").unwrap_err().raw_os_error(), Some(libc::ELOOP));
            assert_eq!(crate::zygote::read_daemon_state_file_nofollow(Some(root), p).unwrap_err().raw_os_error(), Some(libc::ELOOP));
            assert_eq!(crate::zygote::unlink_daemon_state_file_nofollow(Some(root), p).unwrap_err().raw_os_error(), Some(libc::ELOOP));
        };
        for mode in 0..3 {
            let _ = fs::remove_file(&dm_json);
            match mode { 0 => symlink(outside.join("victim_daemon.json"), &dm_json)?, 1 => symlink(&ext_fifo, &dm_json)?, _ => mk_fifo(&dm_json)? }
            chk_dm_eloop(&dm_st.root, &dm_json);
            assert!(!crate::zygote::has_active_local_zygote_daemon(&dm_st) && !crate::zygote::stop_pidfile_daemon(&dm_json)? && crate::zygote::portable_pidfile_alive(&dm_json));
            {
                let _nd = EnvGuard(vec![("TURBO_LEAN_NO_DAEMON", std::env::var_os("TURBO_LEAN_NO_DAEMON"))]);
                std::env::remove_var("TURBO_LEAN_NO_DAEMON");
                assert!(crate::zygote::ensure_local_zygote_daemon_with_token(&dm_st, &empty_env).is_none());
            }
        }
        fs::remove_dir_all(dm_st.root.join("staging"))?;
        symlink(outside.join("staging"), dm_st.root.join("staging"))?;
        chk_dm_eloop(&dm_st.root, &dm_st.root.join("staging/zygote_daemon_cas_deadbeef/zygote_daemon.json"));
        fs::remove_file(&dm_json)?;
        crate::zygote::write_daemon_state_file_private(Some(&dm_st.root), &dm_json, b"{\"ok\":true}")?;
        assert!(dm_json.symlink_metadata()?.permissions().mode() & 0o777 == 0o600 && crate::zygote::read_daemon_state_file_nofollow(Some(&dm_st.root), &dm_json)?.as_deref() == Some("{\"ok\":true}") && crate::zygote::unlink_daemon_state_file_nofollow(Some(&dm_st.root), &dm_json)?);

        struct ConeReset;
        impl Drop for ConeReset { fn drop(&mut self) { crate::module_builder::set_dep_cone_store_root(None); } }
        {
            let (_cr, _eg) = (ConeReset, EnvGuard(vec![("ELAN_HOME", std::env::var_os("ELAN_HOME")), ("PATH", std::env::var_os("PATH")), ("TURBO_LEAN_HOME", std::env::var_os("TURBO_LEAN_HOME")), ("TURBO_LEAN_STAGING_DIR", std::env::var_os("TURBO_LEAN_STAGING_DIR"))]));
            std::env::set_var("ELAN_HOME", &elan_dir);
            std::env::set_var("PATH", format!("{}:/usr/bin:/bin", tc_ro.join("bin").display()));
            std::env::set_var("TURBO_LEAN_STAGING_DIR", &pub755);
            let cfg = crate::module_builder::resolve_project_config_with_trust(&proj, true)?;
            let (ckey, staged_ol) = (crate::module_builder::dep_cone_keys(&cfg).values().next().context("cone key")?.key.clone(), scratch.join("staged_cone.olean"));
            fs::copy(tc_ro.join("lib/lean/Std/Data/HashSet.olean"), &staged_ol)?;
            let ol_raw = fs::read(&staged_ol)?;
            let im = crate::module_builder::DepConeInstallModule {
                module: "DepLint.Sub".into(),
                files: std::collections::BTreeMap::from([("olean".into(), (crate::module_builder::DepConeFile { blake3: blake3::hash(&ol_raw).to_hex().to_string(), size: ol_raw.len() as u64 }, staged_ol))]),
                csimp_posture: None, env_digest: None,
            };
            let mk_cones = || std::collections::BTreeMap::from([(ckey.clone(), vec![im.clone()])]);
            let mut dc_st = TurboStore::open(Some(&scratch.join("dc_store")))?;
            crate::module_builder::set_dep_cone_store_root(Some(&dc_st.root));
            let lib_base = dc_st.root.join("dep-cones/pinned").join(&ckey).join("lib/lean");
            for (target, link_p, chk_b3, also_fifo) in [
                ("dep_cones", dc_st.root.join("dep-cones"), false, false),
                ("dep_pinned", dc_st.root.join("dep-cones/pinned"), false, false),
                ("dep_sub", lib_base.join("DepLint"), true, false),
                ("victim.olean", lib_base.join("DepLint/Sub.olean"), true, true),
                ("victim.ilean", lib_base.join("DepLint/Sub.ilean"), false, true),
                ("forged_index.json", dc_st.root.join("dep-cones/pinned").join(&ckey).join("index.json"), false, true),
            ] {
                for use_fifo in if also_fifo { &[false, true][..] } else { &[false][..] } {
                    fs::create_dir_all(link_p.parent().unwrap())?;
                    if *use_fifo { mk_fifo(&link_p)?; } else { symlink(outside.join(target), &link_p)?; }
                    assert!(is_eloop(&crate::module_builder::install_dep_cones(&mut dc_st, &cfg, crate::module_builder::DepConeSource::Pinned, mk_cones(), &[]).unwrap_err()));
                    if chk_b3 { assert!(is_eloop(&crate::module_builder::blake3_file(&lib_base.join("DepLint/Sub.olean")).unwrap_err())); }
                    assert!(crate::module_builder::dep_cone_set(&cfg).is_empty());
                    fs::remove_file(&link_p)?;
                }
            }
            let rep = crate::module_builder::install_dep_cones(&mut dc_st, &cfg, crate::module_builder::DepConeSource::Pinned, mk_cones(), &[])?;
            assert!((rep.cones, rep.modules) == (1, 1) && crate::module_builder::dep_cone_set(&cfg).cones.len() == 1);

            let (b4_real, b4_sym) = (scratch.join("b4_real"), scratch.join("sym/staging"));
            let _ = (fs::create_dir_all(&b4_real)?, fs::create_dir_all(b4_sym.parent().unwrap())?, symlink(&b4_real, &b4_sym)?);
            std::env::set_var("TURBO_LEAN_HOME", &b4_sym);
            let mut b4_st = TurboStore::open(Some(&b4_sym))?;
            let b4_fast_st = b4_st.fast_staging_dir();
            assert_eq!(b4_fast_st, b4_sym.join("staging"));
            crate::pack::save_compiled_bin_to_shared(&b4_fast_st, fc_src, &seed_bin);
            assert!(crate::pack::try_populate_cached_bin_from_shared(&b4_fast_st, fc_src, &b4_st.root, &bin_key)?);
            assert_eq!(crate::server::execute_fastcheck_payload(&b4_st, &fc_req)?["status"].as_str(), Some("ok"));
            crate::zygote::publish_sealed_anchored(Some(&b4_st.root), &seed_bin, &b4_st.root.join("fastcheck_bins/b4_worker"))?;
            let b4_out = b4_real.join("fastcheck_bins").join(format!("{bin_key}.out"));
            let _ = (fs::remove_file(&b4_out)?, symlink(outside.join("forged.out"), &b4_out)?);
            assert!(is_eloop(&crate::pack::run_or_read_cached_fastcheck_bin(&b4_st.root, &bin_key).unwrap_err()));
            fs::remove_file(&b4_out)?;

            crate::shm_cache::ensure_private_dir_all(&b4_st.root.join("staging/zygote_daemon_cas_deadbeef"))?;
            for dp in [b4_st.root.join("zygote_daemon.json"), b4_st.root.join("staging/zygote_daemon_cas_deadbeef/zygote_daemon.json")] {
                crate::zygote::write_daemon_state_file_private(Some(&b4_st.root), &dp, b"{\"b4\":1}")?;
                assert!(crate::zygote::read_daemon_state_file_nofollow(Some(&b4_st.root), &dp)?.as_deref() == Some("{\"b4\":1}") && crate::zygote::unlink_daemon_state_file_nofollow(Some(&b4_st.root), &dp)?);
            }
            symlink(outside.join("victim_daemon.json"), b4_real.join("zygote_daemon.json"))?;
            chk_dm_eloop(&b4_st.root, &b4_st.root.join("zygote_daemon.json"));
            fs::remove_file(b4_real.join("zygote_daemon.json"))?;

            crate::module_builder::set_dep_cone_store_root(Some(&b4_st.root));
            let b4_rep = crate::module_builder::install_dep_cones(&mut b4_st, &cfg, crate::module_builder::DepConeSource::Pinned, mk_cones(), &[])?;
            let b4_ol = b4_st.root.join("dep-cones/pinned").join(&ckey).join("lib/lean/DepLint/Sub.olean");
            assert!((b4_rep.cones, b4_rep.modules) == (1, 1) && crate::module_builder::dep_cone_set(&cfg).cones.len() == 1 && !crate::module_builder::blake3_file(&b4_ol)?.is_empty());
            let b4_idx = b4_real.join("dep-cones/pinned").join(&ckey).join("index.json");
            let _ = (fs::remove_file(&b4_idx)?, symlink(outside.join("forged_index.json"), &b4_idx)?);
            assert!(crate::module_builder::dep_cone_set(&cfg).is_empty() && is_eloop(&crate::module_builder::install_dep_cones(&mut b4_st, &cfg, crate::module_builder::DepConeSource::Pinned, mk_cones(), &[]).unwrap_err()));
        }

        assert_eq!(snap_outside_tree(&outside)?, baseline);
        fs::remove_dir_all(&scratch)?;
        clean_tmp_shared_cas();
        publish_unit_one(&mut store("b4aux")?, &e)?;
        println!("b4aux fastcheck=closed daemon=closed depcones=closed fifo=closed b4sym=closed outside_writes=0 outside_unlinks=0");
        Ok(())
    }

    #[test]
    fn postcommit_promotions_and_swaps_keep_ledger_synchronized() -> Result<()> {
        let (mut s, e) = (store("postcommit")?, entry());
        let (dest, ino0) = (s.blob_path(&e.blob_hash), fixture(&s, &e, "module_unit", 1, DATA)?);
        let item = [(e.blob_hash.clone(), DATA.to_vec(), e.kind.clone(), e.rel_path.clone(), e.size_bytes)];
        let chk_ledger = |st: &TurboStore, h: &str, exp_ino: u64, exp_dom: &str, exp_pin: i64| -> Result<()> {
            let row: (u64, String, i64) = st.conn.query_row("SELECT inode, trust_domain, pin_level FROM blobs WHERE blob_hash = ?1", [h], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))?;
            assert!(row == (exp_ino, exp_dom.to_string(), exp_pin) && st.root.join("staging").read_dir()?.next().is_none());
            Ok(())
        };
        let leader = |st: &mut TurboStore, k: &str, dom: &str| -> Result<SingleflightLease> {
            match st.acquire_singleflight(k, "test", "olean", dom)? { SingleflightOutcome::Leader(l) => Ok(l), _ => anyhow::bail!("hit") }
        };
        for dom in ["untrusted:pr", "local_unaudited"] {
            assert!(s.store_immutable_blob(DATA, &e.kind, dom, 0).is_ok() && dest.metadata()?.ino() == ino0);
            assert!(s.batch_store_immutable_blobs(&item, dom, 0).is_ok() && dest.metadata()?.ino() == ino0);
        }
        let l_ut = leader(&mut s, "pc_ut", "untrusted:pr")?;
        s.publish_action_with_blob(&l_ut, DATA, &e.kind, &e.rel_path, 1, "untrusted:pr")?;
        drop(l_ut);
        assert_eq!(dest.metadata()?.ino(), ino0);
        chk_ledger(&s, &e.blob_hash, ino0, "trusted", 1)?;

        s.conn.execute("UPDATE blobs SET inode = 0 WHERE blob_hash = ?1", [&e.blob_hash])?;
        s.conn.execute_batch("CREATE TEMP TRIGGER fail_pc BEFORE UPDATE ON blobs BEGIN SELECT RAISE(ABORT,'pc abort'); END;")?;
        assert!(s.store_immutable_blob(DATA, &e.kind, "trusted", 1).is_err() && dest.metadata()?.ino() == ino0);
        assert!(s.batch_store_immutable_blobs(&item, "trusted", 1).is_err() && dest.metadata()?.ino() == ino0);
        let l_fail = leader(&mut s, "pc_fail", "trusted")?;
        assert!(s.publish_action_with_blob(&l_fail, DATA, &e.kind, &e.rel_path, 1, "trusted").is_err() && dest.metadata()?.ino() == ino0);
        drop(l_fail);
        assert!(s.ensure_blob_uncompressed(&e.blob_hash).is_err() && dest.metadata()?.ino() == ino0);
        chk_ledger(&s, &e.blob_hash, 0, "trusted", 1)?;
        s.conn.execute_batch("DROP TRIGGER fail_pc;")?;

        s.store_immutable_blob(DATA, &e.kind, "untrusted:repair", 0)?;
        let ino1 = dest.metadata()?.ino();
        assert_ne!(ino1, ino0);
        chk_ledger(&s, &e.blob_hash, ino1, "trusted", 1)?;

        let _ = (fs::set_permissions(&dest, fs::Permissions::from_mode(0o644))?, fs::write(&dest, b"corrupt")?, s.batch_store_immutable_blobs(&item, "local_unaudited", 0)?);
        let ino2 = dest.metadata()?.ino();
        assert_ne!(ino2, ino1);
        chk_ledger(&s, &e.blob_hash, ino2, "trusted", 1)?;

        let _ = (fs::set_permissions(&dest, fs::Permissions::from_mode(0o644))?, fs::write(&dest, b"corrupt2")?);
        let l_ok = leader(&mut s, "pc_ok", "trusted")?;
        s.publish_action_with_blob(&l_ok, DATA, &e.kind, &e.rel_path, 1, "trusted")?;
        drop(l_ok);
        let ino3 = dest.metadata()?.ino();
        assert_ne!(ino3, ino2);
        chk_ledger(&s, &e.blob_hash, ino3, "trusted", 1)?;

        let _ = (fs::remove_file(&dest)?, fs::write(&dest, DATA)?, fs::set_permissions(&dest, fs::Permissions::from_mode(0o444))?);
        let foreign_ino = dest.metadata()?.ino();
        s.conn.execute("UPDATE blobs SET inode = ?1 WHERE blob_hash = ?2", params![foreign_ino as i64, e.blob_hash])?;
        s.ensure_blob_uncompressed(&e.blob_hash)?;
        let prom_ino = dest.metadata()?.ino();
        assert!(prom_ino != foreign_ino && is_exclusively_created_immutable_cas_inode(&dest.metadata()?, &e.blob_hash));
        chk_ledger(&s, &e.blob_hash, prom_ino, "trusted", 1)?;

        let ol_bytes = b"OLEAN_POSTCOMMIT_COLD_COMPRESS_BLOCK_0123456789\n".repeat(24);
        let ol_hash = s.store_immutable_blob(&ol_bytes, "olean", "trusted", 1)?;
        let (ol_path, ol_raw0) = (s.blob_path(&ol_hash), s.blob_path(&ol_hash).metadata()?.ino());
        let l_ol = leader(&mut s, "pc_ol", "trusted")?;
        s.publish_action(&l_ol, &[BlobEntry { blob_hash: ol_hash.clone(), kind: "olean".into(), size_bytes: ol_bytes.len() as u64, rel_path: "Pc.olean".into() }], 1, 0, 0, "trusted")?;
        drop(l_ol);
        let empty = std::collections::HashSet::new();
        let _ = crate::pack::export_pack_filtered_with_mode(&s, true, &empty, &empty, false)?;
        clean_tmp_shared_cas();
        for ent in fs::read_dir(s.root.join("staging"))? { let _ = fs::remove_file(ent?.path()); }

        s.conn.execute_batch("CREATE TEMP TRIGGER fail_gc BEFORE UPDATE ON blobs BEGIN SELECT RAISE(ABORT,'gc abort'); END;")?;
        assert!(s.run_gc(u64::MAX, 3600, true).is_err() && ol_path.metadata()?.ino() == ol_raw0 && fs::read(&ol_path)? == ol_bytes);
        chk_ledger(&s, &ol_hash, ol_raw0, "trusted", 1)?;
        s.conn.execute_batch("DROP TRIGGER fail_gc;")?;
        assert_eq!(s.run_gc(u64::MAX, 3600, true)?.compressed_blobs, 1);
        let tlz_ino = ol_path.metadata()?.ino();
        assert!(tlz_ino != ol_raw0 && fs::read(&ol_path)?.starts_with(b"TLZ1"));
        chk_ledger(&s, &ol_hash, tlz_ino, "trusted", 1)?;

        s.conn.execute_batch("CREATE TEMP TRIGGER fail_dec BEFORE UPDATE ON blobs BEGIN SELECT RAISE(ABORT,'dec abort'); END;")?;
        assert!(s.ensure_blob_uncompressed(&ol_hash).is_err() && ol_path.metadata()?.ino() == tlz_ino && fs::read(&ol_path)?.starts_with(b"TLZ1"));
        chk_ledger(&s, &ol_hash, tlz_ino, "trusted", 1)?;
        s.conn.execute_batch("DROP TRIGGER fail_dec;")?;
        s.ensure_blob_uncompressed(&ol_hash)?;
        let hot_ino = ol_path.metadata()?.ino();
        assert!(hot_ino != tlz_ino && fs::read(&ol_path)? == ol_bytes);
        chk_ledger(&s, &ol_hash, hot_ino, "trusted", 1)?;

        let _ = (fs::remove_file(&ol_path)?, s.conn.execute("UPDATE blobs SET inode = 0 WHERE blob_hash = ?1", [&ol_hash])?);
        s.conn.execute_batch("CREATE TEMP TRIGGER fail_rec BEFORE UPDATE ON blobs BEGIN SELECT RAISE(ABORT,'rec abort'); END;")?;
        assert!(s.ensure_blob_uncompressed(&ol_hash).is_err() && !ol_path.exists());
        chk_ledger(&s, &ol_hash, 0, "trusted", 1)?;
        s.conn.execute_batch("DROP TRIGGER fail_rec;")?;
        s.ensure_blob_uncompressed(&ol_hash)?;
        let rec_ino = ol_path.metadata()?.ino();
        assert!(fs::read(&ol_path)? == ol_bytes && is_exclusively_created_immutable_cas_inode(&ol_path.metadata()?, &ol_hash));
        chk_ledger(&s, &ol_hash, rec_ino, "trusted", 1)?;

        let pdir = std::env::temp_dir().join(format!("prb2-hardening-{}", std::process::id()));
        {
            use std::os::unix::ffi::OsStrExt;
            let mut ps = TurboStore::open(Some(&pdir))?;
            let (pdest, p_old) = (ps.blob_path(&e.blob_hash), fixture(&ps, &e, "module_unit", 0, DATA)?);
            let (old_ts, pc) = ([libc::timespec { tv_sec: now_unix() - 3600, tv_nsec: 0 }; 2], std::ffi::CString::new(pdest.as_os_str().as_bytes())?);
            assert_eq!(unsafe { libc::utimensat(libc::AT_FDCWD, pc.as_ptr(), old_ts.as_ptr(), libc::AT_SYMLINK_NOFOLLOW) }, 0);
            let (_, rb_path) = backup_displaced_cas_blob(&ps.root, &pdest, &e.blob_hash)?.expect("rb backup");
            let (rbm, st_fd) = (rb_path.metadata()?, open_store_subdir_fd(&ps.root, "staging", false)?);
            assert!(rbm.mtime() <= now_unix() - 3500 && rbm.ctime() >= now_unix() - 5);
            assert!(sweep_staging_dir_fd(&st_fd, true, 0) == (0, 0) && sweep_staging_dir_fd(&st_fd, false, 1) == (0, 0) && rb_path.exists());
            fs::remove_file(&rb_path)?;

            let ex = cas_exclusive_locks(&pdest)?;
            assert!(cas_swap_locks_mode(&pdest, false).err().unwrap().kind() == std::io::ErrorKind::WouldBlock
                && cas_exclusive_locks_budget(&pdest, std::time::Duration::ZERO).err().unwrap().kind() == std::io::ErrorKind::WouldBlock);
            assert_eq!(ps.store_immutable_blob(DATA, &e.kind, "trusted", 1).unwrap_err().downcast_ref::<std::io::Error>().unwrap().kind(), std::io::ErrorKind::WouldBlock);
            assert_eq!(ps.batch_store_immutable_blobs(&item, "trusted", 1).unwrap_err().downcast_ref::<std::io::Error>().unwrap().kind(), std::io::ErrorKind::WouldBlock);
            drop(ex);

            let (mut rb_batch, pg, mut rrows) = (PreparedNativeBatch::default(), ps.native_ingest_guard()?, Vec::new());
            let _ = (rb_batch.prepare(&ps, &e, DATA)?, rb_batch.publish(&ps, &pg, &mut rrows)?, drop(pg));
            assert_ne!(pdest.metadata()?.ino(), p_old);
            let pdest_cl = pdest.clone();
            std::thread::scope(|sc| {
                let h = cas_exclusive_locks(&pdest_cl).unwrap();
                let t = sc.spawn(move || { std::thread::sleep(std::time::Duration::from_millis(320)); drop(h); });
                ps.rollback_cas_journal(false);
                t.join().unwrap();
            });
            assert!(pdest.metadata()?.ino() == p_old && ps.root.join("staging").read_dir()?.next().is_none());

            let pol_hash = ps.store_immutable_blob(&ol_bytes, "olean", "trusted", 1)?;
            let (pol_path, pl) = (ps.blob_path(&pol_hash), leader(&mut ps, "prb2_ol", "trusted")?);
            ps.publish_action(&pl, &[BlobEntry { blob_hash: pol_hash.clone(), kind: "olean".into(), size_bytes: ol_bytes.len() as u64, rel_path: "P.olean".into() }], 1, 0, 0, "trusted")?;
            drop(pl);
            let _ = (crate::pack::export_pack_filtered_with_mode(&ps, true, &empty, &empty, false)?, clean_tmp_shared_cas());
            for ent in fs::read_dir(ps.root.join("staging"))? { let _ = fs::remove_file(ent?.path()); }
            let (pr1, ph1) = (ps.root.clone(), pol_hash.clone());
            std::thread::scope(|sc| -> Result<()> {
                let (gcg, pp) = (try_acquire_cas_gc_guard(&ps.root)?.expect("gc lock_ex"), pol_path.clone());
                let t = sc.spawn(move || -> Result<()> {
                    let ps2 = TurboStore::open(Some(&pr1))?;
                    assert!(ps2.ensure_blob_uncompressed(&ph1).is_err() && !pp.exists());
                    Ok(())
                });
                std::thread::sleep(std::time::Duration::from_millis(40));
                let _ = (fs::remove_file(&pol_path)?, ps.conn.execute("DELETE FROM actions WHERE action_key='prb2_ol'", [])?, ps.conn.execute("DELETE FROM blobs WHERE blob_hash=?1", [&pol_hash])?);
                drop(gcg);
                t.join().unwrap()
            })?;
            assert!(ps.root.join("staging").read_dir()?.next().is_none());
        }
        fs::remove_dir_all(&pdir)?;
        clean_tmp_shared_cas();
        println!("postcommit preserved_ino={ino0} final_sig={prom_ino} final_olean={rec_ino} sync=ok");
        Ok(())
    }

    #[test]
    #[cfg(unix)]
    fn ro_cas_dir_materializes_sharded_and_flat_and_rejects_symlinks_with_o_nofollow() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo_ro_cas_unit_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)?
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&dir);
        let ro_a = dir.join("ro_a");
        let ro_b = dir.join("ro_b");
        let out_dir = dir.join("out");
        fs::create_dir_all(&ro_a)?;
        fs::create_dir_all(&ro_b)?;
        fs::create_dir_all(&out_dir)?;

        let payload_a = b"uncompressed sharded olean payload A";
        let hash_a = blake3::hash(payload_a).to_hex().to_string();
        let shard_a = ro_a.join(&hash_a[..2]);
        fs::create_dir_all(&shard_a)?;
        fs::write(shard_a.join(&hash_a), payload_a)?;

        let payload_b = b"uncompressed flat olean payload B";
        let hash_b = blake3::hash(payload_b).to_hex().to_string();
        fs::write(ro_b.join(&hash_b), payload_b)?;

        let roots = vec![ro_a.clone(), ro_b.clone()];
        let dst_a = out_dir.join(&hash_a);
        let dst_b = out_dir.join(&hash_b);
        assert!(try_materialize_ro_cas_blob_to_path_in(&roots, &hash_a, Some(payload_a.len() as u64), &dst_a)?);
        assert!(try_materialize_ro_cas_blob_to_path_in(&roots, &hash_b, Some(payload_b.len() as u64), &dst_b)?);
        assert_eq!(fs::read(&dst_a)?, payload_a);
        assert_eq!(fs::read(&dst_b)?, payload_b);
        assert!(!fs::symlink_metadata(&dst_a)?.file_type().is_symlink());
        assert!(!fs::symlink_metadata(&dst_b)?.file_type().is_symlink());

        // Tampered content in RO CAS must fail closed on BLAKE3 verification.
        fs::write(ro_b.join(&hash_b), b"corrupted payload bytes!!!!!!!!!!")?;
        assert!(try_open_verified_ro_cas_blob_in(&roots, &hash_b, Some(payload_b.len() as u64)).is_err());

        // Symlink inside RO CAS must fail closed (`O_NOFOLLOW`, `#882`).
        let payload_c = b"symlink target payload C";
        let hash_c = blake3::hash(payload_c).to_hex().to_string();
        let target_c = dir.join("outside_c");
        fs::write(&target_c, payload_c)?;
        std::os::unix::fs::symlink(&target_c, ro_b.join(&hash_c))?;
        let sym_err = try_materialize_ro_cas_blob_to_path_in(&roots, &hash_c, Some(payload_c.len() as u64), &out_dir.join(&hash_c))
            .expect_err("symlinked blob in TURBO_LEAN_RO_CAS_DIR must fail closed");
        assert!(format!("{sym_err:#}").contains("O_NOFOLLOW") || format!("{sym_err:#}").contains("symlink") || format!("{sym_err:#}").contains("ELOOP") || format!("{sym_err:#}").contains("Too many levels of symbolic links"), "{sym_err:#}");

        // `collapse_olean_file_hugepages` strictly refuses SQLite `.db` and small `.olean` files (`R-01`).
        let db_file = dir.join("state.db");
        fs::write(&db_file, vec![0u8; OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES + 4096])?;
        assert!(!collapse_olean_file_hugepages(&db_file), "must never mmap/collapse SQLite .db files");
        let small_olean = dir.join("Small.olean");
        fs::write(&small_olean, b"small")?;
        assert!(!collapse_olean_file_hugepages(&small_olean));
        #[cfg(target_os = "linux")]
        {
            let big_olean = dir.join("Big.olean");
            fs::write(&big_olean, vec![0x42u8; OLEAN_HUGEPAGE_COLLAPSE_MIN_BYTES + 4096])?;
            assert!(collapse_olean_file_hugepages(&big_olean));
        }

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
