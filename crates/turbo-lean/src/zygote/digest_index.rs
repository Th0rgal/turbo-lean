//! Persistent stat-keyed file digest index (EXP-C04 H-C4b).
//!
//! `FILE_DIGEST_MEMO` dies with the process, so every daemon restart re-hashed the whole `.olean`
//! closure. A `DigestIndexSession` (closure snapshot take, worktree scan, authority import)
//! bulk-loads the MAC-verified `file_digest_index` rows under its search directories from the
//! store in one query, lets `read_file_digest_opts` answer a miss of the process memo from them,
//! and writes the new stable observations of the session back in one transaction.
//!
//! A row is used only by `read_file_digest_opts`, after it opened the canonical path once
//! (`O_NOFOLLOW`) and `fstat`ed the handle, and only when all of these hold:
//! - the key matches: same canonical path, same `(dev, ino)` of the opened object;
//! - the stored `(size, mtime, ctime)` equal the fresh `fstat` exactly, and the object is a
//!   regular file;
//! - the device is proven to store sub-second timestamps and the `ctime` is older than
//!   `STAT_TRUST_WINDOW_NS` (the `FILE_DIGEST_MEMO` trust rule), and the opened object is on a
//!   local filesystem, classified by `fstatfs` on its descriptor, never by re-resolving the path
//!   (no NFS/FUSE attribute-cache staleness across processes);
//! - the row's MAC verifies under the store's replay HMAC key, for this index schema version and
//!   `.olean` import parser version. Rows are not bound to the turbo-lean build (D04-04): a
//!   Rust-only rebuild keeps them.
//!
//! Rows are recorded only where `read_file_digest_opts` fills the process memo: pre/post `fstat`
//! equal, the trust rule held when the read began, and the opened object is local. Any store or
//! SQLite error is a miss.

use super::*;
use anyhow::Result;
use crate::db::{FileDigestIndexRow, TurboStore};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

/// Most observations buffered for one store before a flush (beyond that they are dropped).
const MAX_PENDING_ROWS: usize = 1 << 18;
/// Most rows one store's in-memory view holds; past it, the view restarts empty (C04-12).
const MAX_PROCESS_ROWS: usize = 1 << 20;

#[derive(Default)]
struct IndexState {
    /// `None` until first resolved; `Some(None)`: no usable key, the index is off for this root.
    key: Option<Option<[u8; 32]>>,
    /// Canonical directories whose rows were loaded (or are being loaded) in this process.
    loaded_prefixes: HashSet<PathBuf>,
    rows: HashMap<FileDigestKey, CachedFileDigest>,
    pending: HashMap<FileDigestKey, CachedFileDigest>,
}

impl IndexState {
    /// Adds rows to the in-memory view. Past `MAX_PROCESS_ROWS` the earlier view is dropped
    /// first and its prefixes reload on demand, bounding a daemon that serves many projects.
    fn admit(&mut self, rows: impl IntoIterator<Item = (FileDigestKey, CachedFileDigest)>) {
        let rows: Vec<_> = rows.into_iter().collect();
        if self.rows.len() + rows.len() > MAX_PROCESS_ROWS {
            self.rows.clear();
            self.loaded_prefixes.clear();
        }
        self.rows.extend(rows);
    }
}

static INDEX: OnceLock<Mutex<HashMap<PathBuf, IndexState>>> = OnceLock::new();

#[cfg(test)]
thread_local! {
    /// Store root `DigestIndexSession::begin` uses on this test thread (default: off).
    pub(crate) static TEST_DEFAULT_INDEX_ROOT: std::cell::RefCell<Option<PathBuf>> =
        const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// Store roots of the sessions open on this thread (innermost last).
    static ACTIVE: std::cell::RefCell<Vec<PathBuf>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn with_state<T>(root: &Path, f: impl FnOnce(&mut IndexState) -> T) -> Option<T> {
    let mut g = INDEX.get_or_init(Default::default).lock().ok()?;
    Some(f(g.entry(root.to_path_buf()).or_default()))
}

fn active_root() -> Option<PathBuf> {
    ACTIVE.with(|a| a.borrow().last().cloned())
}

/// The store root the index lives in, or `None` when disabled
/// (`TURBO_LEAN_PERSISTENT_DIGEST_INDEX=0`, no persistent cache root). Test builds use only an
/// explicit `begin_at` or `TEST_DEFAULT_INDEX_ROOT`.
fn default_index_root() -> Option<PathBuf> {
    #[cfg(test)]
    {
        TEST_DEFAULT_INDEX_ROOT.with(|c| c.borrow().clone())
    }
    #[cfg(not(test))]
    {
        static ROOT: OnceLock<Option<PathBuf>> = OnceLock::new();
        ROOT.get_or_init(|| {
            if std::env::var("TURBO_LEAN_PERSISTENT_DIGEST_INDEX").is_ok_and(|v| v.trim() == "0") {
                return None;
            }
            crate::shm_cache::persistent_cache_root()
        })
        .clone()
    }
}

/// Project/package roots that must not contain the store for its rows to be trusted: each
/// search directory and, for a `<pkg>/.lake/...` directory, `<pkg>`.
fn disallowed_roots_for(dirs: &[PathBuf]) -> Vec<PathBuf> {
    let mut out = Vec::with_capacity(dirs.len() * 2);
    for d in dirs {
        out.push(d.clone());
        if let Some(pkg) = d
            .ancestors()
            .find(|a| a.file_name().is_some_and(|n| n == ".lake"))
            .and_then(Path::parent)
        {
            out.push(pkg.to_path_buf());
        }
    }
    out
}

fn row_to_cached(row: FileDigestIndexRow) -> Option<(FileDigestKey, CachedFileDigest)> {
    use std::os::unix::ffi::OsStringExt;
    let split = |ns: i64| (ns.div_euclid(1_000_000_000), ns.rem_euclid(1_000_000_000));
    let (mtime_sec, mtime_nsec) = split(row.mtime_ns);
    let (ctime_sec, ctime_nsec) = split(row.ctime_ns);
    let parsed_imports: Option<(Vec<crate::module_builder::ParsedImport>, bool)> = match &row.imports {
        None => None,
        Some(j) => Some(serde_json::from_str(j).ok()?),
    };
    let deps = parsed_imports
        .as_ref()
        .map(|(imps, _)| imps.iter().map(|i| i.module.clone()).collect());
    let sig = OleanFileStatSig {
        dev: row.dev,
        ino: row.ino,
        mtime_sec,
        mtime_nsec,
        ctime_sec,
        ctime_nsec,
        size: row.size,
    };
    let path = PathBuf::from(std::ffi::OsString::from_vec(row.path));
    Some((
        (path, row.dev, row.ino),
        CachedFileDigest { sig, hash: blake3::Hash::from_bytes(row.blake3), deps, parsed_imports },
    ))
}

fn cached_to_row(key: &FileDigestKey, c: &CachedFileDigest) -> Option<FileDigestIndexRow> {
    use std::os::unix::ffi::OsStrExt;
    let ns = |sec: i64, nsec: i64| i64::try_from((sec as i128) * 1_000_000_000 + nsec as i128).ok();
    Some(FileDigestIndexRow {
        path: key.0.as_os_str().as_bytes().to_vec(),
        dev: key.1,
        ino: key.2,
        size: c.sig.size,
        mtime_ns: ns(c.sig.mtime_sec, c.sig.mtime_nsec)?,
        ctime_ns: ns(c.sig.ctime_sec, c.sig.ctime_nsec)?,
        blake3: *c.hash.as_bytes(),
        imports: match &c.parsed_imports {
            None => None,
            Some(p) => Some(serde_json::to_string(p).ok()?),
        },
    })
}

/// Scope in which `read_file_digest_opts` on this thread consults and feeds the persistent index
/// of one store. Dropping it writes the buffered observations in one transaction.
pub(crate) struct DigestIndexSession {
    root: Option<PathBuf>,
}

impl DigestIndexSession {
    /// A session on the default store for files under `dirs` (a no-op when the index is off).
    pub(crate) fn begin(dirs: &[PathBuf]) -> Self {
        match default_index_root() {
            Some(root) => Self::begin_at(&root, dirs),
            None => Self { root: None },
        }
    }

    /// A session on the store at `root` for files under `dirs`. Loads, in one query, the rows
    /// under the canonical forms of `dirs` that this process has not loaded yet.
    pub(crate) fn begin_at(root: &Path, dirs: &[PathBuf]) -> Self {
        let off = Self { root: None };
        if !file_digest_index_usable(root, dirs) {
            return off;
        }
        let canon: Vec<PathBuf> = dirs.iter().filter_map(|d| fs::canonicalize(d).ok()).collect();
        let Some((key, todo)) = with_state(root, |st| {
            let todo: Vec<PathBuf> = canon
                .iter()
                .filter(|d| !st.loaded_prefixes.iter().any(|l| d.starts_with(l)))
                .cloned()
                .collect::<std::collections::BTreeSet<_>>()
                .into_iter()
                .collect();
            // Claimed before loading: a concurrent session sees a miss meanwhile, never a stale hit.
            st.loaded_prefixes.extend(todo.iter().cloned());
            (st.key, todo)
        }) else {
            return off;
        };
        if key == Some(None) {
            return off;
        }
        if key.is_none() || !todo.is_empty() {
            // `None`: the store did not open (retry later); `Some((None, _))`: no usable key.
            let loaded = TurboStore::open_for_file_digest_index(root).ok().map(|store| {
                let key = key.flatten().or_else(|| store.file_digest_index_key(&disallowed_roots_for(dirs)));
                use std::os::unix::ffi::OsStrExt;
                let prefixes: Vec<Vec<u8>> =
                    todo.iter().map(|p| p.as_os_str().as_bytes().to_vec()).collect();
                let rows = key.map(|k| store.load_file_digest_index_rows(&k, &prefixes));
                (key, rows)
            });
            let usable = with_state(root, |st| {
                let rows = match loaded {
                    None => None,
                    Some((key, rows)) => {
                        st.key = Some(key);
                        rows
                    }
                };
                match rows {
                    Some(Ok(rows)) => {
                        st.admit(rows.into_iter().filter_map(row_to_cached));
                        st.loaded_prefixes.extend(todo.iter().cloned());
                        true
                    }
                    // Retry these prefixes in a later session.
                    _ => {
                        for p in &todo {
                            st.loaded_prefixes.remove(p);
                        }
                        false
                    }
                }
            });
            if usable != Some(true) {
                return off;
            }
        }
        ACTIVE.with(|a| a.borrow_mut().push(root.to_path_buf()));
        Self { root: Some(root.to_path_buf()) }
    }
}

/// The store may serve rows for files under `dirs`: it is not inside one of their projects.
fn file_digest_index_usable(root: &Path, dirs: &[PathBuf]) -> bool {
    cfg!(unix) && crate::db::file_digest_index_root_allowed(root, &disallowed_roots_for(dirs))
}

impl Drop for DigestIndexSession {
    fn drop(&mut self) {
        let Some(root) = self.root.take() else {
            return;
        };
        ACTIVE.with(|a| {
            let mut a = a.borrow_mut();
            if let Some(i) = a.iter().rposition(|r| *r == root) {
                a.remove(i);
            }
        });
        let Some((key, pending)) = with_state(&root, |st| (st.key.flatten(), std::mem::take(&mut st.pending))) else {
            return;
        };
        let (Some(key), false) = (key, pending.is_empty()) else {
            return;
        };
        let rows: Vec<FileDigestIndexRow> =
            pending.iter().filter_map(|(k, c)| cached_to_row(k, c)).collect();
        // Fail open: an unwritable store only loses persistence.
        let installed = TurboStore::open_for_file_digest_index(&root)
            .and_then(|store| store.install_file_digest_index_rows(&key, &rows));
        // Installed rows join this process's view: their prefixes are already marked loaded, so
        // after a process-memo eviction they would otherwise miss until a restart (C04-12).
        if installed.is_ok() {
            with_state(&root, |st| st.admit(pending));
        }
    }
}

/// `read_file_digest_opts`' persistent lookup, after the process memo missed. `pre` is the fresh
/// `fstat` of `file`, the handle opened at `key.0`; the caller already proved sub-second
/// timestamps. Locality is that of `file` itself, not of whatever `key.0` resolves to now.
pub(super) fn persisted_digest_lookup(
    key: &FileDigestKey,
    pre: &OleanFileStatSig,
    parse_deps: bool,
    file: &fs::File,
) -> Option<CachedFileDigest> {
    let root = active_root()?;
    if !(pre.ctime_ns() < wall_clock_ns() - STAT_TRUST_WINDOW_NS
        && crate::shm_cache::file_is_on_local_fs(file))
    {
        return None;
    }
    with_state(&root, |st| st.rows.get(key).cloned())
        .flatten()
        .filter(|hit| hit.sig == *pre && (!parse_deps || hit.deps.is_some()))
}

/// Buffers an observation `read_file_digest_opts` just memoized (stable, trust rule held) through
/// `file` for the active session's store, when `file` itself is on a local filesystem.
pub(super) fn persisted_digest_record(key: &FileDigestKey, entry: &CachedFileDigest, file: &fs::File) {
    let Some(root) = active_root() else {
        return;
    };
    if !crate::shm_cache::file_is_on_local_fs(file) {
        return;
    }
    with_state(&root, |st| {
        if st.pending.len() < MAX_PENDING_ROWS {
            st.pending.insert(key.clone(), entry.clone());
        }
    });
}

/// `compute_replayed_olean_ilean_digest` through `read_file_digest_opts` (process memo, then the
/// persistent index): the same files, framing and fail-closed rules (regular non-symlink files,
/// non-empty `.olean`), plus: every hashed object is the one `lstat` found at the path, observed
/// stable.
pub(crate) fn compute_replayed_olean_ilean_digest_indexed(olean_path: &Path) -> Result<String> {
    use std::os::unix::fs::MetadataExt;
    let specs = crate::module_builder::replayed_olean_ilean_specs(olean_path);
    let mut hashes = Vec::with_capacity(specs.len());
    for (tag, p, required) in &specs {
        let lst = match fs::symlink_metadata(p) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound && !*required => {
                hashes.push(None);
                continue;
            }
            Err(e) => {
                return Err(anyhow::Error::new(e).context(format!("Failed to stat artifact {}", p.display())))
            }
        };
        anyhow::ensure!(
            !lst.file_type().is_symlink() && lst.file_type().is_file(),
            "Artifact path `{}` is not a regular file",
            p.display()
        );
        let r = read_file_digest_opts(p, *tag == "olean")
            .ok()
            .flatten()
            .ok_or_else(|| anyhow::anyhow!("Failed to read artifact {}", p.display()))?;
        anyhow::ensure!(
            r.stable && (r.sig.dev, r.sig.ino) == (lst.dev(), lst.ino()),
            "Artifact `{}` changed while it was hashed: fail-closed",
            p.display()
        );
        anyhow::ensure!(
            !(*required && r.sig.size == 0),
            "Replay-verified artifact `{}` is not a non-empty regular file",
            p.display()
        );
        hashes.push(Some(*blake3::Hash::from_hex(&r.hash)?.as_bytes()));
    }
    Ok(crate::module_builder::compose_replayed_olean_ilean_digest(&specs, &hashes))
}

#[cfg(test)]
pub(crate) fn forget_process_state_for_test(root: &Path, dir: &Path) {
    if let Some(m) = INDEX.get() {
        m.lock().unwrap().remove(root);
    }
    if let Some(m) = FILE_DIGEST_MEMO.get() {
        m.lock().unwrap().retain(|k, _| !k.0.starts_with(dir));
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::super::closure::digest_test_hooks;
    use super::*;
    use std::os::unix::fs::MetadataExt;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    struct Fixture {
        dir: PathBuf,
        store: PathBuf,
        reads: Arc<AtomicUsize>,
    }

    impl Fixture {
        fn new(tag: &str) -> Self {
            let base = std::env::temp_dir().join(format!(
                "turbo_dix_{tag}_{}_{}",
                std::process::id(),
                crate::pack::next_tmp_id()
            ));
            let (dir, store) = (base.join("files"), base.join("store"));
            fs::create_dir_all(&dir).unwrap();
            fs::create_dir_all(&store).unwrap();
            let dir = fs::canonicalize(dir).unwrap();
            let reads = Arc::new(AtomicUsize::new(0));
            let r = Arc::clone(&reads);
            digest_test_hooks::set("file_digest_after_stat", move || {
                r.fetch_add(1, Ordering::SeqCst);
            });
            Self { dir, store, reads }
        }
        fn reads(&self) -> usize {
            self.reads.load(Ordering::SeqCst)
        }
        fn session(&self) -> DigestIndexSession {
            let s = DigestIndexSession::begin_at(&self.store, std::slice::from_ref(&self.dir));
            assert!(s.root.is_some(), "the index must be usable on a private temp store");
            s
        }
        /// A daemon restart: empty process memo and index state, same store.
        fn restart(&self) {
            forget_process_state_for_test(&self.store, &self.dir);
        }
        fn read(&self, name: &str) -> FileRead {
            read_file_digest_opts(&self.dir.join(name), false).unwrap().unwrap()
        }
        fn db(&self) -> rusqlite::Connection {
            rusqlite::Connection::open(self.store.join("state.db")).unwrap()
        }
        fn rows(&self) -> i64 {
            self.db().query_row("SELECT count(*) FROM file_digest_index", [], |r| r.get(0)).unwrap()
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            digest_test_hooks::clear();
            forget_process_state_for_test(&self.store, &self.dir);
            let _ = fs::remove_dir_all(self.dir.parent().unwrap());
        }
    }

    fn hex(b: &[u8]) -> String {
        blake3::hash(b).to_hex().to_string()
    }

    fn age_past_trust_window() {
        std::thread::sleep(std::time::Duration::from_millis(2_100));
    }

    /// A stable, aged observation survives a restart: the next session returns the hash from the
    /// index without reading a byte, and only inside a session.
    #[test]
    fn digest_index_hits_after_restart_without_reading() {
        let fx = Fixture::new("hit");
        fs::write(fx.dir.join("a.bin"), b"alpha-bytes").unwrap();
        age_past_trust_window();
        {
            let _s = fx.session();
            assert_eq!(fx.read("a.bin").hash, hex(b"alpha-bytes"));
        }
        assert_eq!((fx.reads(), fx.rows()), (1, 1));
        fx.restart();
        {
            let _s = fx.session();
            let r = fx.read("a.bin");
            assert_eq!(r.hash, hex(b"alpha-bytes"));
            assert!(r.stable);
            assert_eq!(fx.reads(), 1, "a persisted hit must not read the file");
        }
        fx.restart();
        fx.read("a.bin");
        assert_eq!(fx.reads(), 2, "outside a session the index is not consulted");
    }

    /// Same-size in-place rewrite (same inode, newer mtime/ctime) and atomic replacement (new
    /// inode, same size) both miss even once the new ctimes are outside the trust window.
    #[test]
    fn digest_index_misses_on_rewrite_and_replacement() {
        let fx = Fixture::new("change");
        fs::write(fx.dir.join("a.bin"), b"aaaa").unwrap();
        fs::write(fx.dir.join("b.bin"), b"bbbb").unwrap();
        age_past_trust_window();
        let (a0, b0) = {
            let _s = fx.session();
            (fx.read("a.bin"), fx.read("b.bin"))
        };
        assert_eq!(fx.rows(), 2);
        fs::write(fx.dir.join("a.bin"), b"AAAA").unwrap();
        fs::write(fx.dir.join("b.tmp"), b"BBBB").unwrap();
        fs::rename(fx.dir.join("b.tmp"), fx.dir.join("b.bin")).unwrap();
        age_past_trust_window();
        fx.restart();
        let _s = fx.session();
        let a1 = fx.read("a.bin");
        assert_eq!((a1.sig.ino, a1.sig.size), (a0.sig.ino, a0.sig.size));
        assert!(a1.sig.ctime_ns() > a0.sig.ctime_ns());
        assert_eq!(a1.hash, hex(b"AAAA"));
        assert_eq!(fx.reads(), 3, "in-place rewrite must re-read");
        let b1 = fx.read("b.bin");
        assert_ne!(b1.sig.ino, b0.sig.ino);
        assert_eq!(b1.sig.size, b0.sig.size);
        assert_eq!(b1.hash, hex(b"BBBB"));
        assert_eq!(fx.reads(), 4, "atomic replacement must re-read");
    }

    /// An observation whose ctime is inside the trust window is never persisted; an unusable
    /// store (a file, not a directory) fails open to reading.
    #[test]
    fn digest_index_skips_recent_ctime_and_fails_open() {
        let fx = Fixture::new("recent");
        // The store is opened (possibly a slow cold create) before the write. A stall of more than
        // the window between the write and the read still makes the observation legitimately
        // trusted, so only an observation proven recent is asserted on.
        let mut recent_ino = None;
        for _ in 0..5 {
            let _s = fx.session();
            fx.db().execute("DELETE FROM file_digest_index", []).unwrap();
            let _ = fs::remove_file(fx.dir.join("c.bin"));
            fs::write(fx.dir.join("c.bin"), b"fresh").unwrap();
            let r = fx.read("c.bin");
            assert_eq!(r.hash, hex(b"fresh"));
            if wall_clock_ns() - r.sig.ctime_ns() < STAT_TRUST_WINDOW_NS {
                recent_ino = Some(r.sig.ino);
                break;
            }
        }
        let ino = recent_ino.expect("host too loaded to observe a recent ctime");
        let n: i64 = fx
            .db()
            .query_row("SELECT count(*) FROM file_digest_index WHERE ino = ?1", [ino as i64], |r| r.get(0))
            .unwrap();
        assert_eq!(n, 0, "a recent ctime must not be inserted");
        let bogus = fx.dir.parent().unwrap().join("not-a-store");
        fs::write(&bogus, b"").unwrap();
        let s = DigestIndexSession::begin_at(&bogus, std::slice::from_ref(&fx.dir));
        assert!(s.root.is_none());
        let before = fx.reads();
        assert_eq!(fx.read("c.bin").hash, hex(b"fresh"));
        assert_eq!(fx.reads(), before + 1);
    }

    /// Rows whose digest, stat tuple, path or MAC were edited in the database are misses.
    #[test]
    fn digest_index_rejects_tampered_rows() {
        let fx = Fixture::new("tamper");
        for n in ["a", "b", "c"] {
            fs::write(fx.dir.join(format!("{n}.bin")), format!("{n}-content")).unwrap();
        }
        fs::write(fx.dir.join("d.bin"), b"d-content").unwrap();
        age_past_trust_window();
        {
            let _s = fx.session();
            for n in ["a", "b", "c"] {
                fx.read(&format!("{n}.bin"));
            }
        }
        assert_eq!((fx.reads(), fx.rows()), (3, 3));
        let db = fx.db();
        let path = |n: &str| {
            use std::os::unix::ffi::OsStrExt;
            fx.dir.join(n).as_os_str().as_bytes().to_vec()
        };
        // a: forged digest; b: flipped MAC byte; c: row moved to d's path and inode.
        db.execute(
            "UPDATE file_digest_index SET blake3 = ?1 WHERE path = ?2",
            rusqlite::params![blake3::hash(b"forged").as_bytes().as_slice(), path("a.bin")],
        )
        .unwrap();
        let mut mac: Vec<u8> = db
            .query_row("SELECT row_mac FROM file_digest_index WHERE path = ?1", [path("b.bin")], |r| r.get(0))
            .unwrap();
        mac[31] ^= 1;
        db.execute("UPDATE file_digest_index SET row_mac = ?1 WHERE path = ?2", rusqlite::params![mac, path("b.bin")])
            .unwrap();
        let d = fs::metadata(fx.dir.join("d.bin")).unwrap();
        db.execute(
            "UPDATE file_digest_index SET path = ?1, dev = ?2, ino = ?3, size = ?4, mtime_ns = ?5, ctime_ns = ?6 WHERE path = ?7",
            rusqlite::params![
                path("d.bin"),
                d.dev() as i64,
                d.ino() as i64,
                d.size() as i64,
                d.mtime() * 1_000_000_000 + d.mtime_nsec(),
                d.ctime() * 1_000_000_000 + d.ctime_nsec(),
                path("c.bin")
            ],
        )
        .unwrap();
        // A row of the wrong column type is skipped, not fatal to the bulk load.
        db.execute(
            "INSERT INTO file_digest_index VALUES (?1, 1, 1, 1, 1, 1, 'not-a-blob', NULL, ?2, ?3, 'm', 0)",
            rusqlite::params![
                path("z.bin"),
                crate::db::FILE_DIGEST_INDEX_SCHEMA_VERSION,
                crate::module_builder::OLEAN_IMPORT_PARSER_VERSION
            ],
        )
        .unwrap();
        fx.restart();
        let _s = fx.session();
        assert_eq!(fx.read("a.bin").hash, hex(b"a-content"));
        assert_eq!(fx.read("b.bin").hash, hex(b"b-content"));
        assert_eq!(fx.read("d.bin").hash, hex(b"d-content"));
        assert_eq!(fx.reads(), 6, "every tampered row must be a miss");
    }

    /// D04-04: rows written by one turbo-lean build hit in another (different Rust code, epoch
    /// and verifier); a schema or import-parser version change misses, and so does a row whose
    /// version columns were relabeled to the reader's versions.
    #[test]
    fn digest_index_rows_survive_rebuild_but_not_version_change() {
        use crate::db::{with_simulated_file_digest_index_versions as with_versions, FILE_DIGEST_INDEX_SCHEMA_VERSION as S};
        use crate::module_builder::OLEAN_IMPORT_PARSER_VERSION as P;
        use crate::zygote::{verifier_modules_with_edit as edit, with_simulated_verifier as build, VERIFIER_VERSIONS as V};
        let fx = Fixture::new("rebuild");
        fs::write(fx.dir.join("a.bin"), b"rebuild-bytes").unwrap();
        age_past_trust_window();
        let read = || {
            fx.restart();
            let _s = fx.session();
            fx.read("a.bin").hash
        };
        build(V, &edit(0, "\n-- build A\n"), || read());
        assert_eq!((fx.reads(), fx.rows()), (1, 1));
        let cols: Vec<String> = fx
            .db()
            .prepare("SELECT name FROM pragma_table_info('file_digest_index')")
            .unwrap()
            .query_map([], |r| r.get(0))
            .unwrap()
            .map(Result::unwrap)
            .collect();
        assert!(!cols.iter().any(|c| c == "build_epoch"), "{cols:?}");
        assert_eq!(build(V, &edit(0, "\n-- build B\n"), || read()), hex(b"rebuild-bytes"));
        assert_eq!(read(), hex(b"rebuild-bytes"));
        assert_eq!(fx.reads(), 1, "another build must hit without reading");
        // Relabeling the row to other versions does not make its MAC verify under them.
        for v in [(S + 1, P), (S, P + 1)] {
            fx.db().execute("UPDATE file_digest_index SET version = ?1, parser_version = ?2", [v.0, v.1]).unwrap();
            let before = fx.reads();
            assert_eq!(with_versions(v, || read()), hex(b"rebuild-bytes"));
            assert_eq!(fx.reads(), before + 1, "{v:?}: a relabeled row must miss");
        }
        // Rows written under the current versions miss after a schema or parser bump.
        for v in [(S + 1, P), (S, P + 1)] {
            fx.db().execute("DELETE FROM file_digest_index", []).unwrap();
            read();
            let before = fx.reads();
            assert_eq!(read(), hex(b"rebuild-bytes"));
            assert_eq!(fx.reads(), before, "current versions hit");
            assert_eq!(with_versions(v, || read()), hex(b"rebuild-bytes"));
            assert_eq!(fx.reads(), before + 1, "{v:?}: a version bump must miss");
        }
    }

    /// D04-04 migration: a v1 table (rows bound to the build epoch, valid under the v1 MAC of this
    /// very build) is dropped on open, so its rows miss; the re-read is persisted in v2 and hits.
    #[test]
    fn digest_index_v1_epoch_bound_rows_migrate_by_missing() {
        let fx = Fixture::new("legacy");
        fs::write(fx.dir.join("a.bin"), b"legacy-bytes").unwrap();
        age_past_trust_window();
        let m = fs::metadata(fx.dir.join("a.bin")).unwrap();
        let key = {
            let _s = fx.session();
            let store = TurboStore::open_for_file_digest_index(&fx.store).unwrap();
            store.file_digest_index_key(&[]).unwrap()
        };
        let path = {
            use std::os::unix::ffi::OsStrExt;
            fx.dir.join("a.bin").as_os_str().as_bytes().to_vec()
        };
        let (mtime_ns, ctime_ns) = (m.mtime() * 1_000_000_000 + m.mtime_nsec(), m.ctime() * 1_000_000_000 + m.ctime_nsec());
        // The v1 MAC framing, verbatim.
        let mut h = blake3::Hasher::new_keyed(&key);
        h.update(b"turbo-lean-file-digest-index-mac-v1\n");
        h.update(&1i64.to_le_bytes());
        for part in [crate::TURBO_LEAN_BUILD_EPOCH.as_bytes(), path.as_slice()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        for n in [m.dev(), m.ino(), m.size(), mtime_ns as u64, ctime_ns as u64] {
            h.update(&n.to_le_bytes());
        }
        // A forged digest: a v1 row served after the migration would be visible as a wrong hash.
        h.update(blake3::hash(b"forged").as_bytes());
        h.update(&[0u8]);
        let db = fx.db();
        db.execute_batch(
            "DROP TABLE file_digest_index;
             CREATE TABLE file_digest_index (path BLOB NOT NULL, dev INTEGER NOT NULL, ino INTEGER NOT NULL,
                size INTEGER NOT NULL, mtime_ns INTEGER NOT NULL, ctime_ns INTEGER NOT NULL, blake3 BLOB NOT NULL,
                imports TEXT, version INTEGER NOT NULL, build_epoch TEXT NOT NULL, row_mac BLOB NOT NULL,
                seen_at INTEGER NOT NULL, PRIMARY KEY (path, dev, ino));",
        )
        .unwrap();
        db.execute(
            "INSERT INTO file_digest_index VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, NULL, 1, ?8, ?9, 0)",
            rusqlite::params![
                path,
                m.dev() as i64,
                m.ino() as i64,
                m.size() as i64,
                mtime_ns,
                ctime_ns,
                blake3::hash(b"forged").as_bytes().as_slice(),
                crate::TURBO_LEAN_BUILD_EPOCH,
                h.finalize().as_bytes().as_slice()
            ],
        )
        .unwrap();
        drop(db);
        let read = || {
            fx.restart();
            let _s = fx.session();
            fx.read("a.bin").hash
        };
        assert_eq!(read(), hex(b"legacy-bytes"));
        assert_eq!((fx.reads(), fx.rows()), (1, 1), "the v1 row misses and is replaced by a v2 row");
        assert_eq!(read(), hex(b"legacy-bytes"));
        assert_eq!(fx.reads(), 1, "the v2 row hits");
    }

    /// A row is attributed only to its canonical path and opened inode: a symlink swapped in at
    /// the path, or a hard link to the same inode at another path, never gets its digest.
    #[test]
    fn digest_index_does_not_attribute_other_paths() {
        let fx = Fixture::new("link");
        fs::write(fx.dir.join("a.bin"), b"AAAA-content").unwrap();
        fs::write(fx.dir.join("c.bin"), b"CCCC-content").unwrap();
        fs::hard_link(fx.dir.join("a.bin"), fx.dir.join("h.bin")).unwrap();
        age_past_trust_window();
        {
            let _s = fx.session();
            fx.read("a.bin");
        }
        assert_eq!(fx.rows(), 1);
        fx.restart();
        let _s = fx.session();
        let h = fx.read("h.bin");
        assert_eq!((h.hash.as_str(), fx.reads()), (hex(b"AAAA-content").as_str(), 2));
        fs::rename(fx.dir.join("a.bin"), fx.dir.join("a.orig")).unwrap();
        std::os::unix::fs::symlink(fx.dir.join("c.bin"), fx.dir.join("a.bin")).unwrap();
        let r = fx.read("a.bin");
        assert_eq!(r.canon, fx.dir.join("c.bin"));
        assert_eq!(r.hash, hex(b"CCCC-content"));
        assert_eq!(fx.reads(), 3);
    }

    #[cfg(target_os = "linux")]
    const NFS_SUPER_MAGIC: u64 = 0x6969;
    #[cfg(target_os = "linux")]
    const FUSE_SUPER_MAGIC: u64 = 0x6573_5546;
    #[cfg(target_os = "linux")]
    const EXT4_SUPER_MAGIC: u64 = 0xEF53;

    /// Every object classified as filesystem type `ftype` on this thread.
    #[cfg(target_os = "linux")]
    fn classify_all(ftype: u64) -> crate::shm_cache::InjectedFsTypeGuard {
        crate::shm_cache::inject_fs_type_for_test(move |_, _| Some(ftype))
    }

    /// C04-05: an opened object on a nonlocal filesystem (injected NFS or FUSE `f_type`) gets no
    /// persisted write and no persisted hit, even for a row recorded while it was local.
    #[cfg(target_os = "linux")]
    #[test]
    fn digest_index_nonlocal_fs_neither_hits_nor_writes() {
        for (tag, remote) in [("nfs", NFS_SUPER_MAGIC), ("fuse", FUSE_SUPER_MAGIC)] {
            let fx = Fixture::new(tag);
            fs::write(fx.dir.join("r.bin"), b"remote").unwrap();
            age_past_trust_window();
            let read = |ftype: u64| {
                let _c = classify_all(ftype);
                fx.restart();
                let _s = fx.session();
                fx.read("r.bin").hash
            };
            assert_eq!(read(remote), hex(b"remote"));
            assert_eq!((fx.reads(), fx.rows()), (1, 0), "{tag}: a nonlocal object is never persisted");
            read(EXT4_SUPER_MAGIC);
            read(EXT4_SUPER_MAGIC);
            assert_eq!((fx.reads(), fx.rows()), (2, 1), "{tag}: a local object is persisted and served");
            assert_eq!(read(remote), hex(b"remote"));
            assert_eq!(fx.reads(), 3, "{tag}: a persisted row is never served to a nonlocal object");
        }
    }

    /// C04-05: locality is that of the opened object. The file's directory rebound after the
    /// open (to one holding a local object at the same name) neither gets the nonlocal opened
    /// object persisted nor lends it a persisted hit.
    #[cfg(target_os = "linux")]
    #[test]
    fn digest_index_locality_is_of_the_opened_object_not_the_rebound_path() {
        let fx = Fixture::new("rebind");
        let (sub, orig, alt) = (fx.dir.join("sub"), fx.dir.join("sub.orig"), fx.dir.join("sub.alt"));
        for (d, body) in [(&sub, "opened-object"), (&alt, "local-object")] {
            fs::create_dir(d).unwrap();
            fs::write(d.join("a.bin"), body).unwrap();
        }
        let opened_ino = fs::metadata(sub.join("a.bin")).unwrap().ino();
        age_past_trust_window();
        let read = || {
            fx.restart();
            let _s = fx.session();
            fx.read("sub/a.bin").hash
        };
        // Opened object nonlocal, everything else local; `sub` is swapped right after the open.
        let read_rebound = || {
            let _c = crate::shm_cache::inject_fs_type_for_test(move |_, ino| {
                Some(if ino == opened_ino { NFS_SUPER_MAGIC } else { EXT4_SUPER_MAGIC })
            });
            let (s, o, a) = (sub.clone(), orig.clone(), alt.clone());
            digest_test_hooks::set("file_digest_after_open", move || {
                fs::rename(&s, &o).unwrap();
                fs::rename(&a, &s).unwrap();
            });
            let h = read();
            digest_test_hooks::set("file_digest_after_open", || {});
            fs::rename(&sub, &alt).unwrap();
            fs::rename(&orig, &sub).unwrap();
            h
        };
        assert_eq!(read_rebound(), hex(b"opened-object"));
        assert_eq!((fx.reads(), fx.rows()), (1, 0), "a nonlocal opened object is never persisted");
        {
            let _c = classify_all(EXT4_SUPER_MAGIC);
            assert_eq!(read(), hex(b"opened-object"));
        }
        assert_eq!((fx.reads(), fx.rows()), (2, 1));
        assert_eq!(fs::metadata(sub.join("a.bin")).unwrap().ino(), opened_ino);
        assert_eq!(read_rebound(), hex(b"opened-object"));
        assert_eq!(fx.reads(), 3, "a rebound local path never lends its verdict to the opened object");
    }

    /// C04-12: rows a session installed join this process's view, so a later session serves them
    /// after the process memo dropped them (their prefix is already loaded: no reload).
    #[test]
    fn digest_index_serves_own_writes_after_memo_eviction() {
        let fx = Fixture::new("own");
        fs::write(fx.dir.join("a.bin"), b"own-write").unwrap();
        age_past_trust_window();
        {
            let _s = fx.session();
            fx.read("a.bin");
        }
        assert_eq!((fx.reads(), fx.rows()), (1, 1));
        FILE_DIGEST_MEMO.get().unwrap().lock().unwrap().retain(|k, _| !k.0.starts_with(&fx.dir));
        let _s = fx.session();
        assert_eq!(fx.read("a.bin").hash, hex(b"own-write"));
        assert_eq!(fx.reads(), 1, "an installed row must be served without reading the file");
    }

    /// The import-side digest equals `compute_replayed_olean_ilean_digest` and keeps its
    /// fail-closed cases (missing, empty or symlinked `.olean`).
    #[test]
    fn replayed_digest_indexed_matches_bundle_digest() {
        let fx = Fixture::new("replayed");
        let olean = fx.dir.join("M.olean");
        fs::write(&olean, b"olean-bytes-not-parsed").unwrap();
        fs::write(fx.dir.join("M.ilean"), b"ilean").unwrap();
        fs::write(fx.dir.join("M.olean.private"), b"private").unwrap();
        let reference = crate::module_builder::compute_replayed_olean_ilean_digest(&olean).unwrap();
        assert_eq!(compute_replayed_olean_ilean_digest_indexed(&olean).unwrap(), reference);
        fs::write(fx.dir.join("M.olean.server"), b"server").unwrap();
        assert_ne!(compute_replayed_olean_ilean_digest_indexed(&olean).unwrap(), reference);
        assert_eq!(
            compute_replayed_olean_ilean_digest_indexed(&olean).unwrap(),
            crate::module_builder::compute_replayed_olean_ilean_digest(&olean).unwrap()
        );
        let link = fx.dir.join("L.olean");
        std::os::unix::fs::symlink(&olean, &link).unwrap();
        fs::write(fx.dir.join("E.olean"), b"").unwrap();
        for p in [fx.dir.join("Missing.olean"), link, fx.dir.join("E.olean")] {
            assert!(compute_replayed_olean_ilean_digest_indexed(&p).is_err(), "{p:?}");
            assert!(crate::module_builder::compute_replayed_olean_ilean_digest(&p).is_err(), "{p:?}");
        }
    }
}
