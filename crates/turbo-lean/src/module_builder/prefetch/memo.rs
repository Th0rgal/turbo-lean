//! Pinned-dependency import-prefetch memo, kept across invocations and requests (#791). Per root,
//! the per-file hash entries of the dependency `.olean`s a prefetch read are kept on disk (private
//! store subdirectory [`SUBDIR`] of the cache root) and in this process across daemon, MCP and
//! `serve` requests. An entry goes back into the per-file memo only through
//! `store_cached_artifact_file_hash`, and only while a fresh stat that follows no link equals its
//! recorded `(dev, ino, size, mtime, ctime)`: a rewritten, rebuilt or touched `.olean` is read
//! again. A changed `lake-manifest.json`, `lean-toolchain` or build epoch discards the memo. Under
//! untrusted verification nothing is read or written; the root package's own outputs never are.

use super::*;
use std::os::unix::ffi::OsStrExt;
use std::sync::Arc;

/// Subdirectory of the persistent cache root that holds one memo file per project root.
pub(super) const SUBDIR: &str = "import_prefetch_v1";

#[derive(Serialize, Deserialize)]
struct DepMemo {
    root: PathBuf,
    /// [`inputs_digest`] when the memo was written.
    inputs: String,
    entries: Vec<CachedArtifactFileHash>,
}

/// Memos this process read or wrote, at most eight roots, most recent last.
static IN_PROCESS: Mutex<Vec<(PathBuf, Arc<DepMemo>)>> = Mutex::new(Vec::new());

/// What [`seed`] did.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MemoSeed {
    /// Entries put back into the per-file memo; their `.olean`s are not read again.
    pub(crate) seeded: usize,
    /// Entries whose `.olean` changed or is gone; those files are read again.
    pub(crate) stale: usize,
    /// A memo recorded for other inputs was discarded.
    pub(crate) invalidated: bool,
}

/// BLAKE3 of the build epoch, `lake-manifest.json` and `lean-toolchain`; `None` without a manifest
/// and under untrusted verification, where the memo is neither read nor written.
fn inputs_digest(root: &Path) -> Option<String> {
    if crate::shm_cache::is_untrusted_shm_bypass_active() {
        return None;
    }
    let manifest = fs::read(root.join("lake-manifest.json")).ok()?;
    let toolchain = fs::read(root.join("lean-toolchain")).unwrap_or_default();
    let mut h = blake3::Hasher::new();
    h.update(b"import-prefetch-memo-v1\0");
    for part in [
        crate::TURBO_LEAN_BUILD_EPOCH.as_bytes(),
        &manifest,
        &toolchain,
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    Some(h.finalize().to_hex().to_string())
}

fn file_name(root: &Path) -> String {
    format!(
        "{}.json",
        &blake3::hash(root.as_os_str().as_bytes()).to_hex()[..32]
    )
}

fn entry_path(entry: &CachedArtifactFileHash) -> PathBuf {
    PathBuf::from(std::ffi::OsStr::from_bytes(&entry.canon_path_bytes))
}

fn unchanged(entry: &CachedArtifactFileHash) -> bool {
    path_regular_stat_sig_nofollow(&entry_path(entry)) == Some(entry.stat)
}

fn remember(root: &Path, memo: Option<Arc<DepMemo>>) {
    let mut kept = IN_PROCESS.lock().unwrap_or_else(PoisonError::into_inner);
    kept.retain(|(r, _)| r != root);
    if memo.is_some() && kept.len() >= 8 {
        kept.remove(0);
    }
    kept.extend(memo.map(|m| (root.to_path_buf(), m)));
}

/// The memo of `root`, from this process or else from disk.
fn load(root: &Path) -> Option<Arc<DepMemo>> {
    let kept = IN_PROCESS.lock().unwrap_or_else(PoisonError::into_inner);
    match kept.iter().find(|(r, _)| r == root) {
        Some((_, m)) => Some(m.clone()),
        None => {
            drop(kept);
            let bytes =
                crate::shm_cache::read_verified_private_store_file(SUBDIR, &file_name(root))?;
            let memo = Arc::new(serde_json::from_slice::<DepMemo>(&bytes).ok()?);
            remember(root, Some(memo.clone()));
            Some(memo)
        }
    }
}

/// Put the entries of `root`'s memo whose `.olean` still has its recorded stat back into the
/// per-file memo.
pub(crate) fn seed(root: &Path) -> MemoSeed {
    let mut out = MemoSeed::default();
    let (Some(inputs), Some(memo)) = (inputs_digest(root), load(root)) else {
        return out;
    };
    if memo.inputs != inputs || memo.root != root {
        remember(root, None);
        out.invalidated = true;
        return out;
    }
    let now = crate::zygote::wall_clock_ns();
    for entry in &memo.entries {
        let path = entry_path(entry);
        if unchanged(entry) && crate::shm_cache::path_is_on_local_fs(&path) {
            store_cached_artifact_file_hash(&path, entry.clone(), now, false);
        }
        match lookup_cached_artifact_file_hash(&path, entry.stat, false, false) {
            Some(hit) if hit.blake3 == entry.blake3 && unchanged(entry) => out.seeded += 1,
            _ => out.stale += 1,
        }
    }
    out
}

/// Record for `root` the dependency `.olean`s in `read`, with the entries of the previous memo
/// whose `.olean` is unchanged. Written only when the set of `(file, stat)` changed.
pub(crate) fn save(root: &Path, read: Vec<(PathBuf, OleanFileStatSig)>) {
    let Some(inputs) = inputs_digest(root) else {
        return;
    };
    let previous = load(root).filter(|m| m.inputs == inputs && m.root == root);
    let mut entries: BTreeMap<Vec<u8>, CachedArtifactFileHash> = BTreeMap::new();
    for entry in previous
        .iter()
        .flat_map(|m| m.entries.iter())
        .filter(|e| unchanged(e))
    {
        entries.insert(entry.canon_path_bytes.clone(), entry.clone());
    }
    let own_build = root.join(".lake").join("build");
    for (olean, sig) in read.into_iter().filter(|(p, _)| !p.starts_with(&own_build)) {
        if let Some(entry) = lookup_cached_artifact_file_hash(&olean, sig, false, false) {
            entries.insert(entry.canon_path_bytes.clone(), entry);
        }
    }
    let key = |e: &CachedArtifactFileHash| (e.canon_path_bytes.clone(), e.stat);
    let same = |m: &DepMemo| m.entries.iter().map(key).eq(entries.values().map(key));
    if previous.as_deref().map_or(entries.is_empty(), same) {
        return;
    }
    let memo = DepMemo {
        root: root.to_path_buf(),
        inputs,
        entries: entries.into_values().collect(),
    };
    let Ok(bytes) = serde_json::to_vec(&memo) else {
        return;
    };
    if crate::shm_cache::write_verified_private_store_file(SUBDIR, &file_name(root), &bytes).is_ok()
    {
        remember(root, Some(Arc::new(memo)));
    }
}

/// Every `.olean` a prefetch read for `root` in the memo windows still recorded, with its stat.
pub(super) fn read_for_root(root: &Path) -> Vec<(PathBuf, OleanFileStatSig)> {
    let done = PREFETCHED.lock().unwrap_or_else(PoisonError::into_inner);
    let read = done
        .iter()
        .filter(|(_, r, _)| r == root)
        .flat_map(|(_, _, read)| read.values());
    read.map(|(olean, sig, _)| (olean.clone(), *sig)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hit(p: &Path) -> Option<[u8; 32]> {
        let sig = path_regular_stat_sig_nofollow(p)?;
        lookup_cached_artifact_file_hash(p, sig, false, false).map(|e| e.blake3)
    }

    fn counts(s: MemoSeed) -> (usize, usize, bool) {
        (s.seeded, s.stale, s.invalidated)
    }

    /// Run `f(root, oleans, memo_file, cold_hashes)` on a project with three dependency `.olean`s
    /// past the stat trust window, after one cold call hashed them and saved the memo, under a
    /// private `TURBO_LEAN_HOME`. `new_process` then drops every in-process entry.
    fn with_cold_call(tag: &str, f: impl FnOnce(&Path, &[PathBuf], &Path, &[[u8; 32]])) {
        let _env = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let dir =
            std::env::temp_dir().join(format!("tl_prefetch_memo_{tag}_{}", std::process::id()));
        let lib = dir.join("app/.lake/packages/dep/.lake/build/lib/lean/Dep");
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&lib).unwrap();
        fs::write(dir.join("app/lake-manifest.json"), r#"{"packages":[]}"#).unwrap();
        let oleans: Vec<PathBuf> = (0..3u8).map(|i| lib.join(format!("M{i}.olean"))).collect();
        for (i, p) in (0..).zip(&oleans) {
            fs::write(p, vec![b'a' + i; 4096]).unwrap();
        }
        let window = crate::zygote::STAT_TRUST_WINDOW_NS as u64 + 300_000_000;
        std::thread::sleep(std::time::Duration::from_nanos(window));
        let prev = std::env::var_os("TURBO_LEAN_HOME");
        std::env::set_var("TURBO_LEAN_HOME", &dir);
        let root = dir.join("app").canonicalize().unwrap();
        let oleans: Vec<_> = oleans.iter().map(|p| p.canonicalize().unwrap()).collect();
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let cold: Vec<_> = oleans
                .iter()
                .map(|p| hash_single_artifact_file_cached(p, true, false).unwrap())
                .collect();
            let read = cold.iter().map(|e| (entry_path(e), e.stat)).collect();
            save(&root, read);
            let (file, hashes) = (dir.join(SUBDIR).join(file_name(&root)), cold);
            f(
                &root,
                &oleans,
                &file,
                &hashes.iter().map(|e| e.blake3).collect::<Vec<_>>(),
            )
        }));
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_HOME", v),
            None => std::env::remove_var("TURBO_LEAN_HOME"),
        }
        let _ = fs::remove_dir_all(&dir);
        out.unwrap_or_else(|p| std::panic::resume_unwind(p));
    }

    fn new_process(root: &Path) {
        clear_per_file_artifact_hash_memo();
        remember(root, None);
    }

    #[test]
    fn second_call_on_unchanged_oleans_hits_the_memo_without_reading_them() {
        with_cold_call("hit", |root, oleans, file, cold| {
            assert!(file.is_file(), "the memo is persisted under the cache root");
            new_process(root);
            assert!(oleans.iter().all(|p| hit(p).is_none()), "control: cold");
            assert_eq!(counts(seed(root)), (3, 0, false));
            // A per-file hit returns before `hash_single_artifact_file_cached` reads any byte.
            let hits: Vec<_> = oleans.iter().filter_map(|p| hit(p)).collect();
            assert_eq!(hits, cold);
            // A later daemon, MCP or `serve` request in this process needs no disk read either.
            fs::remove_file(file).unwrap();
            clear_per_file_artifact_hash_memo();
            assert_eq!(counts(seed(root)), (3, 0, false));
            // An unchanged second call does not rewrite the memo.
            save(root, read_for_root(root));
            assert!(!file.exists());
        });
    }

    #[test]
    fn a_changed_olean_or_manifest_invalidates_and_the_olean_is_read_again() {
        with_cold_call("stale", |root, oleans, _, cold| {
            fs::write(&oleans[0], vec![b'z'; 4096]).unwrap(); // same size, new bytes and mtime
            fs::write(&oleans[1], vec![b'y'; 8192]).unwrap(); // new size
            new_process(root);
            assert_eq!(counts(seed(root)), (1, 2, false));
            for (p, old) in oleans.iter().zip(cold).take(2) {
                assert_eq!(hit(p), None, "a changed .olean is not served from the memo");
                let reread = hash_single_artifact_file_cached(p, true, false).unwrap();
                assert_ne!(&reread.blake3, old);
                assert_eq!(
                    reread.blake3,
                    *blake3::hash(&fs::read(p).unwrap()).as_bytes()
                );
            }
            assert_eq!(hit(&oleans[2]).as_ref(), Some(&cold[2]));
            // A dependency bump discards the whole memo, unchanged `.olean`s included.
            fs::write(root.join("lake-manifest.json"), r#"{"packages":[{}]}"#).unwrap();
            clear_per_file_artifact_hash_memo();
            assert_eq!(counts(seed(root)), (0, 0, true));
            assert!(oleans.iter().all(|p| hit(p).is_none()));
        });
    }

    #[test]
    fn untrusted_calls_do_not_read_the_memo() {
        with_cold_call("untrusted", |root, oleans, _, _| {
            new_process(root);
            let _bypass = crate::shm_cache::enter_untrusted_shm_bypass();
            assert_eq!(counts(seed(root)), (0, 0, false));
            assert!(oleans.iter().all(|p| hit(p).is_none()));
        });
    }
}
