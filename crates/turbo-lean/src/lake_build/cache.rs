use anyhow::{Context, Result};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use walkdir::WalkDir;

use crate::db::TurboStore;
use crate::splitter::{self, split_lean_source};

use super::*;

#[allow(clippy::type_complexity)]
pub(super) static SINGLE_OLEAN_DIGEST_MEMO: std::sync::OnceLock<
    std::sync::Mutex<
        HashMap<
            PathBuf,
            (
                u64,
                [Option<crate::zygote::OleanFileStatSig>; 6],
                [u8; 32],
                String,
                Vec<String>,
            ),
        >,
    >,
> = std::sync::OnceLock::new();

#[allow(clippy::type_complexity)]
pub(super) struct InterfaceClosureMemoEntry {
    pub(super) window: u64,
    pub(super) self_stats: std::sync::Arc<Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)>>,
    pub(super) sample_check: Option<(
        PathBuf,
        [PathBuf; 5],
        [Option<crate::zygote::OleanFileStatSig>; 6],
        [u8; 32],
    )>,
    pub(super) pkg_dir_presence: std::sync::Arc<Vec<(PathBuf, bool)>>,
    pub(super) self_entries: std::sync::Arc<Vec<String>>,
    pub(super) children: std::sync::Arc<Vec<String>>,
}

#[allow(clippy::type_complexity)]
pub(super) static MODULE_INTERFACE_CLOSURE_MEMO: std::sync::OnceLock<
    std::sync::Mutex<HashMap<(PathBuf, String, String), InterfaceClosureMemoEntry>>,
> = std::sync::OnceLock::new();

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct ShmSingleOleanDigestEntry {
    pub(super) stats: [Option<crate::zygote::OleanFileStatSig>; 6],
    pub(super) sample_key: [u8; 32],
    pub(super) digest: String,
    pub(super) deps: Vec<String>,
    #[serde(default)]
    pub(super) epoch: String,
}

pub(super) fn shm_single_olean_cache_file_name(olean_path: &Path) -> String {
    let key = blake3::hash(olean_path.to_string_lossy().as_bytes())
        .to_hex()
        .to_string();
    format!("oi_{}.json", &key[..28])
}

pub(super) fn compute_olean_bundle_sample_key(
    olean_path: &Path,
    comp_paths: &[PathBuf; 5],
    stats: &[Option<crate::zygote::OleanFileStatSig>; 6],
) -> Option<[u8; 32]> {
    stats[0]?;
    let mut sample_hasher = blake3::Hasher::new();
    sample_hasher.update(b"olean-bundle-sample-v1\n");
    let mut hash_one = |p: &Path, st: Option<crate::zygote::OleanFileStatSig>| -> Option<()> {
        match st {
            None => {
                sample_hasher.update(&[0u8]);
                Some(())
            }
            Some(sig) => {
                let sz = sig.size;
                sample_hasher.update(&[1u8]);
                sample_hasher.update(&sz.to_le_bytes());
                let mut opts = fs::OpenOptions::new();
                opts.read(true);
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt;
                    opts.custom_flags(libc::O_NOFOLLOW);
                }
                let mut f = opts.open(p).ok()?;
                if !f.metadata().ok()?.is_file() {
                    return None;
                }
                use std::io::{Read, Seek, SeekFrom};
                let mut buf = [0u8; 4096];
                let n = f.read(&mut buf).ok()?;
                sample_hasher.update(&buf[..n]);
                if sz > 8192 && f.seek(SeekFrom::End(-4096)).is_ok() {
                    if let Ok(n2) = f.read(&mut buf) {
                        sample_hasher.update(&buf[..n2]);
                    }
                }
                Some(())
            }
        }
    };
    hash_one(olean_path, stats[0])?;
    for i in 0..5 {
        hash_one(&comp_paths[i], stats[i + 1])?;
    }
    Some(*sample_hasher.finalize().as_bytes())
}

pub(crate) fn clear_source_text_memo() {
    if let Some(m) = SOURCE_TEXT_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
}

pub(crate) fn clear_olean_interface_memo() {
    if let Some(m) = SINGLE_OLEAN_DIGEST_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = MODULE_INTERFACE_CLOSURE_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = PROJECT_SOURCE_BLAKE3_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    clear_source_text_memo();
    crate::module_builder::clear_per_file_artifact_hash_memo();
}

pub(crate) fn single_olean_companion_paths(olean_path: &Path) -> [PathBuf; 5] {
    [
        PathBuf::from(format!("{}.server", olean_path.display())),
        PathBuf::from(format!("{}.private", olean_path.display())),
        olean_path.with_extension("ilean"),
        olean_path.with_extension("ir"),
        PathBuf::from(format!("{}.sig", olean_path.with_extension("ir").display())),
    ]
}

pub(crate) fn single_olean_stat_bundle(
    olean_path: &Path,
    comp_paths: &[PathBuf; 5],
) -> [Option<crate::zygote::OleanFileStatSig>; 6] {
    [
        crate::module_builder::path_olean_stat_sig(olean_path),
        crate::module_builder::path_olean_stat_sig(&comp_paths[0]),
        crate::module_builder::path_olean_stat_sig(&comp_paths[1]),
        crate::module_builder::path_olean_stat_sig(&comp_paths[2]),
        crate::module_builder::path_olean_stat_sig(&comp_paths[3]),
        crate::module_builder::path_olean_stat_sig(&comp_paths[4]),
    ]
}

pub(crate) fn compute_single_olean_digest_and_imports_with_stats(
    olean_path: &Path,
    comp_paths: &[PathBuf; 5],
    cur_stats: [Option<crate::zygote::OleanFileStatSig>; 6],
) -> Option<(String, Vec<String>, [u8; 32])> {
    let window = crate::module_builder::current_memo_window();
    cur_stats[0]?;
    let sample_key = compute_olean_bundle_sample_key(olean_path, comp_paths, &cur_stats)?;
    let memo = SINGLE_OLEAN_DIGEST_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    let can_reuse = crate::module_builder::olean_stat_bundle6_trusted_for_reuse(&cur_stats);
    if can_reuse {
        if let Ok(g) = memo.lock() {
            if let Some((w, cached_stats, cached_sample, dig, deps)) = g.get(olean_path) {
                if *w == window && *cached_stats == cur_stats && *cached_sample == sample_key {
                    return Some((dig.clone(), deps.clone(), sample_key));
                }
            }
        }
    }
    let allow_shm = !crate::shm_cache::is_untrusted_shm_bypass_active()
        && crate::shm_cache::path_is_on_local_fs(olean_path);
    let compose_olean_iface_v3_digest =
        |olean_b3: &[u8; 32], comp_hashes: &[Option<[u8; 32]>; 5]| -> String {
            let tags = ["srv", "priv", "ilean", "ir", "ir_sig"];
            let mut h = blake3::Hasher::new();
            h.update(b"olean-full:v3:");
            h.update(olean_b3);
            for (idx, tag) in tags.iter().enumerate() {
                h.update(b"|");
                h.update(tag.as_bytes());
                if let Some(ch) = comp_hashes[idx] {
                    h.update(&[1u8]);
                    h.update(&ch);
                } else {
                    h.update(&[0u8]);
                }
            }
            h.finalize().to_hex().to_string()
        };
    let try_compose_from_per_file_cache = |use_shm_lookup: bool| -> Option<(String, Vec<String>, [u8; 32])> {
        if !can_reuse {
            return None;
        }
        let st0 = cur_stats[0]?;
        let e0 = crate::module_builder::lookup_cached_artifact_file_hash(
            olean_path,
            st0,
            true,
            use_shm_lookup,
        )?;
        let mut comp_hashes: [Option<[u8; 32]>; 5] = [None; 5];
        for i in 0..5 {
            if let Some(cst) = cur_stats[i + 1] {
                let ec = crate::module_builder::lookup_cached_artifact_file_hash(
                    &comp_paths[i],
                    cst,
                    false,
                    use_shm_lookup,
                )?;
                comp_hashes[i] = Some(ec.blake3);
            }
        }
        let olean_deps = e0
            .olean_imports
            .map(|(imps, _)| imps.into_iter().map(|i| i.module).collect::<Vec<String>>())
            .unwrap_or_default();
        let dig = compose_olean_iface_v3_digest(&e0.blake3, &comp_hashes);
        if allow_shm && cur_stats[0].is_some_and(|s| s.size > 65536) {
            let now_ns = crate::zygote::wall_clock_ns();
            if crate::module_builder::olean_stat_bundle6_trusted_to_store(&cur_stats, now_ns) {
                let shm_file_name = shm_single_olean_cache_file_name(olean_path);
                let shm_path = crate::shm_cache::staging_shm_dir()
                    .join("olean_iface_v2")
                    .join(&shm_file_name);
                if fs::symlink_metadata(&shm_path).is_err() {
                    let shm_entry = ShmSingleOleanDigestEntry {
                        stats: cur_stats,
                        sample_key,
                        digest: dig.clone(),
                        deps: olean_deps.clone(),
                        epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                    };
                    if let Ok(shm_bytes) = serde_json::to_vec(&shm_entry) {
                        let _ = crate::shm_cache::write_verified_private_shm_file(
                            "olean_iface_v2",
                            &shm_file_name,
                            &shm_bytes,
                        );
                    }
                }
            }
        }
        if let Ok(mut g) = memo.lock() {
            if crate::module_builder::current_memo_window() == window {
                if g.len() >= 65536 {
                    g.clear();
                }
                g.insert(
                    olean_path.to_path_buf(),
                    (window, cur_stats, sample_key, dig.clone(), olean_deps.clone()),
                );
            }
        }
        Some((dig, olean_deps, sample_key))
    };
    // Try composing from in-process `PER_FILE_ARTIFACT_HASH_MEMO` before touching `olean_iface_v2`
    // shm so warm per-file hashes avoid redundant shm directory/file statx.
    if let Some(hit) = try_compose_from_per_file_cache(false) {
        return Some(hit);
    }
    let use_shm = allow_shm && can_reuse && cur_stats[0].is_some_and(|s| s.size > 65536);
    let shm_file_opt = (allow_shm && cur_stats[0].is_some_and(|s| s.size > 65536))
        .then(|| shm_single_olean_cache_file_name(olean_path));
    if use_shm {
        if let Some(ref shm_file_name) = shm_file_opt {
            if let Some(shm_bytes) =
                crate::shm_cache::read_verified_private_shm_file("olean_iface_v2", shm_file_name)
            {
                if let Ok(entry) = serde_json::from_slice::<ShmSingleOleanDigestEntry>(&shm_bytes) {
                    if entry.epoch == crate::TURBO_LEAN_BUILD_EPOCH
                        && entry.stats == cur_stats
                        && entry.sample_key == sample_key
                    {
                        if let Ok(mut g) = memo.lock() {
                            if crate::module_builder::current_memo_window() == window {
                                if g.len() >= 65536 {
                                    g.clear();
                                }
                                g.insert(
                                    olean_path.to_path_buf(),
                                    (
                                        window,
                                        cur_stats,
                                        sample_key,
                                        entry.digest.clone(),
                                        entry.deps.clone(),
                                    ),
                                );
                            }
                        }
                        return Some((entry.digest, entry.deps, sample_key));
                    }
                }
            }
        }
    }
    // Compose from unified per-file content-hash cache (`file_hash_v1` + in-process memo) while
    // keeping `sample_key` verification (P4-H3 C3/C4/C5).
    if allow_shm {
        if let Some(hit) = try_compose_from_per_file_cache(true) {
            return Some(hit);
        }
    }
    let read_started_ns = crate::zygote::wall_clock_ns();
    let (pre0, bytes, post0) =
        crate::module_builder::read_regular_file_bound_stat(olean_path).ok()?;
    let mut fd_stats = [Some(post0), None, None, None, None, None];
    let mut fd_stable = pre0 == post0;
    let parsed_imps0 = crate::module_builder::parse_olean_binary_imports(&bytes);
    let olean_deps = parsed_imps0
        .as_ref()
        .map(|(imps, _)| imps.iter().map(|i| i.module.clone()).collect::<Vec<String>>())
        .unwrap_or_default();
    let h0 = *blake3::hash(&bytes).as_bytes();
    let lh0 = crate::module_builder::lake_hash_bytes(&bytes);
    let magic0 = bytes.len() >= 32 && bytes.starts_with(b"olean");
    let samp0 = crate::module_builder::compute_single_file_sample_key_bytes(&bytes);
    let mut h = blake3::Hasher::new();
    h.update(b"olean-full:v3:");
    h.update(&h0);
    let mut comp_entries: Vec<(PathBuf, crate::module_builder::CachedArtifactFileHash)> = Vec::new();
    let tags = ["srv", "priv", "ilean", "ir", "ir_sig"];
    for (idx, (tag, comp_path)) in tags.iter().zip(comp_paths.iter()).enumerate() {
        h.update(b"|");
        h.update(tag.as_bytes());
        match crate::module_builder::read_regular_file_bound_stat(comp_path) {
            Ok((cpre, comp_bytes, cpost)) => {
                if cpre != cpost {
                    fd_stable = false;
                }
                fd_stats[idx + 1] = Some(cpost);
                let hc = *blake3::hash(&comp_bytes).as_bytes();
                h.update(&[1u8]);
                h.update(&hc);
                if cpre == cpost {
                    if let Some(cb) = crate::module_builder::canon_artifact_path_bytes(comp_path) {
                        comp_entries.push((
                            comp_path.clone(),
                            crate::module_builder::CachedArtifactFileHash {
                                canon_path_bytes: cb,
                                stat: cpost,
                                blake3: hc,
                                lake_hash: crate::module_builder::lake_hash_bytes(&comp_bytes),
                                olean_magic_ok: false,
                                olean_imports: None,
                                sample_key: Some(
                                    crate::module_builder::compute_single_file_sample_key_bytes(
                                        &comp_bytes,
                                    ),
                                ),
                                epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                            },
                        ));
                    }
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                h.update(&[0u8]);
            }
            Err(_) => return None,
        }
    }
    if pre0 == post0 {
        if let Some(cb0) = crate::module_builder::canon_artifact_path_bytes(olean_path) {
            crate::module_builder::store_cached_artifact_file_hash(
                olean_path,
                crate::module_builder::CachedArtifactFileHash {
                    canon_path_bytes: cb0,
                    stat: post0,
                    blake3: h0,
                    lake_hash: lh0,
                    olean_magic_ok: magic0,
                    olean_imports: parsed_imps0,
                    sample_key: Some(samp0),
                    epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                },
                read_started_ns,
                allow_shm,
            );
        }
    }
    for (cp, ce) in comp_entries {
        crate::module_builder::store_cached_artifact_file_hash(&cp, ce, read_started_ns, allow_shm);
    }
    let dig = h.finalize().to_hex().to_string();
    let post_stats = single_olean_stat_bundle(olean_path, comp_paths);
    let post_sample_opt = compute_olean_bundle_sample_key(olean_path, comp_paths, &post_stats);
    if let Some(post_sample) = post_sample_opt {
        if fd_stable
            && fd_stats == cur_stats
            && post_stats == cur_stats
            && post_sample == sample_key
            && crate::module_builder::olean_stat_bundle6_trusted_to_store(
                &post_stats,
                read_started_ns,
            )
        {
            if let Ok(mut g) = memo.lock() {
                if crate::module_builder::current_memo_window() == window {
                    if g.len() >= 65536 {
                        g.clear();
                    }
                    g.insert(
                        olean_path.to_path_buf(),
                        (
                            window,
                            post_stats,
                            post_sample,
                            dig.clone(),
                            olean_deps.clone(),
                        ),
                    );
                }
            }
            if let Some(shm_file_name) = shm_file_opt {
                let shm_entry = ShmSingleOleanDigestEntry {
                    stats: post_stats,
                    sample_key: post_sample,
                    digest: dig.clone(),
                    deps: olean_deps.clone(),
                    epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
                };
                if let Ok(shm_bytes) = serde_json::to_vec(&shm_entry) {
                    let _ = crate::shm_cache::write_verified_private_shm_file(
                        "olean_iface_v2",
                        &shm_file_name,
                        &shm_bytes,
                    );
                }
            }
        }
    }
    Some((dig, olean_deps, post_sample_opt.unwrap_or(sample_key)))
}

#[allow(clippy::type_complexity)]
pub(super) static PROJECT_SOURCE_BLAKE3_MEMO: std::sync::OnceLock<
    std::sync::Mutex<HashMap<(PathBuf, crate::zygote::OleanFileStatSig, [u8; 32]), (u64, String)>>,
> = std::sync::OnceLock::new();

pub(crate) fn compute_cached_source_blake3(path: &Path) -> Option<String> {
    if let Ok(an) = crate::module_builder::load_source_analysis_cached(path) {
        return Some(blake3::Hash::from(an.blake3).to_hex().to_string());
    }
    compute_cached_source_blake3_bytes(path).map(|b| blake3::Hash::from(b).to_hex().to_string())
}

pub(crate) fn compute_cached_source_blake3_bytes(path: &Path) -> Option<[u8; 32]> {
    if let Ok(an) = crate::module_builder::load_source_analysis_cached(path) {
        return Some(an.blake3);
    }
    let cur_sig = crate::module_builder::path_regular_stat_sig_nofollow(path)?;
    let window = crate::module_builder::current_memo_window();
    let sample_key = if cur_sig.size > 65536 {
        crate::module_builder::compute_single_file_sample_key_nofollow(path, cur_sig.size)?
    } else {
        [0u8; 32]
    };
    let memo_key = (path.to_path_buf(), cur_sig, sample_key);
    let cache = PROJECT_SOURCE_BLAKE3_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
    if crate::zygote::dev_records_subsecond_timestamps(&cur_sig) {
        if let Ok(guard) = cache.lock() {
            if let Some((w, hit)) = guard.get(&memo_key) {
                if *w == window {
                    if let Ok(parsed) = blake3::Hash::from_hex(hit.as_bytes()) {
                        return Some(*parsed.as_bytes());
                    }
                }
            }
        }
    }
    let read_started_ns = crate::zygote::wall_clock_ns();
    let (fd_pre, bytes, fd_post) =
        crate::module_builder::read_regular_file_bound_stat(path).ok()?;
    let h = blake3::hash(&bytes);
    let hex = h.to_hex().to_string();
    if fd_pre == fd_post
        && fd_pre == cur_sig
        && crate::module_builder::path_regular_stat_sig_nofollow(path) == Some(fd_post)
        && crate::module_builder::olean_stat_sig_trusted_at(&fd_post, read_started_ns)
    {
        if let Ok(mut guard) = cache.lock() {
            if crate::module_builder::current_memo_window() == window {
                if guard.len() >= 65_536 {
                    guard.clear();
                }
                guard.insert(memo_key, (window, hex));
            }
        }
    }
    Some(*h.as_bytes())
}

#[derive(Clone)]
pub(crate) struct CachedSourceTextEntry {
    pub(crate) window: u64,
    pub(crate) stat: crate::zygote::OleanFileStatSig,
    pub(crate) text: std::sync::Arc<str>,
    pub(crate) blake3: String,
    pub(crate) header: crate::module_builder::HeaderInfo,
}

static SOURCE_TEXT_MEMO: std::sync::OnceLock<std::sync::Mutex<HashMap<Vec<u8>, CachedSourceTextEntry>>> =
    std::sync::OnceLock::new();

/// Read UTF-8 source text, BLAKE3, and parsed `HeaderInfo` with an in-process fresh-stat-validated
/// memo (`SOURCE_TEXT_MEMO`, 256-entry / 16 MiB cap).
///
/// Always calls fresh `path_regular_stat_sig_nofollow` (C1) and requires `ctime < now - 2s`
/// (`olean_stat_sig_trusted_at`) + subsecond timestamps so same-tick edits (M11) and symlinks
/// never hit stale text. Eliminates redundant `.lean` re-reads across csimp preflight, freshness,
/// hygiene, and pin verification in a single command (`<= 1` open per `.lean` file).
pub(crate) fn read_source_text_blake3_and_header_cached(
    path: &Path,
) -> Option<(std::sync::Arc<str>, String, crate::module_builder::HeaderInfo)> {
    let cur_sig = crate::module_builder::path_regular_stat_sig_nofollow(path)?;
    let window = crate::module_builder::current_memo_window();
    let read_started_ns = crate::zygote::wall_clock_ns();
    let canon_key_opt = crate::module_builder::canon_artifact_path_bytes(path);
    if let Some(ref canon_key) = canon_key_opt {
        if crate::module_builder::olean_stat_sig_trusted_at(&cur_sig, read_started_ns) {
            let memo = SOURCE_TEXT_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
            if let Ok(guard) = memo.lock() {
                if let Some(hit) = guard.get(canon_key) {
                    if hit.window == window && hit.stat == cur_sig {
                        return Some((
                            std::sync::Arc::clone(&hit.text),
                            hit.blake3.clone(),
                            hit.header.clone(),
                        ));
                    }
                }
            }
        }
    }
    let (fd_pre, bytes, fd_post) =
        crate::module_builder::read_regular_file_bound_stat(path).ok()?;
    let h = blake3::hash(&bytes);
    let hex = h.to_hex().to_string();
    let sample_key = if fd_post.size > 65536 {
        crate::module_builder::compute_single_file_sample_key_bytes(&bytes)
    } else {
        [0u8; 32]
    };
    let text_str = String::from_utf8(bytes).ok()?;
    let header = crate::module_builder::parse_header_info(&text_str);
    let text_arc: std::sync::Arc<str> = std::sync::Arc::from(text_str);
    if fd_pre == fd_post
        && fd_pre == cur_sig
        && crate::module_builder::path_regular_stat_sig_nofollow(path) == Some(fd_post)
        && crate::module_builder::olean_stat_sig_trusted_at(&fd_post, read_started_ns)
    {
        let cache = PROJECT_SOURCE_BLAKE3_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
        if let Ok(mut guard) = cache.lock() {
            if crate::module_builder::current_memo_window() == window {
                if guard.len() >= 65_536 {
                    guard.clear();
                }
                guard.insert((path.to_path_buf(), fd_post, sample_key), (window, hex.clone()));
            }
        }
        if let Some(canon_key) = canon_key_opt {
            if text_arc.len() <= 2 * 1024 * 1024 {
                let memo = SOURCE_TEXT_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));
                if let Ok(mut guard) = memo.lock() {
                    if crate::module_builder::current_memo_window() == window {
                        let total_bytes: usize = guard.values().map(|e| e.text.len()).sum();
                        if guard.len() >= 256 || total_bytes.saturating_add(text_arc.len()) > 16 * 1024 * 1024 {
                            guard.clear();
                        }
                        guard.insert(
                            canon_key,
                            CachedSourceTextEntry {
                                window,
                                stat: fd_post,
                                text: std::sync::Arc::clone(&text_arc),
                                blake3: hex.clone(),
                                header: header.clone(),
                            },
                        );
                    }
                }
            }
        }
    }
    Some((text_arc, hex, header))
}

/// Read UTF-8 source text AND compute/populate `PROJECT_SOURCE_BLAKE3_MEMO` in a single `O_NOFOLLOW`
/// read (backed by `SOURCE_TEXT_MEMO`) so callers that need both source text and BLAKE3 never read
/// the `.lean` file twice.
pub(crate) fn read_source_text_and_blake3_cached(path: &Path) -> Option<(String, String)> {
    read_source_text_blake3_and_header_cached(path).map(|(t, h, _)| (t.to_string(), h))
}

pub(crate) fn resolve_project_lean_source(project_dir: &Path, rel_slash: &str) -> Option<PathBuf> {
    if project_dir.as_os_str().is_empty() || rel_slash.is_empty() {
        return None;
    }
    let rel_file = format!("{}.lean", rel_slash);
    let direct = project_dir.join(&rel_file);
    if direct.is_file() {
        return Some(direct);
    }
    for prefix in ["submission", "src", "lean"] {
        let cand = project_dir.join(prefix).join(&rel_file);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

pub(crate) fn resolve_project_olean_for_rel_path(canon_dir: &Path, rel_path: &str) -> PathBuf {
    let lib_lean_dir = canon_dir
        .join(".lake")
        .join("build")
        .join("lib")
        .join("lean");
    let rel_no_ext = Path::new(rel_path).with_extension("");
    let direct = lib_lean_dir.join(&rel_no_ext).with_extension("olean");
    if direct.is_file() {
        return direct;
    }
    let mut comps = rel_no_ext.components();
    if let Some(first) = comps.next().and_then(|c| c.as_os_str().to_str()) {
        if matches!(first, "submission" | "src" | "lean") {
            let rest: PathBuf = comps.collect();
            if !rest.as_os_str().is_empty() {
                let alt = lib_lean_dir.join(&rest).with_extension("olean");
                if alt.is_file() {
                    return alt;
                }
            }
        }
    }
    direct
}

pub(super) fn read_header_imports_from_file(path: &Path) -> Option<Vec<String>> {
    if let Ok(an) = crate::module_builder::load_source_analysis_cached(path) {
        if an.header.header_error.is_some() {
            return None;
        }
        return Some(an.header.imports.clone());
    }
    let hdr = if let Some((_, _, h)) = read_source_text_blake3_and_header_cached(path) {
        h
    } else {
        let content = fs::read_to_string(path).ok()?;
        crate::module_builder::parse_header_info(&content)
    };
    if hdr.header_error.is_some() {
        return None;
    }
    Some(hdr.imports)
}

/// Compute BLAKE3 content digests of all imported `.olean` modules (and project-local `.lean` sources) for `src`.
/// Searches `project_dir/.lake/build/lib/lean`, `project_dir/.lake/packages/*/.lake/build/lib/lean`,
/// and then `lean_path` (or `LEAN_PATH`).
/// Returns a sorted `Vec<String>` of `"<ModName>:<blake3_hex>"`.
///
/// Also carries [`crate::module_builder::project_lake_inputs_tag`] when the workspace declares
/// Lake file inputs: those bytes are read while `src` elaborates but belong to no imported module,
/// so without the extra entry every cache keyed on this list -- file splits, `prefix_env_hash` and
/// so the theorem-shard and proof-fission keys -- would hit on a result computed against the old
/// input. Every caller feeds the list to the same two consumers (seed a split, or re-derive it to
/// validate a cached one), so one entry here invalidates readers and writers together. Absent for
/// every workspace without inputs, which keeps their keys byte-identical.
pub fn compute_imported_olean_interface_hashes(
    src: &str,
    project_dir: &Path,
    lean_path: Option<&str>,
) -> Vec<String> {
    let lake_inputs_tag = crate::module_builder::project_lake_inputs_tag(project_dir);
    compute_imported_olean_interface_hashes_with_tag(src, project_dir, lean_path, lake_inputs_tag)
}

/// The degrade prefix of a search key whose project env could not be resolved. The hash
/// consumer checks it (`compute_imported_olean_interface_hashes_with_precomputed_env`'s
/// fail-closed belt) and tests pin its shape.
pub(crate) const INVALID_SEARCH_DIRS_PREFIX: &str = "__invalid_project_search_dirs__";

/// The fail-closed search key for a resolve that produced NO usable search dirs: CONSTANT
/// per reason, deliberately. All uniqueness lives in the hash consumer's per-call belt
/// entry (`degraded_call_nonce`), so this key stays stable for the memos — the batch
/// session's env memo hands one degraded key to many calls, and the global closure memo's
/// `(project_dir, search_key, module)` entries stay reusable and stat-validated — a fresh
/// unhittable key family per resolve would fill the 32768-entry memo and let one degraded
/// project flush every healthy project's entries with it (the memo clears whole on
/// overflow). The reason still separates distinct failures for a reader of the key; it
/// carries no uniqueness duty.
fn invalid_search_dirs_key(reason: &str) -> String {
    format!("{INVALID_SEARCH_DIRS_PREFIX}:{reason}")
}

/// True when a store KEY carries the degrade marker anywhere in it — THE one pre-skip
/// predicate over keys. The key is the carrier: hashed derivations re-prepend the marker
/// and concatenating derivations keep it inline, so a substring read is the rule here; a
/// prefix or reason parse would miss a mid-key marker.
pub(crate) fn key_carries_degrade(key: &str) -> bool {
    key.contains(INVALID_SEARCH_DIRS_PREFIX)
}

/// The reason tags `invalid_search_dirs_key` mints, one named const each, used by BOTH
/// the mint sites and the array below — membership is compiler-enforced, so a new
/// degrade arm cannot mint a tag the parse reads as `unknown_degrade_reason`. The first
/// covers every `caller_lean_path_utf8` failure, which since the anchor rule tightened
/// is more than UTF-8: a separator the resolution introduced, a relative entry with no
/// caller cwd to anchor it.
pub(crate) const DEGRADE_REASON_INVALID_CALLER_LEAN_PATH: &str = "invalid_caller_lean_path";
pub(crate) const DEGRADE_REASON_INVALID_PROJECT_LIB_DIRS: &str = "invalid_project_lib_dirs";
pub(crate) const DEGRADE_REASON_INVALID_CALLER_LEAN_PATH_ENTRY: &str =
    "invalid_caller_lean_path_entry";

/// Every reason tag `invalid_search_dirs_key` mints — the reason parse below names exactly
/// these, so a marked form whose second segment is a HASH (a derivation's re-prepended
/// marker over a hex output) can never read as a "reason": a user-facing warning built
/// from the parse names a cause, never a digest. A new degrade arm adds its named const
/// here; the round-trip test reads the array, and the shared consts keep the mint sites
/// on it.
pub(crate) const KNOWN_DEGRADE_REASONS: [&str; 3] = [
    DEGRADE_REASON_INVALID_CALLER_LEAN_PATH,
    DEGRADE_REASON_INVALID_PROJECT_LIB_DIRS,
    DEGRADE_REASON_INVALID_CALLER_LEAN_PATH_ENTRY,
];

/// The reason the parse names when a MARKED string's reason segment is none of the
/// known tags: an older writer's tag, a test fixture's invented one, or a digest segment
/// a future derivation carried where the reason sits. It exists so the allowlist chooses
/// only the reason TEXT — detection is the marker alone — and an unknown reason can
/// never read as healthy.
pub(crate) const UNKNOWN_DEGRADE_REASON: &str = "unknown_degrade_reason";

/// The degrade reason when `s` is a degraded search key OR a belt entry minted under one,
/// else None: the supported way for a hash consumer's CALLER to tell "this resolve ran
/// with no usable search dirs" apart from a healthy computation. The per-call belt entry
/// makes degraded recomputations differ ON PURPOSE (no cross-resolve reuse), so a
/// comparison site that cannot see this reports a source divergence that is really the
/// degrade — the error must name the cause instead. DETECTION IS STRUCTURAL: the prefix
/// alone makes Some, whatever follows, so an unmarked healthy string is the only None —
/// a detector routed through this cannot fail open on a reason it does not know. The
/// allowlist chooses only WHICH 'static reason is named: a known tag reads as itself and
/// anything else reads as the explicit unknown. `key_carries_degrade` stays the predicate
/// for KEYS, whose derived forms can carry the marker over a digest segment mid-string.
pub(crate) fn degraded_search_reason(s: &str) -> Option<&'static str> {
    let rest = s.strip_prefix(INVALID_SEARCH_DIRS_PREFIX)?;
    let candidate = rest
        .strip_prefix(':')
        // A bare degraded KEY is all reason; a belt entry carries `:nonce` after it.
        .map(|r| r.split_once(':').map_or(r, |(reason, _)| reason));
    Some(
        candidate
            .and_then(|c| KNOWN_DEGRADE_REASONS.iter().find(|k| **k == c).copied())
            .unwrap_or(UNKNOWN_DEGRADE_REASON),
    )
}

/// The first reason a degraded hash LIST carries, `'static` for a derivation that
/// re-prepends the marker onto its hashed output: the reason segment rides the derived
/// key so its reader still names a cause (never the destroyed inputs' digest). Its
/// `is_some()` is exactly "the list carries a marked entry" — the reason parse never
/// returns None for a marked string — so a split that records `deps_degraded` from it
/// cannot read an unknown-reason degrade as healthy.
pub(crate) fn hashes_degrade_reason<S: AsRef<str>>(hashes: &[S]) -> Option<&'static str> {
    hashes
        .iter()
        .find_map(|h| degraded_search_reason(h.as_ref()))
}

/// True when a hash LIST carries a degraded-computation member — STRUCTURAL, the belt
/// marker alone, whatever reason text follows it. Persist sites use it as their skip
/// test: a degraded list's belt entry is unique to its one call, so a row keyed or
/// stamped with the list can never be matched by any later computation — it only crowds
/// the store. The fail-closed check that produced the list still runs; only the persist
/// is skipped.
pub(crate) fn hashes_carry_degraded_entry<S: AsRef<str>>(hashes: &[S]) -> bool {
    hashes
        .iter()
        .any(|h| h.as_ref().starts_with(INVALID_SEARCH_DIRS_PREFIX))
}

/// The reason, parsed from the marker WHEREVER it sits in a derived key — the read that
/// pairs with [`key_carries_degrade`], which is a `contains` test because composed key
/// forms embed a degraded component mid-string. A prefix-anchored reason parse beside a
/// contains key test reads "degraded, reason unknown-silent" (true + None) on exactly
/// those keys, which defeats the reporting the pair exists for; this wrapper finds the
/// marker first and hands the tail to the prefix parse.
pub(crate) fn degraded_search_reason_anywhere(s: &str) -> Option<&'static str> {
    s.find(INVALID_SEARCH_DIRS_PREFIX)
        .and_then(|i| degraded_search_reason(&s[i..]))
}

/// The ONE persist-skip predicate for a split row: a degraded member in its dep list OR
/// the split's own `deps_degraded` flag. The two signals travel together but are set at
/// different stages (the belt entry at key minting, the flag at split fill, and a
/// precomputed split can ride beside a freshly derived dep list), so a writer reading
/// only one of them can disagree with a writer reading the other on the same row —
/// every shm-split writer and the pr-verify HEAD-tree gate route through this instead.
pub(crate) fn split_row_degraded<S: AsRef<str>>(dep_hashes: &[S], deps_degraded: bool) -> bool {
    deps_degraded || hashes_carry_degraded_entry(dep_hashes)
}

/// The belt's per-call nonce: a process component that does NOT repeat across runs
/// (start-time nanos plus the pid — a pid alone recycles, and a zero-based counter alone
/// repeats byte for byte in every run, so a hash list PERSISTED by one run's degraded
/// computation could be re-derived identically by the next run's and serve import-blind
/// across them) and a per-call counter (the memos hand one degraded key to many calls
/// within a run). The PID reads PER CALL, never cached: a forked child inherits a cached
/// OnceLock value and the counter, so sibling children could mint identical entries,
/// while the live `process::id()` differs per child and the read is cheap. Collision
/// needs the same nanosecond, pid, counter and key at once.
fn degraded_call_nonce() -> String {
    static START_NANOS: std::sync::OnceLock<u128> = std::sync::OnceLock::new();
    static CALL_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let nanos = START_NANOS.get_or_init(|| {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    });
    format!(
        "{:x}-{nanos:x}:call{}",
        std::process::id(),
        CALL_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    )
}

pub(super) fn resolve_olean_search_dirs_and_tc(
    project_dir: &Path,
    lean_path: Option<&str>,
) -> (Vec<PathBuf>, String, Option<(PathBuf, String)>) {
    let resolved_tc: Option<(PathBuf, String)> = if !project_dir.as_os_str().is_empty() {
        let tc = detect_toolchain(project_dir);
        crate::module_builder::resolve_toolchain_compiler_with_trust(project_dir, &tc, true)
            .ok()
            .map(|(_, gh, tc_lib_lean, _)| (tc_lib_lean, gh))
    } else {
        None
    };
    let resolved_tc_lib: Option<PathBuf> = resolved_tc.as_ref().map(|(tc_lib, _)| tc_lib.clone());

    // Each dir rides with its checked LEAN_PATH string: the project collector already paid
    // that walk (its doc promises neither consumer re-walks), and a caller entry pays it
    // ONCE, at push, only after `accepts` admits it — a tail pass re-running the
    // conversion over every accepted dir just to build the key would double the walks per
    // hash computation.
    let mut search_dirs: Vec<(PathBuf, String)> = Vec::new();
    // The accept test is ONE predicate both pushers share, and it runs BEFORE any fallible
    // conversion: an entry the filter drops (not a dir on disk, the toolchain's own lib, or
    // a duplicate) must neither pay the canonicalizing conversion nor be able to FAIL it —
    // with conversion first, a caller entry that would have been dropped anyway degraded
    // the whole computation to its fail-closed key whenever its conversion failed.
    let accepts = |search_dirs: &[(PathBuf, String)], pb: &Path| -> bool {
        if !pb.is_dir() || crate::zygote::is_toolchain_dir_match(pb, resolved_tc_lib.as_deref()) {
            return false;
        }
        let canon_pb = crate::module_builder::canonicalize_dir_cached(pb);
        !search_dirs.iter().any(|(existing, _)| {
            existing == pb
                || match (
                    &canon_pb,
                    crate::module_builder::canonicalize_dir_cached(existing),
                ) {
                    (Some(a), Some(b)) => a == &b,
                    _ => false,
                }
        })
    };
    let push_search_dir = |search_dirs: &mut Vec<(PathBuf, String)>, pb: PathBuf, s: String| {
        if accepts(search_dirs, &pb) {
            search_dirs.push((pb, s));
        }
    };
    let push_lean_path = |search_dirs: &mut Vec<(PathBuf, String)>, lp: &str| -> Result<()> {
        for p in crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(lp)) {
            // The accept test really does run FIRST: the entry is anchored by a PLAIN
            // caller-cwd join with no validation, `accepts` filters the joined path, and
            // only an ACCEPTED entry pays the canonicalizing conversion — whose failure
            // is then fail-closed, since an accepted entry is a live dir that would have
            // served.
            // A dropped entry can no longer degrade the computation by failing a
            // conversion it never needed, whatever its spelling (absolute, relative, or
            // a duplicate of a bad dir).
            let joined = if p.is_absolute() {
                p
            } else {
                // The ONE anchor base (`caller_env` rule), read lazily and only for a
                // relative entry: the scoped caller's cwd under a daemon serve, the
                // process cwd in an ordinary process, and NONE in an unscoped daemon —
                // unanchorable, so fail closed, like any accepted entry whose walk
                // cannot complete. `std::env::current_dir()` here would quietly record
                // `<daemon cwd>/rel` while Lean searches `<caller cwd>/rel`, and a
                // later hit on this key would survive changes in the dir Lean read.
                // BOTH no-base shapes carry the naming context: Ok(None) from an
                // unscoped daemon, and Err from a deleted or unreadable process cwd —
                // a bare `?` on the anchor read would let the second out unnamed.
                crate::module_builder::default_lean_path_anchor_cwd()
                    .and_then(|b| b.context("an unscoped daemon carries no caller cwd"))
                    .context("caller LEAN_PATH has a relative entry and no caller cwd can anchor it")?
                    .join(p)
            };
            // The SHARED anchor pair: the serving anchor normalizes `.`/`..` the same
            // way AND joins relative entries against the same caller-cwd base, so the
            // dir this hash set records cannot drift — in spelling or in base — from
            // the dir Lean really searches for the same entry. The serving anchor
            // ACCEPTS dead-resolution entries exactly like this side (`dead` only says
            // the walk pushed the remaining components raw), so the flag is discarded
            // here on purpose. Its ONE serving-side use — appending `.` to a
            // trailing-slash entry whose resolved form is not a directory — needs no
            // mirror: `accepts` rejects any non-dir up front, so such an entry never
            // joins this set in either spelling, and mirroring it would have to run a
            // fallible conversion BEFORE `accepts`, the exact degrade-by-droppable-
            // entry shape the accept-first contract above exists to prevent (pinned by
            // dropped_caller_entry_never_degrades_the_search_key).
            let (pb, _dead) = crate::module_builder::normalize_lean_path_components(&joined);
            if !accepts(search_dirs, &pb) {
                continue;
            }
            let s = crate::module_builder::path_to_utf8_lean_path_entry(&pb)
                .with_context(|| format!("caller LEAN_PATH entry `{}`", pb.display()))?;
            // FAIL CLOSED on anything the resolution introduced that the lake-entry
            // rule rejects, exactly as the serving anchor does (`anchor_lean_path_str`):
            // the search key below joins on `:`, so a `:`-carrying resolved form would
            // alias two different dir lists onto one healthy-looking key.
            if let Some(err) = crate::module_builder::lake_env_entry_error(&s, "LEAN_PATH") {
                anyhow::bail!(
                    "caller LEAN_PATH entry `{}`: {}",
                    pb.display(),
                    err.describe(&s, "LEAN_PATH")
                );
            }
            search_dirs.push((pb, s));
        }
        Ok(())
    };
    // A degraded key costs every split, shard and closure cache hit for the project (the
    // per-call belt entry makes each degraded list unique), so the CAUSE prints once per
    // (project dir, cause): without it the only visible signal is a reason tag at the one
    // comparison site that reports it, with nothing naming the path at fault.
    let warn_degrade = |reason: &str, e: &anyhow::Error| {
        static WARNED: crate::module_builder::WarnOnce = crate::module_builder::WarnOnce::new();
        if WARNED.first_time(
            format!("{:?}\u{0}{e:#}", project_dir.as_os_str()),
            "degraded-search-dir-resolve",
        ) {
            eprintln!(
                "[turbo-lean] warning: olean search dirs for `{}` did not resolve ({reason}); split and shard results are uncacheable for this run: {e:#}",
                project_dir.display()
            );
        }
    };
    let caller_lp = match lean_path.filter(|s| !s.is_empty()) {
        Some(s) => Ok(Some(s.to_string())),
        None => crate::module_builder::caller_lean_path_utf8(),
    };
    let lp_owned = match caller_lp {
        Ok(v) => v,
        Err(e) => {
            warn_degrade(DEGRADE_REASON_INVALID_CALLER_LEAN_PATH, &e);
            return (
                Vec::new(),
                invalid_search_dirs_key(DEGRADE_REASON_INVALID_CALLER_LEAN_PATH),
                None,
            );
        }
    };
    // A project whose declared dirs fail the lake-entry rule degrades the same way an
    // invalid caller value does: fail-closed, never a silently shorter dir list.
    let project_dirs = match collect_project_lean_lib_dirs(project_dir) {
        Ok(v) => v,
        Err(e) => {
            warn_degrade(DEGRADE_REASON_INVALID_PROJECT_LIB_DIRS, &e);
            return (
                Vec::new(),
                invalid_search_dirs_key(DEGRADE_REASON_INVALID_PROJECT_LIB_DIRS),
                None,
            );
        }
    };
    for (dir, s) in project_dirs {
        push_search_dir(&mut search_dirs, dir, s);
    }
    if let Some(ref lp) = lp_owned.filter(|s| !s.is_empty()) {
        if let Err(e) = push_lean_path(&mut search_dirs, lp) {
            warn_degrade(DEGRADE_REASON_INVALID_CALLER_LEAN_PATH_ENTRY, &e);
            return (
                Vec::new(),
                invalid_search_dirs_key(DEGRADE_REASON_INVALID_CALLER_LEAN_PATH_ENTRY),
                None,
            );
        }
    }
    let search_key = search_dirs
        .iter()
        .map(|(_, s)| s.as_str())
        .collect::<Vec<_>>()
        .join(":");
    (
        search_dirs.into_iter().map(|(d, _)| d).collect(),
        search_key,
        resolved_tc,
    )
}

#[derive(Default)]
#[allow(clippy::type_complexity)]
pub(crate) struct OleanInterfaceBatchSession {
    pub(super) stat_memo: HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>,
    pub(super) valid_closures: HashSet<(PathBuf, String, String)>,
    pub(super) project_env_memo:
        HashMap<(PathBuf, Option<String>), (Vec<PathBuf>, String, Option<(PathBuf, String)>)>,
    pub(super) project_lake_tag_memo: HashMap<PathBuf, Option<String>>,
}

impl OleanInterfaceBatchSession {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn compute_hashes(
        &mut self,
        src: &str,
        project_dir: &Path,
        lean_path: Option<&str>,
    ) -> Vec<String> {
        let tag = if let Some(cached) = self.project_lake_tag_memo.get(project_dir) {
            cached.clone()
        } else {
            let t = crate::module_builder::project_lake_inputs_tag(project_dir);
            self.project_lake_tag_memo
                .insert(project_dir.to_path_buf(), t.clone());
            t
        };
        self.compute_hashes_with_tag(src, project_dir, lean_path, tag)
    }

    pub(crate) fn compute_hashes_with_tag(
        &mut self,
        src: &str,
        project_dir: &Path,
        lean_path: Option<&str>,
        lake_inputs_tag: Option<String>,
    ) -> Vec<String> {
        self.stat_memo.clear();
        self.valid_closures.clear();
        let env_key = (project_dir.to_path_buf(), lean_path.map(|s| s.to_string()));
        let (search_dirs, search_key, resolved_tc) = self
            .project_env_memo
            .entry(env_key)
            .or_insert_with(|| resolve_olean_search_dirs_and_tc(project_dir, lean_path))
            .clone();
        compute_imported_olean_interface_hashes_with_precomputed_env(
            src,
            project_dir,
            &search_dirs,
            &search_key,
            &resolved_tc,
            lake_inputs_tag,
            &mut self.stat_memo,
            &mut self.valid_closures,
        )
    }
}

pub(super) fn closure_self_stats_valid(
    entry: &InterfaceClosureMemoEntry,
    window: u64,
    stat_memo: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>,
) -> bool {
    if entry.window != window {
        return false;
    }
    entry.self_stats.iter().all(|(p, expected_st)| {
        let cur = *stat_memo
            .entry(p.clone())
            .or_insert_with(|| crate::module_builder::path_olean_stat_sig(p));
        cur == *expected_st
            && cur.is_none_or(|ref sig| crate::zygote::dev_records_subsecond_timestamps(sig))
    }) && entry
        .pkg_dir_presence
        .iter()
        .all(|(p, expected_dir)| p.is_dir() == *expected_dir)
        && entry
            .sample_check
            .as_ref()
            .is_none_or(|(cand, comp_paths, stats, expected_sample)| {
                crate::module_builder::olean_stat_bundle6_trusted_for_reuse(stats)
                    && compute_olean_bundle_sample_key(cand, comp_paths, stats).as_ref()
                        == Some(expected_sample)
            })
}

#[allow(clippy::too_many_arguments)]
fn compute_module_imported_olean_interface_hashes(
    root_hdr: &crate::module_builder::HeaderInfo,
    project_dir: &Path,
    search_dirs: &[PathBuf],
    resolved_tc: &Option<(PathBuf, String)>,
    lake_inputs_tag: Option<String>,
    stat_memo: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>,
) -> Vec<String> {
    if root_hdr.import_specs.is_empty() {
        return lake_inputs_tag.into_iter().collect();
    }
    if search_dirs.is_empty() && project_dir.as_os_str().is_empty() {
        return lake_inputs_tag.into_iter().collect();
    }
    let stat_of = |p: &Path,
                   sm: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>|
     -> Option<crate::zygote::OleanFileStatSig> {
        if let Some(&st) = sm.get(p) {
            st
        } else {
            let st = crate::module_builder::path_olean_stat_sig(p);
            sm.insert(p.to_path_buf(), st);
            st
        }
    };
    let search_refs: Vec<&Path> = search_dirs.iter().map(PathBuf::as_path).collect();
    let tc_ref = resolved_tc.as_ref().map(|(tc_lib, _)| tc_lib.as_path());
    let tc_gh_ref = resolved_tc.as_ref().map(|(_, gh)| gh.as_str());
    let mut tc_builtin_memo: HashMap<String, bool> = HashMap::new();
    let mut resolve_mod_some_memo: HashMap<String, bool> = HashMap::new();
    let mut is_tc_builtin_cached = |m: &str| -> bool {
        if let Some(&v) = tc_builtin_memo.get(m) {
            return v;
        }
        let v = crate::zygote::is_resolved_toolchain_builtin_with_githash(
            &search_refs,
            m,
            tc_ref,
            tc_gh_ref,
        );
        tc_builtin_memo.insert(m.to_string(), v);
        v
    };
    let mut is_closure_mod_some_cached = |m: &str| -> bool {
        if let Some(&v) = resolve_mod_some_memo.get(m) {
            return v;
        }
        let v = crate::zygote::resolve_closure_module_with_githash(
            &search_refs,
            m,
            tc_ref,
            tc_gh_ref,
        )
        .is_some();
        resolve_mod_some_memo.insert(m.to_string(), v);
        v
    };

    let mut stack: Vec<(String, bool, bool)> = root_hdr
        .import_specs
        .iter()
        .map(|s| (s.module.clone(), s.import_all, s.is_meta))
        .collect();
    let mut vis_state: HashMap<String, (bool, bool)> = HashMap::new();
    let mut entries_by_mod: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();

    while let Some((cur_mod, req_all, req_meta)) = stack.pop() {
        let rel_slash = crate::module_builder::module_name_to_rel_slash(&cur_mod);
        let rel_olean = format!("{}.olean", rel_slash);
        let sub_lean_opt = resolve_project_lean_source(project_dir, &rel_slash);

        let pkg = rel_slash.split('/').next().unwrap_or_default();
        let pkg_olean = format!("{}.olean", pkg);
        let mut owner_root: Option<&Path> = None;
        for dir in search_dirs {
            let pkg_dir = dir.join(pkg);
            let pkg_olean_path = dir.join(&pkg_olean);
            let st_pkg_olean = stat_of(&pkg_olean_path, stat_memo);
            if pkg_dir.is_dir() || st_pkg_olean.is_some() || pkg_olean_path.exists() {
                owner_root = Some(dir.as_path());
                break;
            }
        }
        if is_tc_builtin_cached(&cur_mod)
            && owner_root.is_none_or(|d| crate::zygote::is_toolchain_dir_match(d, tc_ref))
        {
            owner_root = None;
        }
        if owner_root.is_none() && sub_lean_opt.is_none() && is_tc_builtin_cached(&cur_mod) {
            continue;
        }

        let src_info: Option<(String, String, crate::module_builder::HeaderInfo)> =
            sub_lean_opt.as_deref().and_then(|lp| {
                if let Ok(an) = crate::module_builder::load_source_analysis_cached(lp) {
                    let b3 = blake3::Hash::from(an.blake3).to_hex().to_string();
                    let pub_dig = if !an.public_export_digest.is_empty() {
                        an.public_export_digest.clone()
                    } else if let Ok(raw) = fs::read_to_string(lp) {
                        crate::module_builder::compute_module_source_split_digests(
                            &raw,
                            &an.header,
                            &b3,
                        )
                        .0
                    } else {
                        b3.clone()
                    };
                    Some((b3, pub_dig, an.header.clone()))
                } else {
                    let raw = fs::read_to_string(lp).ok()?;
                    let b3 = blake3::hash(raw.as_bytes()).to_hex().to_string();
                    let hdr = crate::module_builder::parse_header_info(&raw);
                    let (pub_dig, _) = crate::module_builder::compute_module_source_split_digests(
                        &raw, &hdr, &b3,
                    );
                    Some((b3, pub_dig, hdr))
                }
            });

        let cand_opt: Option<PathBuf> = owner_root.and_then(|dir| {
            let cand = dir.join(&rel_olean);
            stat_of(&cand, stat_memo).map(|_| cand)
        });
        let olean_bin_info = cand_opt
            .as_deref()
            .and_then(|c| crate::module_builder::read_olean_binary_imports_cached(c).ok());

        let dep_is_mod = match (&olean_bin_info, &src_info) {
            (Some((_, olean_mod)), Some((_, _, hdr))) => {
                *olean_mod && hdr.is_module && hdr.header_error.is_none()
            }
            (Some((_, olean_mod)), None) => *olean_mod,
            (None, Some((_, _, hdr))) => hdr.is_module && hdr.header_error.is_none(),
            (None, None) => false,
        };
        let mut eff_all = !dep_is_mod || req_all;
        let mut eff_meta = req_meta;
        if let Some(&(prev_all, prev_meta)) = vis_state.get(&cur_mod) {
            if (!eff_all || prev_all) && (!eff_meta || prev_meta) {
                continue;
            }
            eff_all |= prev_all;
            eff_meta |= prev_meta;
        }
        vis_state.insert(cur_mod.clone(), (eff_all, eff_meta));

        let mut self_entries = Vec::new();
        if !eff_all {
            let export_od = cand_opt.as_deref().and_then(|c| {
                crate::module_builder::compute_dep_export_olean_digest_with_policy(c, true).ok()
            });
            match (export_od, &src_info) {
                (Some(od), Some((_, pub_sd, hdr))) => {
                    if hdr.header_error.is_some() {
                        self_entries.push(format!("{}:invalid_header", cur_mod));
                    }
                    self_entries.push(format!("{}:exp={}:pubsrc={}", cur_mod, od, pub_sd));
                }
                (Some(od), None) => {
                    self_entries.push(format!("{}:exp={}", cur_mod, od));
                }
                (None, Some((_, pub_sd, hdr))) => {
                    if hdr.header_error.is_some() {
                        self_entries.push(format!("{}:invalid_header", cur_mod));
                    }
                    if !search_dirs.is_empty() {
                        self_entries.push(format!("{}:unbuilt:pubsrc={}", cur_mod, pub_sd));
                    }
                }
                (None, None) if !search_dirs.is_empty() && !is_tc_builtin_cached(&cur_mod) => {
                    self_entries.push(format!("{}:missing", cur_mod));
                }
                _ => {}
            }
            if let Some((ref specs, _)) = olean_bin_info {
                for sub in specs {
                    if sub.module == cur_mod || !is_closure_mod_some_cached(&sub.module) {
                        continue;
                    }
                    let reachable = sub.is_exported;
                    let c_meta = eff_meta || (reachable && sub.is_meta);
                    if reachable || c_meta {
                        stack.push((sub.module.clone(), false, c_meta));
                    }
                }
            }
            if let Some((_, _, ref hdr)) = src_info {
                if hdr.header_error.is_none() {
                    for sub in &hdr.import_specs {
                        if sub.module == cur_mod {
                            continue;
                        }
                        let reachable = sub.is_exported;
                        let c_meta = eff_meta || (reachable && sub.is_meta);
                        if reachable || c_meta {
                            stack.push((sub.module.clone(), false, c_meta));
                        }
                    }
                }
            }
        } else {
            let full_res = cand_opt.as_deref().and_then(|cand| {
                let comp_paths = single_olean_companion_paths(cand);
                let cur_stats = [
                    stat_of(cand, stat_memo),
                    stat_of(&comp_paths[0], stat_memo),
                    stat_of(&comp_paths[1], stat_memo),
                    stat_of(&comp_paths[2], stat_memo),
                    stat_of(&comp_paths[3], stat_memo),
                    stat_of(&comp_paths[4], stat_memo),
                ];
                let companions_valid = comp_paths
                    .iter()
                    .zip(cur_stats[1..].iter().copied())
                    .all(|(cp, cst)| cst.is_some() || !cp.exists());
                companions_valid
                    .then(|| {
                        compute_single_olean_digest_and_imports_with_stats(
                            cand,
                            &comp_paths,
                            cur_stats,
                        )
                    })
                    .flatten()
            });
            match (full_res, &src_info) {
                (Some((od, olean_sub_mods, _)), Some((raw_sd, _, hdr))) => {
                    self_entries.push(format!("{}:{}:src={}", cur_mod, od, raw_sd));
                    if hdr.header_error.is_some() {
                        self_entries.push(format!("{}:invalid_header", cur_mod));
                    }
                    for sub_mod in olean_sub_mods {
                        if is_closure_mod_some_cached(&sub_mod) {
                            stack.push((sub_mod, false, eff_meta));
                        }
                    }
                }
                (Some((od, olean_sub_mods, _)), None) => {
                    self_entries.push(format!("{}:{}", cur_mod, od));
                    for sub_mod in olean_sub_mods {
                        if is_closure_mod_some_cached(&sub_mod) {
                            stack.push((sub_mod, false, eff_meta));
                        }
                    }
                }
                (None, Some((raw_sd, _, hdr))) => {
                    if !search_dirs.is_empty() {
                        self_entries.push(format!("{}:unbuilt:src={}", cur_mod, raw_sd));
                    }
                    if hdr.header_error.is_some() {
                        self_entries.push(format!("{}:invalid_header", cur_mod));
                    }
                }
                (None, None) if !search_dirs.is_empty() && !is_tc_builtin_cached(&cur_mod) => {
                    self_entries.push(format!("{}:missing", cur_mod));
                }
                _ => {}
            }
            if let Some((ref specs, _)) = olean_bin_info {
                for sub in specs {
                    if sub.module != cur_mod && is_closure_mod_some_cached(&sub.module) {
                        stack.push((sub.module.clone(), sub.import_all, eff_meta || sub.is_meta));
                    }
                }
            }
            if let Some((_, _, ref hdr)) = src_info {
                if hdr.header_error.is_none() {
                    for sub in &hdr.import_specs {
                        if sub.module != cur_mod {
                            stack.push((
                                sub.module.clone(),
                                sub.import_all,
                                eff_meta || sub.is_meta,
                            ));
                        }
                    }
                }
            }
        }
        entries_by_mod.insert(cur_mod, self_entries);
    }

    let mut out: Vec<String> = entries_by_mod.into_values().flatten().collect();
    if let Some(tag) = lake_inputs_tag {
        out.push(tag);
    }
    out.sort();
    out.dedup();
    out
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn compute_imported_olean_interface_hashes_with_precomputed_env(
    src: &str,
    project_dir: &Path,
    search_dirs: &[PathBuf],
    search_key: &str,
    resolved_tc: &Option<(PathBuf, String)>,
    lake_inputs_tag: Option<String>,
    stat_memo: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>,
    valid_closures: &mut HashSet<(PathBuf, String, String)>,
) -> Vec<String> {
    // The fail-closed belt for a degraded env (`invalid_search_dirs_key`): when the search
    // key carries the degrade prefix, every returned hash list that CONSULTED (or should
    // have consulted) the search dirs gets a per-call entry no stored list can contain
    // (`degraded_call_nonce` — unique across calls AND across runs), so a result computed
    // with no usable search dirs can neither hit a cached one nor collide with another
    // import-blind computation. The ONE deliberate exception is the import-free return
    // below: a source with no imports consults no search dir, its list is env-independent,
    // and belting it would only destroy split/shard reuse for such files under a degraded
    // env (their dep-hash compares would fail on every read) with no soundness gain.
    let degraded_entry = search_key
        .starts_with(INVALID_SEARCH_DIRS_PREFIX)
        .then(|| format!("{search_key}:{}", degraded_call_nonce()));
    let finish = |mut entries: Vec<String>| -> Vec<String> {
        if let Some(e) = &degraded_entry {
            entries.push(e.clone());
            entries.sort();
        }
        entries
    };
    let root_hdr = crate::module_builder::parse_header_info(src);
    if root_hdr.imports.is_empty() && root_hdr.import_specs.is_empty() {
        // Import-free: no search dir is consulted, so the list is correct whatever the env
        // and deliberately carries NO degraded entry (the belt's doc above). In practice
        // this is the PRELUDE sources: an ordinary module-less source carries Lean's
        // implicit `Init` import (parse_header_info injects it), consults the search dirs
        // for it, and stays belted by design — fail-closed costs it reuse under a degraded
        // env, never soundness. BOTH header fields must read empty: the module arm keys
        // its own work on `import_specs`, so a header with specs but no plain imports
        // would otherwise skip that arm in every env and serve a dependency-blind list.
        // The fields' agreement on emptiness is pinned by
        // `header_imports_and_import_specs_agree_on_emptiness`; this guard reads both so
        // it stays correct even if that pin drifts. The check sits ABOVE the module arm:
        // an import-free (prelude) MODULE consults no search dir either.
        return lake_inputs_tag.into_iter().collect();
    }
    if root_hdr.is_module && root_hdr.header_error.is_none() {
        return finish(compute_module_imported_olean_interface_hashes(
            &root_hdr,
            project_dir,
            search_dirs,
            resolved_tc,
            lake_inputs_tag,
            stat_memo,
        ));
    }
    let mut worklist = root_hdr.imports;

    if search_dirs.is_empty() && project_dir.as_os_str().is_empty() {
        return finish(lake_inputs_tag.into_iter().collect());
    }

    let window = crate::module_builder::current_memo_window();
    let closure_memo =
        MODULE_INTERFACE_CLOSURE_MEMO.get_or_init(|| std::sync::Mutex::new(HashMap::new()));

    let stat_of = |p: &Path,
                   sm: &mut HashMap<PathBuf, Option<crate::zygote::OleanFileStatSig>>|
     -> Option<crate::zygote::OleanFileStatSig> {
        if let Some(&st) = sm.get(p) {
            st
        } else {
            let st = crate::module_builder::path_olean_stat_sig(p);
            sm.insert(p.to_path_buf(), st);
            st
        }
    };

    worklist.sort();
    worklist.dedup();

    let mut visited_mods: HashSet<String> = HashSet::new();
    let mut stack: Vec<String> = worklist;
    let search_refs: Vec<&Path> = search_dirs.iter().map(PathBuf::as_path).collect();
    let tc_ref = resolved_tc.as_ref().map(|(tc_lib, _)| tc_lib.as_path());
    let tc_gh_ref = resolved_tc.as_ref().map(|(_, gh)| gh.as_str());
    let mut tc_builtin_memo: HashMap<String, bool> = HashMap::new();
    let mut resolve_mod_some_memo: HashMap<String, bool> = HashMap::new();
    let mut is_tc_builtin_cached = |m: &str| -> bool {
        if let Some(&v) = tc_builtin_memo.get(m) {
            return v;
        }
        let v = crate::zygote::is_resolved_toolchain_builtin_with_githash(
            &search_refs,
            m,
            tc_ref,
            tc_gh_ref,
        );
        tc_builtin_memo.insert(m.to_string(), v);
        v
    };
    let mut is_closure_mod_some_cached = |m: &str| -> bool {
        if let Some(&v) = resolve_mod_some_memo.get(m) {
            return v;
        }
        let v = crate::zygote::resolve_closure_module_with_githash(
            &search_refs,
            m,
            tc_ref,
            tc_gh_ref,
        )
        .is_some();
        resolve_mod_some_memo.insert(m.to_string(), v);
        v
    };
    let mut out: Vec<String> = Vec::new();
    let mut uncached_oleans: Vec<(
        String,
        PathBuf,
        [PathBuf; 5],
        [Option<crate::zygote::OleanFileStatSig>; 6],
        Option<PathBuf>,
        Option<String>,
        Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)>,
        Vec<(PathBuf, bool)>,
    )> = Vec::new();

    loop {
        while let Some(cur_mod) = stack.pop() {
            if !visited_mods.insert(cur_mod.clone()) {
                continue;
            }
            let cur_key = (
                project_dir.to_path_buf(),
                search_key.to_string(),
                cur_mod.clone(),
            );
            let cached_node = if let Ok(g) = closure_memo.lock() {
                if let Some(entry) = g.get(&cur_key) {
                    if entry.window == window
                        && (valid_closures.contains(&cur_key)
                            || closure_self_stats_valid(entry, window, stat_memo))
                    {
                        valid_closures.insert(cur_key.clone());
                        Some((entry.self_entries.clone(), entry.children.clone()))
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((self_entries, children)) = cached_node {
                out.extend(self_entries.iter().cloned());
                for ch in children.iter() {
                    if !visited_mods.contains(ch) {
                        stack.push(ch.clone());
                    }
                }
                continue;
            }

            let rel_slash = crate::module_builder::module_name_to_rel_slash(&cur_mod);
            let rel_olean = format!("{}.olean", rel_slash);
            let mut self_stats: Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)> =
                Vec::new();
            let sub_lean_opt = resolve_project_lean_source(project_dir, &rel_slash);
            if let Some(ref lp) = sub_lean_opt {
                let st = stat_of(lp, stat_memo);
                self_stats.push((lp.clone(), st));
            }
            let src_digest_opt = sub_lean_opt
                .as_deref()
                .and_then(compute_cached_source_blake3);

            let pkg = rel_slash.split('/').next().unwrap_or_default();
            let pkg_olean = format!("{}.olean", pkg);
            let mut pkg_dir_presence: Vec<(PathBuf, bool)> = Vec::new();
            let mut owner_root: Option<&Path> = None;
            for dir in search_dirs {
                let pkg_dir = dir.join(pkg);
                let has_pkg_dir = pkg_dir.is_dir();
                pkg_dir_presence.push((pkg_dir, has_pkg_dir));
                let pkg_olean_path = dir.join(&pkg_olean);
                let st_pkg_olean = stat_of(&pkg_olean_path, stat_memo);
                self_stats.push((pkg_olean_path.clone(), st_pkg_olean));
                if has_pkg_dir || st_pkg_olean.is_some() || pkg_olean_path.exists() {
                    owner_root = Some(dir.as_path());
                    break;
                }
            }
            if is_tc_builtin_cached(&cur_mod)
                && owner_root.is_none_or(|d| crate::zygote::is_toolchain_dir_match(d, tc_ref))
            {
                owner_root = None;
            }

            let mut matched_olean: Option<(
                PathBuf,
                [PathBuf; 5],
                [Option<crate::zygote::OleanFileStatSig>; 6],
            )> = None;
            if let Some(dir) = owner_root {
                let cand = dir.join(&rel_olean);
                let st0 = stat_of(&cand, stat_memo);
                self_stats.push((cand.clone(), st0));
                if st0.is_some() {
                    let comp_paths = single_olean_companion_paths(&cand);
                    let cur_stats = [
                        st0,
                        stat_of(&comp_paths[0], stat_memo),
                        stat_of(&comp_paths[1], stat_memo),
                        stat_of(&comp_paths[2], stat_memo),
                        stat_of(&comp_paths[3], stat_memo),
                        stat_of(&comp_paths[4], stat_memo),
                    ];
                    let companions_valid = comp_paths
                        .iter()
                        .zip(cur_stats[1..].iter().copied())
                        .all(|(cp, cst)| cst.is_some() || !cp.exists());
                    for (cp, cst) in comp_paths.iter().zip(cur_stats[1..].iter().copied()) {
                        self_stats.push((cp.clone(), cst));
                    }
                    if companions_valid {
                        matched_olean = Some((cand, comp_paths, cur_stats));
                    }
                }
            }

            if let Some((cand, comp_paths, cur_stats)) = matched_olean {
                let sample_opt =
                    crate::module_builder::olean_stat_bundle6_trusted_for_reuse(&cur_stats)
                        .then(|| compute_olean_bundle_sample_key(&cand, &comp_paths, &cur_stats))
                        .flatten();
                let fast_hit = sample_opt.and_then(|sample_key| {
                    let memo = SINGLE_OLEAN_DIGEST_MEMO
                        .get_or_init(|| std::sync::Mutex::new(HashMap::new()));
                    let mut hit = None;
                    if let Ok(g) = memo.lock() {
                        if let Some((w, cached_stats, cached_sample, dig, deps)) = g.get(&cand) {
                            if *w == window
                                && *cached_stats == cur_stats
                                && *cached_sample == sample_key
                            {
                                hit = Some((dig.clone(), deps.clone(), sample_key));
                            }
                        }
                    }
                    hit
                });
                if let Some((od, olean_sub_mods, sample_key)) = fast_hit {
                    let mut self_entries = Vec::new();
                    match src_digest_opt {
                        Some(sd) => self_entries.push(format!("{}:{}:src={}", cur_mod, od, sd)),
                        None => self_entries.push(format!("{}:{}", cur_mod, od)),
                    }
                    let mut children: Vec<String> = olean_sub_mods
                        .into_iter()
                        .filter(|sub_mod| is_closure_mod_some_cached(sub_mod))
                        .collect();
                    if let Some(ref sub_lean) = sub_lean_opt {
                        if let Some(sub_mods) = read_header_imports_from_file(sub_lean) {
                            children.extend(sub_mods);
                        } else {
                            self_entries.push(format!("{}:invalid_header", cur_mod));
                        }
                    }
                    children.sort();
                    children.dedup();
                    out.extend(self_entries.iter().cloned());
                    for ch in &children {
                        if !visited_mods.contains(ch) {
                            stack.push(ch.clone());
                        }
                    }
                    let fast_closure_started_ns = crate::zygote::wall_clock_ns();
                    if self_stats
                        .iter()
                        .filter_map(|(_, st)| st.as_ref())
                        .all(|sig| {
                            crate::module_builder::olean_stat_sig_trusted_at(
                                sig,
                                fast_closure_started_ns,
                            )
                        })
                    {
                        let entry = InterfaceClosureMemoEntry {
                            window,
                            self_stats: std::sync::Arc::new(self_stats),
                            sample_check: Some((cand, comp_paths, cur_stats, sample_key)),
                            pkg_dir_presence: std::sync::Arc::new(pkg_dir_presence),
                            self_entries: std::sync::Arc::new(self_entries),
                            children: std::sync::Arc::new(children),
                        };
                        if let Ok(mut g) = closure_memo.lock() {
                            if crate::module_builder::current_memo_window() == window {
                                if g.len() >= 32768 {
                                    g.clear();
                                    valid_closures.clear();
                                }
                                g.insert(cur_key.clone(), entry);
                                valid_closures.insert(cur_key);
                            }
                        }
                    }
                } else {
                    uncached_oleans.push((
                        cur_mod,
                        cand,
                        comp_paths,
                        cur_stats,
                        sub_lean_opt,
                        src_digest_opt,
                        self_stats,
                        pkg_dir_presence,
                    ));
                }
                continue;
            }

            let mut self_entries = Vec::new();
            match src_digest_opt {
                Some(sd) if !search_dirs.is_empty() => {
                    self_entries.push(format!("{}:unbuilt:src={}", cur_mod, sd));
                }
                None if !search_dirs.is_empty() => {
                    let tc_exempt = is_tc_builtin_cached(&cur_mod);
                    if !tc_exempt {
                        self_entries.push(format!("{}:missing", cur_mod));
                    }
                }
                _ => {}
            }
            let mut children = Vec::new();
            if let Some(ref sub_lean) = sub_lean_opt {
                if let Some(sub_mods) = read_header_imports_from_file(sub_lean) {
                    children.extend(sub_mods);
                } else {
                    self_entries.push(format!("{}:invalid_header", cur_mod));
                }
            }
            children.sort();
            children.dedup();
            out.extend(self_entries.iter().cloned());
            for ch in &children {
                if !visited_mods.contains(ch) {
                    stack.push(ch.clone());
                }
            }
            let src_closure_started_ns = crate::zygote::wall_clock_ns();
            if self_stats
                .iter()
                .filter_map(|(_, st)| st.as_ref())
                .all(|sig| {
                    crate::module_builder::olean_stat_sig_trusted_at(sig, src_closure_started_ns)
                })
            {
                let entry = InterfaceClosureMemoEntry {
                    window,
                    self_stats: std::sync::Arc::new(self_stats),
                    sample_check: None,
                    pkg_dir_presence: std::sync::Arc::new(pkg_dir_presence),
                    self_entries: std::sync::Arc::new(self_entries),
                    children: std::sync::Arc::new(children),
                };
                if let Ok(mut g) = closure_memo.lock() {
                    if crate::module_builder::current_memo_window() == window {
                        if g.len() >= 32768 {
                            g.clear();
                            valid_closures.clear();
                        }
                        g.insert(cur_key.clone(), entry);
                        valid_closures.insert(cur_key);
                    }
                }
            }
        }

        if uncached_oleans.is_empty() {
            break;
        }

        let batch = std::mem::take(&mut uncached_oleans);
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4);
        let computed: Vec<Option<(String, Vec<String>, [u8; 32])>> = if batch.len() >= 2
            && workers > 1
        {
            par_map_indexed(batch.len(), 1, workers, |idx| {
                let (_, ref cand, ref comp_paths, cur_stats, _, _, _, _) = batch[idx];
                compute_single_olean_digest_and_imports_with_stats(cand, comp_paths, cur_stats)
            })
        } else {
            batch
                .iter()
                .map(|(_, cand, comp_paths, cur_stats, _, _, _, _)| {
                    compute_single_olean_digest_and_imports_with_stats(cand, comp_paths, *cur_stats)
                })
                .collect()
        };

        for (
            (
                cur_mod,
                cand,
                comp_paths,
                cur_stats,
                sub_lean_opt,
                src_digest_opt,
                self_stats,
                pkg_dir_presence,
            ),
            res_opt,
        ) in batch.into_iter().zip(computed)
        {
            let mut self_entries = Vec::new();
            let mut children = Vec::new();
            let mut sample_check = None;
            match (res_opt, src_digest_opt) {
                (Some((od, olean_sub_mods, sample_key)), Some(sd)) => {
                    sample_check = Some((cand, comp_paths, cur_stats, sample_key));
                    self_entries.push(format!("{}:{}:src={}", cur_mod, od, sd));
                    children.extend(
                        olean_sub_mods
                            .into_iter()
                            .filter(|sub_mod| is_closure_mod_some_cached(sub_mod)),
                    );
                }
                (Some((od, olean_sub_mods, sample_key)), None) => {
                    sample_check = Some((cand, comp_paths, cur_stats, sample_key));
                    self_entries.push(format!("{}:{}", cur_mod, od));
                    children.extend(
                        olean_sub_mods
                            .into_iter()
                            .filter(|sub_mod| is_closure_mod_some_cached(sub_mod)),
                    );
                }
                (None, Some(sd)) if !search_dirs.is_empty() => {
                    self_entries.push(format!("{}:unbuilt:src={}", cur_mod, sd));
                }
                (None, None) if !search_dirs.is_empty() => {
                    let tc_exempt = is_tc_builtin_cached(&cur_mod);
                    if !tc_exempt {
                        self_entries.push(format!("{}:missing", cur_mod));
                    }
                }
                _ => {}
            }
            if let Some(ref sub_lean) = sub_lean_opt {
                if let Some(sub_mods) = read_header_imports_from_file(sub_lean) {
                    children.extend(sub_mods);
                } else {
                    self_entries.push(format!("{}:invalid_header", cur_mod));
                }
            }
            children.sort();
            children.dedup();
            out.extend(self_entries.iter().cloned());
            for ch in &children {
                if !visited_mods.contains(ch) {
                    stack.push(ch.clone());
                }
            }
            let closure_started_ns = crate::zygote::wall_clock_ns();
            let closure_trusted_to_store =
                self_stats
                    .iter()
                    .filter_map(|(_, st)| st.as_ref())
                    .all(|sig| {
                        crate::module_builder::olean_stat_sig_trusted_at(sig, closure_started_ns)
                    });
            if closure_trusted_to_store {
                let cur_key = (project_dir.to_path_buf(), search_key.to_string(), cur_mod);
                let entry = InterfaceClosureMemoEntry {
                    window,
                    self_stats: std::sync::Arc::new(self_stats),
                    sample_check,
                    pkg_dir_presence: std::sync::Arc::new(pkg_dir_presence),
                    self_entries: std::sync::Arc::new(self_entries),
                    children: std::sync::Arc::new(children),
                };
                if let Ok(mut g) = closure_memo.lock() {
                    if crate::module_builder::current_memo_window() == window {
                        if g.len() >= 32768 {
                            g.clear();
                            valid_closures.clear();
                        }
                        g.insert(cur_key.clone(), entry);
                        valid_closures.insert(cur_key);
                    }
                }
            }
        }
    }

    if let Some(tag) = lake_inputs_tag {
        out.push(tag);
    }
    out.sort();
    out.dedup();
    finish(out)
}

pub(crate) fn compute_imported_olean_interface_hashes_with_tag(
    src: &str,
    project_dir: &Path,
    lean_path: Option<&str>,
    lake_inputs_tag: Option<String>,
) -> Vec<String> {
    let mut session = OleanInterfaceBatchSession::new();
    session.compute_hashes_with_tag(src, project_dir, lean_path, lake_inputs_tag)
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub(crate) struct ShmCachedFileSplit {
    pub src_blake3: String,
    pub split_key: String,
    pub split: splitter::SplitResult,
    #[serde(default)]
    pub prefix_src: String,
    #[serde(default)]
    pub known_modified: bool,
    #[serde(default)]
    pub dep_hashes: Vec<String>,
}

/// Compact ~500-byte `/dev/shm` project stat summary so `build` and `ci-verify` never have to
/// deserialize 800 KB of full `SplitResult` shards when file stats are unchanged.
#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub(crate) struct ShmProjectStatSummary {
    pub file_hashes: BTreeMap<String, String>,
    pub per_file_interfaces: BTreeMap<String, String>,
    pub total_files: usize,
    pub total_shards: usize,
    pub flagged_files: Vec<(String, Vec<String>)>,
}

pub(crate) fn shm_file_splits_dir(store: &TurboStore) -> PathBuf {
    let dir = store.fast_staging_dir().join("file_splits_v11");
    let _ = crate::shm_cache::ensure_private_dir_all(&dir);
    dir
}

pub(crate) fn compute_single_stat_hash(pk: &str, ms: i64, mn: i64, sz: i64) -> String {
    let mut h = blake3::Hasher::new();
    // v9 invalidates declaration scopes computed before lossless dotted-component canonicalization.
    // v10 includes checking-weakening hygiene fields in cached file splits.
    // v11 invalidates splits computed before 3-byte `/--`/`/-!` docstring & raw/interp lexing fixes.
    // v12-v15 include nested `/--` inside outer block comments/literals fix and retroactive attribute_targets.
    h.update(b"single-stat-split:v16\n");
    h.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    h.update(b"\n");
    h.update(pk.as_bytes());
    h.update(b":");
    h.update(&ms.to_le_bytes());
    h.update(&mn.to_le_bytes());
    h.update(&sz.to_le_bytes());
    h.finalize().to_hex().to_string()
}

pub(crate) fn compact_split_for_shm_cache(split: &splitter::SplitResult) -> splitter::SplitResult {
    let mut compact = split.clone();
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
    compact
}

pub(crate) fn compute_stat_slice_hash(stats: &[(String, i64, i64, i64)]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"project-stat-splits:v14\n");
    h.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    h.update(b"\n");
    for (pk, ms, mn, sz) in stats {
        h.update(pk.as_bytes());
        h.update(b":");
        h.update(&ms.to_le_bytes());
        h.update(&mn.to_le_bytes());
        h.update(&sz.to_le_bytes());
        h.update(b"\n");
    }
    h.finalize().to_hex().to_string()
}

/// Fast ~500-byte `/dev/shm` project stat summary lookup for `build` and `ci-verify`.
pub(crate) fn load_project_stat_summary_cached(
    store: &TurboStore,
    project_dir: &Path,
    paths: &[PathBuf],
) -> Result<ShmProjectStatSummary> {
    let tag = if paths.is_empty() { None } else { crate::module_builder::try_project_lake_inputs_tag(project_dir)? };
    load_project_stat_summary_with_inputs_tag(store, project_dir, tag.as_deref(), paths)
}

/// Caller-tagged variant: a dependency resolved under the root must never be re-resolved with its own `lean-toolchain`.
pub(super) fn load_project_stat_summary_with_inputs_tag(store: &TurboStore, project_dir: &Path, lake_inputs_tag: Option<&str>, paths: &[PathBuf]) -> Result<ShmProjectStatSummary> {
    if paths.is_empty() {
        return Ok(ShmProjectStatSummary {
            file_hashes: BTreeMap::new(),
            per_file_interfaces: BTreeMap::new(),
            total_files: 0,
            total_shards: 0,
            flagged_files: Vec::new(),
        });
    }
    let file_stats = stat_lean_files_parallel(paths);
    let valid_stats: Vec<(String, i64, i64, i64)> =
        file_stats.iter().filter_map(|s| s.clone()).collect();

    let cfg_candidates = crate::module_builder::workspace_lake_config_candidates(project_dir)?;

    let summary_path = if paths.len() <= 2048 && valid_stats.len() == paths.len() {
        let mut key_h = blake3::Hasher::new();
        key_h.update(b"project-stat-summary-v6\n");
        key_h.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        key_h.update(b"\n");
        key_h.update(compute_stat_slice_hash(&valid_stats).as_bytes());
        key_h.update(b"\n");
        if let Some(tag) = lake_inputs_tag {
            key_h.update(tag.as_bytes());
            key_h.update(b"\n");
        }
        for cand in &cfg_candidates {
            if let Ok(bytes) = fs::read(cand) {
                key_h.update(cand.to_string_lossy().as_bytes());
                key_h.update(b":");
                key_h.update(blake3::hash(&bytes).as_bytes());
                key_h.update(b"\n");
            }
        }
        if let Ok(bytes) = fs::read(project_dir.join("lake-manifest.json")) {
            key_h.update(b"lake-manifest.json:");
            key_h.update(blake3::hash(&bytes).as_bytes());
            key_h.update(b"\n");
        }
        let stat_hash = key_h.finalize().to_hex().to_string();
        let p = store.fast_staging_dir().join(format!(
            "project_stat_summary_v10_{}.json",
            &stat_hash[..24]
        ));
        if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&p) {
            if let Ok(summary) = serde_json::from_slice::<ShmProjectStatSummary>(&bytes) {
                if summary.total_files == paths.len() {
                    return Ok(summary);
                }
            }
        }
        Some(p)
    } else {
        None
    };

    let (parsed_files, _) = load_and_split_files_with_hashes_cached(store, paths)?;
    let mut file_hashes = BTreeMap::new();
    let mut per_file_interfaces = BTreeMap::new();
    let mut total_shards = 0usize;
    let mut flagged_files = Vec::new();

    for (lf, src_hash_hex, src, split) in &parsed_files {
        total_shards += split.shards.len();
        let rel = lf.strip_prefix(project_dir).unwrap_or(lf);
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        let src_hash = if !src_hash_hex.is_empty() {
            src_hash_hex.clone()
        } else {
            blake3::hash(src.as_bytes()).to_hex().to_string()
        };
        file_hashes.insert(rel_str.clone(), src_hash);
        per_file_interfaces.insert(rel_str.clone(), split.interface_hash.clone());
        // Raw items: this summary is cached, so the axiom policy is applied where it is used.
        if !split.hygiene.flagged_items.is_empty() {
            flagged_files.push((rel_str, split.hygiene.flagged_items.clone()));
        }
    }

    let summary = ShmProjectStatSummary {
        file_hashes,
        per_file_interfaces,
        total_files: parsed_files.len(),
        total_shards,
        flagged_files,
    };

    if let Some(p) = summary_path {
        if let Ok(bytes) = serde_json::to_vec(&summary) {
            let _ = crate::shm_cache::atomic_write_shm(&p, &bytes);
        }
    }

    Ok(summary)
}

/// Folds the workspace's `input_file` / `input_dir` digests into a whole-project action key
/// (`build`, `ci-verify`): those files are read during elaboration, so a changed input must never
/// reuse a cached whole-project verdict. Unlike the per-module key this ignores `needs`, because a
/// project-wide action covers every library.
///
/// Dependency packages are included. A dependency's `input_dir` is read while its own modules
/// elaborate, and a project-wide `build` / `ci-verify` builds those modules too, so a key that
/// only named the root package's inputs would hand back a green verdict after an edit under
/// `.lake/packages/<dep>/`.
///
/// Projects whose Lake config declares no file inputs are not touched at all (their keys stay
/// byte-identical); a config that does declare them but cannot be resolved statically fails
/// closed rather than yielding a key that silently drops the inputs.
pub(crate) fn update_with_lake_input_digests(
    hasher: &mut blake3::Hasher,
    project_dir: &Path,
) -> Result<()> {
    if !crate::module_builder::workspace_may_declare_lake_inputs(project_dir) {
        return Ok(());
    }
    let cfg = crate::module_builder::resolve_project_config(project_dir).with_context(|| {
        format!(
            "Lake config of {} declares file inputs but does not resolve statically: fail-closed static Lake config gate",
            project_dir.display()
        )
    })?;
    let digest = crate::module_builder::workspace_lake_inputs_digest(&cfg)?;
    hasher.update(b"lake-inputs-v2\n");
    hasher.update(digest.as_bytes());
    Ok(())
}

/// Fast-path project interface key computation using the `/dev/shm` project stat summary
/// so `build` and `ci-verify` cache hits never need to deserialize full `SplitResult` shard arrays.
pub(crate) fn compute_project_interface_key_fast_summary(
    store: &TurboStore,
    project_dir: &Path,
    toolchain: &str,
    targets: &[String],
    trust_domain: &str,
) -> Result<(String, String, BTreeMap<String, String>)> {
    if !trust_domain.starts_with("untrusted") {
        crate::module_builder::ensure_caller_lean_path_utf8()?;
    }
    let mut hasher = blake3::Hasher::new();
    // v3: `module_full` outputs must come from kernel-replayed (non-toolchain) modules; v2
    // outputs predate the replay. The provenance versions retire outputs across later bumps.
    // v7: bind canonical workspace Lake config digest, global C-emission flags, custom CC env,
    // and full native/package `.lake/build` outputs.
    hasher.update(b"turbo-lean-build-v8\n");
    hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    hasher.update(b"\n");

    hasher.update(&crate::zygote::ZYGOTE_SCANNER_VERSION.to_le_bytes());
    hasher.update(&crate::zygote::ZYGOTE_REPLAY_VERSION.to_le_bytes());
    hasher.update(toolchain.as_bytes());
    hasher.update(b"\n");
    hasher.update(trust_domain.as_bytes());
    hasher.update(b"\n");
    hasher.update(if crate::module_builder::global_emit_c_enabled() {
        b"emit_c:1\n"
    } else {
        b"emit_c:0\n"
    });
    let cc_tag = crate::module_builder::custom_cc_env_digest_tag();
    if !cc_tag.is_empty() {
        hasher.update(b"cc:");
        hasher.update(cc_tag.as_bytes());
        hasher.update(b"\n");
    }
    let effective_targets: Vec<String>;
    let mut resolved_cfg = None;
    let targets_for_hash: &[String] = if has_lake_config(project_dir) {
        let cfg = crate::module_builder::resolve_project_config_with_trust(
            project_dir,
            trust_domain.starts_with("untrusted"),
        )
        .with_context(|| {
            format!(
                "Static Lake config validation failed for {}",
                project_dir.display()
            )
        })?;
        hasher.update(b"ws_cfg:");
        hasher.update(cfg.canonical_config_digest.as_bytes());
        hasher.update(b"\n");
        let inputs_digest = crate::module_builder::workspace_lake_inputs_digest(&cfg)?;
        if !inputs_digest.is_empty() {
            hasher.update(b"ws_inputs:");
            hasher.update(inputs_digest.as_bytes());
        }
        effective_targets = crate::module_builder::normalize_build_targets(&cfg, targets);
        let is_untrusted = trust_domain.starts_with("untrusted");
        let (exe_targets, prep_targets) = if is_untrusted {
            (Vec::new(), effective_targets.clone())
        } else {
            crate::module_builder::resolve_requested_exe_link_targets(&cfg, &effective_targets)
        };
        let _ = crate::module_builder::build_module_dag_with_trust(&cfg, &prep_targets, is_untrusted)?;
        if !is_untrusted {
            if !exe_targets.is_empty() {
                hasher.update(b"exe_link:v1\n");
                for exe_t in &exe_targets {
                    hasher.update(exe_t.lake_spec.as_bytes());
                    hasher.update(b"->");
                    let rel_bin = exe_t
                        .binary_path
                        .strip_prefix(project_dir)
                        .unwrap_or(&exe_t.binary_path);
                    hasher.update(rel_bin.to_string_lossy().as_bytes());
                    hasher.update(b"\n");
                }
            }
        }
        resolved_cfg = Some(cfg);
        &effective_targets
    } else {
        targets
    };

    for t in targets_for_hash {
        hasher.update(t.as_bytes());
        hasher.update(b",");
    }
    hasher.update(b"\n");

    for cfg_name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
        if let Ok(bytes) = fs::read(project_dir.join(cfg_name)) {
            let cfg_hash = blake3::hash(&bytes);
            hasher.update(cfg_name.as_bytes());
            hasher.update(b":");
            hasher.update(cfg_hash.as_bytes());
            hasher.update(b"\n");
        }
    }
    for cand in crate::module_builder::workspace_lake_config_candidates(project_dir)? {
        if let Ok(bytes) = fs::read(&cand) {
            let rel = cand.strip_prefix(project_dir).unwrap_or(&cand);
            hasher.update(b"cand:");
            hasher.update(rel.to_string_lossy().as_bytes());
            hasher.update(b":");
            hasher.update(blake3::hash(&bytes).as_bytes());
            hasher.update(b"\n");
        }
    }
    hasher.update(std::env::consts::OS.as_bytes());
    hasher.update(b"-");
    hasher.update(std::env::consts::ARCH.as_bytes());
    hasher.update(b"\n");
    let allowed = splitter::allowed_axioms();
    if allowed.len() > splitter::STANDARD_AXIOMS.len() {
        hasher.update(b":axioms:");
        hasher.update(allowed.join(",").as_bytes());
        hasher.update(b"\n");
    }
    for (tag, env_key) in [
        ("csimp", "TURBO_LEAN_ALLOWED_CSIMP"),
        ("unsafe", "TURBO_LEAN_ALLOWED_UNSAFE"),
        ("implemented_by", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
        ("ffi", "TURBO_LEAN_ALLOWED_FFI"),
        ("ffi_cache_sources", crate::splitter::FFI_CACHE_SOURCES_ENV),
        ("host_effects", crate::splitter::TRUSTED_HOST_EFFECTS_ENV),
        ("trust_pure_elab", crate::splitter::TRUSTED_PURE_ELAB_ENV),
        ("test_modules", splitter::HYGIENE_TEST_MODULES_ENV),
        (
            "negative_control_modules",
            splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
        ),
    ] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() {
                hasher.update(format!(":{tag}:{trimmed}\n").as_bytes());
            }
        }
    }
    hasher.update(format!(":host_effects_audits:{}\n", crate::splitter::audited_pinned_modules_policy()).as_bytes());
    let active_excludes = crate::splitter::active_exclude_patterns();
    if !active_excludes.is_empty() {
        hasher.update(format!(":exclude:{}\n", active_excludes.join(",")).as_bytes());
    }
    update_with_lake_input_digests(&mut hasher, project_dir)?;

    let lean_files = collect_project_lean_files(project_dir, true, None);
    let summary = load_project_stat_summary_cached(store, project_dir, &lean_files)?;
    let mut interface_hasher = blake3::Hasher::new();
    interface_hasher.update(toolchain.as_bytes());

    for lf in &lean_files {
        let rel = lf.strip_prefix(project_dir).unwrap_or(lf);
        let rel_str = rel.to_string_lossy().replace('\\', "/");
        if let Some(src_hash_hex) = summary.file_hashes.get(&rel_str) {
            hasher.update(rel_str.as_bytes());
            hasher.update(b":");
            if let Ok(raw) = blake3::Hash::from_hex(src_hash_hex.as_bytes()) {
                hasher.update(raw.as_bytes());
            } else {
                hasher.update(src_hash_hex.as_bytes());
            }
            hasher.update(b"\n");
        }
        if let Some(ih) = summary.per_file_interfaces.get(&rel_str) {
            interface_hasher.update(rel_str.as_bytes());
            interface_hasher.update(b":");
            interface_hasher.update(ih.as_bytes());
            interface_hasher.update(b"\n");
        }
    }

    if let Some(cfg) = resolved_cfg {
        hash_workspace_dep_packages(store, project_dir, &cfg, &mut hasher, &mut interface_hasher)?;
    }

    Ok((hasher.finalize().to_hex().to_string(), interface_hasher.finalize().to_hex().to_string(), summary.file_hashes))
}

fn hash_workspace_dep_packages(
    store: &TurboStore,
    project_dir: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    hasher: &mut blake3::Hasher,
    interface_hasher: &mut blake3::Hasher,
) -> Result<()> {
    let canon_proj = project_dir.canonicalize().unwrap_or_else(|_| project_dir.to_path_buf());
    for dp in &cfg.dep_pkgs {
        let hdr = format!("dep_pkg:v2:{}:{}:{}\n", dp.name, dp.base_name, dp.config_digest);
        hasher.update(hdr.as_bytes());
        interface_hasher.update(hdr.as_bytes());
        let mut roots = vec![dp.pkg_src_dir()];
        for d in dp.libs.iter().map(|l| dp.lib_src_dir(l)).chain(dp.exes.iter().map(|e| dp.exe_src_dir(e))) {
            if !roots.contains(&d) { roots.push(d); }
        }
        let canon_dp = dp.pkg_root.canonicalize().unwrap_or_else(|_| dp.pkg_root.clone());
        let (dp_build, dp_pkgs) = (dp.build_root(), dp.pkg_root.join(&dp.packages_dir));
        let (dp_build_c, dp_pkgs_c) = (dp_build.canonicalize().ok(), dp_pkgs.canonicalize().ok());
        let mut discovered: BTreeMap<String, PathBuf> = BTreeMap::new();
        for (r_idx, walk_root) in roots.iter().enumerate() {
            match fs::symlink_metadata(walk_root) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(e.into()),
                Ok(_) => { fs::canonicalize(walk_root).with_context(|| format!("Unresolvable source root `{}` in dependency `{}`", walk_root.display(), dp.name))?; }
            }
            for entry_res in WalkDir::new(walk_root).follow_links(true).into_iter().filter_entry(|e| {
                if e.depth() == 0 { return true; }
                let name = e.file_name().to_string_lossy();
                if matches!(name.as_ref(), ".git" | ".lake" | ".elan" | ".cargo" | ".benchmark-tools" | "target" | "node_modules") {
                    return false;
                }
                let p = e.path();
                p != dp_build && p != dp_pkgs && !p.canonicalize().ok().is_some_and(|cp| dp_build_c.as_ref() == Some(&cp) || dp_pkgs_c.as_ref() == Some(&cp))
            }) {
                let entry = entry_res.map_err(|err| anyhow::anyhow!("Dependency `{}` scan failed at `{}`: {err}", dp.name, walk_root.display()))?;
                if !entry.file_type().is_file() { continue; }
                let p = entry.path();
                let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
                if p.extension().and_then(|s| s.to_str()) != Some("lean") || fname.starts_with(".turbo_statement_dump_") {
                    continue;
                }
                let canon_p = fs::canonicalize(p)?;
                let rel_str = p.strip_prefix(&dp.pkg_root).or_else(|_| p.strip_prefix(&canon_dp))
                    .map(|r| r.to_string_lossy().replace('\\', "/"))
                    .unwrap_or_else(|_| format!("root{r_idx}/{}", p.strip_prefix(walk_root).unwrap_or(p).to_string_lossy().replace('\\', "/")));
                discovered.insert(rel_str, canon_p);
            }
        }
        let cnt = format!("dep_count:{}:{}\n", dp.name, discovered.len());
        hasher.update(cnt.as_bytes());
        interface_hasher.update(cnt.as_bytes());
        if discovered.is_empty() { continue; }
        let mut unique_canons: Vec<PathBuf> = discovered.values().cloned().collect();
        unique_canons.sort();
        unique_canons.dedup();
        let dep_summary = load_project_stat_summary_with_inputs_tag(store, &canon_dp, Some(&dp.config_digest), &unique_canons)?;
        for (rel_str, canon_p) in &discovered {
            let sum_key = canon_p.strip_prefix(&canon_dp).unwrap_or(canon_p).to_string_lossy().replace('\\', "/");
            let canon_target = canon_p.strip_prefix(&canon_proj).unwrap_or(canon_p).to_string_lossy().replace('\\', "/");
            let src_hex = match dep_summary.file_hashes.get(&sum_key) {
                Some(h) => h.clone(),
                None => blake3::hash(&fs::read(canon_p)?).to_hex().to_string(),
            };
            let iface_hex = dep_summary.per_file_interfaces.get(&sum_key).map(String::as_str).unwrap_or(&src_hex);
            let rec = format!("dep:{}:{}:{rel_str}->{canon_target}:", dp.name, dp.config_digest);
            hasher.update(format!("{rec}{src_hex}:{iface_hex}\n").as_bytes());
            interface_hasher.update(format!("{rec}{iface_hex}\n").as_bytes());
        }
    }
    Ok(())
}

/// Zero-read stat-backed file split loader returning `(path, src_blake3_hex, optional_src, SplitResult)`.
#[allow(clippy::type_complexity)]
pub(crate) fn load_and_split_files_with_hashes_cached(
    store: &TurboStore,
    paths: &[PathBuf],
) -> Result<(Vec<(PathBuf, String, String, splitter::SplitResult)>, usize)> {
    if paths.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let file_stats = stat_lean_files_parallel(paths);
    let valid_stats: Vec<(String, i64, i64, i64)> =
        file_stats.iter().filter_map(|s| s.clone()).collect();

    let mut batch_session = OleanInterfaceBatchSession::new();
    let shm_stat_path = if paths.len() <= 2048 && valid_stats.len() == paths.len() {
        let stat_hash = compute_stat_slice_hash(&valid_stats);
        let p = store
            .fast_staging_dir()
            .join(format!("project_stat_splits_v11_{}.json", &stat_hash[..24]));
        if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&p) {
            if let Ok(cached_entries) = serde_json::from_slice::<Vec<ShmCachedFileSplit>>(&bytes) {
                if cached_entries.len() == paths.len()
                    && cached_entries.iter().zip(paths.iter()).all(|(c, path)| {
                        let proj_dir = infer_project_dir_from_lean_file(path);
                        batch_session.compute_hashes(&c.split.imports_header, &proj_dir, None)
                            == c.dep_hashes
                    })
                {
                    let out: Vec<(PathBuf, String, String, splitter::SplitResult)> = paths
                        .iter()
                        .cloned()
                        .zip(cached_entries)
                        .map(|(path, c)| (path, c.src_blake3, c.prefix_src, c.split))
                        .collect();
                    return Ok((out, paths.len()));
                }
            }
        }
        Some(p)
    } else {
        None
    };

    let splits_dir = shm_file_splits_dir(store);
    let mut hits = 0usize;
    let mut results: Vec<Option<(PathBuf, String, String, splitter::SplitResult, Vec<String>)>> =
        vec![None; paths.len()];
    let mut miss_indices = Vec::new();

    for (idx, p) in paths.iter().enumerate() {
        if let Some((ref pk, ms, mn, sz)) = file_stats[idx] {
            let st_hash = compute_single_stat_hash(pk, ms, mn, sz);
            let st_path = splits_dir.join(format!("st_{}.json", &st_hash[..24]));
            if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&st_path) {
                if let Ok(c) = serde_json::from_slice::<ShmCachedFileSplit>(&bytes) {
                    if !c.src_blake3.is_empty() {
                        let proj_dir = infer_project_dir_from_lean_file(p);
                        let cur_deps =
                            batch_session.compute_hashes(&c.split.imports_header, &proj_dir, None);
                        if cur_deps == c.dep_hashes {
                            hits += 1;
                            results[idx] =
                                Some((p.clone(), c.src_blake3, c.prefix_src, c.split, cur_deps));
                            continue;
                        }
                    }
                }
            }
        }
        miss_indices.push(idx);
    }

    if !miss_indices.is_empty() {
        let miss_paths: Vec<PathBuf> = miss_indices.iter().map(|&i| paths[i].clone()).collect();
        let miss_srcs = read_lean_files_parallel(&miss_paths);
        let (miss_parsed, content_hits) = split_and_audit_with_hashes_cached(store, &miss_srcs)?;
        hits += content_hits;
        for (m_pos, (p, src_blake3, src, split)) in miss_parsed.into_iter().enumerate() {
            let orig_idx = miss_indices[m_pos];
            let proj_dir = infer_project_dir_from_lean_file(&p);
            let dep_hashes = batch_session.compute_hashes(&split.imports_header, &proj_dir, None);
            if let Some((ref pk, ms, mn, sz)) = file_stats[orig_idx] {
                let st_hash = compute_single_stat_hash(pk, ms, mn, sz);
                let st_path = splits_dir.join(format!("st_{}.json", &st_hash[..24]));
                // Through the ONE shm-split persist gate: a degraded dep list's row can
                // never validate on re-read and would overwrite a healthy `st_` row.
                crate::check::write_shm_cached_split(
                    &st_path,
                    String::new(),
                    src_blake3.clone(),
                    &split,
                    String::new(),
                    false,
                    dep_hashes.clone(),
                );
            }
            results[orig_idx] = Some((p, src_blake3, src, split, dep_hashes));
        }
    }

    let resolved_all: Vec<(PathBuf, String, String, splitter::SplitResult, Vec<String>)> = results
        .into_iter()
        .map(|r| r.expect("all file splits resolved"))
        .collect();
    if let Some(p) = shm_stat_path {
        let compacts: Vec<ShmCachedFileSplit> = resolved_all
            .iter()
            .map(|(_, sb, _, sp, dep_hashes)| ShmCachedFileSplit {
                src_blake3: sb.clone(),
                split_key: String::new(),
                split: compact_split_for_shm_cache(sp),
                prefix_src: String::new(),
                known_modified: false,
                dep_hashes: dep_hashes.clone(),
            })
            .collect();
        // The SLICE form of the shm-split degrade skip: one degraded member's belt entry
        // makes the whole slice unmatchable on re-read, and a dead slice at this key
        // shadows the healthy write a later run would make.
        let carries_degrade = compacts
            .iter()
            .any(|c| split_row_degraded(&c.dep_hashes, c.split.deps_degraded));
        if !carries_degrade {
            if let Ok(bytes) = serde_json::to_vec(&compacts) {
                let _ = crate::shm_cache::atomic_write_shm(&p, &bytes);
            }
        }
    }
    let final_results: Vec<(PathBuf, String, String, splitter::SplitResult)> = resolved_all
        .into_iter()
        .map(|(p, sb, src, sp, _)| (p, sb, src, sp))
        .collect();
    Ok((final_results, hits))
}

pub(crate) type SourceFileSplit = (PathBuf, String, splitter::SplitResult);
pub(crate) type FileSplitsWithCacheHits = (Vec<SourceFileSplit>, usize);

/// Zero-read stat-backed file split loader: checks `(path_key, mtime_sec, mtime_nsec, size_bytes)`
/// in `/dev/shm` or `file_stat_cache` joined with `file_split_cache` first, and only reads/hashes/splits files
/// that miss the stat cache. On stat cache hit, the returned `String` source is empty (`""`) and
/// can be lazily loaded if a theorem shard miss requires source reconstruction.
pub(crate) fn load_and_split_files_cached(
    store: &TurboStore,
    paths: &[PathBuf],
) -> Result<FileSplitsWithCacheHits> {
    let (with_hashes, hits) = load_and_split_files_with_hashes_cached(store, paths)?;
    let out = with_hashes
        .into_iter()
        .map(|(p, _sb, src, sp)| (p, src, sp))
        .collect();
    Ok((out, hits))
}

pub(crate) fn compute_file_split_key_with_deps(src_blake3: &str, dep_hashes: &[String]) -> String {
    if dep_hashes.is_empty() {
        return TurboStore::compute_file_split_key_from_src_hash(src_blake3);
    }
    let mut h = blake3::Hasher::new();
    h.update(src_blake3.as_bytes());
    for dh in dep_hashes {
        h.update(b"\n");
        h.update(dh.as_bytes());
    }
    TurboStore::compute_file_split_key_from_src_hash(&h.finalize().to_hex())
}

#[allow(clippy::type_complexity)]
pub(crate) fn split_and_audit_with_hashes_cached(
    store: &TurboStore,
    files: &[(PathBuf, String)],
) -> Result<(Vec<(PathBuf, String, String, splitter::SplitResult)>, usize)> {
    if files.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let default_workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    let mut batch_session = OleanInterfaceBatchSession::new();
    let file_deps: Vec<Vec<String>> = files
        .iter()
        .map(|(path, src)| {
            let proj_dir = infer_project_dir_from_lean_file(path);
            batch_session.compute_hashes(src, &proj_dir, None)
        })
        .collect();

    let file_keys: Vec<(String, String)> = par_map_indexed(files.len(), 8, default_workers, |i| {
        let sb = blake3::hash(files[i].1.as_bytes()).to_hex().to_string();
        let fk = compute_file_split_key_with_deps(&sb, &file_deps[i]);
        (sb, fk)
    });

    let shm_proj_path = if files.len() <= 128 {
        let mut ch = blake3::Hasher::new();
        ch.update(b"project-content-splits:v13\n");
        ch.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
        ch.update(b"\n");
        for (_, fk) in &file_keys {
            ch.update(fk.as_bytes());
            ch.update(b"\n");
        }
        let p = store.fast_staging_dir().join(format!(
            "project_splits_v12_{}.json",
            &ch.finalize().to_hex()[..24]
        ));
        if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&p) {
            if let Ok(cached_splits) = serde_json::from_slice::<Vec<splitter::SplitResult>>(&bytes)
            {
                if cached_splits.len() == files.len() {
                    let out: Vec<(PathBuf, String, String, splitter::SplitResult)> = files
                        .iter()
                        .cloned()
                        .zip(file_keys)
                        .zip(cached_splits)
                        .map(|(((path, src), (sb, _)), sp)| (path, sb, src, sp))
                        .collect();
                    return Ok((out, files.len()));
                }
            }
        }
        Some(p)
    } else {
        None
    };

    let splits_dir = shm_file_splits_dir(store);
    let mut hits = 0usize;
    let mut results: Vec<Option<splitter::SplitResult>> = vec![None; files.len()];
    let mut db_miss_indices = Vec::new();
    let mut db_miss_hashes = Vec::new();

    for (idx, (_sb, fk)) in file_keys.iter().enumerate() {
        let fk_path = splits_dir.join(format!("fk_{}.json", &fk[..24]));
        if let Some(bytes) = crate::shm_cache::read_staging_nofollow(&fk_path) {
            if let Ok(sp) = serde_json::from_slice::<splitter::SplitResult>(&bytes) {
                hits += 1;
                results[idx] = Some(sp);
                continue;
            }
        }
        db_miss_indices.push(idx);
        db_miss_hashes.push(fk.clone());
    }

    // The batch path's own degrade gate, shared by every writer below: a degraded
    // split's fk key embeds the per-call belt entry, so no later run can ever read the
    // row or file back — and a LOOPED degraded project would otherwise grow /dev/shm
    // (a fresh fk_ file per run) and SQLite (dead rows, plus healthy stat rows pointing
    // at a dead fk) without bound. These writers sit in front of the store's two
    // enforcement gates (they write shm cache files and split/stat rows, not
    // action blobs), so the skip here is correctness for the caches, not economy.
    let degraded_at = |idx: usize, sp: &splitter::SplitResult| {
        split_row_degraded(&file_deps[idx], sp.deps_degraded)
    };
    let mut miss_indices = Vec::new();
    if !db_miss_indices.is_empty() {
        let cached_map = store.batch_get_file_splits(&db_miss_hashes)?;
        for &idx in &db_miss_indices {
            let fk = &file_keys[idx].1;
            if let Some(split) = cached_map.get(fk).cloned() {
                hits += 1;
                if !degraded_at(idx, &split) {
                    let fk_path = splits_dir.join(format!("fk_{}.json", &fk[..24]));
                    if let Ok(bytes) = serde_json::to_vec(&compact_split_for_shm_cache(&split)) {
                        let _ = crate::shm_cache::atomic_write_shm(&fk_path, &bytes);
                    }
                }
                results[idx] = Some(split);
            } else {
                miss_indices.push(idx);
            }
        }
    }

    let mut new_splits: Vec<(String, splitter::SplitResult)> =
        Vec::with_capacity(miss_indices.len());
    if !miss_indices.is_empty() {
        let computed_misses: Vec<(usize, splitter::SplitResult)> =
            par_map_indexed(miss_indices.len(), 2, default_workers, |m_pos| {
                let file_idx = miss_indices[m_pos];
                (
                    file_idx,
                    split_lean_source(&files[file_idx].1, &file_deps[file_idx]),
                )
            });

        for (file_idx, split) in computed_misses {
            if !degraded_at(file_idx, &split) {
                let fk = &file_keys[file_idx].1;
                let fk_path = splits_dir.join(format!("fk_{}.json", &fk[..24]));
                if let Ok(bytes) = serde_json::to_vec(&compact_split_for_shm_cache(&split)) {
                    let _ = crate::shm_cache::atomic_write_shm(&fk_path, &bytes);
                }
                new_splits.push((fk.clone(), split.clone()));
            }
            results[file_idx] = Some(split);
        }
    }

    if !new_splits.is_empty() {
        let refs: Vec<(String, &splitter::SplitResult)> =
            new_splits.iter().map(|(h, sp)| (h.clone(), sp)).collect();
        let _ = store.batch_put_file_splits(&refs);
    }

    // Record `(path_key, mtime_sec, mtime_nsec, size_bytes, split_key)` in `file_stat_cache`
    // and `/dev/shm` `st_{stat_hash}.json` even if `new_splits` was empty (e.g., restored file mtime).
    let paths_only: Vec<PathBuf> = files.iter().map(|(p, _)| p.clone()).collect();
    let stats = stat_lean_files_parallel(&paths_only);
    let mut stat_rows = Vec::with_capacity(files.len());
    let mut valid_stats = Vec::with_capacity(files.len());
    for (idx, st_opt) in stats.into_iter().enumerate() {
        if let Some((pk, ms, mn, sz)) = st_opt {
            if let Some(ref sp) = results[idx] {
                let st_hash = compute_single_stat_hash(&pk, ms, mn, sz);
                let st_path = splits_dir.join(format!("st_{}.json", &st_hash[..24]));
                if !crate::shm_cache::staging_exists_nofollow(&st_path) || !new_splits.is_empty() {
                    // Their nofollow existence probe (the staging hardening) around
                    // OUR one shm-split persist gate, like every other writer — the
                    // chokepoint carries the degrade gate the inline write lacked.
                    crate::check::write_shm_cached_split(
                        &st_path,
                        String::new(),
                        file_keys[idx].0.clone(),
                        sp,
                        String::new(),
                        false,
                        file_deps[idx].clone(),
                    );
                }
            }
            valid_stats.push((pk.clone(), ms, mn, sz));
            // No stat row for a degraded file: the row would point a HEALTHY stat at a
            // dead fk (the split row the gates above never wrote), shadowing the healthy
            // write a later clean run makes for the same path.
            let idx_degraded = results[idx]
                .as_ref()
                .is_some_and(|sp| degraded_at(idx, sp));
            if !new_splits.is_empty() && !idx_degraded {
                stat_rows.push((pk, ms, mn, sz, file_keys[idx].1.clone()));
            }
        }
    }
    if !stat_rows.is_empty() {
        let _ = store.batch_put_file_stats(&stat_rows);
    }
    if files.len() <= 128 && valid_stats.len() == files.len() {
        let stat_hash = compute_stat_slice_hash(&valid_stats);
        let stat_p = store
            .fast_staging_dir()
            .join(format!("project_stat_splits_v11_{}.json", &stat_hash[..24]));
        if !crate::shm_cache::staging_exists_nofollow(&stat_p) || !new_splits.is_empty() {
            let compacts: Vec<ShmCachedFileSplit> = results
                .iter()
                .enumerate()
                .filter_map(|(idx, r)| {
                    r.as_ref().map(|sp| ShmCachedFileSplit {
                        src_blake3: file_keys[idx].0.clone(),
                        split_key: String::new(),
                        split: compact_split_for_shm_cache(sp),
                        prefix_src: String::new(),
                        known_modified: false,
                        dep_hashes: file_deps[idx].clone(),
                    })
                })
                .collect();
            // The slice degrade skip, as at the batch loader's slice write above.
            let carries_degrade = compacts
                .iter()
                .any(|c| split_row_degraded(&c.dep_hashes, c.split.deps_degraded));
            if compacts.len() == files.len() && !carries_degrade {
                if let Ok(bytes) = serde_json::to_vec(&compacts) {
                    let _ = crate::shm_cache::atomic_write_shm(&stat_p, &bytes);
                }
            }
        }
    }

    let final_results: Vec<(PathBuf, String, String, splitter::SplitResult)> = files
        .iter()
        .enumerate()
        .map(|(idx, (path, src))| {
            (
                path.clone(),
                file_keys[idx].0.clone(),
                src.clone(),
                results[idx].take().expect("all file splits resolved"),
            )
        })
        .collect();

    if let Some(p) = shm_proj_path {
        // The v12 project slice takes the same degrade gate as the v11 stat slice: its
        // key embeds every fk, so a degraded member means a fresh unreadable file per
        // run, never a hit.
        let carries_degrade = final_results
            .iter()
            .enumerate()
            .any(|(idx, (_, _, _, sp))| degraded_at(idx, sp));
        if !p.exists() && !carries_degrade {
            let compacts: Vec<splitter::SplitResult> = final_results
                .iter()
                .map(|(_, _, _, sp)| compact_split_for_shm_cache(sp))
                .collect();
            if let Ok(bytes) = serde_json::to_vec(&compacts) {
                let _ = crate::shm_cache::atomic_write_shm(&p, &bytes);
            }
        }
    }

    Ok((final_results, hits))
}

/// Batch-split and hygiene-audit `.lean` source files using `/dev/shm` + SQLite `file_split_cache`
/// and multi-threaded `std::thread::scope` workers for hashing and cache misses.
/// Returns `(Vec<(PathBuf, String, SplitResult)>, cache_hits)`.
pub(crate) fn split_and_audit_cached(
    store: &TurboStore,
    files: &[(PathBuf, String)],
) -> Result<FileSplitsWithCacheHits> {
    let (with_hashes, hits) = split_and_audit_with_hashes_cached(store, files)?;
    let out = with_hashes
        .into_iter()
        .map(|(p, _sb, src, sp)| (p, src, sp))
        .collect();
    Ok((out, hits))
}

/// Recursively discover `.lean` source files inside `root` (or optional `scope` subdirectory),
/// excluding all hidden directories (`.*` such as `.benchmark-tools`, `.lake`, `.git`, `.elan`),
/// `target`, and `node_modules`.
pub(crate) fn collect_project_lean_files(
    root: &Path,
    include_lakefile: bool,
    scope: Option<&Path>,
) -> Vec<PathBuf> {
    let canon_root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let apply_excludes = !crate::splitter::active_exclude_patterns().is_empty()
        && !canon_root
            .components()
            .any(|c| c.as_os_str() == "packages" || c.as_os_str() == ".lake")
        && match std::env::var(crate::splitter::EXCLUDE_ROOT_ENV) {
            Ok(er) if !er.trim().is_empty() => {
                let canon_er = Path::new(er.trim())
                    .canonicalize()
                    .unwrap_or_else(|_| PathBuf::from(er.trim()));
                canon_root == canon_er || (scope.is_none() && canon_root.starts_with(&canon_er))
            }
            _ => true,
        };
    let exclude_base = match std::env::var(crate::splitter::EXCLUDE_ROOT_ENV) {
        Ok(er) if !er.trim().is_empty() => {
            let canon_er = Path::new(er.trim())
                .canonicalize()
                .unwrap_or_else(|_| PathBuf::from(er.trim()));
            if canon_root.starts_with(&canon_er) {
                canon_er
            } else {
                canon_root.clone()
            }
        }
        _ => canon_root.clone(),
    };
    let walk_root = match scope {
        Some(sc) => {
            let joined = if sc.is_absolute() {
                sc.to_path_buf()
            } else {
                root.join(sc)
            };
            joined.canonicalize().unwrap_or(joined)
        }
        None => root.to_path_buf(),
    };
    if walk_root.is_file() {
        return vec![walk_root];
    }
    let mut lean_files: Vec<PathBuf> = Vec::new();
    for entry in WalkDir::new(&walk_root)
        .into_iter()
        .filter_entry(|e| {
            let name = e.file_name().to_string_lossy();
            if e.depth() > 0 && name.starts_with('.') {
                return false;
            }
            name != ".git"
                && name != ".lake"
                && name != ".elan"
                && name != ".cargo"
                && name != ".benchmark-tools"
                && name != "target"
                && name != "node_modules"
        })
        .flatten()
    {
        if entry.file_type().is_file() {
            let p = entry.path();
            let fname = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if p.extension().and_then(|s| s.to_str()) == Some("lean")
                && !fname.starts_with(".turbo_statement_dump_")
                && (include_lakefile || fname != "lakefile.lean")
            {
                if apply_excludes && fname != "lakefile.lean" {
                    let canon_p = p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
                    let rel = canon_p
                        .strip_prefix(&exclude_base)
                        .or_else(|_| p.strip_prefix(root))
                        .ok()
                        .map(|r| r.to_string_lossy().replace('\\', "/"));
                    if rel
                        .as_deref()
                        .is_some_and(crate::splitter::rel_path_excluded)
                    {
                        continue;
                    }
                }
                lean_files.push(p.to_path_buf());
            }
        }
    }
    lean_files.sort();
    lean_files
}

/// Recursively discover `.lean` source files inside a file or directory (excluding hidden directories, `target`, `node_modules`, and `lakefile.lean`).
pub(crate) fn collect_lean_files(root: &Path) -> Vec<PathBuf> {
    collect_project_lean_files(root, false, None)
}

/// The files of `files` whose edit against git revision `rev` is not local, i.e. changes more than
/// theorem proof bodies (proof irrelevance makes those invisible to other declarations). Files
/// new since `rev` are not local. Outside a git repository nothing is reported.
pub(crate) fn nonlocal_edits(files: &[PathBuf], rev: &str) -> Vec<String> {
    let has_git_ancestor_or_env = |dir: &Path| {
        if std::env::var_os("GIT_DIR").is_some() || std::env::var_os("GIT_WORK_TREE").is_some() {
            return true;
        }
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        canon
            .ancestors()
            .any(|a| fs::symlink_metadata(a.join(".git")).is_ok())
    };
    let is_nonlocal = |f: &PathBuf| {
        let Ok(cur) = fs::read_to_string(f) else {
            return false;
        };
        let name = f.file_name().unwrap_or_default().to_string_lossy();
        let parent = f.parent().unwrap_or(Path::new("."));
        if !has_git_ancestor_or_env(parent) {
            return false;
        }
        let Ok(mut git) = crate::trusted_tools::git(parent) else {
            return true; // A missing trusted Git inside a repository must invalidate reuse.
        };
        let base = git
            .arg("-C")
            .arg(f.parent().unwrap_or(Path::new(".")))
            .args(["show", "--no-textconv", "--no-ext-diff"])
            .arg(format!("{}:./{}", rev, name))
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).into_owned());
        let Some(base) = base else {
            // New since `rev` (inside a repository); outside git there is no edit to classify.
            return crate::trusted_tools::git(parent)
                .map(|mut git| {
                    git.arg("-C")
                        .arg(parent)
                        .args([
                            "rev-parse",
                            "--verify",
                            "-q",
                            "--end-of-options",
                            &format!("{}^0", rev),
                        ])
                        .output()
                        .is_ok_and(|o| o.status.success())
                })
                .unwrap_or(true);
        };
        if base == cur {
            return false;
        }
        let (c, b) = (
            splitter::split_lean_source(&cur, &[]),
            splitter::split_lean_source(&base, &[]),
        );
        c.interface_hash != b.interface_hash || c.shards.len() != b.shards.len()
    };
    files
        .iter()
        .filter(|f| is_nonlocal(f))
        .map(|f| f.display().to_string())
        .collect()
}

#[cfg(test)]
mod slice1a_tests {
    use super::*;
    use crate::module_builder::{
        build_module_dag_with_trust, build_project_modules_native_with_audit,
        ensure_imported_oleans_replayed_with_roots_and_axioms, import_pin_current,
        prebuilt_olean_export_info, resolve_import_site, resolve_project_config,
        resolve_project_config_with_trust, verify_imported_package_module_source_hygiene,
        DepImportMemo, ImportSite, LakeClosureCache,
    };

    #[test]
    fn pkg_authority_and_exe_roots_fail_closed_cold_and_warm() -> Result<()> {
        let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("LEAN_PATH");
        std::env::remove_var("LEAN_PATH");
        let dir = std::env::temp_dir().join(format!("s1a-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        for sub in ["app/vendor/a", "app/vendor/d"] { fs::create_dir_all(dir.join(sub))?; }
        let root = dir.join("app").canonicalize()?;
        for (p, s) in [("lean-toolchain", "leanprover/lean4:v4.36.0\n"), ("lake-manifest.json", "{\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"name\":\"a\",\"dir\":\"vendor/a\",\"configFile\":\"lakefile.toml\",\"inherited\":false},{\"type\":\"path\",\"name\":\"d\",\"dir\":\"vendor/d\",\"configFile\":\"lakefile.toml\",\"inherited\":false}],\"name\":\"app\"}\n"), ("vendor/a/lakefile.toml", "name = \"a\"\n[[lean_lib]]\nname = \"Depa\"\n"), ("vendor/a/Depa.lean", "def depaVal : Nat := 1\n"), ("vendor/d/lakefile.toml", "name = \"d\"\n[[lean_lib]]\nname = \"Depd\"\n"), ("vendor/d/Depd.lean", "def depVal : Nat := 7\n"), ("App.lean", "import Std\nimport Depd\ntheorem ok : depVal = 7 := rfl\n")] { fs::write(root.join(p), s)?; }
        let reqs = "[[require]]\nname = \"a\"\npath = \"vendor/a\"\n[[require]]\nname = \"d\"\npath = \"vendor/d\"\n";
        let res = (|| -> Result<()> {
            fs::write(root.join("lakefile.toml"), format!("name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n{reqs}"))?;
            let (root_lib, depa_lib, depd_lib) = (root.join(".lake/build/lib/lean"), root.join("vendor/a/.lake/build/lib/lean"), root.join("vendor/d/.lake/build/lib/lean"));
            for d in [&root_lib, &depa_lib, &depd_lib] { fs::create_dir_all(d)?; }
            let (cfg, ucfg, mut store) = (resolve_project_config(&root)?, resolve_project_config_with_trust(&root, true)?, TurboStore::open(Some(&dir.join("store")))?);
            assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Toolchain) && matches!(resolve_import_site(&cfg, "Depd"), ImportSite::Module(_)));
            for (lib_dir, mods) in [(&root_lib, &["Std", "Depd"][..]), (&depa_lib, &["Std", "Depd"][..]), (&depd_lib, &["Std"][..])] {
                for &m in mods {
                    let rogue = lib_dir.join(format!("{m}.olean"));
                    fs::write(&rogue, b"rogue")?;
                    assert!(matches!(resolve_import_site(&cfg, m), ImportSite::Unresolved) && !import_pin_current(&cfg, &DepImportMemo::default(), m, None) && prebuilt_olean_export_info(&cfg, false, &rogue, &mut LakeClosureCache::default()).is_none());
                    assert!(verify_imported_package_module_source_hygiene(&cfg, m, &rogue, &[]).is_err() && build_module_dag_with_trust(&cfg, &[], false).is_err() && build_module_dag_with_trust(&ucfg, &[], true).is_err());
                    assert!(crate::lake_build::ensure_project_imports_fresh_for_check_with_options(&root, &[root.join("App.lean")], true, None).is_err() && build_project_modules_native_with_audit(&mut store, &root, &[], "trusted", 0, false, true, None, true).is_err());
                    fs::remove_file(&rogue)?;
                }
                fs::create_dir_all(lib_dir.join("Std"))?;
                fs::write(root.join("App.lean"), "import Std.Data.HashSet\ntheorem ok : True := trivial\n")?;
                assert!(matches!(resolve_import_site(&cfg, "Std.Data.HashSet"), ImportSite::Unresolved) && build_module_dag_with_trust(&cfg, &[], false).is_err() && build_module_dag_with_trust(&ucfg, &[], true).is_err() && crate::lake_build::ensure_project_imports_fresh_for_check_with_options(&root, &[root.join("App.lean")], true, None).is_err());
                fs::remove_dir_all(lib_dir.join("Std"))?;
                fs::write(root.join("App.lean"), "import Std\nimport Depd\ntheorem ok : depVal = 7 := rfl\n")?;
            }
            for (exe_root, src_rel) in [("Std", "Std.lean"), ("Std.Tool", "Std/Tool.lean"), ("Depd", "Depd.lean"), ("App", "bin/App.lean")] {
                let _ = fs::remove_dir_all(root.join(".lake"));
                let (src_file, exe_sd) = (root.join(src_rel), if src_rel.starts_with("bin/") { "srcDir = \"bin\"\n" } else { "" });
                fs::create_dir_all(src_file.parent().unwrap())?;
                fs::write(&src_file, "def main : IO Unit := pure ()\n")?;
                fs::write(root.join("lakefile.toml"), format!("name = \"app\"\ndefaultTargets = [\"App\", \"tool\"]\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"tool\"\n{exe_sd}root = \"{exe_root}\"\n{reqs}"))?;
                let (ecfg, eucfg) = (resolve_project_config(&root)?, resolve_project_config_with_trust(&root, true)?);
                assert!(build_module_dag_with_trust(&ecfg, &[], false).is_err() && build_module_dag_with_trust(&ecfg, &["tool".into()], false).is_err() && build_module_dag_with_trust(&eucfg, &[], true).is_err());
                if exe_root != "App" {
                    let probe_imp = if exe_root == "Std.Tool" { "Std.Data.HashSet" } else { exe_root };
                    assert!(matches!(resolve_import_site(&ecfg, probe_imp), ImportSite::Unresolved) && build_module_dag_with_trust(&ecfg, &["App".into()], false).is_err());
                    let fake = root.join(".lake/build/lib/lean").join(format!("{}.olean", exe_root.replace('.', "/")));
                    fs::create_dir_all(fake.parent().unwrap())?;
                    fs::write(&fake, b"exe-olean")?;
                    assert!(verify_imported_package_module_source_hygiene(&ecfg, exe_root, &fake, &[]).is_err());
                }
                fs::remove_file(&src_file)?;
            }
            for (p, s) in [("vendor/d/lakefile.toml", "name = \"d\"\n[[lean_lib]]\nname = \"Depd\"\n[[lean_exe]]\nname = \"d-cli\"\nroot = \"Main\"\n"), ("vendor/d/Main.lean", "def main : IO Unit := pure ()\n"), ("Main.lean", "import App\ndef main : IO Unit := pure ()\n"), ("Rogue.lean", "def main : IO Unit := pure ()\n"), ("Helper.lean", "def h : Nat := 1\n"), ("Consumer.lean", "import Helper\ntheorem t : h = 1 := rfl\n"), ("BadExe.lean", "import Helper\nimport Main\ntheorem t : True := trivial\n")] { fs::write(root.join(p), s)?; }
            let write_exe = |r: &str| fs::write(root.join("lakefile.toml"), format!("name = \"app\"\ndefaultTargets = [\"App\", \"app\"]\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"app\"\nroot = \"{r}\"\n{reqs}"));
            write_exe("Main")?;
            let mcfg = resolve_project_config(&root)?;
            assert!(build_module_dag_with_trust(&mcfg, &[], false).is_ok() && build_module_dag_with_trust(&mcfg, &["app".into(), "@d/d-cli".into()], false).is_err());
            fs::create_dir_all(&depd_lib)?;
            fs::write(depd_lib.join("Main.olean"), b"dep-exe")?;
            assert!(build_module_dag_with_trust(&mcfg, &[], false).is_ok());
            fs::write(depd_lib.join("Rogue.olean"), b"rogue")?;
            write_exe("Rogue")?;
            assert!(build_module_dag_with_trust(&resolve_project_config(&root)?, &[], false).is_err());
            fs::remove_file(depd_lib.join("Rogue.olean"))?;
            write_exe("Main")?;
            fs::create_dir_all(&root_lib)?;
            fs::write(root_lib.join("Main.olean"), b"root-exe")?;
            assert!(build_module_dag_with_trust(&mcfg, &["@d/d-cli".into()], false).is_err());
            assert!(ensure_imported_oleans_replayed_with_roots_and_axioms(&store, &root, &[root.join("Consumer.lean")], &[], &[]).is_ok() && ensure_imported_oleans_replayed_with_roots_and_axioms(&store, &root, &[root.join("BadExe.lean")], &[], &[]).is_err());
            assert!(crate::lake_build::build_imported_standalone_modules_overlay(&mut store, &root, &[root.join("BadExe.lean")], true, "untrusted", false, None).is_err());
            fs::write(root.join("Main.lean"), "def main : IO Unit := pure ()\n")?;
            assert!(std::process::Command::new("lean").current_dir(&root).args(["Main.lean", "-o", ".lake/build/lib/lean/Main.olean"]).status()?.success() && ensure_imported_oleans_replayed_with_roots_and_axioms(&store, &root, &[root.join("Consumer.lean")], &["Main".into()], &[]).is_ok() && ensure_imported_oleans_replayed_with_roots_and_axioms(&store, &root, &[root.join("BadExe.lean")], &["Main".into()], &[]).is_err());
            let (_bg, p3) = (crate::module_builder::BWRAP_TEST_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner()), dir.join("s1a3"));
            fs::create_dir_all(&p3)?;
            for (p, s) in [(".gitignore", ".lake/\n"), ("lean-toolchain", "leanprover/lean4:v4.36.0\n"), ("lakefile.toml", "name = \"p\"\ndefaultTargets = [\"App\", \"tool\"]\n[[lean_lib]]\nname = \"App\"\n[[lean_exe]]\nname = \"tool\"\nroot = \"OnlyExe\"\n"), ("App.lean", "def a : Nat := 1\n"), ("OnlyExe.lean", "def exeSecret : Nat := 99\ndef main : IO Unit := pure ()\n"), ("Helper.lean", "def h : Nat := 1\n"), ("Probe.lean", "import Helper\nimport OnlyExe\ntheorem t : exeSecret + h = 100 := by decide\n")] { fs::write(p3.join(p), s)?; }
            let git = std::env::var("TURBO_LEAN_GIT").unwrap_or_else(|_| "git".into());
            for a in [&["init", "-q"][..], &["config", "user.name", "t"], &["config", "user.email", "t@t"], &["add", "."], &["commit", "-q", "--no-gpg-sign", "-m", "b"]] { assert!(std::process::Command::new(&git).args(a).current_dir(&p3).status()?.success()); }
            fs::write(p3.join("Probe.lean"), "import Helper\nimport OnlyExe\ntheorem t : exeSecret + h = 100 := rfl\n")?;
            let fb = crate::module_builder::ScopedTestBwrapOverride::write_fake_bwrap_script(&dir)?;
            let _bw = crate::module_builder::ScopedTestBwrapOverride::set(fb.to_string_lossy());
            let err = format!("{:#}", crate::pr_verify::run_pr_verify_command(&mut store, true, p3, "HEAD".into(), "untrusted".into(), false, None, None, None, None, false, 0, None).unwrap_err());
            assert!(err.contains("OnlyExe"), "BF-S1A-3 untrusted pr-verify must reject OnlyExe: {err}");
            Ok(())
        })();
        match prev { Some(v) => std::env::set_var("LEAN_PATH", v), None => std::env::remove_var("LEAN_PATH") }
        let _ = fs::remove_dir_all(&dir);
        res
    }
}
