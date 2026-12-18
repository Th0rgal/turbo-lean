use anyhow::{Context, Result};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::db::{BlobEntry, TurboStore};
use crate::pack;
use crate::splitter;

use super::*;

pub(crate) fn verified_sources_manifest_path(canon_dir: &Path) -> PathBuf {
    canon_dir
        .join(".lake")
        .join("build")
        .join(".turbo_verified_sources.json")
}

/// EXP-B06 (reviews B06-01/02): what a cone-scoped Lake-input refresh (#813) consumed, split so it can
/// be taken before the refresh (cold `.olean`s may be missing) and compared after it. The input
/// snapshot binds the Lake-inputs digest, policy identity, Lean githash, canonical project config,
/// `lake-manifest.json` bytes, the exact set of refreshed modules (bound apart from the import reach:
/// the same reach can cover different refreshed sets), every DAG module the refreshed modules reach
/// through imports (source BLAKE3) with the exact bytes of every file each embeds
/// (`include_str`/`include_bin`), and the names of the external `.olean`s they import. It reads no
/// build output. `None` (fail closed: refresh) on an unreadable source or embedded file or a
/// non-literal include path.
pub(crate) fn lake_inputs_cone_inputs(
    dir: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    refreshed: &[String],
) -> Option<String> {
    let inputs = crate::module_builder::workspace_lake_inputs_digest(cfg).ok().filter(|d| !d.is_empty())?;
    let manifest = fs::read(dir.join("lake-manifest.json")).map(|b| blake3::hash(&b).to_hex().to_string()).unwrap_or_default();
    let mut h = blake3::Hasher::new();
    let mut put = |tag: &str, v: &str| {
        for x in [tag, v] { h.update(&(x.len() as u64).to_le_bytes()); h.update(x.as_bytes()); }
    };
    put("version", "turbo-lean-lake-inputs-cone-inputs-v3");
    put("inputs", &inputs);
    put("policy", &crate::splitter::current_policy_identity());
    put("lean", &cfg.lean_githash);
    put("config", &cfg.canonical_config_digest);
    put("manifest", &manifest);
    let mut sorted: Vec<&String> = refreshed.iter().collect();
    sorted.sort();
    sorted.dedup();
    put("refreshed.len", &sorted.len().to_string());
    for m in &sorted { put("refreshed", m); }
    for (m, (src_path, _)) in cone_reach(cfg, dag, refreshed)? {
        let src = fs::read(&src_path).ok()?;
        put("module", &m);
        put("src", &blake3::hash(&src).to_hex());
        let text = String::from_utf8(src).ok()?;
        if crate::module_builder::source_uses_include_str(&text) || text.contains("include_bin") {
            let rels = crate::splitter::extract_include_relative_paths(&text)?;
            if rels.is_empty() { return None; }
            let base = src_path.parent()?;
            for rel in rels {
                let bytes = fs::read(base.join(&rel)).ok()?;
                put("embed.path", &rel.to_string_lossy());
                put("embed.bytes", &blake3::hash(&bytes).to_hex());
            }
        }
    }
    for (m, _) in cone_externals(dag, refreshed) { put("external", &m); }
    Some(h.finalize().to_hex().to_string())
}

/// The build outputs the refresh left: the `.olean` artifact-set digest of every reached module and of
/// every external `.olean` imported. `None` when any is missing or unreadable.
pub(crate) fn lake_inputs_cone_outputs(
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    refreshed: &[String],
) -> Option<String> {
    let mut h = blake3::Hasher::new();
    let mut put = |tag: &str, v: &str| {
        for x in [tag, v] { h.update(&(x.len() as u64).to_le_bytes()); h.update(x.as_bytes()); }
    };
    put("version", "turbo-lean-lake-inputs-cone-outputs-v3");
    let reach = cone_reach(cfg, dag, refreshed)?;
    for (m, (_, olean)) in &reach {
        put("module", m);
        put("olean", &crate::module_builder::compute_olean_artifact_set_digest_with_policy(olean, true).ok()?);
    }
    for (m, olean) in cone_externals(dag, refreshed) {
        if reach.contains_key(&m) { continue; }
        put("external", &m);
        put("olean", &crate::module_builder::compute_olean_artifact_set_digest_with_policy(&olean, true).ok()?);
    }
    Some(h.finalize().to_hex().to_string())
}

/// `module -> (source, .olean)` for the refreshed modules and every DAG module they reach.
fn cone_reach(
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    refreshed: &[String],
) -> Option<BTreeMap<String, (PathBuf, PathBuf)>> {
    let mut out = BTreeMap::new();
    let mut stack: Vec<String> = refreshed.to_vec();
    while let Some(m) = stack.pop() {
        if out.contains_key(&m) { continue; }
        let paths = match dag.nodes.get(&m) {
            Some(n) => {
                stack.extend(n.direct_dag_deps.iter().cloned());
                (n.src_path.clone(), n.olean_path.clone())
            }
            None => {
                // A refreshed module outside the DAG (a dependency module): resolve it like the replay.
                let spec = crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &m).or_else(|| {
                    match crate::module_builder::resolve_import_site(cfg, &m) {
                        crate::module_builder::ImportSite::Module(s) => Some(*s),
                        _ => None,
                    }
                })?;
                (spec.src_path.clone(), crate::module_builder::spec_olean_path(&spec))
            }
        };
        out.insert(m, paths);
    }
    Some(out)
}

/// External `.olean`s imported by the reached DAG modules.
fn cone_externals(dag: &crate::module_builder::ModuleDag, refreshed: &[String]) -> BTreeMap<String, PathBuf> {
    let mut seen = HashSet::new();
    let mut out = BTreeMap::new();
    let mut stack: Vec<&str> = refreshed.iter().map(String::as_str).collect();
    while let Some(m) = stack.pop() {
        if !seen.insert(m) { continue; }
        if let Some(n) = dag.nodes.get(m) {
            stack.extend(n.direct_dag_deps.iter().map(String::as_str));
            out.extend(n.external_olean_deps.iter().cloned());
        }
    }
    out
}

/// The store row (under its replay HMAC key, never a project-local file: a fresh or foreign store
/// has none) attesting that this store refreshed and replayed a cone consuming exactly `inputs` and
/// leaving exactly `outputs`.
fn lake_inputs_cone_row(inputs: &str, outputs: &str) -> String { format!("lake-inputs-cone-v3:{inputs}:{outputs}") }

fn lake_inputs_cone_key(store: &TurboStore, cfg: &crate::module_builder::ProjectConfig) -> Option<[u8; 32]> {
    store.load_verified_replay_hmac_key(&crate::module_builder::project_disallowed_replay_store_roots(cfg))
}

/// Whether `store` attests a refresh and replay of this cone with exactly its current inputs and outputs.
pub(crate) fn lake_inputs_cone_already_refreshed(store: &TurboStore, cfg: &crate::module_builder::ProjectConfig, inputs: Option<&str>, outputs: Option<&str>) -> bool {
    let (Some(key), Some(inputs), Some(outputs)) = (lake_inputs_cone_key(store, cfg), inputs, outputs) else { return false };
    store.has_verified_import_cone(&key, &lake_inputs_cone_row(inputs, outputs), &cfg.lean_githash)
}

/// After a successful refresh and replay: attest it, only if its input snapshot is unchanged since
/// before the refresh started (nothing it did not consume is attested) and its outputs exist now.
pub(crate) fn record_lake_inputs_cone(store: &TurboStore, cfg: &crate::module_builder::ProjectConfig, inputs_before: Option<&str>, inputs_after: Option<String>, outputs_after: Option<String>) {
    let (Some(key), Some(before), Some(after), Some(outputs)) = (lake_inputs_cone_key(store, cfg), inputs_before, inputs_after, outputs_after) else { return };
    if before == after {
        let _ = store.record_verified_import_cone(&key, &lake_inputs_cone_row(&after, &outputs), &cfg.lean_githash);
    }
}

pub(crate) fn load_verified_project_manifest(
    canon_dir: &Path,
) -> Option<crate::module_builder::VerifiedDepManifest> {
    let manifest_path = verified_sources_manifest_path(canon_dir);
    let bytes = fs::read(&manifest_path).ok()?;
    let mut manifest: crate::module_builder::VerifiedDepManifest =
        serde_json::from_slice(&bytes).ok()?;
    let cfg = crate::module_builder::resolve_project_config(canon_dir).ok()?;
    let expected_inputs = crate::module_builder::workspace_lake_inputs_digest(&cfg).ok()?;
    if manifest.pkg_name != cfg.root_pkg.name
        || manifest.toolchain != cfg.toolchain
        || manifest.lean_githash != cfg.lean_githash
        || manifest.pkg_config_digest != cfg.root_pkg.config_digest
        // `pkg_config_digest` pins the input *declarations* but not their contents, and every
        // module check below is a source hash or an mtime: without this a `.sol` edit would leave
        // the whole manifest -- and so every `.olean` it vouches for -- accepted as fresh. The
        // workspace digest, not just the root package's: the manifest vouches for `.olean` files
        // whose modules import dependency modules, whose own elaboration reads the dependency's
        // inputs.
        || manifest.lake_inputs_digest != expected_inputs
        || manifest.workspace_config_digest != cfg.canonical_config_digest
        || manifest.allowed_axioms != crate::splitter::allowed_axioms()
        || manifest.kernel_policy_digest != crate::splitter::current_policy_identity()
    {
        return None;
    }
    manifest.cfg = Some(cfg);
    Some(manifest)
}

/// P0-4: whether `entry` (a root-package module importing `imports`) was elaborated against the
/// current artifacts of its direct imports, each resolved as at build time and verified with its
/// whole closure (`module_builder::import_pin_current`).
pub(super) fn entry_import_pins_current(
    manifest: &crate::module_builder::VerifiedDepManifest,
    entry: &crate::module_builder::VerifiedDepModuleEntry,
    hdr: &crate::module_builder::HeaderInfo,
) -> bool {
    let Some(cfg) = manifest.cfg.as_ref() else {
        return false;
    };
    let mut cache = crate::module_builder::LakeClosureCache::for_project(cfg);
    crate::module_builder::verified_entry_imports_current_for_header(entry, hdr, |imp, pin_spec| {
        crate::module_builder::import_pin_current_with_policy(
            cfg,
            &manifest.dep_import_memo,
            &mut cache,
            imp,
            pin_spec,
            true,
        )
    })
}

pub(super) fn entry_import_pins_fresh_for_build(
    manifest: &crate::module_builder::VerifiedDepManifest,
    entry: &crate::module_builder::VerifiedDepModuleEntry,
    hdr: &crate::module_builder::HeaderInfo,
    cache: &mut crate::module_builder::LakeClosureCache,
) -> bool {
    let Some(cfg) = manifest.cfg.as_ref() else {
        return false;
    };
    crate::module_builder::verified_entry_imports_current_for_header(entry, hdr, |imp, pin_spec| {
        crate::module_builder::import_pin_fresh_for_build(cfg, cache, imp, pin_spec)
    })
}

/// `true` when the package declares Lake file inputs whose current contents are not the ones
/// `.turbo_verified_sources.json` was recorded against -- including when there is no manifest at
/// all, which is exactly the "built by plain `lake build`, or by a turbo-lean that predates this
/// field" case.
///
/// [`load_verified_project_manifest`] already rejects a mismatched manifest, but callers that read
/// a missing manifest as "nothing to invalidate" need the difference spelled out: dropping the
/// manifest *removes* the only per-module signal they have, so they must be told to treat the
/// modules as stale rather than merely losing the record.
///
/// Always `false` for a workspace that declares no inputs, so no existing project pays anything.
pub(crate) fn lake_inputs_changed_since_manifest(canon_dir: &Path) -> bool {
    // No Lake config at all means no declared inputs, so there is nothing this can be wrong
    // about. But a config that *exists* and will not resolve is a different answer: the inputs it
    // declares are unknown, and reporting "unchanged" there would accept every `.olean` the
    // manifest vouches for against bytes nobody looked at. That case fails closed.
    if !has_lake_config(canon_dir)
        && !crate::module_builder::workspace_may_declare_lake_inputs(canon_dir)
    {
        return false;
    }
    let Ok(cfg) = crate::module_builder::resolve_project_config(canon_dir) else {
        return true;
    };
    let Ok(expected) = crate::module_builder::workspace_lake_inputs_digest(&cfg) else {
        return true;
    };
    if expected.is_empty() {
        return false;
    }
    let recorded = fs::read(verified_sources_manifest_path(canon_dir))
        .ok()
        .and_then(|b| serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&b).ok())
        .map(|m| m.lake_inputs_digest);
    recorded.as_deref() != Some(expected.as_str())
}

pub(crate) fn verify_project_module_entry_and_sidecars(
    canon_dir: &Path,
    rel_src: &str,
    expected_src_blake3: &str,
    manifest: &crate::module_builder::VerifiedDepManifest,
) -> bool {
    let Some(entry) = manifest.modules.get(rel_src) else {
        return false;
    };
    if !entry.kernel_audited
        || entry.src_blake3 != expected_src_blake3
        || entry.lake_inputs_digest != manifest.lake_inputs_digest
    {
        return false;
    }
    let olean_path = resolve_project_olean_for_rel_path(canon_dir, rel_src);
    if !olean_path.is_file() {
        return false;
    }
    let Ok(actual_art_dig) =
        crate::module_builder::compute_olean_artifact_set_digest_with_policy(&olean_path, true)
    else {
        return false;
    };
    if entry.olean_artifact_digest != actual_art_dig {
        return false;
    }
    let src_path = canon_dir.join(rel_src);
    let Ok(src_raw) = fs::read_to_string(&src_path) else {
        return false;
    };
    let actual_src_b3 = blake3::hash(src_raw.as_bytes()).to_hex().to_string();
    if actual_src_b3 != expected_src_blake3 {
        return false;
    }
    let lib_lean_dir = canon_dir.join(".lake/build/lib/lean");
    let rel_slash = olean_path
        .strip_prefix(&lib_lean_dir)
        .unwrap_or(&olean_path)
        .with_extension("")
        .to_string_lossy()
        .replace('\\', "/");
    let mod_name = crate::module_builder::rel_slash_to_module_name(&rel_slash);
    let has_disallowed_effects = match manifest.cfg.as_ref().and_then(|cfg| {
        crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &mod_name)
            .map(|spec| (cfg, spec))
    }) {
        Some((cfg, spec)) => crate::module_builder::spec_source_has_disallowed_elab_host_effects(
            cfg, &spec, &src_raw,
        ),
        None => crate::splitter::source_may_execute_elab_host_effects(&src_raw, false),
    };
    if has_disallowed_effects {
        return false;
    }
    let hdr = crate::module_builder::parse_header_info(&src_raw);
    if hdr.header_error.is_some() {
        return false;
    }
    // P0-4: reject `.olean`s elaborated against an older artifact of one of their imports
    // (toolchain, configuration, and source were matched above).
    if !crate::c_abi::verify_module_cache_key(
        true,
        true,
        true,
        entry_import_pins_current(manifest, entry, &hdr),
        true,
    ) {
        return false;
    }
    let needs_c = crate::module_builder::global_emit_c_enabled()
        || hdr.has_c_export
        || manifest.cfg.as_ref().is_some_and(|cfg| {
            crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &mod_name)
                .is_some_and(|sp| sp.precompile_modules || sp.emit_c_default || sp.is_exe_target)
        });
    let ir_dir = canon_dir.join(".lake/build/ir");
    crate::module_builder::verify_module_lake_sidecars(
        &olean_path,
        Some(&ir_dir),
        &rel_slash,
        &src_raw,
        hdr.is_module,
        needs_c,
    )
    .is_ok()
}

pub(crate) fn are_all_project_oleans_up_to_date(
    canon_dir: &Path,
    file_hashes: &BTreeMap<String, String>,
) -> bool {
    let lib_lean_dir = canon_dir.join(".lake/build/lib/lean");
    if file_hashes.is_empty() || !lib_lean_dir.is_dir() {
        return false;
    }
    let Some(manifest) = load_verified_project_manifest(canon_dir) else {
        return false;
    };

    let Ok(cfg) = crate::module_builder::resolve_project_config(canon_dir) else {
        return false;
    };
    let lakefile_mtime = std::iter::once(&cfg.root_pkg)
        .chain(cfg.dep_pkgs.iter())
        .flat_map(|pkg| {
            [
                "lakefile.lean",
                "lakefile.toml",
                "lake-manifest.json",
                "lean-toolchain",
            ]
            .into_iter()
            .filter_map(|name| {
                fs::metadata(pkg.pkg_root.join(name))
                    .and_then(|m| m.modified())
                    .ok()
            })
        })
        .max();
    let opt_out = worktree_auto_link_disabled(canon_dir);
    let mut checked_oleans = 0usize;

    for (rel_path, cur_b3) in file_hashes {
        if rel_path == "lakefile.lean" || rel_path.ends_with("/lakefile.lean") {
            continue;
        }
        let rel_no_ext = Path::new(rel_path).with_extension("");
        let olean_path = resolve_project_olean_for_rel_path(canon_dir, rel_path);
        let olean_meta = match fs::metadata(&olean_path) {
            Ok(m) if m.is_file() && m.len() > 0 => m,
            _ => {
                if rel_no_ext.components().count() == 1
                    && canon_dir.join(&rel_no_ext).is_dir()
                    && !manifest.modules.contains_key(rel_path)
                {
                    continue;
                }
                return false;
            }
        };
        if !verify_project_module_entry_and_sidecars(canon_dir, rel_path, cur_b3, &manifest) {
            return false;
        }
        checked_oleans += 1;
        // #483.2 / #339 (P10): content-hash freshness already held above (source BLAKE3, artifact
        // digest, dep `.olean` interface pins). When the `.olean` is a CAS-installed hardlink its
        // mtime is the CAS blob's, so the mtime-ordering rejections below would spuriously fail
        // the fast path for frozen-cone leaf workers and trigger an upstream rebuild.
        let cas_hardlinked = crate::module_builder::no_rebuild_upstream_enabled()
            && crate::module_builder::olean_installed_as_cas_hardlink(&olean_path);
        let olean_mtime = olean_meta.modified().ok();
        if !cas_hardlinked {
            if let (Some(om), Some(lm)) = (olean_mtime, lakefile_mtime) {
                if om < lm {
                    return false;
                }
            }
        }
        if opt_out && !cas_hardlinked {
            let src_path = canon_dir.join(rel_path);
            let src_mtime = fs::metadata(&src_path).and_then(|m| m.modified()).ok();
            let is_mtime_fresh = match (src_mtime, olean_mtime) {
                (Some(sm), Some(om)) if om >= sm => lakefile_mtime.is_none_or(|lm| om >= lm),
                _ => false,
            };
            if !is_mtime_fresh {
                return false;
            }
            let Some(imps) = read_header_imports_from_file(&src_path) else {
                return false;
            };
            if let Some(om) = olean_mtime {
                for imp in imps {
                    let imp_slash = crate::module_builder::module_name_to_rel_slash(&imp);
                    if let Some(dep_src) = resolve_project_lean_source(canon_dir, &imp_slash) {
                        if fs::metadata(&dep_src)
                            .and_then(|m| m.modified())
                            .is_ok_and(|dep_sm| om < dep_sm)
                        {
                            return false;
                        }
                        let dep_olean = lib_lean_dir.join(format!("{}.olean", imp_slash));
                        if fs::metadata(&dep_olean)
                            .and_then(|m| m.modified())
                            .map_or(true, |dep_om| om < dep_om)
                        {
                            return false;
                        }
                    }
                }
            }
        }
    }

    if checked_oleans == 0 {
        return false;
    }
    crate::module_builder::verify_project_native_and_c_sidecars_up_to_date(&cfg, &[])
}

pub(crate) fn are_all_project_oleans_replayed_in_store(
    store: &TurboStore,
    canon_dir: &Path,
    file_hashes: &BTreeMap<String, String>,
) -> bool {
    let Ok(cfg) = crate::module_builder::resolve_project_config(canon_dir) else {
        return false;
    };
    let (lean_path, _) = crate::module_builder::build_lean_search_path(&cfg, false);
    let dirs = crate::module_builder::olean_search_dirs(&lean_path, &cfg.toolchain_lib_lean);
    let mut replay_batch =
        crate::module_builder::ReplayLookupBatchCache::new(store, &cfg, &lean_path);
    let mut worklist = Vec::new();
    for rel_path in file_hashes.keys() {
        if rel_path == "lakefile.lean" || rel_path.ends_with("/lakefile.lean") {
            continue;
        }
        let olean_path = resolve_project_olean_for_rel_path(canon_dir, rel_path);
        if olean_path.is_file() {
            match infer_module_name_from_olean_path(&cfg, &olean_path) {
                Some((mod_name, _)) if crate::module_builder::resolve_olean_along_search_dirs(&dirs, &mod_name).as_deref() != Some(olean_path.as_path()) => return false,
                Some((mod_name, is_root))
                    if is_root || crate::splitter::module_has_allowed_ffi(&mod_name) =>
                {
                    if !replay_batch.is_audited_in_store(
                        store,
                        &cfg,
                        &lean_path,
                        &mod_name,
                        &olean_path,
                    ) {
                        return false;
                    }
                }
                Some((mod_name, _)) => {
                    if !replay_batch.is_replayed_in_store(store, &cfg, &lean_path, &mod_name, &olean_path) {
                        return false;
                    }
                }
                // Authority is bound to a module name: an `.olean` without one has none.
                None => return false,
            }
            if let Ok((imps, _)) =
                crate::module_builder::read_olean_binary_imports_cached(&olean_path)
            {
                worklist.extend(imps.into_iter().map(|i| i.module));
            }
        }
    }
    let allowed_axioms = crate::splitter::allowed_axioms();
    let mut seen = HashSet::new();
    while let Some(m) = worklist.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let Some(path) = replay_batch.resolve_module_olean(&m) else {
            return false;
        };
        if crate::module_builder::is_verified_toolchain_olean_file(
            &cfg.toolchain_lib_lean,
            Some(&cfg.lean_githash),
            &path,
        ) {
            continue;
        }
        let Ok(needs_audit) = crate::module_builder::verify_imported_package_module_source_hygiene(
            &cfg, &m, &path, &allowed_axioms,
        ) else {
            return false;
        };
        if needs_audit {
            if !replay_batch.is_audited_in_store(store, &cfg, &lean_path, &m, &path) {
                return false;
            }
        } else if !replay_batch.is_replayed_in_store(store, &cfg, &lean_path, &m, &path) {
            return false;
        }
        let Ok((imps, _)) = crate::module_builder::read_olean_binary_imports_cached(&path) else {
            return false;
        };
        worklist.extend(imps.into_iter().map(|i| i.module));
    }
    true
}

pub(super) fn infer_module_name_from_olean_path(
    cfg: &crate::module_builder::ProjectConfig,
    olean_path: &Path,
) -> Option<(String, bool)> {
    let root_lib = cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir);
    if let Ok(rel) = olean_path.strip_prefix(&root_lib) {
        let rel_no_ext = rel.with_extension("");
        let parts: Vec<String> = rel_no_ext
            .components()
            .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
            .collect();
        if !parts.is_empty() {
            return Some((
                crate::module_builder::format_lean_module_name_from_parts(
                    parts.iter().map(String::as_str),
                ),
                true,
            ));
        }
    }
    for dp in &cfg.dep_pkgs {
        let dep_lib = dp.build_root().join(&dp.lean_lib_dir);
        if let Ok(rel) = olean_path.strip_prefix(&dep_lib) {
            let rel_no_ext = rel.with_extension("");
            let parts: Vec<String> = rel_no_ext
                .components()
                .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
                .collect();
            if !parts.is_empty() {
                return Some((
                    crate::module_builder::format_lean_module_name_from_parts(
                        parts.iter().map(String::as_str),
                    ),
                    false,
                ));
            }
        }
    }
    None
}

pub(super) fn ensure_olean_roots_and_imports_replayed_in_store(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    seed_oleans: Vec<(String, PathBuf, bool)>,
) -> Result<()> {
    let (replay_lp, _) = crate::module_builder::build_lean_search_path(cfg, false);
    let dirs = crate::module_builder::olean_search_dirs(&replay_lp, &cfg.toolchain_lib_lean);
    let mut root_mods: Vec<(String, PathBuf)> = Vec::new();
    let mut dep_mods: Vec<(String, PathBuf)> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    let mut worklist = Vec::new();
    for (mod_name, olean_path, is_root_pkg) in seed_oleans {
        if !olean_path.is_file() {
            continue;
        }
        anyhow::ensure!(
            crate::module_builder::resolve_olean_along_search_dirs(&dirs, &mod_name).as_deref()
                == Some(olean_path.as_path()),
            "missing or shadowed replay input {mod_name}"
        );
        if !seen.insert(mod_name.clone()) {
            continue;
        }
        let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(&olean_path)
            .with_context(|| {
                format!(
                    "Failed to parse binary `.olean` header of `{mod_name}` (`{}`): fail-closed",
                    olean_path.display()
                )
            })?;
        worklist.extend(imps.into_iter().map(|i| i.module));
        if is_root_pkg {
            root_mods.push((mod_name, olean_path));
        } else {
            dep_mods.push((mod_name, olean_path));
        }
    }
    while let Some(m) = worklist.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let Some(path) = crate::module_builder::resolve_olean_along_search_dirs(&dirs, &m) else {
            anyhow::bail!("missing or shadowed replay input {m}");
        };
        if crate::module_builder::is_verified_toolchain_olean_file(
            &cfg.toolchain_lib_lean,
            Some(&cfg.lean_githash),
            &path,
        ) {
            continue;
        }
        let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(&path)
            .with_context(|| {
                format!(
                    "Failed to parse binary `.olean` header of imported `{m}` (`{}`): fail-closed",
                    path.display()
                )
            })?;
        worklist.extend(imps.into_iter().map(|i| i.module));
        dep_mods.push((m, path));
    }
    let allowed_axioms = crate::splitter::allowed_axioms();
    let mut replay_batch =
        crate::module_builder::ReplayLookupBatchCache::new(store, cfg, &replay_lp);
    let mut pending_deps = Vec::new();
    let mut pending_roots = Vec::new();
    for (m, path) in &dep_mods {
        let needs_audit = crate::module_builder::verify_imported_package_module_source_hygiene(
            cfg,
            m,
            path,
            &allowed_axioms,
        )?;
        if needs_audit {
            if !replay_batch.is_audited_in_store(store, cfg, &replay_lp, m, path) {
                pending_roots.push(m.clone());
            }
        } else if !replay_batch.is_replayed_in_store(store, cfg, &replay_lp, m, path) {
            pending_deps.push(m.clone());
        }
    }
    if !pending_deps.is_empty() {
        crate::zygote::kernel_replay_modules_with_zygote(store, cfg, &pending_deps, &replay_lp)
            .context("Imported `.olean` failed independent kernel replay")?;
    }
    for (m, path) in &root_mods {
        if !replay_batch.is_audited_in_store(store, cfg, &replay_lp, m, path) {
            pending_roots.push(m.clone());
        }
    }
    if !pending_roots.is_empty() {
        crate::zygote::audit_compiled_modules_with_zygote(
            store,
            cfg,
            &pending_roots,
            &replay_lp,
            &[],
            false,
        )
        .context("Project `.olean` failed in-kernel soundness & replay audit")?;
    }
    Ok(())
}

pub(crate) fn ensure_project_and_imported_oleans_replayed_in_store(
    store: &TurboStore,
    canon_dir: &Path,
    file_hashes: &BTreeMap<String, String>,
) -> Result<()> {
    let cfg = crate::module_builder::resolve_project_config(canon_dir).context(
        "Cannot kernel-replay project `.olean`s without a resolvable project configuration: fail-closed",
    )?;
    let mut seed_oleans = Vec::new();
    for rel_path in file_hashes.keys() {
        if rel_path == "lakefile.lean" || rel_path.ends_with("/lakefile.lean") {
            continue;
        }
        let olean_path = resolve_project_olean_for_rel_path(canon_dir, rel_path);
        if olean_path.is_file() {
            if let Some((mod_name, is_root)) = infer_module_name_from_olean_path(&cfg, &olean_path)
            {
                seed_oleans.push((mod_name, olean_path, is_root));
            }
        }
    }
    ensure_olean_roots_and_imports_replayed_in_store(store, &cfg, seed_oleans)
}

pub(super) fn ensure_materialized_outputs_replayed_in_store(
    store: &TurboStore,
    canon_dir: &Path,
    outputs: &[BlobEntry],
    file_hashes: &BTreeMap<String, String>,
    targets: &[String],
) -> Result<()> {
    if targets.is_empty() {
        return ensure_project_and_imported_oleans_replayed_in_store(store, canon_dir, file_hashes);
    }
    let cfg = crate::module_builder::resolve_project_config(canon_dir).context(
        "Cannot kernel-replay materialized target `.olean`s without a resolvable project configuration: fail-closed",
    )?;
    let mut seed_oleans = Vec::new();
    for entry in outputs {
        if entry.kind != "olean" {
            continue;
        }
        let olean_path = canon_dir.join(&entry.rel_path);
        if olean_path.is_file() {
            if let Some((mod_name, is_root)) = infer_module_name_from_olean_path(&cfg, &olean_path)
            {
                seed_oleans.push((mod_name, olean_path, is_root));
            }
        }
    }
    ensure_olean_roots_and_imports_replayed_in_store(store, &cfg, seed_oleans)
}

pub(crate) fn is_file_and_imports_verified_in_manifest(
    canon_dir: &Path,
    canon_file: &Path,
    actual_hash: &str,
    manifest: &crate::module_builder::VerifiedDepManifest,
) -> bool {
    let rel_path = canon_file
        .strip_prefix(canon_dir)
        .unwrap_or(canon_file)
        .to_string_lossy()
        .replace('\\', "/");
    if !verify_project_module_entry_and_sidecars(canon_dir, &rel_path, actual_hash, manifest) {
        return false;
    }
    let Some(mut worklist) = read_header_imports_from_file(canon_file) else {
        return false;
    };
    let mut visited = HashSet::new();
    while let Some(mod_name) = worklist.pop() {
        if !visited.insert(mod_name.clone()) {
            continue;
        }
        let imp_slash = crate::module_builder::module_name_to_rel_slash(&mod_name);
        if let Some(dep_src) = resolve_project_lean_source(canon_dir, &imp_slash) {
            let dep_rel = dep_src
                .strip_prefix(canon_dir)
                .unwrap_or(&dep_src)
                .to_string_lossy()
                .replace('\\', "/");
            let Some(actual_dep_hash) = compute_cached_source_blake3(&dep_src) else {
                return false;
            };
            if !verify_project_module_entry_and_sidecars(
                canon_dir,
                &dep_rel,
                &actual_dep_hash,
                manifest,
            ) {
                return false;
            }
            let Some(sub_imps) = read_header_imports_from_file(&dep_src) else {
                return false;
            };
            for sub_imp in sub_imps {
                if !visited.contains(&sub_imp) {
                    worklist.push(sub_imp);
                }
            }
        }
    }
    true
}

pub(crate) fn is_file_hash_verified_in_lake_build(
    canon_dir: &Path,
    canon_file: &Path,
    actual_hash: &str,
) -> bool {
    let Some(manifest) = load_verified_project_manifest(canon_dir) else {
        return false;
    };
    is_file_and_imports_verified_in_manifest(canon_dir, canon_file, actual_hash, &manifest)
}

pub(crate) fn is_file_verified_in_lake_build(
    canon_dir: &Path,
    canon_file: &Path,
    src: &str,
) -> bool {
    let actual_hash = blake3::hash(src.as_bytes()).to_hex().to_string();
    is_file_hash_verified_in_lake_build(canon_dir, canon_file, &actual_hash)
}

#[cfg(test)]
pub(crate) fn resolve_prebuilt_module_import(
    canon_project_dir: &Path,
    canon_file: &Path,
) -> Option<String> {
    resolve_prebuilt_module_import_with_path(canon_project_dir, canon_file).map(|(m, _)| m)
}

pub(super) fn resolve_prebuilt_module_import_with_path(
    canon_project_dir: &Path,
    canon_file: &Path,
) -> Option<(String, PathBuf)> {
    let rel = canon_file.strip_prefix(canon_project_dir).ok()?;
    let rel_no_ext = rel.with_extension("");
    let parts: Vec<String> = rel_no_ext
        .components()
        .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
        .collect();
    if parts.is_empty() {
        return None;
    }
    if parts.len() >= 4 && parts[0] == ".lake" && parts[1] == "packages" {
        let pkg_name = &parts[2];
        let pkg_root = canon_project_dir
            .join(".lake")
            .join("packages")
            .join(pkg_name);
        return resolve_prebuilt_module_import_with_path(&pkg_root, canon_file);
    }
    let lib_lean_dir = canon_project_dir
        .join(".lake")
        .join("build")
        .join("lib")
        .join("lean");
    let direct_olean = lib_lean_dir.join(&rel_no_ext).with_extension("olean");
    let (olean_path, mod_parts) = if direct_olean.is_file() {
        (direct_olean, parts.as_slice())
    } else if parts.len() >= 2 && matches!(parts[0].as_str(), "submission" | "src" | "lean") {
        let mut stripped_rel = PathBuf::new();
        for p in &parts[1..] {
            stripped_rel.push(p);
        }
        let alt_olean = lib_lean_dir.join(&stripped_rel).with_extension("olean");
        if alt_olean.is_file() {
            (alt_olean, &parts[1..])
        } else {
            return None;
        }
    } else {
        return None;
    };

    let manifest = load_verified_project_manifest(canon_project_dir)?;
    let actual_hash = compute_cached_source_blake3(canon_file)?;
    if !is_file_and_imports_verified_in_manifest(
        canon_project_dir,
        canon_file,
        &actual_hash,
        &manifest,
    ) {
        return None;
    }
    Some((
        crate::module_builder::format_lean_module_name_from_parts(
            mod_parts.iter().map(String::as_str),
        ),
        olean_path,
    ))
}

/// Resolve the pre-compiled `.olean` module import name ONLY when both local manifest freshness AND
/// `TurboStore` SQLite DB kernel-replay authority (`kernel_replayed_oleans`) hold for the target
/// `.olean` and all of its transitive non-toolchain `.olean` imports.
pub(crate) fn resolve_replayed_prebuilt_module_import(
    store: &TurboStore,
    canon_project_dir: &Path,
    canon_file: &Path,
) -> Option<String> {
    let (mod_name, olean_path) =
        resolve_prebuilt_module_import_with_path(canon_project_dir, canon_file)?;
    verify_module_olean_and_imports_replayed_in_store(
        store,
        canon_project_dir,
        &mod_name,
        &olean_path,
    )
}

/// Resolve the pre-compiled `.olean` module import name for a proof-only edited PR file whose
/// on-disk `.lake/build/lib/lean/<Mod>.olean` has already passed `pr-verify`'s kernel statement /
/// proof-irrelevance gate and whose `.olean` + transitive non-toolchain `.olean` imports hold
/// `TurboStore` kernel-replay authority (`kernel_replayed_oleans`), without requiring a
/// `.turbo_verified_sources.json` manifest (e.g. on stock `lake build` checkouts) or unmodified
/// source hash.
pub(crate) fn resolve_replayed_proof_only_module_import(
    store: &TurboStore,
    canon_project_dir: &Path,
    canon_file: &Path,
    allowed_src: &str,
) -> Option<String> {
    if allowed_src.is_empty() {
        return None;
    }
    let cfg = crate::module_builder::resolve_project_config(canon_project_dir).ok()?;
    let canon_target = canon_file
        .canonicalize()
        .unwrap_or_else(|_| canon_file.to_path_buf());
    let pkg_src_base = cfg.root_pkg.pkg_root.join(&cfg.root_pkg.src_dir);
    let mut resolved_mod: Option<crate::module_builder::DiscoveredModuleSpec> = None;
    for lib in cfg.root_pkg.libs.iter().rev() {
        let lib_src = match &lib.src_dir {
            Some(sd) => pkg_src_base.join(sd),
            None => pkg_src_base.clone(),
        };
        let lib_src_canon = lib_src.canonicalize().unwrap_or(lib_src);
        let Ok(rel) = canon_target.strip_prefix(&lib_src_canon) else {
            continue;
        };
        if rel.extension().and_then(|e| e.to_str()) != Some("lean") {
            continue;
        }
        let rel_no_ext = rel.with_extension("");
        let parts: Vec<String> = rel_no_ext
            .components()
            .filter_map(|c| c.as_os_str().to_str().map(|s| s.to_string()))
            .collect();
        if parts.is_empty() {
            continue;
        }
        let mod_name = crate::module_builder::format_lean_module_name_from_parts(
            parts.iter().map(String::as_str),
        );
        if let Some(spec) = crate::module_builder::resolve_importable_module_in_package(
            &cfg.root_pkg,
            true,
            &mod_name,
        ) {
            let spec_src_canon = spec
                .src_path
                .canonicalize()
                .unwrap_or_else(|_| spec.src_path.clone());
            if spec_src_canon == canon_target {
                resolved_mod = Some(spec);
                break;
            }
        }
    }
    let spec = resolved_mod?;
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    let olean_path = spec.build_lib_lean_dir.join(format!("{rel_slash}.olean"));
    if !olean_path.is_file() {
        return None;
    }
    let header = crate::module_builder::parse_header_info(allowed_src);
    if header.header_error.is_some() {
        return None;
    }
    let needs_c = spec.emit_c_default || crate::module_builder::global_emit_c_enabled();
    crate::module_builder::verify_module_lake_sidecars_inner_opts_ext(
        &olean_path,
        needs_c.then_some(spec.build_ir_dir.as_path()),
        &rel_slash,
        allowed_src,
        header.is_module,
        needs_c,
        true,
        true,
        !needs_c,
    )
    .ok()?;
    verify_module_olean_and_imports_replayed_in_store(
        store,
        canon_project_dir,
        &spec.module_name,
        &olean_path,
    )
}

pub(super) fn verify_module_olean_and_imports_replayed_in_store(
    store: &TurboStore,
    canon_project_dir: &Path,
    mod_name: &str,
    olean_path: &Path,
) -> Option<String> {
    let cfg = crate::module_builder::resolve_project_config(canon_project_dir).ok()?;
    let lean_path = resolve_remote_lean_path(canon_project_dir, None);
    let mut replay_batch =
        crate::module_builder::ReplayLookupBatchCache::new(store, &cfg, &lean_path);
    let root_ok = if crate::splitter::module_has_allowed_ffi(mod_name) {
        replay_batch.is_audited_in_store(store, &cfg, &lean_path, mod_name, olean_path)
    } else {
        replay_batch.is_replayed_in_store(store, &cfg, &lean_path, mod_name, olean_path)
    };
    if !root_ok {
        return None;
    }
    let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(olean_path).ok()?;
    let mut worklist: Vec<String> = imps.into_iter().map(|i| i.module).collect();
    let mut seen = HashSet::new();
    while let Some(m) = worklist.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let path = replay_batch.resolve_module_olean(&m)?;
        if crate::module_builder::is_verified_toolchain_olean_file(
            &cfg.toolchain_lib_lean,
            Some(&cfg.lean_githash),
            &path,
        ) {
            continue;
        }
        let dep_ok = if crate::splitter::module_has_allowed_ffi(&m) {
            replay_batch.is_audited_in_store(store, &cfg, &lean_path, &m, &path)
        } else {
            replay_batch.is_replayed_in_store(store, &cfg, &lean_path, &m, &path)
        };
        if !dep_ok {
            return None;
        }
        let (sub_imps, _) = crate::module_builder::read_olean_binary_imports_cached(&path).ok()?;
        worklist.extend(sub_imps.into_iter().map(|i| i.module));
    }
    Some(mod_name.to_string())
}

pub(super) fn remove_module_node_artifacts(node: &crate::module_builder::ModuleNode) {
    let rel = crate::module_builder::module_name_to_rel_slash(&node.module_name);
    let _ = remove_build_artifacts_in_dirs_checked(&node.pkg_root, &node.build_lib_lean_dir, &node.build_ir_dir, &rel);
}

pub(crate) fn purge_sorry_artifacts_after_allow_sorry_failure(
    canon_dir: &Path,
    seed_files: &[PathBuf],
) {
    if !worktree_auto_link_disabled(canon_dir) {
        let _ = purge_workspace_sorry_artifacts_and_manifest(canon_dir, seed_files, &[]);
    }
}

/// Purge modulo-`sorry` build artifacts and `.turbo_verified_sources.json` entries across the
/// full workspace DAG + standalone graph (covering non-root `srcDir`, multi-hop transitive
/// dependents `A -> B -> C`, and pre-existing sorry-bearing imports).
pub(crate) fn workspace_tainted_sorry_paths(
    canon_dir: &Path,
    extra_seed_files: &[PathBuf],
) -> HashSet<PathBuf> {
    collect_workspace_sorry_taint(canon_dir, extra_seed_files, &[]).1
}

pub(super) fn collect_workspace_sorry_taint(
    canon_dir: &Path,
    extra_seed_files: &[PathBuf],
    extra_seed_mods: &[String],
) -> (
    HashSet<String>,
    HashSet<PathBuf>,
    Option<ProjectDependentClosure>,
) {
    let file_has_sorry = |p: &Path| -> bool {
        crate::module_builder::load_source_hygiene_cached(p)
            .map(|h| h.has_sorry)
            .unwrap_or(false)
    };
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());

    let mut sorry_mod_set: HashSet<String> = HashSet::new();
    let mut sorry_canon_paths: HashSet<PathBuf> = HashSet::new();

    for (rf, rm) in extra_seed_files.iter().zip(extra_seed_mods.iter()) {
        if file_has_sorry(rf) {
            sorry_mod_set.insert(rm.clone());
            sorry_canon_paths.insert(canon(rf));
        }
    }
    for rf in extra_seed_files {
        if file_has_sorry(rf) {
            sorry_canon_paths.insert(canon(rf));
        }
    }

    let closure_opt = compute_project_dependent_closure(canon_dir, &[], false).ok();
    let roots_fallback = closure_opt
        .as_ref()
        .map(|c| package_source_roots(canon_dir, &c.cfg.root_pkg))
        .unwrap_or_else(|| vec![canon(canon_dir)]);

    if let Some(ref closure) = closure_opt {
        if let Some(ref dag) = closure.dag {
            for (m, node) in &dag.nodes {
                let cpath = canon(&node.src_path);
                if sorry_canon_paths.contains(&cpath) || file_has_sorry(&node.src_path) {
                    sorry_mod_set.insert(m.clone());
                    sorry_canon_paths.insert(cpath);
                }
            }
        }
        for (m, spec) in &closure.standalone_all {
            let cpath = canon(&spec.src_path);
            if sorry_canon_paths.contains(&cpath) || file_has_sorry(&spec.src_path) {
                sorry_mod_set.insert(m.clone());
                sorry_canon_paths.insert(cpath);
            }
        }
    } else {
        for lf in collect_project_lean_files(canon_dir, false, None) {
            let cpath = canon(&lf);
            if sorry_canon_paths.contains(&cpath) || file_has_sorry(&lf) {
                sorry_canon_paths.insert(cpath.clone());
                if let Some(r) = roots_fallback.iter().find(|r| cpath.starts_with(r)) {
                    if let Ok(rel) = cpath.strip_prefix(r) {
                        let m = crate::module_builder::format_lean_module_name_from_parts(
                            rel.with_extension("")
                                .components()
                                .filter_map(|c| c.as_os_str().to_str()),
                        );
                        if !m.is_empty() {
                            sorry_mod_set.insert(m);
                        }
                    }
                }
            }
        }
    }

    if sorry_mod_set.is_empty() && sorry_canon_paths.is_empty() {
        return (sorry_mod_set, sorry_canon_paths, closure_opt);
    }

    // Fixed-point transitive dependent closure across DAG nodes, standalone modules, and rechecked files.
    if let Some(ref closure) = closure_opt {
        let mut changed = true;
        while changed {
            changed = false;
            if let Some(ref dag) = closure.dag {
                for (m, node) in &dag.nodes {
                    if !sorry_mod_set.contains(m)
                        && node
                            .direct_dag_deps
                            .iter()
                            .any(|d| sorry_mod_set.contains(d))
                    {
                        sorry_mod_set.insert(m.clone());
                        sorry_canon_paths.insert(canon(&node.src_path));
                        changed = true;
                    }
                }
            }
            for (m, spec) in &closure.standalone_all {
                if !sorry_mod_set.contains(m)
                    && spec.imports.iter().any(|d| sorry_mod_set.contains(d))
                {
                    sorry_mod_set.insert(m.clone());
                    sorry_canon_paths.insert(canon(&spec.src_path));
                    changed = true;
                }
            }
        }
    }

    let mut recheck_changed = true;
    while recheck_changed {
        recheck_changed = false;
        for (rf, rm) in extra_seed_files.iter().zip(extra_seed_mods.iter()) {
            if sorry_mod_set.contains(rm) {
                sorry_canon_paths.insert(canon(rf));
                continue;
            }
            let imports_sorry = fs::read_to_string(rf)
                .map(|s| {
                    crate::module_builder::parse_header_info(&s)
                        .imports
                        .iter()
                        .any(|imp| sorry_mod_set.contains(imp))
                })
                .unwrap_or(false);
            if imports_sorry {
                sorry_mod_set.insert(rm.clone());
                sorry_canon_paths.insert(canon(rf));
                recheck_changed = true;
            }
        }
    }

    (sorry_mod_set, sorry_canon_paths, closure_opt)
}

pub(super) fn purge_workspace_sorry_artifacts_and_manifest(
    canon_dir: &Path,
    extra_seed_files: &[PathBuf],
    extra_seed_mods: &[String],
) -> Result<HashSet<String>> {
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let (sorry_mod_set, sorry_canon_paths, closure_opt) =
        collect_workspace_sorry_taint(canon_dir, extra_seed_files, extra_seed_mods);
    if sorry_mod_set.is_empty() && sorry_canon_paths.is_empty() {
        return Ok(sorry_mod_set);
    }

    // Purge all build artifacts for tainted modules, including `.lake/build`
    // fallbacks, only after the same ownership preflight as a check.
    validate_check_layout(canon_dir)?;
    if let Some(ref closure) = closure_opt {
        if let Some(ref dag) = closure.dag {
            validate_module_outputs(&closure.cfg, dag)?;
            for m in &sorry_mod_set {
                if let Some(node) = dag.nodes.get(m) {
                    remove_module_node_artifacts(node);
                }
            }
        }
    }
    for m in &sorry_mod_set {
        let rel_slash = crate::module_builder::module_name_to_rel_slash(m);
        remove_module_build_artifacts(canon_dir, &rel_slash);
    }

    // Remove tainted `pkg_root`-relative keys from `.turbo_verified_sources.json`.
    let manifest_path = verified_sources_manifest_path(canon_dir);
    if let Some(mut manifest) = fs::read(&manifest_path)
        .ok()
        .and_then(|b| serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&b).ok())
    {
        let mut keys_to_remove: HashSet<String> = HashSet::new();
        if let Some(ref closure) = closure_opt {
            if let Some(ref dag) = closure.dag {
                for m in &sorry_mod_set {
                    if let Some(node) = dag.nodes.get(m) {
                        let rel = node
                            .src_path
                            .strip_prefix(&node.pkg_root)
                            .unwrap_or(&node.src_path)
                            .to_string_lossy()
                            .replace('\\', "/");
                        keys_to_remove.insert(rel);
                    }
                }
            }
        }
        let canon_root = canon(canon_dir);
        for cp in &sorry_canon_paths {
            let rel = cp
                .strip_prefix(&canon_root)
                .or_else(|_| cp.strip_prefix(canon_dir))
                .unwrap_or(cp)
                .to_string_lossy()
                .replace('\\', "/");
            keys_to_remove.insert(rel);
        }
        let mut modified = false;
        for k in keys_to_remove {
            if manifest.modules.remove(&k).is_some() {
                modified = true;
            }
        }
        if modified {
            if let Ok(json_bytes) = serde_json::to_vec(&manifest) {
                let _ = fs::write(&manifest_path, json_bytes);
            } else {
                let _ = fs::remove_file(&manifest_path);
            }
        }
    }

    Ok(sorry_mod_set)
}

/// Remove a module's refresh artifacts below `root` without following symlinks.
pub(super) fn remove_build_artifacts_in_dirs_checked(root: &Path, lib: &Path, ir: &Path, rel: &str) -> Result<()> {
    visit_refresh_artifacts(lib, ir, rel, |path| {
        crate::db::remove_artifact(root, &path)
            .with_context(|| format!("Failed to purge stale build artifact `{}` before Lake refresh", path.display()))
    })
}

pub(crate) fn remove_spec_build_artifacts_checked(
    spec: &crate::module_builder::DiscoveredModuleSpec,
) -> Result<()> {
    let rel_slash = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    remove_build_artifacts_in_dirs_checked(&spec.pkg_root, &spec.build_lib_lean_dir, &spec.build_ir_dir, &rel_slash)
}

pub(super) fn remove_module_build_artifacts_checked(canon_dir: &Path, rel_slash: &str) -> Result<()> {
    let lib_lean_dir = canon_dir.join(".lake/build/lib/lean");
    let ir_dir = canon_dir.join(".lake/build/ir");
    remove_build_artifacts_in_dirs_checked(canon_dir, &lib_lean_dir, &ir_dir, rel_slash)
}

pub(super) fn remove_module_build_artifacts(canon_dir: &Path, rel_slash: &str) {
    let _ = remove_module_build_artifacts_checked(canon_dir, rel_slash);
}

/// Translate a list of stale modules into the targets to hand `lake build`, replacing any module
/// that an input-bearing library can build by that library's name, and appending `@<pkg>/<exe>:exe`
/// for any `lean_exe` whose root module is in `modules`.
///
/// `lake build <Mod>` uses Lake's own attribution (the *last* `lean_lib` that can build `Mod`, or
/// the `lean_exe` whose root is `Mod`), and:
/// 1. That attribution may not be the library whose `needs` names the input `Mod` reads. Lake would
///    then compare a trace with no input entry in it, find it unchanged, and report `Mod` up to
///    date -- leaving the stale `.olean` in place.
/// 2. Passing `<Mod>` for a `lean_exe` root module only refreshes `<Mod>.olean` and leaves the
///    compiled executable in `.lake/build/bin/<exe>` stale; `@<pkg>/<exe>:exe` both evaluates the
///    executable's own `extraDep` (`needs`) trace and relinks the binary.
///
/// Ordering matters inside a single `lake build` invocation: Lake memoizes each module's build job
/// under the *first* target that schedules it. Input-bearing library targets are therefore placed
/// **before** plain module and `@<pkg>/<exe>:exe` targets so a shared module (or one imported by a
/// non-input-bearing target) is never memoized under an input-blind `extraDep` first.
///
/// Deleting the artifacts first would not be enough on its own: Lake can restore an `.olean` from
/// its artifact cache keyed on that same input-blind trace.
///
/// Returns `modules` unchanged for every project without Lake file inputs and without matching
/// `lean_exe` roots.
pub(crate) fn lake_refresh_targets(canon_dir: &Path, modules: &[String]) -> Vec<String> {
    let Ok(cfg) = crate::module_builder::resolve_project_config(canon_dir) else {
        return modules.to_vec();
    };
    let any_inputs =
        !cfg.root_pkg.inputs.is_empty() || cfg.dep_pkgs.iter().any(|dp| !dp.inputs.is_empty());
    let any_matching_exe = modules
        .iter()
        .any(|m| !crate::module_builder::exe_targets_for_module(&cfg, m).is_empty());
    let qualify_non_root_mod = |m: &str| -> String {
        if m.starts_with('+')
            || m.starts_with('@')
            || m.contains('/')
            || crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, m).is_some()
        {
            return m.to_string();
        }
        if cfg
            .dep_pkgs
            .iter()
            .any(|dp| crate::module_builder::resolve_importable_module_in_package(dp, false, m).is_some())
        {
            format!("+{m}")
        } else {
            m.to_string()
        }
    };
    if !any_inputs && !any_matching_exe {
        return modules.iter().map(|m| qualify_non_root_mod(m)).collect();
    }
    let mut input_lib_targets: Vec<String> = Vec::new();
    let mut other_targets: Vec<String> = Vec::new();
    for m in modules {
        let libs = if any_inputs {
            crate::module_builder::input_bearing_libs_for_module(&cfg, m)
        } else {
            Vec::new()
        };
        let exes = crate::module_builder::exe_targets_for_module(&cfg, m);
        input_lib_targets.extend(libs.iter().cloned());
        if libs.is_empty() && exes.is_empty() {
            other_targets.push(qualify_non_root_mod(m));
        } else {
            other_targets.extend(exes);
        }
    }
    input_lib_targets.sort();
    input_lib_targets.dedup();
    other_targets.sort();
    other_targets.dedup();
    other_targets.retain(|t| !input_lib_targets.contains(t));
    input_lib_targets.extend(other_targets);
    input_lib_targets
}

pub(super) struct DiscoveredRootImportMod {
    pub(super) mod_name: String,
    pub(super) imp_slash: String,
    pub(super) dep_src: PathBuf,
    pub(super) dep_olean: PathBuf,
    pub(super) is_lake_target: bool,
}

/// Inspect all transitive workspace imports (root package and workspace dependencies) of
/// `target_files` in `canon_dir`.
/// If any imported module `<M>` has a stale `.olean` on disk (older than `<M>.lean`,
/// older than one of its transitive dependencies, or mismatched against `.turbo_verified_sources.json`),
/// bring it up to date with Lake when the project has a Lake config (failing if Lake cannot),
/// or else purge the stale `.olean` artifacts, so `lean` / `ZygoteWorker` never elaborates against a stale `.olean`.
/// With the worktree opt-out, report stale modules before changing any artifacts or manifests.
pub(crate) fn ensure_project_imports_fresh(
    canon_dir: &Path,
    target_files: &[PathBuf],
    rev: Option<&str>,
    build_missing: bool,
) -> Result<usize> {
    ensure_project_imports_fresh_inner(canon_dir, target_files, rev, build_missing, false, None)
}

/// `prefetch_jobs` sizes the closure prefetch (#791), run after the Lake input check and before the
/// csimp and macro-trigger checks, which read what it warms; none when `verify_only`.
pub(super) fn ensure_project_imports_fresh_inner(
    canon_dir: &Path,
    target_files: &[PathBuf],
    rev: Option<&str>,
    build_missing: bool,
    verify_only: bool,
    prefetch_jobs: Option<usize>,
) -> Result<usize> {
    // Fail closed immediately if the workspace may declare Lake file inputs (`input_dir` /
    // `input_file`) or has an unparseable manifest/config that fails static resolution.
    let _ = crate::module_builder::try_project_lake_inputs_tag(canon_dir)?;
    if !verify_only {
        crate::module_builder::prefetch_import_closure_for_refresh(canon_dir, target_files, prefetch_jobs);
    }

    // Zero-config `csimp` import policy (`#411`/`#412`, roadmap P9): dependency-package
    // `@[csimp]` theorems are auto-allowed, while a project-owned `@[csimp]` theorem the
    // configured allowlist does not cover fails closed here — before any Lake rebuild, audit,
    // or replay work — naming the `[csimp] allow` fix. Read-only: the effective allowlist is
    // exported to the worker environment by the CLI preflight, never mutated mid-walk.
    super::preflight_zero_config_csimp_import_policy(
        canon_dir,
        super::CsimpPreflightScope::Targets(target_files.to_vec()),
        false,
    )?;
    crate::module_builder::reject_imported_macro_trigger_invocations(
        canon_dir,
        target_files,
        None,
        None,
    )?;

    let manifest_path = verified_sources_manifest_path(canon_dir);
    // Pins and artifact digests describe disk whatever policy they were recorded under, so only
    // the schema has to match here. A manifest that exists but does not parse (legacy schema,
    // corruption) gives no evidence: every built import is refreshed and the file dropped.
    let (mut manifest_opt, unusable_manifest) = match fs::read(&manifest_path) {
        Ok(bytes) => {
            match serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&bytes) {
                Ok(m) => (Some(m), false),
                Err(_) => (None, true),
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (None, false),
        Err(_) => (None, true),
    };

    let mut worklist: Vec<String> = Vec::new();
    let mut target_rel_slashes: Vec<String> = Vec::new();
    for tf in target_files {
        if tf.try_exists()? || fs::symlink_metadata(tf).is_ok() {
            let imps = read_header_imports_from_file(tf).ok_or_else(|| {
                anyhow::anyhow!(
                    "Unparseable or unreadable import header in `{}`: fail-closed import freshness gate",
                    tf.display()
                )
            })?;
            worklist.extend(imps);
        }
        if let Ok(rel) = tf.strip_prefix(canon_dir) {
            let rel_no_ext = rel.with_extension("");
            let mut comps = rel_no_ext.components();
            if let Some(first) = comps.next().and_then(|c| c.as_os_str().to_str()) {
                if matches!(first, "submission" | "src" | "lean") {
                    let rest: PathBuf = comps.collect();
                    if !rest.as_os_str().is_empty() {
                        target_rel_slashes.push(rest.to_string_lossy().replace('\\', "/"));
                        continue;
                    }
                }
            }
            target_rel_slashes.push(rel_no_ext.to_string_lossy().replace('\\', "/"));
        }
    }
    if worklist.is_empty() {
        return Ok(0);
    }

    // Ownership matches build order (root, then dependency packages, ambiguity fail-closed, then
    // toolchain). A name in `Init`/`Std`/`Lean`/`Lake` is not reserved: skip it only once it
    // actually resolves as a toolchain module. A present Lake config (or non-empty
    // `lake-manifest.json` / `.lake/packages/*`) that fails to resolve is not "no config":
    // dependency ownership cannot be established, so fail closed before any cache lookup or
    // `.lake` write. Standalone directories keep the legacy filesystem lookup only when every
    // non-root import resolves in the active toolchain's `lib/lean`.
    let has_dep_packages = (canon_dir.join("lake-manifest.json").try_exists()? && {
        let (_, pkgs, _) = crate::module_builder::parse_lake_manifest(canon_dir, false)
            .with_context(|| {
                format!(
                    "Failed to resolve Lean options and workspace configuration in {}",
                    canon_dir.display()
                )
            })?;
        !pkgs.is_empty()
    }) || (canon_dir.join(".lake/packages").try_exists()?
        && fs::read_dir(canon_dir.join(".lake/packages"))
            .with_context(|| {
                format!(
                    "Failed to read dependency packages in {}",
                    canon_dir.display()
                )
            })?
            .next()
            .is_some());
    let has_workspace_cfg = canon_dir.join("lakefile.lean").try_exists()?
        || canon_dir.join("lakefile.toml").try_exists()?
        || has_dep_packages;
    let root_cfg = if has_workspace_cfg {
        Some(
            crate::module_builder::resolve_project_config(canon_dir).with_context(|| {
                format!(
                    "Failed to resolve Lean options and workspace configuration in {}",
                    canon_dir.display()
                )
            })?,
        )
    } else {
        None
    };
    if let Some(m) = manifest_opt.as_mut() {
        m.cfg = root_cfg.clone();
    }
    let root_lib_lean_dir = root_cfg
        .as_ref()
        .map(|cfg| {
            cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir)
        })
        .unwrap_or_else(|| canon_dir.join(".lake/build/lib/lean"));
    let opt_out = worktree_auto_link_disabled(canon_dir);
    let mut closure_cache = crate::module_builder::checkout_shared_lake_closure_cache(
        root_cfg.as_ref(),
        verify_only,
        !opt_out,
    );
    let expected_lake_inputs = match &root_cfg {
        Some(cfg) => closure_cache.workspace_lake_inputs_digest_cached(cfg)?,
        None => String::new(),
    };
    let has_lake_inputs = !expected_lake_inputs.is_empty();
    let root_lake_inputs_stale = if !has_lake_inputs {
        false
    } else {
        manifest_opt
            .as_ref()
            .map(|m| m.lake_inputs_digest.as_str())
            != Some(expected_lake_inputs.as_str())
    };

    let resolve_root_import = |mod_name: &str,
                               imp_slash: &str|
     -> Result<Option<DiscoveredRootImportMod>> {
        if let Some(ref cfg) = root_cfg {
            if let Some(spec) =
                crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, mod_name)
            {
                let dep_olean = spec.build_lib_lean_dir.join(format!("{imp_slash}.olean"));
                return Ok(Some(DiscoveredRootImportMod {
                    mod_name: mod_name.to_string(),
                    imp_slash: imp_slash.to_string(),
                    dep_src: spec.src_path,
                    dep_olean,
                    is_lake_target: true,
                }));
            }
            anyhow::ensure!(
                crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, mod_name).is_none(),
                "Non-importable executable root `{mod_name}` cannot be imported: fail-closed"
            );
            let site = crate::module_builder::resolve_import_site(cfg, mod_name);
            if matches!(site, crate::module_builder::ImportSite::Toolchain | crate::module_builder::ImportSite::Module(_)) {
                return Ok(None);
            }
            if matches!(site, crate::module_builder::ImportSite::Unresolved) {
                let pkg_head = imp_slash.split('/').next().unwrap_or_default();
                let dep_claims = cfg.dep_pkgs.iter().any(|dp| {
                    crate::module_builder::resolve_importable_module_in_package(dp, false, mod_name).is_some()
                        || crate::module_builder::pkg_claims_module_prefix(dp, &crate::module_builder::pkg_lean_lib_dir(dp), pkg_head)
                });
                if dep_claims
                    || (crate::module_builder::earlier_pkg_lib_shadows(cfg, None, mod_name).is_some()
                        && (crate::module_builder::dir_claims_module_prefix(&cfg.toolchain_lib_lean, pkg_head)
                            || resolve_project_lean_source(canon_dir, imp_slash).is_none()))
                {
                    anyhow::bail!("unidentified or shadowed prebuilt module {mod_name}");
                }
            }
        }
        Ok(resolve_project_lean_source(canon_dir, imp_slash).map(|dep_src| DiscoveredRootImportMod {
            mod_name: mod_name.to_string(),
            imp_slash: imp_slash.to_string(),
            dep_src,
            dep_olean: root_lib_lean_dir.join(format!("{imp_slash}.olean")),
            is_lake_target: false,
        }))
    };

    let mut visited = HashSet::new();
    let mut ordered_imports: Vec<DiscoveredRootImportMod> = Vec::new();
    let mut mod_index: HashMap<String, usize> = HashMap::new();
    let mut adj: HashMap<String, Vec<String>> = HashMap::new();
    let mut hdr_by_mod: HashMap<String, crate::module_builder::HeaderInfo> = HashMap::new();
    let mut src_by_path: HashMap<PathBuf, String> = HashMap::new();
    let mut analysis_by_path: HashMap<PathBuf, std::sync::Arc<crate::module_builder::CachedSourceAnalysis>> =
        HashMap::new();
    let mut hash_by_path: HashMap<PathBuf, String> = HashMap::new();
    let mut non_root_imports: Vec<String> = Vec::new();
    let mut standalone_tc_lib_lean: Option<PathBuf> = None;
    while let Some(mod_name) = worklist.pop() {
        if !visited.insert(mod_name.clone()) {
            continue;
        }
        let imp_slash = crate::module_builder::module_name_to_rel_slash(&mod_name);
        if let Some(info) = resolve_root_import(&mod_name, &imp_slash)? {
            let hdr = if let Ok(an) = crate::module_builder::load_source_analysis_cached(&info.dep_src)
            {
                if an.header.header_error.is_some() {
                    anyhow::bail!(
                        "Unparseable or unreadable import header in `{}`: fail-closed import freshness gate",
                        info.dep_src.display()
                    );
                }
                let h_hex = blake3::Hash::from(an.blake3).to_hex().to_string();
                let hdr_clone = an.header.clone();
                hash_by_path.insert(info.dep_src.clone(), h_hex);
                analysis_by_path.insert(info.dep_src.clone(), an);
                hdr_clone
            } else {
                let (src, src_hash_opt) =
                    if let Some((s, h)) = read_source_text_and_blake3_cached(&info.dep_src) {
                        (s, Some(h))
                    } else {
                        let s = fs::read_to_string(&info.dep_src).map_err(|_| {
                            anyhow::anyhow!(
                                "Unparseable or unreadable import header in `{}`: fail-closed import freshness gate",
                                info.dep_src.display()
                            )
                        })?;
                        (s, None)
                    };
                let parsed = Some(crate::module_builder::parse_header_info(&src))
                    .filter(|h| h.header_error.is_none())
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "Unparseable or unreadable import header in `{}`: fail-closed import freshness gate",
                            info.dep_src.display()
                        )
                    })?;
                if let Some(h) = src_hash_opt {
                    hash_by_path.insert(info.dep_src.clone(), h);
                }
                src_by_path.insert(info.dep_src.clone(), src);
                parsed
            };
            for sub_imp in &hdr.imports {
                if !visited.contains(sub_imp) {
                    worklist.push(sub_imp.clone());
                }
            }
            adj.insert(mod_name.clone(), hdr.imports.clone());
            hdr_by_mod.insert(mod_name.clone(), hdr);
            mod_index.insert(mod_name, ordered_imports.len());
            ordered_imports.push(info);
        } else if let Some(cfg) = root_cfg.as_ref() {
            if !matches!(
                crate::module_builder::resolve_import_site(cfg, &mod_name),
                crate::module_builder::ImportSite::Toolchain
            ) {
                non_root_imports.push(mod_name);
            }
        } else if mod_name == "Init" {
            continue;
        } else {
            let tc_lib = match standalone_tc_lib_lean.as_ref() {
                Some(tc_lib) => tc_lib,
                None => {
                    let tc = detect_toolchain(canon_dir);
                    let (_, _, tc_lib, _) =
                        crate::module_builder::resolve_toolchain_compiler_with_trust(
                            canon_dir, &tc, true,
                        )
                        .with_context(|| {
                            format!(
                                "Cannot verify standalone import `{mod_name}` without an installed Lean toolchain in {}",
                                canon_dir.display()
                            )
                        })?;
                    standalone_tc_lib_lean.insert(tc_lib)
                }
            };
            anyhow::ensure!(
                tc_lib
                    .join(format!(
                        "{}.olean",
                        crate::module_builder::module_name_to_rel_slash(&mod_name)
                    ))
                    .is_file(),
                "Unresolved non-root import `{mod_name}` in Lake-less directory {}: fail-closed import freshness gate",
                canon_dir.display()
            );
        }
    }
    // Dependency-package and prebuilt imports whose closure is not provably consistent (P0-4):
    // Lean would otherwise load them next to their rebuilt imports without re-checking. Their
    // evidence lives in their own package manifests / Lake traces, so it is inspected even
    // without a root manifest.
    let mut stale_dep_mods: HashSet<String> = HashSet::new();
    non_root_imports.sort();
    non_root_imports.dedup();
    let dep_cfg = if non_root_imports.is_empty() {
        None
    } else {
        root_cfg.clone()
    };
    if let Some(cfg) = dep_cfg.as_ref() {
        let fresh_memo = crate::module_builder::DepImportMemo::default();
        let memo = manifest_opt
            .as_ref()
            .map_or(&fresh_memo, |m| &m.dep_import_memo);
        stale_dep_mods.extend(non_root_imports.into_iter().filter(|m| {
            crate::module_builder::dep_pkg_module_stale(cfg, memo, &mut closure_cache, m)
                || (build_missing && crate::module_builder::dep_pkg_module_missing_olean(cfg, m))
        }));
    }
    if ordered_imports.is_empty() && stale_dep_mods.is_empty() {
        return Ok(0);
    }

    let root_pkg_has_inputs = root_cfg
        .as_ref()
        .is_some_and(|cfg| !cfg.root_pkg.inputs.is_empty());

    let mut stale_mods: HashSet<String> = HashSet::new();
    let mut tier_pin_exempt_mods: HashSet<String> = HashSet::new();
    // #483.2 / #339 (P10): modules whose CAS-hardlinked `.olean` passed the fail-closed
    // content-hash check (see `cas_hardlink_content_fresh_decision`).
    let mut cas_content_fresh_mods: HashSet<String> = HashSet::new();
    let mut input_dep_verified_this_call: HashSet<(PathBuf, String)> = HashSet::new();
    for info in &ordered_imports {
        let dep_olean = &info.dep_olean;
        let olean_meta = fs::metadata(dep_olean).ok();
        let src_meta = fs::metadata(&info.dep_src).ok();
        let dep_rel = info
            .dep_src
            .strip_prefix(canon_dir)
            .unwrap_or(&info.dep_src)
            .to_string_lossy()
            .replace('\\', "/");
        let cur_hash = hash_by_path
            .get(&info.dep_src)
            .cloned()
            .or_else(|| compute_cached_source_blake3(&info.dep_src));
        let root_spec_opt = root_cfg.as_ref().and_then(|cfg| {
            crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, &info.mod_name)
                .map(|spec| (cfg, spec))
        });
        let cached_analysis_opt = analysis_by_path.get(&info.dep_src);
        let cached_src_opt = src_by_path.get(&info.dep_src).map(String::as_str);
        let src_elab_host_effects_stale = !verify_only
            && olean_meta.is_some()
            && if let Some(an) = cached_analysis_opt {
                match root_spec_opt.as_ref() {
                    Some((cfg, spec)) => {
                        crate::module_builder::spec_source_has_disallowed_elab_host_effects_from_analysis(
                            cfg, spec, an,
                        )
                    }
                    None => an.elab_host_effects_allow_pure_macros,
                }
            } else {
                cached_src_opt
                    .map(|s| match root_spec_opt.as_ref() {
                        Some((cfg, spec)) => {
                            crate::module_builder::spec_source_has_disallowed_elab_host_effects(
                                cfg, spec, s,
                            )
                        }
                        None => crate::splitter::source_may_execute_elab_host_effects(s, false),
                    })
                    .unwrap_or(true)
            };

        let closure_uses_lake_inputs = opt_out
            || match root_spec_opt.as_ref() {
                Some((cfg, spec)) => closure_cache
                    .module_closure_depends_on_lake_inputs_with_src_cache_and_verified(
                        cfg,
                        spec,
                        &src_by_path,
                        &mut input_dep_verified_this_call,
                    ),
                None => true,
            };

        let pkg_inputs_stale = !verify_only
            && root_lake_inputs_stale
            && closure_uses_lake_inputs
            && (olean_meta.is_some()
                || (info.is_lake_target && (build_missing || root_pkg_has_inputs)));

        // An entry whose artifacts or import pins moved on (e.g. an import rebuilt, restored,
        // or CAS-restored without a newer mtime) marks its `.olean` stale even when timestamps
        // look ordered; staleness then propagates to dependents below.
        // A recorded toolchain or Lean githash other than the one this check elaborates with
        // is stale evidence, even when sources, artifacts, and unpinned toolchain imports match.
        // Without a resolvable config (`lean_githash` unknown) or an installed compiler, the
        // manifest's toolchain identity cannot be matched, so fail closed.
        let identity_stale = manifest_opt.as_ref().is_some_and(|m| {
            m.modules.contains_key(&dep_rel)
                && match root_cfg.as_ref() {
                    Some(cfg) => {
                        cfg.lean_bin.as_os_str().is_empty()
                            || m.pkg_name != cfg.root_pkg.name
                            || m.toolchain != cfg.toolchain
                            || m.lean_githash != cfg.lean_githash
                            || m.pkg_config_digest != cfg.root_pkg.config_digest
                            || (closure_uses_lake_inputs
                                && m.lake_inputs_digest != expected_lake_inputs)
                    }
                    None => true,
                }
        });
        let has_manifest_entry = manifest_opt
            .as_ref()
            .is_some_and(|m| m.modules.contains_key(&dep_rel));
        let manifest_stale = identity_stale
            || match (&manifest_opt, &cur_hash) {
                (Some(m), Some(ch)) => match m.modules.get(&dep_rel) {
                    Some(e) => {
                        e.src_blake3 != *ch
                            || (closure_uses_lake_inputs
                                && e.lake_inputs_digest != expected_lake_inputs)
                            || (olean_meta.is_some()
                                && !(m.cfg.as_ref().is_some_and(|cfg| {
                                    crate::module_builder::entry_artifacts_current(
                                        cfg, dep_olean, e,
                                    ) && (!info.is_lake_target
                                        || match (root_spec_opt.as_ref(), cached_analysis_opt, cached_src_opt) {
                                            (Some((_, spec)), Some(an), _) => {
                                                crate::module_builder::root_module_lake_sidecars_current_with_analysis_cached(
                                                    cfg,
                                                    &info.mod_name,
                                                    spec,
                                                    an,
                                                    &mut closure_cache,
                                                )
                                            }
                                            (Some((_, spec)), None, Some(src)) => {
                                                crate::module_builder::root_module_lake_sidecars_current_with_src(
                                                    cfg,
                                                    &info.mod_name,
                                                    spec,
                                                    src,
                                                )
                                            }
                                            _ => crate::module_builder::root_module_lake_sidecars_current(
                                                cfg,
                                                &info.mod_name,
                                            ),
                                        })
                                }) && hdr_by_mod.get(&info.mod_name).is_some_and(|hdr| {
                                    let prev_allow = closure_cache.allow_stale_manifest_hydration;
                                    closure_cache.allow_stale_manifest_hydration = !opt_out;
                                    let ok = entry_import_pins_fresh_for_build(
                                        m,
                                        e,
                                        hdr,
                                        &mut closure_cache,
                                    );
                                    closure_cache.allow_stale_manifest_hydration = prev_allow;
                                    ok
                                })))
                    }
                    None => {
                        !verify_only
                            && has_lake_inputs
                            && closure_uses_lake_inputs
                            && (olean_meta.is_some()
                                || (info.is_lake_target && root_pkg_has_inputs))
                    }
                },
                (None, _) => {
                    !verify_only
                        && info.is_lake_target
                        && root_pkg_has_inputs
                        && closure_uses_lake_inputs
                }
                _ => false,
            };
        let lake_root_stale = info.is_lake_target
            && !has_manifest_entry
            && olean_meta.is_some()
            && root_cfg.as_ref().is_some_and(|cfg| {
                let prev_allow = closure_cache.allow_stale_manifest_hydration;
                closure_cache.allow_stale_manifest_hydration = !opt_out;
                let stale = crate::module_builder::root_pkg_lake_module_stale(
                    cfg,
                    &mut closure_cache,
                    &info.mod_name,
                );
                closure_cache.allow_stale_manifest_hydration = prev_allow;
                stale
            });
        let src_elab_host_effects_stale = src_elab_host_effects_stale
            && (cached_src_opt
                .map(|s| {
                    root_spec_opt.as_ref().is_none_or(|(cfg, spec)| {
                        crate::module_builder::source_ineligible_for_stamp_reuse(
                            cfg,
                            &spec.pkg_root,
                            &spec.module_name,
                            &spec.src_path,
                            s,
                        )
                    })
                })
                .unwrap_or_else(|| {
                    fs::read_to_string(&info.dep_src)
                        .map(|s| {
                            root_spec_opt.as_ref().is_none_or(|(cfg, spec)| {
                                crate::module_builder::source_ineligible_for_stamp_reuse(
                                    cfg,
                                    &spec.pkg_root,
                                    &spec.module_name,
                                    &spec.src_path,
                                    &s,
                                )
                            })
                        })
                        .unwrap_or(true)
                })
                || opt_out
                || unusable_manifest
                || identity_stale
                || manifest_stale
                || !has_manifest_entry);
        let cryptographically_verified = !opt_out
            && olean_meta.is_some()
            && !src_elab_host_effects_stale
            && !pkg_inputs_stale
            && !manifest_stale
            && !lake_root_stale
            && !unusable_manifest
            && (has_manifest_entry
                || (info.is_lake_target
                    && root_cfg
                        .as_ref()
                        .is_some_and(|cfg| !cfg.lean_bin.as_os_str().is_empty())));
        // #483.2 / #339 (P10): when the `.olean` is a CAS-installed hardlink its `mtime` is the
        // CAS blob's, not the worktree's, so mtime ordering proves nothing in either direction.
        // Under `--no-rebuild-upstream` a manifest entry that passes the content-hash checks
        // above (source BLAKE3 + artifact digest + dep `.olean` interface pins) counts as fresh
        // regardless of how its `mtime` compares to sources or sibling `.olean`s.
        // Fail closed: `manifest_stale` is `false` when `cur_hash` is `None` (symlinked `.lean`
        // refused under `O_NOFOLLOW`, read error), so the source hash must be present AND match
        // the manifest entry before mtime ordering may be bypassed.
        let cas_hardlink_content_fresh = cas_hardlink_content_fresh_decision(
            crate::module_builder::no_rebuild_upstream_enabled(),
            olean_meta.is_some(),
            olean_meta.is_some()
                && crate::module_builder::olean_installed_as_cas_hardlink(dep_olean),
            identity_stale,
            manifest_stale,
            cur_hash.as_deref(),
            manifest_opt
                .as_ref()
                .and_then(|m| m.modules.get(&dep_rel))
                .map(|e| e.src_blake3.as_str()),
        );
        if cas_hardlink_content_fresh {
            cas_content_fresh_mods.insert(info.mod_name.clone());
        }
        let mtime_stale = if cryptographically_verified || cas_hardlink_content_fresh {
            false
        } else {
            match (&olean_meta, &src_meta) {
                (Some(om), Some(sm)) => match (om.modified(), sm.modified()) {
                    (Ok(ot), Ok(st)) => ot < st,
                    _ => true,
                },
                (Some(_), None) => true,
                (None, _) => has_manifest_entry,
            }
        };
        let trace_stale = if olean_meta.as_ref().is_some_and(|m| m.is_file()) {
            let trace_path = dep_olean.with_extension("trace");
            if trace_path.is_file() {
                fs::read(&trace_path)
                    .ok()
                    .and_then(|b| serde_json::from_slice::<serde_json::Value>(&b).ok())
                    .is_none()
            } else {
                info.is_lake_target || has_manifest_entry
            }
        } else {
            false
        };
        let olean_githash_stale = olean_meta.is_some()
            && match root_cfg.as_ref() {
                Some(cfg)
                    if !cfg.lean_bin.as_os_str().is_empty()
                        && cfg.lean_githash != "lean-not-installed" =>
                {
                    crate::module_builder::read_olean_header_version_and_githash(dep_olean)
                        .is_none_or(|(_, gh)| !gh.eq_ignore_ascii_case(cfg.lean_githash.trim()))
                }
                _ => false,
            };
        let refreshed_sidecars_stale = verify_only
            && info.is_lake_target
            && root_cfg.as_ref().is_none_or(|cfg| {
                !crate::module_builder::root_module_lake_sidecars_current(cfg, &info.mod_name)
            });
        if refreshed_sidecars_stale
            || src_elab_host_effects_stale
            || pkg_inputs_stale
            || manifest_stale
            || lake_root_stale
            || olean_githash_stale
            || mtime_stale
            || trace_stale
            || (unusable_manifest && olean_meta.is_some())
            || (build_missing
                && info.is_lake_target
                && !olean_meta.as_ref().is_some_and(|m| m.is_file()))
        {
            stale_mods.insert(info.mod_name.clone());
        } else if olean_meta.is_some()
            && hdr_by_mod.get(&info.mod_name).is_some_and(|h| h.is_module)
            && ((has_manifest_entry
                && manifest_opt
                    .as_ref()
                    .and_then(|m| m.modules.get(&dep_rel))
                    .is_some_and(|e| {
                        !e.import_export_digests.is_empty() || !e.import_meta_digests.is_empty()
                    }))
                || (!has_manifest_entry && info.is_lake_target && root_cfg.is_some()))
        {
            tier_pin_exempt_mods.insert(info.mod_name.clone());
        }
    }

    stale_mods.extend(stale_dep_mods.iter().cloned());
    let opt_out_for_prop = worktree_auto_link_disabled(canon_dir);
    // Propagate staleness downstream across the imported workspace subgraph.
    // Force at least one pass even when `stale_mods` is initially empty so mtime inversions
    // between non-manifest modules are still caught.
    let mut changed = true;
    while changed {
        changed = false;
        for info in &ordered_imports {
            if stale_mods.contains(&info.mod_name) {
                continue;
            }
            let dep_rel = info
                .dep_src
                .strip_prefix(canon_dir)
                .unwrap_or(&info.dep_src)
                .to_string_lossy()
                .replace('\\', "/");
            // #483.2 / #339 (P10): a CAS-hardlinked `.olean` of a manifest-recorded module is
            // judged by its content hashes (checked above), never by mtime ordering against
            // sibling CAS-hardlinked artifacts whose blob mtimes are unrelated.
            let self_crypto_verified = (!opt_out_for_prop
                && (tier_pin_exempt_mods.contains(&info.mod_name)
                    || manifest_opt
                        .as_ref()
                        .is_some_and(|m| m.modules.contains_key(&dep_rel))
                    || (info.is_lake_target
                        && root_cfg
                            .as_ref()
                            .is_some_and(|cfg| !cfg.lean_bin.as_os_str().is_empty()))))
                || cas_content_fresh_mods.contains(&info.mod_name);
            let self_om = fs::metadata(&info.dep_olean)
                .and_then(|m| m.modified())
                .ok();
            if let Some(children) = adj.get(&info.mod_name) {
                for ch in children {
                    if stale_mods.contains(ch) {
                        stale_mods.insert(info.mod_name.clone());
                        changed = true;
                        break;
                    }
                    if !self_crypto_verified {
                        if let Some(&ch_idx) = mod_index.get(ch) {
                            let ch_info = &ordered_imports[ch_idx];
                            let ch_om = fs::metadata(&ch_info.dep_olean)
                                .and_then(|m| m.modified())
                                .ok();
                            let ch_sm = fs::metadata(&ch_info.dep_src)
                                .and_then(|m| m.modified())
                                .ok();
                            if let (Some(som), Some(com)) = (self_om, ch_om) {
                                if som < com {
                                    stale_mods.insert(info.mod_name.clone());
                                    changed = true;
                                    break;
                                }
                            }
                            if let (Some(som), Some(csm)) = (self_om, ch_sm) {
                                if som < csm {
                                    stale_mods.insert(info.mod_name.clone());
                                    changed = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if stale_mods.is_empty() {
        return Ok(0);
    }
    let mut targets: Vec<String> = stale_mods.iter().cloned().collect();
    targets.sort();
    if verify_only {
        anyhow::bail!(
            "Imports remained stale after `lake build`: {}",
            targets.join(", ")
        );
    }
    if worktree_auto_link_disabled(canon_dir) {
        anyhow::bail!(
            "Worktree opt-out prevents refreshing stale imports: {}. Rebuild explicitly with Lake (`lake build {}`), then retry.",
            targets.join(", "),
            targets.join(" ")
        );
    }
    // #483.2 / #339 (P10): a frozen-cone leaf worker fails fast naming every stale/missing
    // upstream import instead of silently triggering a multi-hour upstream rebuild — and it never
    // mutates the frozen cone either: stale non-target `.olean`s (and the Lake-less purge below)
    // are left in place, even when no Lake target is stale.
    if crate::module_builder::no_rebuild_upstream_enabled() {
        anyhow::bail!("{}", frozen_cone_stale_upstream_error(&targets));
    }
    if has_lake_config(canon_dir) {
        // Refresh, host-effect and stale non-target purges below all remove files.
        validate_check_layout(canon_dir)?;
        let (lake_targets, non_target_stale): (Vec<String>, Vec<String>) = if let Some(ref cfg) = root_cfg {
            targets.iter().cloned().partition(|m| is_importable_pkg_module(cfg, m))
        } else if let Some(pkg) = crate::module_builder::optional_package_config(canon_dir).ok().flatten() {
            targets.iter().cloned().partition(|m| crate::module_builder::resolve_importable_module_in_package(&pkg, true, m).is_some())
        } else {
            (targets.clone(), Vec::new())
        };
        if !non_target_stale.is_empty() {
            if let Some(ref cfg) = root_cfg {
                for m in &non_target_stale {
                    if !matches!(
                        crate::module_builder::resolve_import_site(cfg, m),
                        crate::module_builder::ImportSite::Toolchain
                    ) && resolve_project_lean_source(
                        canon_dir,
                        &crate::module_builder::module_name_to_rel_slash(m),
                    )
                    .is_none()
                    {
                        anyhow::bail!(
                            "Stale non-workspace/prebuilt imports {} cannot be rebuilt by Lake; rebuild their source packages, then retry.",
                            non_target_stale.join(", ")
                        );
                    }
                }
            }
        }
        // Lake owns `.lake/build` for target-owned modules (whose files may be hard links into its
        // artifact cache): let Lake bring stale target imports up to date, and purge any stale
        // standalone non-target `.olean`s left in `.lake/build/lib/lean`.
        let mut locally_rebuilt = None;
        if !lake_targets.is_empty() {
            let bypass_lake_cache = if let Some(ref cfg) = root_cfg {
                crate::module_builder::purge_elab_host_effect_artifacts_in_closure(
                    cfg,
                    &lake_targets,
                )?
            } else {
                let mut purged = false;
                for info in &ordered_imports {
                    if stale_mods.contains(&info.mod_name)
                        && fs::read_to_string(&info.dep_src)
                            .map(|s| {
                                crate::splitter::source_may_execute_elab_host_effects(&s, false)
                            })
                            .unwrap_or(true)
                    {
                        remove_module_build_artifacts_checked(canon_dir, &info.imp_slash)?;
                        purged = true;
                    }
                }
                purged
            };
            let rebuild_dag = root_cfg
                .as_ref()
                .filter(|_| bypass_lake_cache)
                .map(|cfg| crate::module_builder::build_module_dag(cfg, &lake_targets))
                .transpose()?;
            lake_build_modules_opts(
                canon_dir,
                &lake_refresh_targets(canon_dir, &lake_targets),
                rev,
                bypass_lake_cache,
            )?;
            locally_rebuilt = rebuild_dag;
        }
        for mod_name in &non_target_stale {
            let imp_slash = crate::module_builder::module_name_to_rel_slash(mod_name);
            remove_module_build_artifacts_checked(canon_dir, &imp_slash)?;
        }
        if let Some(mut manifest) = manifest_opt {
            for info in &ordered_imports {
                if stale_mods.contains(&info.mod_name) {
                    let dep_rel = info
                        .dep_src
                        .strip_prefix(canon_dir)
                        .unwrap_or(&info.dep_src)
                        .to_string_lossy()
                        .replace('\\', "/");
                    manifest.modules.remove(&dep_rel);
                }
            }
            if let Ok(json_bytes) = serde_json::to_vec(&manifest) {
                let _ = fs::write(&manifest_path, json_bytes);
            } else {
                let _ = fs::remove_file(&manifest_path);
            }
        } else if unusable_manifest {
            let _ = fs::remove_file(&manifest_path);
        }
        if let Some(cfg) = dep_cfg.as_ref() {
            for m in &stale_dep_mods {
                crate::module_builder::forget_refreshed_dep_module(cfg, m);
            }
        }
        ensure_project_imports_fresh_inner(canon_dir, target_files, rev, build_missing, true, None)?;
        if let (Some(cfg), Some(dag)) = (root_cfg.as_ref(), locally_rebuilt.as_ref()) {
            crate::module_builder::record_locally_rebuilt_sources(cfg, dag, &lake_targets)?;
        }
        return Ok(targets.len());
    }
    if !stale_dep_mods.is_empty() {
        let mut deps: Vec<_> = stale_dep_mods.into_iter().collect();
        deps.sort();
        anyhow::bail!(
            "Stale dependency-package imports {} (built against older imports); rebuild them with `turbo-lean build`, then retry.",
            deps.join(", ")
        );
    }

    if let Some(mut manifest) = manifest_opt {
        for info in &ordered_imports {
            if stale_mods.contains(&info.mod_name) {
                let dep_rel = info
                    .dep_src
                    .strip_prefix(canon_dir)
                    .unwrap_or(&info.dep_src)
                    .to_string_lossy()
                    .replace('\\', "/");
                manifest.modules.remove(&dep_rel);
            }
        }
        if let Ok(json_bytes) = serde_json::to_vec(&manifest) {
            let _ = fs::write(&manifest_path, json_bytes);
        } else {
            let _ = fs::remove_file(&manifest_path);
        }
    } else {
        let _ = fs::remove_file(&manifest_path);
    }
    for info in &ordered_imports {
        if stale_mods.contains(&info.mod_name) {
            remove_module_build_artifacts(canon_dir, &info.imp_slash);
        }
    }
    for t_slash in &target_rel_slashes {
        remove_module_build_artifacts(canon_dir, t_slash);
    }

    Ok(stale_mods.len())
}

pub(crate) fn ensure_project_imports_fresh_for_check_with_options(
    canon_dir: &Path,
    target_files: &[PathBuf],
    build_missing: bool,
    jobs: Option<usize>,
) -> Result<usize> {
    ensure_project_imports_fresh_inner(canon_dir, target_files, None, build_missing, false, jobs)
}

pub(crate) fn ensure_project_imports_fresh_for_check(
    canon_dir: &Path,
    target_files: &[PathBuf],
) -> Result<usize> {
    ensure_project_imports_fresh_for_check_with_options(canon_dir, target_files, false, None)
}

/// Verification rebuilds always use stock Lake. Project build_command wrappers may
/// otherwise substitute the compiler whose artifacts support the verdict.
pub(crate) fn lake_build_modules(
    canon_dir: &Path,
    modules: &[String],
    rev: Option<&str>,
) -> Result<()> {
    lake_build_modules_opts(canon_dir, modules, rev, false)
}

#[cfg(test)]
thread_local! {
    /// One-shot configuration edit after replay but before the input snapshot is checked.
    pub(super) static REFRESH_CONFIG_EDIT: std::cell::Cell<Option<String>> = const { std::cell::Cell::new(None) };
    /// Lake refresh builds started on this thread (tests of warm reuse).
    pub(super) static LAKE_REFRESH_BUILDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Lake-input refreshes that replayed modules on this thread (tests of warm reuse).
    pub(super) static LAKE_INPUT_REPLAYS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(super) fn lake_build_modules_opts(
    canon_dir: &Path,
    modules: &[String],
    _rev: Option<&str>,
    bypass_artifact_cache: bool,
) -> Result<()> {
    #[cfg(test)]
    LAKE_REFRESH_BUILDS.with(|c| c.set(c.get() + 1));
    if worktree_auto_link_disabled(canon_dir) {
        anyhow::bail!(
            "Worktree opt-out prevents automatic Lake rebuild of modules: {}. Rebuild explicitly with Lake (`lake build {}`), then retry.",
            modules.join(", "),
            modules.join(" ")
        );
    }
    let tools = crate::module_builder::ToolchainExecutables::resolve(
        canon_dir,
        &detect_toolchain(canon_dir),
    )?;
    let check_files: Vec<PathBuf> = collect_project_lean_files(canon_dir, false, None);
    if let Ok(cfg) = crate::module_builder::resolve_project_config(canon_dir) {
        crate::module_builder::ensure_lake_may_load_workspace(&cfg)?;
        let (_, prep) = crate::module_builder::resolve_requested_exe_link_targets(&cfg, modules);
        match crate::module_builder::build_module_dag(&cfg, &prep) {
            Ok(dag) => validate_module_outputs(&cfg, &dag)?,
            // Lake reports an unbuildable target itself; still check every declared output first.
            Err(_) => validate_check_layout(canon_dir)?,
        }
        crate::module_builder::reject_imported_macro_trigger_invocations_with_cfg(
            Some(&cfg),
            &check_files,
            None,
            None,
        )?;
    } else {
        crate::module_builder::reject_imported_macro_trigger_invocations(
            canon_dir,
            &check_files,
            None,
            None,
        )?;
    }
    let _isolated_cache = if bypass_artifact_cache {
        Some(crate::check::PrivateScratchDir::create(
            &crate::check::verified_private_temp_scratch_base()?,
            "turbo_lake_nocache",
        )?)
    } else {
        None
    };
    let mut cmd = Command::new(&tools.lake);
    cmd.env("PATH", tools.lake_build_path(canon_dir))
        .env("LEAN", &tools.lean)
        .env("LAKE", &tools.lake)
        .env("LEANC", &tools.leanc);
    if let Some(ref scratch) = _isolated_cache {
        cmd.arg("--no-cache")
            .env("LAKE_ARTIFACT_CACHE", "false")
            .env("LAKE_CACHE_DIR", &scratch.path);
    }
    let out = cmd
        .arg("build")
        .args(modules)
        .current_dir(canon_dir)
        .output()
        .map_err(|e| anyhow::anyhow!("failed to run `{}`: {}", tools.lake.display(), e))?;
    if !out.status.success() {
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        anyhow::bail!(
            "`{} <{} modules>` failed:\n{}",
            tools.lake.display(),
            modules.len(),
            lake_failure_excerpt(&log)
        );
    }
    Ok(())
}

/// The last 40 lines of a failed Lake run, preceded by every earlier `error:` line: Lake prints
/// a target's error when its job finishes, which can be thousands of log lines before the end.
pub(super) fn lake_failure_excerpt(log: &str) -> String {
    const TAIL: usize = 40;
    let lines: Vec<&str> = log.lines().collect();
    let split = lines.len().saturating_sub(TAIL);
    let earlier: Vec<&str> = lines[..split]
        .iter()
        .copied()
        .filter(|l| l.starts_with("error:"))
        .collect();
    let tail = lines[split..].join("\n");
    if earlier.is_empty() {
        tail
    } else {
        format!("{}\n...\n{tail}", earlier.join("\n"))
    }
}

pub(crate) fn has_lake_config(canon_dir: &Path) -> bool {
    canon_dir.join("lakefile.lean").is_file()
        || canon_dir.join("lakefile.toml").is_file()
        || canon_dir.join("lake-manifest.json").is_file()
        || crate::module_builder::package_config_path(canon_dir, None)
            .ok()
            .flatten()
            .is_some()
}

#[derive(Clone, Debug)]
pub(super) struct StandaloneModuleSpec {
    pub(super) module_name: String,
    pub(super) src_path: PathBuf,
    pub(super) src_root: PathBuf,
    pub(super) is_module: bool,
    pub(super) imports: Vec<String>,
    pub(super) import_visibilities: HashMap<String, crate::module_builder::DepImportVisibility>,
}

pub(super) struct ProjectDependentClosure {
    pub(super) cfg: crate::module_builder::ProjectConfig,
    pub(super) dag: Option<crate::module_builder::ModuleDag>,
    pub(super) dag_seeds: Vec<String>,
    pub(super) lake_seeds: Vec<String>,
    pub(super) edited_dag_modules: Vec<String>,
    pub(super) deleted_modules: Vec<String>,
    pub(super) dag_modules: Option<Vec<String>>,
    pub(super) dag_files: Option<Vec<PathBuf>>,
    pub(super) standalone_all: BTreeMap<String, StandaloneModuleSpec>,
    pub(super) standalone_modules: Vec<StandaloneModuleSpec>,
}

pub(super) fn package_source_roots(
    canon_dir: &Path,
    pkg: &crate::module_builder::PackageConfig,
) -> Vec<PathBuf> {
    let canon = |p: PathBuf| p.canonicalize().unwrap_or(p);
    let base = canon(canon_dir.join(&pkg.src_dir));
    let mut roots = vec![base.clone()];
    roots.extend(
        pkg.libs
            .iter()
            .filter_map(|lib| lib.src_dir.as_ref())
            .map(|dir| canon(base.join(dir))),
    );
    roots.extend(
        pkg.exes
            .iter()
            .filter_map(|exe| exe.src_dir.as_ref())
            .map(|dir| canon(base.join(dir))),
    );
    let canon_proj = canon(canon_dir.to_path_buf());
    if !roots.contains(&canon_proj) {
        roots.push(canon_proj);
    }
    roots.sort_by_key(|root| std::cmp::Reverse(root.components().count()));
    roots.dedup();
    roots
}

pub(super) fn discover_standalone_project_modules(
    canon_dir: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: Option<&crate::module_builder::ModuleDag>,
    edited: &HashSet<PathBuf>,
    is_untrusted: bool,
    strict_sources: bool,
) -> Result<BTreeMap<String, StandaloneModuleSpec>> {
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let roots = package_source_roots(canon_dir, &cfg.root_pkg);
    let dag_paths: HashSet<PathBuf> = dag
        .map(|d| d.nodes.values().map(|n| canon(&n.src_path)).collect())
        .unwrap_or_default();
    let mut out = BTreeMap::new();
    for source in collect_project_lean_files(canon_dir, false, None) {
        let canon_src = canon(&source);
        if dag_paths.contains(&canon_src) {
            continue;
        }
        let Some(root) = roots.iter().find(|r| canon_src.starts_with(r)).cloned() else {
            continue;
        };
        let Ok(rel) = canon_src.strip_prefix(&root) else {
            continue;
        };
        let mod_name = crate::module_builder::format_lean_module_name_from_parts(
            rel.with_extension("")
                .components()
                .filter_map(|c| c.as_os_str().to_str()),
        );
        if mod_name.is_empty() || dag.is_some_and(|d| d.nodes.contains_key(&mod_name)) {
            continue;
        }
        if crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &mod_name)
            .is_some_and(|spec| canon(&spec.src_path) == canon_src)
        {
            continue;
        }
        if is_untrusted {
            let meta = fs::symlink_metadata(&source).with_context(|| {
                format!(
                    "Failed to stat standalone Lean source `{}`",
                    source.display()
                )
            })?;
            anyhow::ensure!(
                !meta.file_type().is_symlink(),
                "Untrusted dependent recheck rejected symlink standalone source `{}`",
                source.display()
            );
        }
        let is_edited = edited.contains(&canon_src);
        let src_text = match fs::read_to_string(&source) {
            Ok(s) => s,
            Err(e) if is_untrusted || strict_sources || is_edited => {
                return Err(e).with_context(|| {
                    format!(
                        "Failed to read standalone Lean source `{}`",
                        source.display()
                    )
                });
            }
            Err(_) => continue,
        };
        let hdr = crate::module_builder::parse_header_info(&src_text);
        if let Some(err) = hdr.header_error {
            if is_untrusted || strict_sources || is_edited {
                anyhow::bail!(
                    "Invalid module header in standalone Lean file `{}`: {}",
                    source.display(),
                    err
                );
            }
            continue;
        }
        let import_visibilities = crate::module_builder::header_direct_import_visibilities(&hdr);
        if let Some(prev) = out.insert(
            mod_name.clone(),
            StandaloneModuleSpec {
                module_name: mod_name.clone(),
                src_path: canon_src,
                src_root: root,
                is_module: hdr.is_module,
                imports: hdr.imports,
                import_visibilities,
            },
        ) {
            anyhow::bail!(
                "Ambiguous standalone Lean module `{}` resolved to both `{}` and `{}`",
                mod_name,
                prev.src_path.display(),
                source.display()
            );
        }
    }
    Ok(out)
}

pub(super) fn compute_project_dependent_closure(
    canon_dir: &Path,
    edits: &[String],
    is_untrusted: bool,
) -> Result<ProjectDependentClosure> {
    compute_project_dependent_closure_inner(canon_dir, edits, is_untrusted, is_untrusted)
}

pub(super) fn compute_project_dependent_closure_inner(
    canon_dir: &Path,
    edits: &[String],
    is_untrusted: bool,
    strict_graph: bool,
) -> Result<ProjectDependentClosure> {
    let cfg = crate::module_builder::resolve_project_config_with_trust(canon_dir, is_untrusted)?;
    let roots = package_source_roots(canon_dir, &cfg.root_pkg);
    let root_base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
    let edited: HashSet<PathBuf> = edits
        .iter()
        .map(|e| canon_dir.join(e))
        .map(|p| p.canonicalize().unwrap_or(p))
        .collect();
    let assurance = if !is_untrusted {
        let allowed = splitter::allowed_axioms();
        crate::module_builder::discover_trusted_assurance_surface(
            canon_dir,
            &cfg.root_pkg,
            &allowed,
        )
    } else {
        crate::module_builder::TrustedAssuranceSurface::default()
    };
    let mut dag_seeds: Vec<String> =
        cfg.root_pkg
            .libs
            .iter()
            // A library whose own `srcDir` the gate refused (riemann-hypothesis' `Challenge`,
            // `srcDir = ".."`) is not seeded: its roots cannot be located, one unresolvable seed
            // failed the whole DAG and `impact` fell back to invalidating the project (#792). Its
            // files are discovered as standalone modules and their imports tracked. Any other
            // expansion error (a missing root beside present ones, an unreadable glob directory)
            // still fails the strict closure (B02-04), so no valid sibling root is dropped.
            .filter(|l| !l.src_dir_refused)
            .filter(|l| {
                let excluded = assurance.lib_names.contains(&l.name)
                    || crate::module_builder::lib_sources_all_excluded_by_cli(&cfg.root_pkg, l);
                !excluded
                    || crate::module_builder::expand_lib_configured_modules(&cfg.root_pkg, l)
                        .is_ok_and(|pairs| {
                            pairs.iter().any(|(_, p)| {
                                edited.contains(&p.canonicalize().unwrap_or_else(|_| p.clone()))
                            })
                        })
            })
            .map(|l| format!("@{}/{}", root_base, l.name))
            .collect();
    let mut lake_seeds: Vec<String> = cfg
        .root_pkg
        .libs
        .iter()
        .filter(|l| dag_seeds.contains(&format!("@{}/{}", root_base, l.name)))
        .map(|l| l.name.clone())
        .collect();
    for exe in &cfg.root_pkg.exes {
        if assurance.exe_names.contains(&exe.name)
            || crate::module_builder::exe_source_excluded_by_cli(&cfg.root_pkg, exe)
        {
            let exe_edited =
                crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &exe.root)
                    .is_some_and(|spec| {
                        edited.contains(&spec.src_path.canonicalize().unwrap_or(spec.src_path))
                    });
            if !exe_edited {
                continue;
            }
        }
        let exe_dag_target = format!("@{}/{}:default", root_base, exe.name);
        if !dag_seeds.contains(&exe_dag_target) {
            dag_seeds.push(exe_dag_target);
        }
        let exe_lake_target = format!("@{}/{}:exe", root_base, exe.name);
        if !lake_seeds.contains(&exe_lake_target) {
            lake_seeds.push(exe_lake_target);
        }
    }
    let mut deleted = Vec::new();
    for e in edited.iter().filter(|e| !e.exists()) {
        for r in &roots {
            if let Ok(rel) = e.strip_prefix(r) {
                let m = crate::module_builder::rel_slash_to_module_name(&rel.with_extension("").to_string_lossy());
                if !m.is_empty() && !deleted.contains(&m) {
                    deleted.push(m);
                }
            }
        }
    }
    let matches_deleted = |dep: &str| -> bool {
        deleted
            .iter()
            .any(|x| dep == x || x.ends_with(&format!(".{}", dep)))
    };

    let mut dag_opt = if is_untrusted || strict_graph {
        Some(crate::module_builder::build_module_dag_with_trust(
            &cfg,
            &dag_seeds,
            is_untrusted,
        )?)
    } else {
        crate::module_builder::build_module_dag_with_trust(&cfg, &dag_seeds, false).ok()
    };
    let mut standalone_all = discover_standalone_project_modules(
        canon_dir,
        &cfg,
        dag_opt.as_ref(),
        &edited,
        is_untrusted,
        strict_graph,
    )?;
    if !is_untrusted && !assurance.mod_names.is_empty() {
        standalone_all
            .retain(|m, s| !assurance.mod_names.contains(m) || edited.contains(&s.src_path));
    }
    // If any non-excluded standalone module imports a root-package module that was skipped from
    // initial `dag_seeds` (e.g. a CLI-excluded library acting as a bridge between an edited root
    // module and a non-excluded standalone file), seed `+<Mod>` into `dag_seeds` and rebuild the
    // DAG so the full transitive dependency chain stays intact and audited.
    if let Some(ref dag) = dag_opt {
        let mut bridge_seeds: Vec<String> = Vec::new();
        for spec in standalone_all.values() {
            for imp in &spec.imports {
                if !dag.nodes.contains_key(imp)
                    && !standalone_all.contains_key(imp)
                    && crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, imp)
                        .is_some()
                {
                    let target = format!("+{imp}");
                    if !dag_seeds.contains(&target) && !bridge_seeds.contains(&target) {
                        bridge_seeds.push(target);
                    }
                }
            }
        }
        if !bridge_seeds.is_empty() {
            dag_seeds.extend(bridge_seeds);
            dag_opt = if is_untrusted || strict_graph {
                Some(crate::module_builder::build_module_dag_with_trust(
                    &cfg,
                    &dag_seeds,
                    is_untrusted,
                )?)
            } else {
                crate::module_builder::build_module_dag_with_trust(&cfg, &dag_seeds, false).ok()
            };
        }
    }

    if let Some(dag) = dag_opt {
        let edited_dag_modules: Vec<String> = dag
            .nodes
            .iter()
            .filter(|(_, n)| {
                edited.contains(&n.src_path.canonicalize().unwrap_or(n.src_path.clone()))
            })
            .map(|(m, _)| m.clone())
            .collect();
        let mut dag_closure: std::collections::BTreeSet<String> =
            edited_dag_modules.iter().cloned().collect();
        let mut standalone_closure: std::collections::BTreeSet<String> = standalone_all
            .iter()
            .filter(|(_, s)| edited.contains(&s.src_path))
            .map(|(m, _)| m.clone())
            .collect();

        let mut changed = true;
        while changed {
            changed = false;
            for (m, n) in &dag.nodes {
                if !dag_closure.contains(m)
                    && n.direct_dag_deps.iter().any(|d| {
                        dag_closure.contains(d)
                            || standalone_closure.contains(d)
                            || matches_deleted(d)
                    })
                {
                    dag_closure.insert(m.clone());
                    changed = true;
                }
            }
            for (m, s) in &standalone_all {
                if !standalone_closure.contains(m)
                    && s.imports.iter().any(|d| {
                        dag_closure.contains(d)
                            || standalone_closure.contains(d)
                            || matches_deleted(d)
                    })
                {
                    standalone_closure.insert(m.clone());
                    changed = true;
                }
            }
        }
        // Also pull in any upstream standalone module transitively imported by a standalone module in the closure,
        // so standalone elaboration always has `.olean`s for upstream standalone imports.
        let mut up_changed = true;
        while up_changed {
            up_changed = false;
            let current: Vec<String> = standalone_closure.iter().cloned().collect();
            for m in current {
                if let Some(spec) = standalone_all.get(&m) {
                    for imp in &spec.imports {
                        if standalone_all.contains_key(imp)
                            && standalone_closure.insert(imp.clone())
                        {
                            up_changed = true;
                        }
                    }
                }
            }
        }
        let files: Vec<PathBuf> = dag_closure
            .iter()
            .filter_map(|m| dag.nodes.get(m).map(|n| n.src_path.clone()))
            .collect();
        let standalone_specs =
            topologically_order_standalone_modules(&standalone_all, &standalone_closure)?;
        Ok(ProjectDependentClosure {
            cfg,
            dag: Some(dag),
            dag_seeds,
            lake_seeds,
            edited_dag_modules,
            deleted_modules: deleted,
            dag_modules: Some(dag_closure.into_iter().collect()),
            dag_files: Some(files),
            standalone_all,
            standalone_modules: standalone_specs,
        })
    } else {
        let standalone_closure: std::collections::BTreeSet<String> =
            standalone_all.keys().cloned().collect();
        let standalone_specs =
            topologically_order_standalone_modules(&standalone_all, &standalone_closure)?;
        Ok(ProjectDependentClosure {
            cfg,
            dag: None,
            dag_seeds,
            lake_seeds,
            edited_dag_modules: Vec::new(),
            deleted_modules: deleted,
            dag_modules: None,
            dag_files: None,
            standalone_all,
            standalone_modules: standalone_specs,
        })
    }
}

/// Partition `standalone_modules` into topological compilation waves using `spec.imports`
/// restricted to the slice. Fails closed on duplicate module names, self-imports, or import cycles.
pub(super) fn partition_standalone_modules_into_waves<'a>(
    standalone_modules: &'a [StandaloneModuleSpec],
) -> Result<Vec<Vec<&'a StandaloneModuleSpec>>> {
    let mut remaining: BTreeMap<&'a str, &'a StandaloneModuleSpec> = BTreeMap::new();
    for spec in standalone_modules {
        anyhow::ensure!(
            remaining
                .insert(spec.module_name.as_str(), spec)
                .is_none(),
            "Duplicate standalone module `{}` in standalone re-check set",
            spec.module_name
        );
        anyhow::ensure!(
            !spec.imports.iter().any(|dep| dep == &spec.module_name),
            "Module import cycle detected: {} -> {}",
            spec.module_name,
            spec.module_name
        );
    }
    let mut waves: Vec<Vec<&'a StandaloneModuleSpec>> = Vec::new();
    while !remaining.is_empty() {
        let ready: Vec<&'a str> = remaining
            .iter()
            .filter(|(name, spec)| {
                !spec
                    .imports
                    .iter()
                    .any(|dep| dep.as_str() != **name && remaining.contains_key(dep.as_str()))
            })
            .map(|(name, _)| *name)
            .collect();
        anyhow::ensure!(
            !ready.is_empty(),
            "Module import cycle detected among standalone Lean files: {:?}",
            remaining.keys().collect::<Vec<_>>()
        );
        let mut wave = Vec::with_capacity(ready.len());
        for name in ready {
            let spec = remaining.remove(name).expect("ready module present");
            wave.push(spec);
        }
        waves.push(wave);
    }
    Ok(waves)
}

/// Bounded worker count for a standalone compilation wave: reads `TURBO_LEAN_JOBS` (>= 1),
/// capped by host CPU count and available memory divided by 4 GiB.
pub(super) fn standalone_recheck_worker_count(wave_len: usize) -> usize {
    if wave_len <= 1 {
        return 1;
    }
    let cpu_cap = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .max(1);
    let mem_cap = crate::shm_cache::MemoryBudgetGovernor::detect()
        .recommended_parallel_workers(4096)
        .max(1);
    let host_cap = cpu_cap.min(mem_cap).max(1);
    let env_jobs = std::env::var("TURBO_LEAN_JOBS")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n > 0);
    let limit = match env_jobs {
        Some(j) => j.min(host_cap).max(1),
        None => host_cap,
    };
    wave_len.min(limit).max(1)
}

/// Publish one staged standalone module's `.olean` and sidecars from `work_dir` into
/// `olean_out_dir` at a wave barrier, clearing stale outputs first and rejecting symlinks.
fn publish_staged_standalone_artifacts(
    work_dir: &Path,
    olean_out_dir: &Path,
    module_name: &str,
) -> Result<()> {
    const ALL_SUFFIXES: [&str; 5] = [".olean", ".olean.server", ".olean.private", ".ilean", ".ir"];
    const SIDECAR_SUFFIXES: [&str; 4] = [".olean.server", ".olean.private", ".ilean", ".ir"];

    let rel_slash = crate::module_builder::module_name_to_rel_slash(module_name);
    let staged_olean = work_dir.join(format!("{rel_slash}.olean"));
    let meta = fs::symlink_metadata(&staged_olean).with_context(|| {
        format!("Standalone compilation produced no `.olean` for `{module_name}`")
    })?;
    anyhow::ensure!(
        !meta.file_type().is_symlink() && meta.file_type().is_file() && meta.len() > 0,
        "Standalone `.olean` for `{module_name}` is missing, empty, or a symlink"
    );
    for suffix in ALL_SUFFIXES {
        let _ = fs::remove_file(olean_out_dir.join(format!("{rel_slash}{suffix}")));
    }
    let published_olean = olean_out_dir.join(format!("{rel_slash}.olean"));
    if let Some(parent) = published_olean.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::copy(&staged_olean, &published_olean)?;
    for suffix in SIDECAR_SUFFIXES {
        let side_src = work_dir.join(format!("{rel_slash}{suffix}"));
        if let Ok(sm) = fs::symlink_metadata(&side_src) {
            if !sm.file_type().is_symlink() && sm.file_type().is_file() {
                let side_dst = olean_out_dir.join(format!("{rel_slash}{suffix}"));
                let _ = fs::copy(&side_src, &side_dst);
            }
        }
    }
    Ok(())
}

pub(super) fn topologically_order_standalone_modules(
    all_standalone: &BTreeMap<String, StandaloneModuleSpec>,
    selected: &std::collections::BTreeSet<String>,
) -> Result<Vec<StandaloneModuleSpec>> {
    let mut remaining: BTreeMap<String, StandaloneModuleSpec> = selected
        .iter()
        .filter_map(|m| all_standalone.get(m).map(|s| (m.clone(), s.clone())))
        .collect();
    let mut ordered = Vec::with_capacity(remaining.len());
    while !remaining.is_empty() {
        let ready: Vec<String> = remaining
            .iter()
            .filter(|(name, spec)| {
                !spec
                    .imports
                    .iter()
                    .any(|dep| dep != *name && remaining.contains_key(dep))
            })
            .map(|(name, _)| name.clone())
            .collect();
        anyhow::ensure!(
            !ready.is_empty(),
            "Module import cycle detected among standalone Lean files: {:?}",
            remaining.keys().collect::<Vec<_>>()
        );
        for name in ready {
            let spec = remaining.remove(&name).expect("ready module present");
            anyhow::ensure!(
                !spec.imports.iter().any(|dep| dep == &spec.module_name),
                "Module import cycle detected: {} -> {}",
                spec.module_name,
                spec.module_name
            );
            ordered.push(spec);
        }
    }
    Ok(ordered)
}

pub struct StandaloneOleanOverlay {
    pub olean_dir: PathBuf,
    pub(super) _scratch: crate::check::PrivateScratchDir,
}

/// #441: per-module compile timeout for the standalone re-check phase. Delegates to
/// `module_compile_timeout_secs` so `TURBO_LEAN_MODULE_TIMEOUT_SECS` (and the untrusted-mode
/// clamp) governs it instead of a hard-coded 300 s.
pub(super) fn standalone_recheck_compile_timeout(is_untrusted: bool) -> std::time::Duration {
    std::time::Duration::from_secs(crate::module_builder::module_compile_timeout_secs(
        is_untrusted,
    ))
}

/// #442: module-relative stem for every artifact that participates in the standalone re-check
/// `.olean` tree. Lean 4.31+ module-system imports resolve `<Mod>.ir` IR data files next to their
/// `.olean` on `LEAN_PATH`, so `.ir` files must be merged alongside the artifact-set suffixes or
/// re-checked imports fail with `missing IR data file`.
pub(super) fn standalone_olean_tree_rel_stem(rel: &str) -> Option<String> {
    const SUFFIXES: [&str; 5] = [".olean.server", ".olean.private", ".olean", ".ilean", ".ir"];
    // Only the final path component carries the extension; match it at a true extension
    // boundary (the whole trailing suffix, e.g. `Base.ir.sig` is NOT a `.ir` artifact).
    let (dir, file) = match rel.rfind(['/', '\\']) {
        Some(i) => (&rel[..=i], &rel[i + 1..]),
        None => ("", rel),
    };
    let stem = SUFFIXES.iter().find_map(|s| file.strip_suffix(s))?;
    // A boundary needs a non-empty module stem (`Up/.ir` is a dotfile, not `Up`'s IR) that is not
    // itself an artifact name (`Base.olean.ir` / `Base.ir.ir` are foreign files).
    if stem.is_empty() || stem.ends_with('.') || SUFFIXES.iter().any(|s| stem.ends_with(s)) {
        return None;
    }
    Some(format!("{dir}{stem}"))
}

/// #483.2 / #339 (P10): error raised by a frozen-cone (`--no-rebuild-upstream`) leaf worker
/// instead of rebuilding or deleting any stale upstream import.
pub(super) fn frozen_cone_stale_upstream_error(stale: &[String]) -> String {
    format!(
        "--no-rebuild-upstream (--frozen-cone): upstream import(s) stale or missing: {}; refusing to trigger an upstream rebuild or delete upstream `.olean`s. Materialize upstream `.olean`s from the CAS or build upstream first.",
        stale.join(", ")
    )
}

/// #483.2 / #339 (P10): whether a CAS-installed hardlinked `.olean` may bypass mtime ordering
/// under `--no-rebuild-upstream`. Fails closed unless the current source hash is known
/// (`cur_hash` is `None` for a symlinked `.lean` refused under `O_NOFOLLOW` or on a read error,
/// in which case `manifest_stale` is vacuously `false`) AND equals the manifest entry's hash.
pub(super) fn cas_hardlink_content_fresh_decision(
    no_rebuild_upstream: bool,
    olean_present: bool,
    olean_is_cas_hardlink: bool,
    identity_stale: bool,
    manifest_stale: bool,
    cur_hash: Option<&str>,
    manifest_src_hash: Option<&str>,
) -> bool {
    no_rebuild_upstream
        && olean_present
        && olean_is_cas_hardlink
        && !identity_stale
        && !manifest_stale
        && match (cur_hash, manifest_src_hash) {
            (Some(cur), Some(recorded)) => !cur.is_empty() && cur == recorded,
            _ => false,
        }
}

/// #440: device id of `path` on unix (`None` when it cannot be determined). A not-yet-created
/// candidate directory reports the device of its nearest existing ancestor (where it would be
/// created).
pub(crate) fn fs_device_id(path: &Path) -> Option<u64> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let mut cur = Some(path);
        while let Some(p) = cur {
            match fs::metadata(p) {
                Ok(m) => return Some(m.dev()),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => cur = p.parent(),
                Err(_) => return None,
            }
        }
        None
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        None
    }
}

/// #440: pick the staging base for the standalone re-check so populating `olean_out_dir` never
/// falls back to copying: `store.fast_staging_dir()` is RAM-backed `/dev/shm`, and when the
/// workspace `.olean` trees live on another filesystem every `fs::hard_link` fails with EXDEV and
/// `merge_pkg_oleans_into_staging` would copy multi-GiB dependency trees into RAM. When the
/// preferred base cannot hardlink the sources, the first fallback sharing a source device wins;
/// when no candidate shares it (or devices are undeterminable), the preferred base is kept and
/// the per-file copy fallback remains as the last resort.
pub(crate) fn choose_same_fs_staging_base_with(
    preferred: &Path,
    source_dirs: &[PathBuf],
    fallbacks: &[PathBuf],
    device_of: &dyn Fn(&Path) -> Option<u64>,
) -> PathBuf {
    let Some(src_dev) = source_dirs.iter().find_map(|d| device_of(d)) else {
        return preferred.to_path_buf();
    };
    if device_of(preferred) == Some(src_dev) {
        return preferred.to_path_buf();
    }
    fallbacks
        .iter()
        .find(|f| device_of(f) == Some(src_dev))
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| preferred.to_path_buf())
}

/// #440: per-UID private staging subdirectory under `std::env::temp_dir()` so the standalone
/// re-check never stages directly inside shared sticky `/tmp` (`0o1777`).
pub(crate) fn private_temp_staging_candidate() -> PathBuf {
    #[cfg(unix)]
    let uid = unsafe { libc::geteuid() };
    #[cfg(not(unix))]
    let uid = 0u32;
    std::env::temp_dir().join(format!("turbo-lean-staging-{uid}"))
}

/// #440: ordered same-filesystem staging candidates for the standalone re-check. The turbo
/// store's own `staging` dir comes first, then a per-UID private subdirectory under the system
/// temp dir (`turbo-lean-staging-<uid>`), then a private scratch dir under the root package's
/// `.lake` — never inside `lib/lean` (it would shadow `LEAN_PATH` resolution) and only when
/// `.lake` may be written (`lake_scratch` is `None` under `--no-auto-worktree-link` / preserved
/// `.lake` snapshots). Each candidate is accepted by [`choose_same_fs_staging_base_with`] only
/// when its `st_dev` matches the source `.olean` trees.
pub(crate) fn same_fs_staging_candidates(
    store_root: &Path,
    lake_scratch: Option<&Path>,
) -> Vec<PathBuf> {
    let mut out = vec![store_root.join("staging"), private_temp_staging_candidate()];
    out.extend(lake_scratch.map(Path::to_path_buf));
    out
}

/// #440: ensure `dir` exists as a non-symlink directory owned by the current UID with mode
/// `0o700` before passing it to `PrivateScratchDir::create`. Creates missing directories with
/// `0o700` and tightens an existing owner-owned permissive directory (e.g. `0o755` under default
/// `umask 022`) via fd-bound `fchmod`, while rejecting symlinks, non-directories, foreign-owned
/// directories, and raw root / shared `temp_dir()` paths.
pub(crate) fn ensure_private_dir(dir: &Path) -> Result<()> {
    let normalized: PathBuf = dir.components().collect();
    if normalized.as_os_str().is_empty()
        || normalized == Path::new(".")
        || normalized.parent().is_none()
    {
        anyhow::bail!(
            "Refusing to use empty, relative `.`, or root directory `{}` as private staging base",
            dir.display()
        );
    }
    let temp_dir: PathBuf = std::env::temp_dir().components().collect();
    if normalized == temp_dir
        || fs::canonicalize(&temp_dir)
            .ok()
            .zip(fs::canonicalize(&normalized).ok())
            .is_some_and(|(t, n)| t == n)
    {
        anyhow::bail!(
            "Refusing to use shared temp directory `{}` directly as private staging base",
            dir.display()
        );
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};

        match fs::symlink_metadata(&normalized) {
            Ok(sym) => {
                if sym.file_type().is_symlink() || !sym.file_type().is_dir() {
                    anyhow::bail!(
                        "Refusing to use non-directory or symlink `{}` as private staging base",
                        dir.display()
                    );
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                let mut builder = fs::DirBuilder::new();
                builder.recursive(true).mode(0o700);
                match builder.create(&normalized) {
                    Ok(()) => {}
                    Err(ce) if ce.kind() == std::io::ErrorKind::AlreadyExists => {}
                    Err(ce) => {
                        return Err(ce).with_context(|| {
                            format!("Failed to create private staging base `{}`", dir.display())
                        });
                    }
                }
            }
            Err(e) => {
                return Err(e).with_context(|| {
                    format!("Failed to inspect private staging base `{}`", dir.display())
                });
            }
        }

        let mut opts = fs::OpenOptions::new();
        opts.read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_DIRECTORY);
        let dir_f = opts.open(&normalized).with_context(|| {
            format!(
                "Failed to open private staging base `{}` with O_NOFOLLOW|O_DIRECTORY",
                dir.display()
            )
        })?;
        let meta = dir_f
            .metadata()
            .with_context(|| format!("Failed to stat private staging base `{}`", dir.display()))?;
        let lmeta = fs::symlink_metadata(&normalized)
            .with_context(|| format!("Failed to lstat private staging base `{}`", dir.display()))?;
        if lmeta.file_type().is_symlink()
            || !lmeta.file_type().is_dir()
            || !meta.file_type().is_dir()
            || lmeta.dev() != meta.dev()
            || lmeta.ino() != meta.ino()
        {
            anyhow::bail!(
                "Private staging base `{}` failed nofollow inode verification",
                dir.display()
            );
        }

        let euid = unsafe { libc::geteuid() };
        if meta.uid() != euid {
            anyhow::bail!(
                "Private staging base `{}` is not owned by current uid ({})",
                dir.display(),
                euid
            );
        }
        if (meta.mode() & 0o777) != 0o700 {
            dir_f
                .set_permissions(fs::Permissions::from_mode(0o700))
                .with_context(|| {
                    format!(
                        "Failed to tighten permissions to 0700 on private staging base `{}`",
                        dir.display()
                    )
                })?;
            let after = dir_f.metadata().with_context(|| {
                format!(
                    "Failed to re-stat private staging base `{}` after chmod",
                    dir.display()
                )
            })?;
            if after.uid() != euid || (after.mode() & 0o777) != 0o700 {
                anyhow::bail!(
                    "Private staging base `{}` did not retain 0700 owner-only permissions",
                    dir.display()
                );
            }
        }
        let lmeta_after = fs::symlink_metadata(&normalized).with_context(|| {
            format!("Failed to re-lstat private staging base `{}`", dir.display())
        })?;
        if lmeta_after.file_type().is_symlink()
            || !lmeta_after.file_type().is_dir()
            || lmeta_after.dev() != meta.dev()
            || lmeta_after.ino() != meta.ino()
        {
            anyhow::bail!(
                "Private staging base `{}` changed during permission hardening",
                dir.display()
            );
        }
        Ok(())
    }
    #[cfg(not(unix))]
    {
        fs::create_dir_all(&normalized).with_context(|| {
            format!("Failed to create private staging base `{}`", dir.display())
        })?;
        Ok(())
    }
}

/// Filesystem-backed counterpart of [`choose_same_fs_staging_base_with`] used by the standalone
/// re-check: an explicit `TURBO_LEAN_STAGING_DIR` is honored verbatim, otherwise the fast staging
/// dir is kept only when it can hardlink the workspace `.olean` trees, else the first
/// [`same_fs_staging_candidates`] entry sharing the sources' device is used; when none matches,
/// the preferred base is kept (per-file copy fallback).
pub(crate) fn choose_same_fs_staging_base(
    preferred: &Path,
    source_dirs: &[PathBuf],
    store_root: &Path,
    lake_scratch: Option<&Path>,
) -> PathBuf {
    if std::env::var_os("TURBO_LEAN_STAGING_DIR").is_some() {
        return preferred.to_path_buf();
    }
    let fallbacks = same_fs_staging_candidates(store_root, lake_scratch);
    // Only existing `.olean` trees define the source device (a missing dependency build dir
    // would otherwise report its ancestor's device).
    let existing_sources: Vec<PathBuf> =
        source_dirs.iter().filter(|d| d.is_dir()).cloned().collect();
    choose_same_fs_staging_base_with(preferred, &existing_sources, &fallbacks, &fs_device_id)
}

/// #483.2 / #339 (P10): workspace imports of `cfg` whose expected `.olean` artifact is missing on
/// disk, paired with the path a rebuild would produce (cheap: config + stat only, no hashing).
pub(super) fn missing_target_import_oleans(
    cfg: &crate::module_builder::ProjectConfig,
    imports: &[String],
) -> Vec<(String, PathBuf)> {
    let lib_lean_dir = cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir);
    imports
        .iter()
        .filter_map(|m| {
            let rel = crate::module_builder::module_name_to_rel_slash(m);
            let olean = if let Some(spec) =
                crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, m)
            {
                spec.build_lib_lean_dir.join(format!("{}.olean", rel))
            } else {
                let mut found = None;
                for dp in &cfg.dep_pkgs {
                    if let Some(spec) =
                        crate::module_builder::resolve_importable_module_in_package(dp, false, m)
                    {
                        found = Some(spec.build_lib_lean_dir.join(format!("{}.olean", rel)));
                        break;
                    }
                }
                found.unwrap_or_else(|| lib_lean_dir.join(format!("{}.olean", rel)))
            };
            (!olean.is_file()).then(|| (m.clone(), olean))
        })
        .collect()
}

/// #442/#440: merge target-owned `.olean` artifacts (including Lean 4.31+ `.ir` data files) from
/// `pkg`'s Lake build tree into `dst_dir` by hard link (copy fallback; always copying when
/// `preserve_lake` is active so `.lake` link counts and `ctime` stay untouched).
#[allow(clippy::too_many_arguments)]
pub(super) fn merge_pkg_oleans_into_staging(
    pkg: &crate::module_builder::PackageConfig,
    is_root: bool,
    dst_dir: &Path,
    preserve_lake: bool,
    standalone_names: &HashSet<&str>,
    is_untrusted: bool,
    verified_target_modules: Option<&HashSet<String>>,
) -> Result<()> {
    let pkg_preserve_lake = preserve_lake || worktree_auto_link_disabled(&pkg.pkg_root);
    let src_dir = pkg.build_root().join(&pkg.lean_lib_dir);
    if !src_dir.is_dir() {
        return Ok(());
    }
    let mut stack = vec![(src_dir.clone(), dst_dir.to_path_buf())];
    while let Some((cur_src, cur_dst)) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur_src) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            let Ok(meta) = fs::symlink_metadata(&p) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            let dst_p = cur_dst.join(entry.file_name());
            if meta.file_type().is_dir() {
                stack.push((p, dst_p));
            } else if meta.file_type().is_file() {
                let base_rel = if let Ok(r) = p.strip_prefix(&src_dir) {
                    standalone_olean_tree_rel_stem(&r.to_string_lossy())
                } else {
                    None
                };
                let Some(rel_no_ext) = base_rel else {
                    continue;
                };
                let mod_name = crate::module_builder::format_lean_module_name_from_parts(
                    Path::new(&rel_no_ext)
                        .components()
                        .filter_map(|c| c.as_os_str().to_str()),
                );
                if mod_name.is_empty()
                    || standalone_names.contains(mod_name.as_str())
                    || crate::module_builder::resolve_importable_module_in_package(pkg, is_root, &mod_name)
                        .is_none()
                    || (is_untrusted
                        && !verified_target_modules
                            .is_some_and(|allowed| allowed.contains(mod_name.as_str())))
                {
                    continue;
                }
                if dst_p.exists() {
                    continue;
                }
                if let Some(parent) = dst_p.parent() {
                    fs::create_dir_all(parent)?;
                }
                if pkg_preserve_lake || fs::hard_link(&p, &dst_p).is_err() {
                    fs::copy(&p, &dst_p)?;
                }
            }
        }
    }
    Ok(())
}

fn is_importable_pkg_module(cfg: &crate::module_builder::ProjectConfig, m: &str) -> bool {
    crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, m).is_some()
        || cfg.dep_pkgs.iter().any(|dp| crate::module_builder::resolve_importable_module_in_package(dp, false, m).is_some())
}

fn collect_standalone_pkg_imports(
    cfg: &crate::module_builder::ProjectConfig,
    standalone_names: &HashSet<&str>,
    specs: &[StandaloneModuleSpec],
) -> Vec<String> {
    let mut out: Vec<String> = specs.iter()
        .flat_map(|s| s.imports.iter())
        .filter(|m| !standalone_names.contains(m.as_str()) && is_importable_pkg_module(cfg, m))
        .cloned()
        .collect();
    out.sort();
    out.dedup();
    out
}

fn verify_untrusted_standalone_import_site(cfg: &crate::module_builder::ProjectConfig, imp: &str) -> Result<()> {
    if crate::module_builder::resolve_importable_module_in_package(&cfg.root_pkg, true, imp).is_some() {
        return Ok(());
    }
    anyhow::ensure!(
        crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, imp).is_none(),
        "Non-importable executable root `{imp}` cannot be imported: fail-closed"
    );
    anyhow::ensure!(
        matches!(crate::module_builder::resolve_import_site(cfg, imp), crate::module_builder::ImportSite::Toolchain | crate::module_builder::ImportSite::Module(_)),
        "unidentified or shadowed prebuilt module {imp}"
    );
    Ok(())
}

fn verify_untrusted_standalone_imported_oleans(
    cfg: &crate::module_builder::ProjectConfig,
    base_lp: &str,
    standalone_names: &HashSet<&str>,
    seed_imports: &[String],
) -> Result<()> {
    let mut dirs: Vec<PathBuf> = std::env::split_paths(base_lp).collect();
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() && !dirs.contains(&cfg.toolchain_lib_lean) {
        dirs.push(cfg.toolchain_lib_lean.clone());
    }
    let allowed = splitter::allowed_axioms();
    let (mut seen, mut worklist) = (HashSet::new(), seed_imports.to_vec());
    while let Some(m) = worklist.pop() {
        if standalone_names.contains(m.as_str()) || !seen.insert(m.clone()) {
            continue;
        }
        verify_untrusted_standalone_import_site(cfg, &m)?;
        let Some(path) = crate::module_builder::resolve_olean_along_search_dirs(&dirs, &m) else {
            anyhow::bail!("missing or shadowed standalone import {m}");
        };
        if !crate::module_builder::is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &path) {
            crate::module_builder::verify_imported_package_module_source_hygiene(cfg, &m, &path, &allowed)?;
            let (imps, _) = crate::module_builder::read_olean_binary_imports_cached(&path)?;
            worklist.extend(imps.into_iter().map(|i| i.module));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_and_audit_standalone_modules(
    store_opt: Option<&TurboStore>,
    canon_dir: &Path,
    standalone_modules: &[StandaloneModuleSpec],
    is_untrusted: bool,
    verified_target_modules: Option<&HashSet<String>>,
    rev: Option<&str>,
    retain_oleans: bool,
    allow_sorry: bool,
) -> Result<(Vec<PathBuf>, Option<StandaloneOleanOverlay>)> {
    if standalone_modules.is_empty() {
        return Ok((Vec::new(), None));
    }
    let mut ephemeral_store_dir: Option<PathBuf> = None;
    struct EphemeralDirGuard(Option<PathBuf>);
    impl Drop for EphemeralDirGuard {
        fn drop(&mut self) {
            if let Some(ref p) = self.0 {
                let _ = fs::remove_dir_all(p);
            }
        }
    }
    let owned_store: Option<TurboStore> = if store_opt.is_none() {
        let dir = std::env::temp_dir().join(format!(
            "turbo_standalone_store_{}_{}",
            std::process::id(),
            pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        ephemeral_store_dir = Some(dir.clone());
        Some(TurboStore::open(Some(&dir))?)
    } else {
        None
    };
    let _ephemeral_guard = EphemeralDirGuard(ephemeral_store_dir);
    let store: &TurboStore = match store_opt {
        Some(s) => s,
        None => owned_store.as_ref().expect("owned store initialized"),
    };

    let cfg = crate::module_builder::resolve_project_config_with_trust(canon_dir, is_untrusted)?;
    let standalone_names: HashSet<&str> = standalone_modules
        .iter()
        .map(|s| s.module_name.as_str())
        .collect();
    let standalone_files: Vec<PathBuf> = standalone_modules
        .iter()
        .map(|s| s.src_path.clone())
        .collect();

    if !is_untrusted {
        let target_imports = collect_standalone_pkg_imports(&cfg, &standalone_names, standalone_modules);
        // #483.2 / #339 (P10): a frozen-cone leaf worker must fail fast (<2s: config resolve +
        // stat only, no hashing, no Lake) naming the missing upstream `.olean`, instead of
        // silently triggering a multi-hour upstream rebuild below.
        if crate::module_builder::no_rebuild_upstream_enabled() {
            let missing = missing_target_import_oleans(&cfg, &target_imports);
            if !missing.is_empty() {
                anyhow::bail!(
                    "--no-rebuild-upstream (--frozen-cone): missing upstream `.olean` artifact(s): {}; refusing to trigger an upstream rebuild",
                    missing
                        .iter()
                        .map(|(m, p)| format!("{m} ({})", p.display()))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
        }
        if worktree_auto_link_disabled(canon_dir) {
            ensure_project_imports_fresh_for_check(canon_dir, &standalone_files)?;
        } else {
            ensure_project_imports_fresh_for_check(canon_dir, &standalone_files)?;
            let missing_target_imports = missing_target_import_oleans(&cfg, &target_imports);
            if !missing_target_imports.is_empty() {
                let names: Vec<String> = missing_target_imports
                    .iter()
                    .map(|(m, _)| m.clone())
                    .collect();
                let targets = lake_refresh_targets(canon_dir, &names);
                lake_build_modules(canon_dir, &targets, rev)?;
            }
        }
        if allow_sorry {
            let mut allowed = splitter::allowed_axioms();
            if !allowed.iter().any(|a| a == "sorryAx") {
                allowed.push("sorryAx".to_string());
            }
            crate::module_builder::ensure_imported_oleans_replayed_with_roots_and_axioms(
                store,
                canon_dir,
                &standalone_files,
                &target_imports,
                &allowed,
            )?;
        } else {
            ensure_modules_and_imports_replayed(
                store,
                canon_dir,
                &standalone_files,
                &target_imports,
            )?;
        }
    }

    // Elaborate standalone modules in topological order into an isolated staging directory outside `.lake`
    // (preserving `--no-auto-worktree-link` worktrees) and run Stage 1C / kernel replay over the outputs.
    // #440: keep the staging base on the workspace `.olean` trees' filesystem when the fast
    // `/dev/shm` staging dir would force every `fs::hard_link` into a multi-GiB cross-device copy.
    let root_build_dir = cfg.root_pkg.build_root().join(&cfg.root_pkg.lean_lib_dir);
    let mut merge_source_dirs: Vec<PathBuf> = cfg
        .dep_pkgs
        .iter()
        .map(|dp| dp.build_root().join(&dp.lean_lib_dir))
        .collect();
    // Root `.olean` tree first: it defines the workspace device the staging base must match.
    merge_source_dirs.insert(0, root_build_dir.clone());
    // Never stage inside `.lake` when it must stay untouched (`--no-auto-worktree-link`).
    let lake_scratch = (!worktree_auto_link_disabled(canon_dir)).then(|| {
        cfg.root_pkg.build_root().join("turbo_recheck_staging")
    });
    let staging_base = choose_same_fs_staging_base(
        &store.fast_staging_dir(),
        &merge_source_dirs,
        &store.root,
        lake_scratch.as_deref(),
    );
    ensure_private_dir(&staging_base)?;
    let scratch = crate::check::PrivateScratchDir::create(&staging_base, "standalone_recheck")?;
    let staging_dir = scratch
        .path
        .canonicalize()
        .unwrap_or_else(|_| scratch.path.clone());
    let olean_out_dir = staging_dir.join("oleans");
    fs::create_dir_all(&olean_out_dir)?;

    // #442: merge target-owned `.olean`s (and Lean 4.31+ `.ir` IR data files) into `olean_out_dir`
    // by hard link (copy fallback; always copying when `preserve_lake` is active so `.lake` link
    // counts and `ctime` stay untouched) from root/dependency `.lake/build/lib/lean` directories so
    // `olean_out_dir` can sit FIRST on `LEAN_PATH`. In Lean 4's `SearchPath.findWithExt`, a matching
    // top-level subdirectory (e.g. `TurboLean/` in `.lake/build/lib/lean`) pins module resolution
    // (`TurboLean.olean` AND `TurboLean.Spec`) to the first directory containing either `TurboLean/`
    // or `TurboLean.olean`. Merging target-owned artifacts into `olean_out_dir` lets both
    // `TurboLean.olean` and `TurboLean/Spec.olean` (and their `.ir` files) resolve cleanly without
    // touching `.lake` (preserving `--no-auto-worktree-link` snapshots) while never copying
    // unverified non-target `.olean`s.
    let preserve_lake = worktree_auto_link_disabled(canon_dir);
    let merge_pkg_oleans =
        |pkg: &crate::module_builder::PackageConfig, is_root: bool, dst_dir: &Path| -> Result<()> {
            merge_pkg_oleans_into_staging(
                pkg,
                is_root,
                dst_dir,
                preserve_lake,
                &standalone_names,
                is_untrusted,
                verified_target_modules,
            )
        };
    merge_pkg_oleans(&cfg.root_pkg, true, &olean_out_dir)?;
    for dp in &cfg.dep_pkgs {
        merge_pkg_oleans(dp, false, &olean_out_dir)?;
    }

    // #441: the per-module compile timeout follows `TURBO_LEAN_MODULE_TIMEOUT_SECS`
    // (`module_compile_timeout_secs`) instead of a hard-coded 300 s; announce the phase so
    // hung/failing standalone compiles are attributable in CI logs.
    let waves = partition_standalone_modules_into_waves(standalone_modules)?;
    let max_wave_len = waves.iter().map(Vec::len).max().unwrap_or(1);
    let max_workers = standalone_recheck_worker_count(max_wave_len);
    let compile_timeout = standalone_recheck_compile_timeout(is_untrusted);
    eprintln!(
        "[turbo-lean] standalone re-check: compiling {} standalone module(s) in {} wave(s) (workers={}), per-module timeout {}s (untrusted={})",
        standalone_modules.len(),
        waves.len(),
        max_workers,
        compile_timeout.as_secs(),
        is_untrusted
    );

    let (base_lp, ld_library_path_env) =
        crate::module_builder::build_lean_search_path(&cfg, is_untrusted);
    let combined_lp = if base_lp.is_empty() {
        olean_out_dir.to_string_lossy().to_string()
    } else {
        format!("{}:{}", olean_out_dir.display(), base_lp)
    };

    if is_untrusted {
        for spec in standalone_modules {
            let head = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
            let head = head.split('/').next().unwrap_or_default();
            anyhow::ensure!(
                crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &spec.module_name).is_none()
                    && !crate::module_builder::is_builtin_toolchain_module(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &spec.module_name)
                    && !crate::module_builder::dir_claims_module_prefix(&cfg.toolchain_lib_lean, head)
                    && !cfg.dep_pkgs.iter().any(|dp| crate::module_builder::pkg_libs_claim_module_prefix(dp, head)),
                "Standalone module `{}` shadows package or toolchain target: fail-closed", spec.module_name
            );
        }
        let seeds: Vec<String> = standalone_modules.iter().flat_map(|s| s.imports.iter().cloned()).collect();
        verify_untrusted_standalone_imported_oleans(&cfg, &base_lp, &standalone_names, &seeds)?;
        let bwrap_path = crate::module_builder::probe_bwrap_sandbox(canon_dir).ok_or_else(|| {
            anyhow::anyhow!(
                "Untrusted standalone module verification requires a working bubblewrap (`bwrap`) sandbox: fail-closed sandbox gate"
            )
        })?;
        let tc_prefix = cfg
            .toolchain_lib
            .parent()
            .filter(|p| p.is_dir() && p.is_absolute() && *p != Path::new("/"))
            .ok_or_else(|| {
                anyhow::anyhow!(
                    "Invalid toolchain prefix `{}` for bubblewrap sandbox: fail-closed sandbox gate",
                    cfg.toolchain_lib.display()
                )
            })?;
        crate::module_builder::validate_untrusted_sandbox_search_paths(
            &cfg,
            tc_prefix,
            &base_lp,
            &ld_library_path_env,
        )?;
        let compile_one_untrusted =
            |wave_idx: usize, mod_idx: usize, spec: &StandaloneModuleSpec| -> Result<PathBuf> {
                let src_text = fs::read_to_string(&spec.src_path)?;
                let split = splitter::split_lean_source(&src_text, &[]);
                anyhow::ensure!(
                    !split.hygiene.effective_has_checking_weakening(),
                    "Soundness hygiene violation in {}: {:?}",
                    spec.src_path.display(),
                    split.hygiene.disallowed_items()
                );
                anyhow::ensure!(
                    !split.hygiene.native_violation(),
                    "[TurboLean.KernelGate] native_decide/bv_decide in {} requires the base project's axiom allowlist",
                    spec.src_path.display()
                );
                crate::module_builder::reject_imported_macro_trigger_invocations_with_cfg(
                    Some(&cfg),
                    std::slice::from_ref(&spec.src_path),
                    Some(&src_text),
                    Some(&combined_lp),
                )?;
                let file_args = crate::module_builder::resolve_file_lean_args_in_package(
                    &cfg.root_pkg,
                    &spec.src_path,
                );
                crate::module_builder::validate_lean_args(&file_args)?;

                let work_dir = staging_dir.join(format!("work_w{wave_idx}_m{mod_idx}"));
                fs::create_dir_all(&work_dir)?;
                let rel_slash =
                    crate::module_builder::module_name_to_rel_slash(&spec.module_name);
                let staged_olean = work_dir.join(format!("{}.olean", rel_slash));
                if let Some(parent) = staged_olean.parent() {
                    fs::create_dir_all(parent)?;
                }

                let mut cmd = Command::new(&bwrap_path);
                cmd.args([
                    "--unshare-all",
                    "--new-session",
                    "--die-with-parent",
                    "--clearenv",
                    "--setenv",
                    "PATH",
                    "/usr/bin:/bin",
                    "--setenv",
                    "LEAN_PATH",
                    &combined_lp,
                    "--setenv",
                    "LEAN_STACK_SIZE_KB",
                    "262144",
                ]);
                if !ld_library_path_env.is_empty() {
                    cmd.args(["--setenv", "LD_LIBRARY_PATH", &ld_library_path_env]);
                }
                cmd.args(["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]);
                for sys_p in [
                    "/usr",
                    "/bin",
                    "/lib",
                    "/lib64",
                    "/etc/ld.so.cache",
                    "/etc/localtime",
                ] {
                    cmd.args(["--ro-bind-try", sys_p, sys_p]);
                }
                cmd.arg("--ro-bind").arg(tc_prefix).arg(tc_prefix);
                cmd.arg("--ro-bind")
                    .arg(&cfg.root_pkg.pkg_root)
                    .arg(&cfg.root_pkg.pkg_root);
                for dp in &cfg.dep_pkgs {
                    if !dp.pkg_root.starts_with(&cfg.root_pkg.pkg_root) {
                        cmd.arg("--ro-bind").arg(&dp.pkg_root).arg(&dp.pkg_root);
                    }
                }
                let mut plugin_boot_env = std::collections::HashMap::new();
                plugin_boot_env.insert("ELAN_TOOLCHAIN".to_string(), cfg.toolchain.clone());
                let poison_plugin = crate::zygote::resolve_stock_lean_poison_plugin(
                    &crate::shm_cache::cache_root(),
                    &cfg.lean_bin,
                    &plugin_boot_env,
                    false,
                    false,
                )?;
                cmd.arg("--ro-bind").arg(&olean_out_dir).arg(&olean_out_dir);
                if let Some(plugin_dir) = poison_plugin.as_ref().and_then(|p| p.parent()) {
                    if !plugin_dir.starts_with(&cfg.root_pkg.pkg_root)
                        && !plugin_dir.starts_with(tc_prefix)
                        && !plugin_dir.starts_with(&olean_out_dir)
                        && !plugin_dir.starts_with(&work_dir)
                    {
                        cmd.arg("--ro-bind").arg(plugin_dir).arg(plugin_dir);
                    }
                }
                cmd.arg("--bind").arg(&work_dir).arg(&work_dir);
                cmd.arg("--chdir").arg(&cfg.root_pkg.pkg_root);
                cmd.arg(&cfg.lean_bin);
                crate::module_builder::scrub_untrusted_env(&mut cmd);
                cmd.args(["-M", "4096"]);
                for arg in crate::module_builder::filter_allowed_lean_args(&file_args) {
                    cmd.arg(arg);
                }
                if let Some(ref plugin) = poison_plugin {
                    cmd.arg(format!("--plugin={}", plugin.display()));
                }
                cmd.arg("-Dwarn.sorry=true")
                    .arg("-Ddebug.skipKernelTC=false")
                    .arg(&spec.src_path)
                    .arg("-R")
                    .arg(&spec.src_root)
                    .arg("-o")
                    .arg(&staged_olean);

                let out = crate::module_builder::run_command_with_timeout(
                    &mut cmd,
                    compile_timeout,
                    true,
                )?;
                if !out.status.success() {
                    anyhow::bail!(
                        "Untrusted standalone Lean module `{}` failed compilation:\n{}\n{}",
                        spec.module_name,
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    );
                }
                let stdout_str = String::from_utf8_lossy(&out.stdout);
                let stderr_str = String::from_utf8_lossy(&out.stderr);
                if stdout_str.contains("declaration uses ")
                    || stderr_str.contains("declaration uses ")
                {
                    anyhow::bail!(
                        "Untrusted standalone module `{}` rejected due to `sorry` axiom usage",
                        spec.module_name
                    );
                }
                let meta = fs::symlink_metadata(&staged_olean).with_context(|| {
                    format!(
                        "Untrusted standalone compilation produced no `.olean` for `{}`",
                        spec.module_name
                    )
                })?;
                anyhow::ensure!(
                    !meta.file_type().is_symlink() && meta.file_type().is_file() && meta.len() > 0,
                    "Untrusted standalone `.olean` for `{}` is missing, empty, or a symlink",
                    spec.module_name
                );
                Ok(work_dir)
            };

        for (wave_idx, wave) in waves.iter().enumerate() {
            let workers = standalone_recheck_worker_count(wave.len());
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let mut results: Vec<(usize, Result<PathBuf>)> = if workers <= 1 {
                wave.iter()
                    .enumerate()
                    .map(|(i, spec)| (i, compile_one_untrusted(wave_idx, i, spec)))
                    .collect()
            } else {
                std::thread::scope(|s| {
                    let mut handles = Vec::with_capacity(workers);
                    for _ in 0..workers {
                        let next_ref = &next_idx;
                        let compile_ref = &compile_one_untrusted;
                        handles.push(s.spawn(move || {
                            let mut local = Vec::new();
                            loop {
                                let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                if i >= wave.len() {
                                    break;
                                }
                                local.push((i, compile_ref(wave_idx, i, wave[i])));
                            }
                            local
                        }));
                    }
                    let mut all = Vec::with_capacity(wave.len());
                    for h in handles {
                        all.extend(h.join().unwrap_or_else(|_| {
                            vec![(
                                usize::MAX,
                                Err(anyhow::anyhow!(
                                    "untrusted standalone compile worker panicked"
                                )),
                            )]
                        }));
                    }
                    all
                })
            };
            results.sort_by_key(|(i, _)| *i);
            let mut staged_dirs = Vec::with_capacity(wave.len());
            for (i, res) in results {
                let wd = res?;
                staged_dirs.push((i, wd));
            }
            for (i, wd) in staged_dirs {
                publish_staged_standalone_artifacts(&wd, &olean_out_dir, &wave[i].module_name)?;
            }
        }
        let mod_names: Vec<String> = standalone_modules
            .iter()
            .map(|s| s.module_name.clone())
            .collect();
        crate::zygote::audit_compiled_modules_with_zygote(
            store,
            &cfg,
            &mod_names,
            &combined_lp,
            std::slice::from_ref(&olean_out_dir),
            true,
        )
        .context(
            "Untrusted standalone module `.olean` failed in-kernel soundness & replay audit",
        )?;
    } else {
        let mut env_vars = HashMap::new();
        env_vars.insert("LEAN_PATH".to_string(), combined_lp.clone());
        if !ld_library_path_env.is_empty() {
            env_vars.insert("LD_LIBRARY_PATH".to_string(), ld_library_path_env);
        }
        let allowed = splitter::allowed_axioms();
        let assurance = crate::module_builder::discover_trusted_assurance_surface(
            canon_dir,
            &cfg.root_pkg,
            &allowed,
        );
        let compile_one_trusted =
            |wave_idx: usize, mod_idx: usize, spec: &StandaloneModuleSpec| -> Result<PathBuf> {
                let src_text = fs::read_to_string(&spec.src_path)?;
                let split = splitter::split_lean_source(&src_text, &[]);
                let canon_spec = spec
                    .src_path
                    .canonicalize()
                    .unwrap_or_else(|_| spec.src_path.clone());
                let is_assurance = !split.hygiene.has_checking_weakening_option
                    && split.shards.is_empty()
                    && assurance.canon_paths.contains(&canon_spec);
                anyhow::ensure!(
                    !split.hygiene.effective_has_checking_weakening() || is_assurance,
                    "Soundness hygiene violation in {}: {:?}",
                    spec.src_path.display(),
                    split.hygiene.disallowed_items_under(&allowed)
                );
                anyhow::ensure!(
                    !split.hygiene.native_violation_under(&allowed),
                    "[TurboLean.KernelGate] native_decide/bv_decide in {} requires the base project's axiom allowlist",
                    spec.src_path.display()
                );
                if !is_assurance {
                    crate::module_builder::reject_imported_macro_trigger_invocations_with_cfg(
                        Some(&cfg),
                        std::slice::from_ref(&spec.src_path),
                        Some(&src_text),
                        Some(&combined_lp),
                    )?;
                }
                let file_args = crate::module_builder::resolve_file_lean_args_in_package(
                    &cfg.root_pkg,
                    &spec.src_path,
                );
                crate::module_builder::validate_lean_args(&file_args)?;

                let work_dir = staging_dir.join(format!("work_w{wave_idx}_m{mod_idx}"));
                fs::create_dir_all(&work_dir)?;
                let rel_slash =
                    crate::module_builder::module_name_to_rel_slash(&spec.module_name);
                let staged_olean = work_dir.join(format!("{}.olean", rel_slash));
                if let Some(parent) = staged_olean.parent() {
                    fs::create_dir_all(parent)?;
                }
                let raw_standalone = fs::read_to_string(&spec.src_path).unwrap_or_default();
                let mentions_macro_cmd = raw_standalone.contains("run_cmd")
                    || raw_standalone.contains("run_elab")
                    || raw_standalone.contains("run_meta");
                let poison_eval =
                    crate::splitter::allow_macro_cmd_enabled() && mentions_macro_cmd;
                if poison_eval {
                    crate::splitter::reject_checking_weakening(&raw_standalone)?;
                }
                let poison_plugin = crate::zygote::resolve_stock_lean_poison_plugin(
                    &crate::shm_cache::cache_root(),
                    &cfg.lean_bin,
                    &env_vars,
                    poison_eval,
                    poison_eval || crate::splitter::allow_macro_cmd_enabled(),
                )?;
                let mut cmd = crate::module_builder::verifier_command(&cfg.lean_bin, &env_vars)?;
                cmd.current_dir(canon_dir);
                for arg in crate::module_builder::filter_allowed_lean_args(&file_args) {
                    cmd.arg(arg);
                }
                if let Some(ref plugin) = poison_plugin {
                    cmd.arg(format!("--plugin={}", plugin.display()));
                }
                cmd.arg(if allow_sorry {
                    "-Dwarn.sorry=false"
                } else {
                    "-Dwarn.sorry=true"
                })
                .arg("-Ddebug.skipKernelTC=false")
                .arg(&spec.src_path)
                .arg("-R")
                .arg(&spec.src_root)
                .arg("-o")
                .arg(&staged_olean);
                let out = crate::module_builder::run_command_with_timeout(
                    &mut cmd,
                    compile_timeout,
                    false,
                )?;
                if !out.status.success() {
                    anyhow::bail!(
                        "Standalone Lean module `{}` failed compilation:\n{}\n{}",
                        spec.module_name,
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    );
                }
                let stdout_str = String::from_utf8_lossy(&out.stdout);
                let stderr_str = String::from_utf8_lossy(&out.stderr);
                if !allow_sorry
                    && (stdout_str.contains("declaration uses ")
                        || stderr_str.contains("declaration uses "))
                {
                    anyhow::bail!(
                        "Standalone module `{}` rejected due to `sorry` axiom usage",
                        spec.module_name
                    );
                }
                let meta = fs::symlink_metadata(&staged_olean).with_context(|| {
                    format!(
                        "Standalone compilation produced no `.olean` for `{}`",
                        spec.module_name
                    )
                })?;
                anyhow::ensure!(
                    !meta.file_type().is_symlink() && meta.file_type().is_file() && meta.len() > 0,
                    "Standalone `.olean` for `{}` is missing, empty, or a symlink",
                    spec.module_name
                );
                Ok(work_dir)
            };

        for (wave_idx, wave) in waves.iter().enumerate() {
            let workers = standalone_recheck_worker_count(wave.len());
            let next_idx = std::sync::atomic::AtomicUsize::new(0);
            let mut results: Vec<(usize, Result<PathBuf>)> = if workers <= 1 {
                wave.iter()
                    .enumerate()
                    .map(|(i, spec)| (i, compile_one_trusted(wave_idx, i, spec)))
                    .collect()
            } else {
                std::thread::scope(|s| {
                    let mut handles = Vec::with_capacity(workers);
                    for _ in 0..workers {
                        let next_ref = &next_idx;
                        let compile_ref = &compile_one_trusted;
                        handles.push(s.spawn(move || {
                            let mut local = Vec::new();
                            loop {
                                let i = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                if i >= wave.len() {
                                    break;
                                }
                                local.push((i, compile_ref(wave_idx, i, wave[i])));
                            }
                            local
                        }));
                    }
                    let mut all = Vec::with_capacity(wave.len());
                    for h in handles {
                        all.extend(h.join().unwrap_or_else(|_| {
                            vec![(
                                usize::MAX,
                                Err(anyhow::anyhow!("standalone compile worker panicked")),
                            )]
                        }));
                    }
                    all
                })
            };
            results.sort_by_key(|(i, _)| *i);
            let mut staged_dirs = Vec::with_capacity(wave.len());
            for (i, res) in results {
                let wd = res?;
                staged_dirs.push((i, wd));
            }
            for (i, wd) in staged_dirs {
                publish_staged_standalone_artifacts(&wd, &olean_out_dir, &wave[i].module_name)?;
            }
        }
        let mod_names: Vec<String> = standalone_modules
            .iter()
            .filter(|s| !assurance.mod_names.contains(&s.module_name))
            .map(|s| s.module_name.clone())
            .collect();
        if !mod_names.is_empty() {
            crate::zygote::audit_compiled_modules_with_zygote_options(
                store,
                &cfg,
                &mod_names,
                &combined_lp,
                std::slice::from_ref(&olean_out_dir),
                false,
                allow_sorry,
            )
            .context("Standalone module `.olean` failed in-kernel soundness & replay audit")?;
        }
    }

    let overlay = if retain_oleans {
        Some(StandaloneOleanOverlay {
            olean_dir: olean_out_dir,
            _scratch: scratch,
        })
    } else {
        None
    };

    Ok((standalone_files, overlay))
}

/// After a non-local edit, re-check with Lake the edited modules and every project module that
/// imports them, directly or not (Lake replays unchanged imports from its build or artifact
/// cache). Without a module graph it re-checks every `lean_lib`; without a Lake config it
/// refuses to pass. Returns the number of modules re-checked (0: all libraries).
/// The Lake workspace a check of `target` refreshes and whose dependents it rechecks.
pub(crate) fn check_lake_root(canon_dir: &Path, target: &Path) -> PathBuf {
    let lake_root = target.canonicalize().ok().and_then(|f| {
        f.ancestors()
            .find(|a| has_lake_config(a) || a.join("lake-manifest.json").is_file())
            .map(PathBuf::from)
    });
    let dir = if has_lake_config(canon_dir) || canon_dir.join("lake-manifest.json").is_file() {
        canon_dir.to_path_buf()
    } else {
        lake_root.unwrap_or_else(|| canon_dir.to_path_buf())
    };
    // An empty project dir means the working directory (`current_dir("")` cannot spawn Lake).
    let dir = Path::new(".").join(dir);
    dir.canonicalize().unwrap_or(dir)
}

/// Ownership preflight for `check`, before any import refresh, purge, elaboration, `.olean`
/// write or CAS commit: every module of every package inside `project` (library globs,
/// executables and dependencies included) may be refreshed or rechecked as a dependent.
/// `file` with its module name when a root library or executable owns it (Lake builds no other
/// project `.lean` file): a stray `test/*.lean` in no target (verity's `test/ByteExternalCall`,
/// #813) is not a module.
/// The name is read relative to each library's and executable's source directory.
pub(super) fn owned_root_module(cfg: &crate::module_builder::ProjectConfig, file: PathBuf) -> Option<(PathBuf, String)> {
    let pkg = &cfg.root_pkg;
    let src_dirs = std::iter::once(pkg.pkg_src_dir()).chain(pkg.libs.iter().map(|l| pkg.lib_src_dir(l))).chain(pkg.exes.iter().map(|e| pkg.exe_src_dir(e)));
    let m = src_dirs.filter_map(|d| file.strip_prefix(&d).ok().map(|r| crate::module_builder::rel_slash_to_module_name(&r.with_extension("").to_string_lossy())))
        .find(|m| crate::module_builder::resolve_module_in_package(pkg, true, m).is_some_and(|spec| spec.src_path == file))?;
    Some((file, m))
}

/// Whether Lake could build `file` as a root-package module (B02-03): `Owned` when a library or
/// executable provably owns it; `Unknown` when a target whose own `srcDir` the gate refused
/// (riemann-hypothesis' `Challenge`, `srcDir = ".."`) may own it, i.e. a path suffix of the file
/// falls inside that target's root or glob names (its source directory cannot be located, so the
/// name is read from that suffix); `ProvenUnowned` otherwise (a stray `test/*.lean`).
pub(super) enum RootOwnership {
    Owned(String),
    Unknown(String),
    ProvenUnowned,
}

pub(super) fn root_module_ownership(cfg: &crate::module_builder::ProjectConfig, file: &Path) -> RootOwnership {
    if let Some((_, m)) = owned_root_module(cfg, file.to_path_buf()) {
        return RootOwnership::Owned(m);
    }
    let pkg = &cfg.root_pkg;
    let Ok(rel) = file.strip_prefix(&pkg.pkg_root) else { return RootOwnership::ProvenUnowned };
    let comps: Vec<String> = rel.with_extension("").components().map(|c| c.as_os_str().to_string_lossy().into_owned()).collect();
    let names = |n: &str| crate::module_builder::module_name_to_rel_slash(n).split('/').map(str::to_string).collect::<Vec<_>>();
    // Roots and globs both claim a name prefix here: a superset of `isLocalModule`, so never too few.
    let refused: Vec<Vec<String>> = pkg.libs.iter().filter(|l| l.src_dir_refused)
        .flat_map(|l| l.roots.iter().cloned().chain(std::iter::once(l.name.clone())).chain(l.globs.iter().map(|g| {
            let (crate::module_builder::GlobSpec::One(n) | crate::module_builder::GlobSpec::Submodules(n) | crate::module_builder::GlobSpec::AndSubmodules(n)) = g;
            n.clone()
        })).collect::<Vec<_>>())
        .chain(pkg.exes.iter().filter(|e| e.src_dir_refused).map(|e| e.root.clone()))
        .map(|n| names(&n)).filter(|n| !n.is_empty()).collect();
    (0..comps.len())
        .find(|&i| refused.iter().any(|n| comps[i..].starts_with(n)))
        .map_or(RootOwnership::ProvenUnowned, |i| RootOwnership::Unknown(crate::module_builder::rel_slash_to_module_name(&comps[i..].join("/"))))
}

/// EXP-B06 (riemann-hypothesis' `cache` exe and `Challenge` lib, `srcDir = ".."`): a root target whose
/// `srcDir` the gate refused is never a module-DAG seed of the Lake-input refresh (its root cannot be
/// located, and seeding it resolved the wrong path and failed the whole DAG), so its files - every file
/// `root_module_ownership` calls `Unknown` - are judged from their own headers instead. Returns the
/// modules among `files` that may see a refreshed Lake input: one that reads a Lake input or uses
/// `include_str` itself, imports a module of `closure` (input-bearing or importing one), or imports
/// anything other than a toolchain module, a module-DAG node outside `closure`, or another such file
/// that is itself unaffected (fixpoint). An unreadable file, a malformed header or an unresolved import
/// counts as affected (fail closed). The caller defers what is returned (never records the new inputs
/// digest over it); an empty result proves the refused targets cannot observe the refresh.
pub(crate) fn refused_target_files_seeing_lake_inputs(
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    closure: &std::collections::BTreeSet<String>,
    files: &[(PathBuf, String)],
) -> Vec<String> {
    let own: HashMap<&str, &Path> = files.iter().map(|(f, m)| (m.as_str(), f.as_path())).collect();
    let mut affected: HashSet<String> = HashSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (file, m) in files {
            if affected.contains(m) {
                continue;
            }
            let hit = match fs::read_to_string(file) {
                Err(_) => true,
                Ok(src) => {
                    let header = crate::module_builder::parse_header_info(&src);
                    header.header_error.is_some()
                        || crate::module_builder::source_uses_include_str(&src)
                        || crate::module_builder::module_directly_depends_on_lake_inputs(cfg, &cfg.root_pkg.pkg_root, m, &src)
                        || header.imports.iter().any(|imp| {
                            if closure.contains(imp) {
                                return true;
                            }
                            if dag.nodes.contains_key(imp) {
                                return false;
                            }
                            if own.contains_key(imp.as_str()) {
                                return affected.contains(imp);
                            }
                            !matches!(crate::module_builder::resolve_import_site(cfg, imp), crate::module_builder::ImportSite::Toolchain)
                        })
                }
            };
            if hit {
                affected.insert(m.clone());
                changed = true;
            }
        }
    }
    let mut out: Vec<String> = affected.into_iter().collect();
    out.sort();
    out
}

pub(crate) fn validate_check_layout(project: &Path) -> Result<()> {
    // Ownership is declared by a package config; a bare manifest declares no outputs.
    if crate::module_builder::package_config_path(project, None)?.is_none() {
        return Ok(());
    }
    let cfg = crate::module_builder::snapshot_import_config(project).with_context(|| {
        format!("Failed to resolve Lean options and workspace configuration in {}", project.display())
    })?;
    let root = &cfg.root_pkg.pkg_root;
    let mut specs = Vec::new();
    let packages = std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).enumerate();
    for (i, pkg) in packages.filter(|(_, p)| p.pkg_root.starts_with(root)) {
        let mut names: Vec<String> = pkg.exes.iter().map(|exe| exe.root.clone()).collect();
        // Like Lake's `isLocalModule`, a library builds its globs and anything below a root.
        // A missing root has no module to refresh; its declared namespace is still checked.
        for lib in &pkg.libs {
            let below = lib.roots.iter().map(|r| crate::module_builder::GlobSpec::AndSubmodules(r.clone()));
            for glob in lib.globs.iter().cloned().chain(below) {
                let modules = crate::module_builder::expand_glob_in_dir(&pkg.lib_src_dir(lib), &glob, false)?;
                names.extend(modules.into_iter().map(|(m, _)| m));
            }
        }
        specs.extend(names.iter().filter_map(|m| crate::module_builder::resolve_module_in_package(pkg, i == 0, m)));
    }
    validate_refresh_outputs(&cfg, &specs)
}

pub(crate) fn recheck_dependents_if_nonlocal(
    store: &TurboStore,
    canon_dir: &Path,
    target: &Path,
) -> Result<()> {
    recheck_dependents_if_nonlocal_with_options(store, canon_dir, target, false)
}

pub(crate) fn recheck_dependents_if_nonlocal_with_options(
    store: &TurboStore,
    canon_dir: &Path,
    target: &Path,
    allow_sorry: bool,
) -> Result<()> {
    recheck_dependents_if_nonlocal_for_check(store, canon_dir, target, allow_sorry, false, false, false)
}

/// `check --disallow-statement-changes` (#797): set by the CLI, read by [`ensure_no_statement_changes_for_check`].
pub const DISALLOW_STATEMENT_CHANGES_ENV: &str = "TURBO_LEAN_DISALLOW_STATEMENT_CHANGES";

/// With `--disallow-statement-changes`, refuse a file whose statements (interface) differ from
/// `HEAD` before any Lean run, instead of re-checking every dependent with Lake afterwards.
pub(crate) fn ensure_no_statement_changes_for_check(canon_dir: &Path, target: &Path) -> Result<()> {
    if std::env::var_os(DISALLOW_STATEMENT_CHANGES_ENV).is_none() {
        return Ok(());
    }
    let (dir, file) = check_project_dir_and_file(canon_dir, target)?;
    let edits = nonlocal_edits(&collect_project_lean_files(&dir, false, Some(&file)), "HEAD");
    if edits.is_empty() {
        return Ok(());
    }
    let closure = has_lake_config(&dir).then(|| compute_project_dependent_closure(&dir, &edits, false).ok()).flatten();
    let affected = closure.and_then(|c| c.dag_files.map(|f| (f.len() + c.standalone_modules.len()).to_string()));
    anyhow::bail!(
        "STATEMENT CHANGED vs HEAD in {} ({} module(s) in the dependent closure): refused by \
         `--disallow-statement-changes` without re-checking dependents",
        edits.join(", "),
        affected.as_deref().unwrap_or("unknown")
    )
}

fn check_project_dir_and_file(canon_dir: &Path, target: &Path) -> Result<(PathBuf, PathBuf)> {
    let (dir, file) = project_dir_and_file(canon_dir, target)?;
    validate_check_layout(&dir)?;
    Ok((dir, file))
}

/// `check_project_dir_and_file` without the output-layout validation, for a caller that runs
/// `validate_check_layout` itself right before its first write (H-B3: a warm `check --decl` cache
/// hit with no non-local edit and unchanged Lake inputs writes nothing, and `check` already
/// validated the layout during setup).
fn project_dir_and_file(canon_dir: &Path, target: &Path) -> Result<(PathBuf, PathBuf)> {
    let dir = check_lake_root(canon_dir, target);
    let _ = crate::module_builder::try_project_lake_inputs_tag(&dir)?;
    let file = Some(dir.join(target))
        .filter(|f| f.exists())
        .unwrap_or_else(|| target.to_path_buf());
    Ok((dir, file))
}

/// `scope_to_target_cone` (single-file `check`, #813): when Lake file inputs changed, refresh only
/// the input-bearing modules `target` imports; the rest are named, deferred, and left unrecorded.
pub(crate) fn recheck_dependents_if_nonlocal_for_check(
    store: &TurboStore,
    canon_dir: &Path,
    target: &Path,
    allow_sorry: bool,
    decl_mode: bool,
    decl_with_sorry_siblings: bool,
    scope_to_target_cone: bool,
) -> Result<()> {
    let (dir, file) = project_dir_and_file(canon_dir, target)?;
    let files = collect_project_lean_files(&dir, false, Some(&file));
    let edits = nonlocal_edits(&files, "HEAD");
    // Only the two branches below write (purge, Lake refresh, replay records); each validates first.
    if !edits.is_empty() {
        validate_check_layout(&dir)?;
        if decl_mode && has_lake_config(&dir) {
            if let Ok(closure) = compute_project_dependent_closure(&dir, &edits, false) {
                let canon_target = file.canonicalize().unwrap_or_else(|_| file.clone());
                let has_strict_reverse_dependent = match closure.dag_files.as_ref() {
                    Some(df) => {
                        df.iter()
                            .any(|p| p.canonicalize().unwrap_or_else(|_| p.clone()) != canon_target)
                            || closure.standalone_modules.iter().any(|s| {
                                s.src_path
                                    .canonicalize()
                                    .unwrap_or_else(|_| s.src_path.clone())
                                    != canon_target
                            })
                    }
                    None => true,
                };
                if !has_strict_reverse_dependent {
                    if decl_with_sorry_siblings || allow_sorry {
                        let mut fail_seeds = vec![file.clone()];
                        for e in &edits {
                            fail_seeds.push(dir.join(e));
                        }
                        purge_sorry_artifacts_after_allow_sorry_failure(&dir, &fail_seeds);
                    }
                    return Ok(());
                }
            }
        }
        eprintln!(
            "[turbo-lean] non-local edit in {}: re-checking dependents with Lake \
             (`--disallow-statement-changes` gives an immediate verdict instead)",
            edits.join(", ")
        );
        crate::phase_timing::set_check_activity("re-checking dependents with Lake");
        let recheck_allow_sorry = allow_sorry || decl_with_sorry_siblings;
        let recheck_res = if recheck_allow_sorry {
            lake_recheck_dependents_with_store_and_options(
                None,
                &dir,
                &edits,
                None,
                !allow_sorry && decl_with_sorry_siblings,
                true,
            )
        } else {
            lake_recheck_dependents_with_store(Some(store), &dir, &edits, None, false)
        };
        if recheck_res.is_err() && recheck_allow_sorry {
            let mut fail_seeds = vec![file.clone()];
            for e in &edits {
                fail_seeds.push(dir.join(e));
            }
            purge_sorry_artifacts_after_allow_sorry_failure(&dir, &fail_seeds);
        }
        let (n, rechecked_files, rechecked_mods, _overlay) = recheck_res?;
        // The Lake re-check above is not Lean elaboration: replays get a fresh Lean-phase budget.
        let _lean_phase = crate::zygote::LeanPhaseGuard::start();
        crate::phase_timing::set_check_activity("replaying re-checked dependents");
        if recheck_allow_sorry {
            // Replay only clean modules; purge Lake `.olean` / `.ir` / `.c` artifacts and manifest
            // entries for any module whose source contains `sorry` (or transitively imports a
            // sorry-bearing module across the full DAG + standalone graph, including non-root `srcDir`).
            let mut seed_files = rechecked_files.clone();
            seed_files.push(file.clone());
            for e in &edits {
                seed_files.push(dir.join(e));
            }
            let dependent_audit = (|| -> Result<()> {
                if allow_sorry || !decl_with_sorry_siblings {
                    return Ok(());
                }
                let cfg = crate::module_builder::resolve_project_config(&dir)?;
                let canon_target = file.canonicalize().unwrap_or_else(|_| file.clone());
                let assurance = crate::module_builder::discover_trusted_assurance_surface(
                    &dir,
                    &cfg.root_pkg,
                    &splitter::allowed_axioms(),
                );
                let modules: Vec<_> = rechecked_files
                    .iter()
                    .zip(&rechecked_mods)
                    .filter(|(path, module)| {
                        let canon = path.canonicalize().unwrap_or_else(|_| (*path).clone());
                        canon != canon_target
                            && !assurance.canon_paths.contains(&canon)
                            && !assurance.mod_names.contains(*module)
                    })
                    .map(|(_, module)| module.clone())
                    .collect();
                if modules.is_empty() {
                    return Ok(());
                }
                let (mut lean_path, _) = crate::module_builder::build_lean_search_path(&cfg, false);
                let extra: Vec<_> = _overlay
                    .iter()
                    .map(|overlay| overlay.olean_dir.clone())
                    .collect();
                if let Some(path) = extra.first() {
                    lean_path = format!("{}:{lean_path}", path.display());
                }
                crate::zygote::audit_compiled_modules_with_zygote(
                    store, &cfg, &modules, &lean_path, &extra, false,
                )
                .context("Dependent modules failed strict soundness audit")
            })();
            let sorry_mod_set =
                purge_workspace_sorry_artifacts_and_manifest(&dir, &seed_files, &rechecked_mods)?;
            dependent_audit?;
            if !allow_sorry && decl_with_sorry_siblings {
                let canon_target = file.canonicalize().unwrap_or_else(|_| file.clone());
                let assurance = crate::module_builder::optional_package_config(&dir)
                    .ok()
                    .flatten()
                    .map(|pkg| {
                        let allowed = splitter::allowed_axioms();
                        crate::module_builder::discover_trusted_assurance_surface(
                            &dir, &pkg, &allowed,
                        )
                    })
                    .unwrap_or_default();
                for (rf, rm) in rechecked_files.iter().zip(rechecked_mods.iter()) {
                    let canon_rf = rf.canonicalize().unwrap_or_else(|_| rf.clone());
                    if canon_rf == canon_target
                        || assurance.canon_paths.contains(&canon_rf)
                        || assurance.mod_names.contains(rm)
                    {
                        continue;
                    }
                    if let Ok(hyg) = crate::module_builder::load_source_hygiene_cached(rf) {
                        if !hyg.is_clean_or_deferred_to_kernel_gate() {
                            let violations: Vec<_> = hyg
                                .disallowed_items()
                                .into_iter()
                                .filter(|v| {
                                    !splitter::HygieneReport {
                                        flagged_items: vec![v.clone()],
                                        ..Default::default()
                                    }
                                    .is_clean_or_deferred_to_kernel_gate()
                                })
                                .collect();
                            anyhow::ensure!(
                                violations.is_empty(),
                                "Soundness hygiene violation in dependent {}: {}",
                                rf.display(),
                                violations.join(", ")
                            );
                        }
                        anyhow::ensure!(
                            !hyg.has_sorry,
                            "Dependent module `{}` ({}) contains `sorry`",
                            rm,
                            rf.display()
                        );
                    }
                }
            }
            let mut clean_files = Vec::new();
            let mut clean_mods = Vec::new();
            for (rf, rm) in rechecked_files.iter().zip(rechecked_mods.iter()) {
                if !sorry_mod_set.contains(rm) {
                    clean_files.push(rf.clone());
                    clean_mods.push(rm.clone());
                }
            }
            if !clean_files.is_empty() {
                ensure_modules_and_imports_replayed(store, &dir, &clean_files, &clean_mods)?;
            }
        } else {
            let assurance = crate::module_builder::optional_package_config(&dir)
                .ok()
                .flatten()
                .map(|pkg| {
                    let allowed = splitter::allowed_axioms();
                    crate::module_builder::discover_trusted_assurance_surface(&dir, &pkg, &allowed)
                })
                .unwrap_or_default();
            let mut replay_files = Vec::with_capacity(rechecked_files.len());
            let mut replay_mods = Vec::with_capacity(rechecked_mods.len());
            for (rf, rm) in rechecked_files.iter().zip(rechecked_mods.iter()) {
                let canon_rf = rf.canonicalize().unwrap_or_else(|_| rf.clone());
                if !assurance.canon_paths.contains(&canon_rf) && !assurance.mod_names.contains(rm) {
                    replay_files.push(rf.clone());
                    replay_mods.push(rm.clone());
                }
            }
            if !replay_files.is_empty() {
                ensure_modules_and_imports_replayed(store, &dir, &replay_files, &replay_mods)?;
            }
        }
        eprintln!(
            "[turbo-lean] Lake re-checked {} modules (0: all libraries)",
            n
        );
    } else if lake_inputs_changed_since_manifest(&dir) {
        validate_check_layout(&dir)?;
        if let Ok(cfg) = crate::module_builder::resolve_project_config(&dir) {
            let root_base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
            let allowed = splitter::allowed_axioms();
            let assurance = crate::module_builder::discover_trusted_assurance_surface(
                &dir,
                &cfg.root_pkg,
                &allowed,
            );
            let target_canon = file.canonicalize().unwrap_or_else(|_| file.clone());
            let target_in_assurance = assurance
                .canon_paths
                .iter()
                .any(|ap| ap == &target_canon || ap.starts_with(&target_canon));
            // A lib whose declared roots are all missing (generated, gitignored) and has no
            // other globs cannot be built by Lake and has no existing root modules to check,
            // so it is not a re-check seed. Mixed-root libraries are kept to fail closed.
            let missing_root_libs: Vec<String> = cfg
                .root_pkg
                .libs
                .iter()
                .filter(|l| crate::module_builder::lib_all_roots_missing(&cfg.root_pkg, l))
                .map(|l| l.name.clone())
                .collect();
            let mut skipped_libs = missing_root_libs.clone();
            // A lib whose sources all lie under `[project] exclude` is out of scope, so it is not
            // a re-check seed. Seeding it would put its (possibly deliberately unsound) modules in
            // the module DAG, whose hygiene refusal falls back to re-checking every library.
            let excluded_libs: Vec<String> = cfg
                .root_pkg
                .libs
                .iter()
                .filter(|l| crate::module_builder::lib_sources_all_excluded(&cfg.root_pkg, l))
                .map(|l| l.name.clone())
                .collect();
            if !excluded_libs.is_empty() {
                eprintln!(
                    "[turbo-lean] Lake file inputs changed: skipping libraries excluded by `[project] exclude` ({})",
                    excluded_libs.join(", ")
                );
            }
            let keep_root_lib = |lib: &crate::module_builder::LeanLibConfig| -> bool {
                (target_in_assurance || !assurance.lib_names.contains(&lib.name))
                    && !missing_root_libs.contains(&lib.name)
                    && !excluded_libs.contains(&lib.name)
            };
            // A root executable whose `srcDir` the gate refused is judged by its files below
            // (`refused_target_files_seeing_lake_inputs`), never seeded: its root cannot be located.
            let keep_root_exe = |exe: &crate::module_builder::LeanExeConfig| -> bool {
                !exe.src_dir_refused && (target_in_assurance || !assurance.exe_names.contains(&exe.name))
            };
            let mut input_libs: Vec<String> = Vec::new();
            let mut input_exes: Vec<String> = Vec::new();
            let mut input_exe_dag_seeds: Vec<String> = Vec::new();
            if !cfg.root_pkg.inputs.is_empty() {
                input_libs.extend(
                    cfg.root_pkg
                        .libs
                        .iter()
                        .filter(|l| !l.needs.is_empty() && keep_root_lib(l))
                        .map(|l| l.name.clone()),
                );
                for e in cfg
                    .root_pkg
                    .exes
                    .iter()
                    .filter(|e| !e.needs.is_empty() && keep_root_exe(e))
                {
                    input_exes.push(format!("@{}/{}:exe", root_base, e.name));
                    input_exe_dag_seeds.push(format!("@{}/{}:default", root_base, e.name));
                }
            }
            for dp in &cfg.dep_pkgs {
                if !dp.inputs.is_empty() {
                    let dp_base = crate::module_builder::pkg_target_base_name(dp);
                    for l in dp.libs.iter().filter(|l| !l.needs.is_empty()) {
                        let name = format!("{}/{}", dp_base, l.name);
                        if crate::module_builder::lib_all_roots_missing(dp, l) {
                            skipped_libs.push(name);
                        } else {
                            input_libs.push(name);
                        }
                    }
                    for e in dp.exes.iter().filter(|e| !e.needs.is_empty()) {
                        input_exes.push(format!("@{}/{}:exe", dp_base, e.name));
                        input_exe_dag_seeds.push(format!("@{}/{}:default", dp_base, e.name));
                    }
                }
            }
            input_libs.sort();
            input_libs.dedup();
            input_exes.sort();
            input_exes.dedup();
            input_exe_dag_seeds.sort();
            input_exe_dag_seeds.dedup();
            if !skipped_libs.is_empty() {
                eprintln!(
                    "[turbo-lean] Lake file inputs changed: skipping libraries whose root source files are all missing ({})",
                    skipped_libs.join(", ")
                );
            }
            let has_pkg_inputs = !cfg.root_pkg.inputs.is_empty()
                || cfg.dep_pkgs.iter().any(|dp| !dp.inputs.is_empty());
            if has_pkg_inputs && has_lake_config(&dir) {
                let mut lib_seeds: Vec<String> = cfg
                    .root_pkg
                    .libs
                    .iter()
                    .filter(|l| keep_root_lib(l))
                    .map(|l| l.name.clone())
                    .collect();
                lib_seeds.extend(input_libs.iter().cloned());
                lib_seeds.sort();
                lib_seeds.dedup();

                // A partly excluded library contributes only its in-scope modules (H-B8).
                let partly_excluded: std::collections::BTreeMap<&str, Vec<String>> = cfg
                    .root_pkg
                    .libs
                    .iter()
                    .filter(|l| keep_root_lib(l))
                    .filter_map(|l| crate::module_builder::lib_kept_module_seeds(&cfg.root_pkg, l, &root_base).map(|s| (l.name.as_str(), s)))
                    .collect();
                let mut dag_seeds: Vec<String> = cfg
                    .root_pkg
                    .libs
                    .iter()
                    .filter(|l| keep_root_lib(l))
                    .flat_map(|l| partly_excluded.get(l.name.as_str()).cloned().unwrap_or_else(|| vec![format!("@{}/{}", root_base, l.name)]))
                    .collect();
                dag_seeds.extend(input_libs.iter().filter(|l| !partly_excluded.contains_key(l.as_str())).cloned());
                dag_seeds.extend(
                    cfg.root_pkg
                        .exes
                        .iter()
                        .filter(|e| keep_root_exe(e))
                        .map(|e| format!("@{}/{}:default", root_base, e.name)),
                );
                dag_seeds.extend(input_exe_dag_seeds);
                dag_seeds.sort();
                dag_seeds.dedup();

                let mut lake_exe_seeds: Vec<String> = input_exes.clone();
                lake_exe_seeds.sort();
                lake_exe_seeds.dedup();

                let mut ordered_targets = input_libs.clone();
                let mut cone_deferred = false;
                let mut cone_reused = false;
                let mut cone_inputs_before: Option<String> = None;
                let mut cone_dag: Option<crate::module_builder::ModuleDag> = None;
                let mut bypass_lake_cache = false;
                let mut closure_files: Vec<PathBuf>;
                let mut closure_mods: Vec<String>;
                let dag_result = crate::module_builder::build_module_dag_with_trust(&cfg, &dag_seeds, false);
                if let Err(e) = &dag_result {
                    eprintln!("[turbo-lean] Lake file inputs changed: module DAG unavailable ({e:#}); re-checking every module a library or executable owns");
                }
                if let Ok(dag) = dag_result {
                    let mut closure: std::collections::BTreeSet<String> = dag
                        .nodes
                        .iter()
                        .filter_map(|(m, n)| {
                            let spec_has_include_str =
                                crate::module_builder::resolve_module_in_package(
                                    &cfg.root_pkg,
                                    true,
                                    m,
                                )
                                .or_else(|| match crate::module_builder::resolve_import_site(&cfg, m)
                                {
                                    crate::module_builder::ImportSite::Module(s) => Some(*s),
                                    _ => None,
                                })
                                .is_some_and(|spec| {
                                    fs::read_to_string(&spec.src_path)
                                        .map(|s| {
                                            crate::module_builder::module_directly_depends_on_lake_inputs(
                                                &cfg,
                                                &spec.pkg_root,
                                                &spec.module_name,
                                                &s,
                                            )
                                        })
                                        .unwrap_or(true)
                                });
                            if !crate::module_builder::input_bearing_libs_for_module(&cfg, m)
                                .is_empty()
                                || !crate::module_builder::input_bearing_exes_for_module(&cfg, m)
                                    .is_empty()
                                || spec_has_include_str
                                || fs::read_to_string(&n.src_path)
                                    .map(|s| crate::module_builder::source_uses_include_str(&s))
                                    .unwrap_or(true)
                            {
                                Some(m.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    let mut changed = !closure.is_empty();
                    while changed {
                        changed = false;
                        for (m, n) in &dag.nodes {
                            if !closure.contains(m)
                                && n.direct_dag_deps.iter().any(|d| closure.contains(d))
                            {
                                closure.insert(m.clone());
                                changed = true;
                            }
                        }
                    }
                    // Files of refused-`srcDir` root targets (not DAG seeds): defer any that could see
                    // the refreshed inputs, so the new inputs digest is never recorded over them.
                    let refused_files: Vec<(PathBuf, String)> = collect_project_lean_files(&dir, false, None)
                        .into_iter()
                        .filter_map(|f| match root_module_ownership(&cfg, &f) {
                            RootOwnership::Unknown(m) if !dag.nodes.contains_key(&m) => Some((f, m)),
                            _ => None,
                        })
                        .collect();
                    let refused_stale = refused_target_files_seeing_lake_inputs(&cfg, &dag, &closure, &refused_files);
                    if !refused_stale.is_empty() {
                        eprintln!(
                            "[turbo-lean] Lake file inputs changed: deferring {} module(s) of targets whose `srcDir` the gate refuses ({}); they may depend on the changed inputs",
                            refused_stale.len(), refused_stale.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
                        );
                        cone_deferred = true;
                    }
                    if scope_to_target_cone {
                        // The cone: the target's module, its reverse dependents (they must see the
                        // refreshed inputs through it), and everything those import.
                        let mut up: std::collections::BTreeSet<String> = dag.nodes.iter()
                            .filter(|(_, n)| n.src_path.canonicalize().ok().as_ref() == Some(&target_canon))
                            .map(|(m, _)| m.clone())
                            .collect();
                        let mut grew = !up.is_empty();
                        while grew {
                            let more: Vec<String> = dag.nodes.iter()
                                .filter(|(m, n)| !up.contains(*m) && n.direct_dag_deps.iter().any(|d| up.contains(d)))
                                .map(|(m, _)| m.clone())
                                .collect();
                            grew = !more.is_empty();
                            up.extend(more);
                        }
                        let header = fs::read_to_string(&file).map(|s| splitter::split_lean_source(&s, &[]).imports_header).unwrap_or_default();
                        let mut stack = crate::module_builder::parse_header_imports(&header);
                        stack.extend(up);
                        let mut cone = std::collections::BTreeSet::new();
                        while let Some(m) = stack.pop() {
                            if let Some(n) = dag.nodes.get(&m).filter(|_| cone.insert(m.clone())) {
                                stack.extend(n.direct_dag_deps.iter().cloned());
                            }
                        }
                        // Input-bearing libraries and `needs` executables that build a cone module.
                        let in_cone: std::collections::BTreeSet<String> = cone.iter()
                            .flat_map(|m| crate::module_builder::input_bearing_libs_for_module(&cfg, m)
                                .into_iter()
                                .chain(crate::module_builder::input_bearing_exes_for_module(&cfg, m)))
                            .collect();
                        let deferred: Vec<String> = closure.iter().filter(|m| !cone.contains(*m))
                            .chain(input_libs.iter().chain(&input_exes).filter(|t| !in_cone.contains(*t)))
                            .cloned()
                            .collect();
                        if !deferred.is_empty() {
                            eprintln!(
                                "[turbo-lean] Lake file inputs changed: deferring {} input-bearing target(s) outside the import cone of {} ({}{}); `turbo-lean build` refreshes them",
                                deferred.len(), file.display(), deferred.iter().take(8).cloned().collect::<Vec<_>>().join(", "),
                                if deferred.len() > 8 { ", ..." } else { "" }
                            );
                            closure.retain(|m| cone.contains(m));
                            ordered_targets.retain(|t| in_cone.contains(t));
                            input_exes.retain(|t| in_cone.contains(t));
                            cone_deferred = true;
                        }
                    }
                    closure_files = closure
                        .iter()
                        .filter_map(|m| dag.nodes.get(m).map(|n| n.src_path.clone()))
                        .collect();
                    closure_mods = closure.into_iter().collect();
                    // EXP-B06: this cone was already refreshed under the current inputs digest and
                    // nothing in it changed since: no Lake build, no replays (deferred targets stay
                    // deferred and the workspace digest stays unrecorded).
                    cone_inputs_before = (cone_deferred && !closure_mods.is_empty())
                        .then(|| lake_inputs_cone_inputs(&dir, &cfg, &dag, &closure_mods))
                        .flatten();
                    if cone_deferred
                        && !closure_mods.is_empty()
                        && lake_inputs_cone_already_refreshed(store, &cfg, cone_inputs_before.as_deref(),
                            cone_inputs_before.is_some().then(|| lake_inputs_cone_outputs(&cfg, &dag, &closure_mods)).flatten().as_deref())
                    {
                        eprintln!(
                            "[turbo-lean] Lake file inputs: this store refreshed and replayed the {} input-bearing module(s) of this import cone in exactly their current state (inputs, embedded files, imports, config); nothing to redo",
                            closure_mods.len()
                        );
                        cone_reused = true;
                    } else if cone_inputs_before.is_some() {
                        cone_dag = Some(dag.clone());
                    }
                    // Two-phase: every untraced `include_str` module is collected first, and an
                    // external one fails closed before anything is deleted.
                    if !cone_reused {
                    bypass_lake_cache |=
                        crate::module_builder::purge_untraced_include_str_artifacts(
                            &cfg,
                            &closure_mods,
                        )?;
                    }
                    let all_fresh_on_disk = cone_reused || !bypass_lake_cache
                        && {
                            let mut all_ok = crate::module_builder::with_shared_lake_closure_cache(
                                &cfg,
                                false,
                                !worktree_auto_link_disabled(&cfg.root_pkg.pkg_root),
                                |fresh_cache| {
                                    let prev_allow = fresh_cache.allow_stale_manifest_hydration;
                                    fresh_cache.allow_stale_manifest_hydration = true;
                                    let mut ok = true;
                                    for m in &closure_mods {
                                        let spec_opt =
                                            crate::module_builder::resolve_module_in_package(
                                                &cfg.root_pkg,
                                                true,
                                                m,
                                            )
                                            .or_else(|| {
                                                match fresh_cache
                                                    .resolve_import_site_cached(&cfg, m)
                                                {
                                                    crate::module_builder::ImportSite::Module(s) => {
                                                        Some(*s)
                                                    }
                                                    _ => None,
                                                }
                                            });
                                        let mod_ok = spec_opt.is_some_and(|spec| {
                                            let mut vis = HashSet::new();
                                            crate::module_builder::lake_closure_export_info(
                                                &cfg,
                                                &spec,
                                                false,
                                                fresh_cache,
                                                &mut vis,
                                            )
                                            .is_some()
                                        });
                                        if !mod_ok {
                                            ok = false;
                                            break;
                                        }
                                    }
                                    fresh_cache.allow_stale_manifest_hydration = prev_allow;
                                    ok
                                },
                            );
                            if all_ok {
                                let check_exes: Vec<String> =
                                    lake_refresh_targets(&dir, &closure_mods)
                                        .into_iter()
                                        .chain(input_exes.iter().cloned())
                                        .filter(|t| t.ends_with(":exe"))
                                        .collect();
                                if !check_exes.is_empty()
                                && !crate::module_builder::verify_project_native_and_c_sidecars_up_to_date(
                                    &cfg,
                                    &check_exes,
                                )
                            {
                                all_ok = false;
                            }
                            }
                            all_ok
                        };
                    if all_fresh_on_disk {
                        ordered_targets.clear();
                    } else {
                        for t in lake_refresh_targets(&dir, &closure_mods) {
                            if !ordered_targets.contains(&t) {
                                ordered_targets.push(t);
                            }
                        }
                        for t in input_exes {
                            if !ordered_targets.contains(&t) {
                                ordered_targets.push(t);
                            }
                        }
                    }
                } else {
                    for t in lib_seeds.into_iter().chain(lake_exe_seeds) {
                        if !ordered_targets.contains(&t) {
                            ordered_targets.push(t);
                        }
                    }
                    // Only modules a root library or executable owns (Lake builds nothing else): a
                    // stray `test/*.lean` in no target (verity's `test/ByteExternalCall`, #813) is
                    // not a module, so it is neither replayed nor refreshed.
                    (closure_files, closure_mods) = collect_project_lean_files(&dir, false, None)
                        .into_iter()
                        .filter(|f| {
                            target_in_assurance
                                || !assurance
                                    .canon_paths
                                    .contains(&f.canonicalize().unwrap_or_else(|_| f.clone()))
                        })
                        // Owned and possibly-owned (`Unknown`, B02-03) files are re-checked; only a
                        // file no target can own is left out.
                        .filter_map(|f| match root_module_ownership(&cfg, &f) {
                            RootOwnership::Owned(m) | RootOwnership::Unknown(m) => Some((f, m)),
                            RootOwnership::ProvenUnowned => None,
                        })
                        .unzip();
                }

                if !ordered_targets.is_empty() {
                    eprintln!(
                        "[turbo-lean] Lake file inputs changed: re-checking input-bearing targets and dependents ({}) with Lake",
                        ordered_targets.join(", ")
                    );
                    crate::phase_timing::set_check_activity("refreshing input-bearing targets with Lake");
                    lake_build_modules_opts(&dir, &ordered_targets, None, bypass_lake_cache)?;
                }
                // Lake time above is not Lean elaboration: the replays below get a fresh budget.
                let _lean_phase = crate::zygote::LeanPhaseGuard::start();
                if cone_reused {
                    closure_files.clear();
                    closure_mods.clear();
                }
                crate::phase_timing::set_check_activity("replaying modules that use Lake file inputs");
                #[cfg(test)]
                if !closure_files.is_empty() {
                    LAKE_INPUT_REPLAYS.with(|c| c.set(c.get() + 1));
                }
                if allow_sorry {
                    let sorry_mod_set = purge_workspace_sorry_artifacts_and_manifest(
                        &dir,
                        &closure_files,
                        &closure_mods,
                    )?;
                    let mut clean_files = Vec::new();
                    let mut clean_mods = Vec::new();
                    for (rf, rm) in closure_files.iter().zip(closure_mods.iter()) {
                        if !sorry_mod_set.contains(rm) {
                            clean_files.push(rf.clone());
                            clean_mods.push(rm.clone());
                        }
                    }
                    if !clean_files.is_empty() {
                        ensure_modules_and_imports_replayed(
                            store,
                            &dir,
                            &clean_files,
                            &clean_mods,
                        )?;
                    }
                } else if !closure_files.is_empty() {
                    ensure_modules_and_imports_replayed(
                        store,
                        &dir,
                        &closure_files,
                        &closure_mods,
                    )?;
                }
                // The refreshed and replayed cone is recorded so a repeated check under the same
                // inputs skips it (EXP-B06); deferred targets are not in it.
                if cone_deferred && !cone_reused && !allow_sorry && !closure_mods.is_empty() {
                    if let Some(dag) = &cone_dag {
                        #[cfg(test)]
                        if let Some(text) = REFRESH_CONFIG_EDIT.with(|c| c.take()) {
                            fs::write(dir.join("lakefile.toml"), text)?;
                        }
                        // Configuration re-read so a config change during the refresh is seen.
                        if let Ok(cfg_after) = crate::module_builder::resolve_project_config(&dir) {
                            let inputs_after = lake_inputs_cone_inputs(&dir, &cfg_after, dag, &closure_mods);
                            let outputs_after = lake_inputs_cone_outputs(&cfg_after, dag, &closure_mods);
                            record_lake_inputs_cone(store, &cfg, cone_inputs_before.as_deref(), inputs_after, outputs_after);
                        }
                    }
                }
                crate::phase_timing::set_check_activity("hydrating traces");
                // Deferred targets are still stale: never record the new inputs digest over them.
                if allow_sorry
                    || cone_deferred
                    || worktree_auto_link_disabled(&dir)
                    || crate::module_builder::hydrate_project_traces_with_store(&dir, Some(store))
                        .is_err()
                {
                    let _ = fs::remove_file(verified_sources_manifest_path(&dir));
                    for dp in &cfg.dep_pkgs {
                        let _ = fs::remove_file(
                            dp.build_root().join(".turbo_verified_sources.json"),
                        );
                    }
                }
            }
        }
    } else if (allow_sorry || decl_with_sorry_siblings) && !worktree_auto_link_disabled(&dir) {
        // Even when `nonlocal_edits` is empty (e.g. a sorry-bearing upstream import was
        // already committed at `HEAD` and refreshed by `ensure_project_imports_fresh_for_check`),
        // purge any sorry-tainted workspace `.olean` / `.ir` / `.c` artifacts and manifest entries.
        let _ =
            purge_workspace_sorry_artifacts_and_manifest(&dir, std::slice::from_ref(&file), &[])?;
    }
    Ok(())
}

pub(super) fn read_git_baseline_source(src_path: &Path, rev: &str) -> Option<String> {
    let name = src_path.file_name()?.to_string_lossy();
    let parent = src_path.parent().unwrap_or(Path::new("."));
    let mut git = crate::trusted_tools::git(parent).ok()?;
    git.arg("-C")
        .arg(parent)
        .args(["show", "--no-textconv", "--no-ext-diff"])
        .arg(format!("{}:./{}", rev, name))
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
}

pub(super) fn read_git_baseline_source_checked(
    src_path: &Path,
    rev: &str,
    explicit_rev: bool,
) -> Result<Option<String>> {
    let trimmed = rev.trim();
    anyhow::ensure!(
        !trimmed.is_empty() && !trimmed.starts_with('-'),
        "Invalid git revision `{rev}`"
    );
    let name = src_path
        .file_name()
        .context("Target path has no file name")?
        .to_string_lossy();
    let parent = src_path.parent().unwrap_or(Path::new("."));
    let run_git = |args: &[&str]| -> Result<std::process::Output> {
        crate::trusted_tools::git(parent)?
            .arg("-C")
            .arg(parent)
            .args(args)
            .output()
            .with_context(|| format!("Failed to invoke git in {}", parent.display()))
    };
    let rev_tree = format!("{trimmed}^{{tree}}");
    let verified = run_git(&["rev-parse", "--verify", "--end-of-options", &rev_tree]);
    match verified {
        Ok(out) if out.status.success() => {}
        Ok(out) => {
            if explicit_rev {
                let stderr = String::from_utf8_lossy(&out.stderr);
                let detail = stderr.trim();
                if detail.is_empty() {
                    anyhow::bail!("Invalid git revision `{rev}` in {}", parent.display());
                }
                anyhow::bail!(
                    "Invalid git revision `{rev}` in {}: {detail}",
                    parent.display()
                );
            }
            return Ok(None);
        }
        Err(e) => {
            if explicit_rev {
                return Err(e);
            }
            return Ok(None);
        }
    }
    let spec = format!("{trimmed}:./{name}");
    let shown = run_git(&["show", "--no-textconv", "--no-ext-diff", &spec])?;
    if shown.status.success() {
        return Ok(Some(String::from_utf8_lossy(&shown.stdout).into_owned()));
    }
    let named = run_git(&["rev-parse", "--verify", "-q", "--end-of-options", &spec])?;
    anyhow::ensure!(
        !named.status.success(),
        "Cannot read `{spec}` in {}: {}",
        parent.display(),
        String::from_utf8_lossy(&shown.stderr).trim()
    );
    Ok(None)
}

#[derive(Clone, Debug)]
pub(super) struct PreRebuildModuleBaseline {
    pub(super) full_dig: String,
    pub(super) export_dig: String,
    pub(super) meta_dig: String,
    pub(super) lake_export_info: Option<crate::module_builder::LakeModuleExportInfo>,
    pub(super) ir_pair_dig: Option<([u8; 32], Option<[u8; 32]>)>,
    pub(super) olean_pub_sig: crate::zygote::OleanPublicSignatureReply,
    pub(super) base_pub_sig_digest: Option<String>,
    pub(super) base_meta_sig_digest: Option<String>,
    pub(super) cur_pub_sig_digest: String,
    pub(super) cur_meta_sig_digest: String,
}

pub(super) fn read_module_ir_pair_digest(olean_path: &Path) -> Option<([u8; 32], Option<[u8; 32]>)> {
    let ir_path = olean_path.with_extension("ir");
    let ir_sig_path = PathBuf::from(format!("{}.sig", ir_path.display()));
    let ir_bytes = fs::read(&ir_path).ok()?;
    let need_sig = crate::module_builder::olean_requires_ir_sig(olean_path);
    let ir_sig = match fs::read(&ir_sig_path) {
        Ok(b) => Some(*blake3::hash(&b).as_bytes()),
        Err(_) if !need_sig => None,
        Err(_) => return None,
    };
    Some((*blake3::hash(&ir_bytes).as_bytes(), ir_sig))
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct ModuleCutoffVerdict {
    pub(super) cuts_off_public: bool,
    pub(super) cuts_off_meta: bool,
}

pub(super) fn capture_pre_rebuild_module_baselines(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    edited_dag_modules: &[String],
    rev: Option<&str>,
    is_untrusted: bool,
) -> Option<HashMap<String, PreRebuildModuleBaseline>> {
    if edited_dag_modules.is_empty() {
        return None;
    }
    let (lean_path_env, _) = crate::module_builder::build_lean_search_path(cfg, is_untrusted);
    let mut pre_lake_memo = HashMap::new();
    let mut out = HashMap::new();
    for m in edited_dag_modules {
        let node = dag.nodes.get(m)?;
        if !node.is_module
            || node.precompile_modules
            || node.is_exe_target
            || node.needs_dynlib
            || !node.olean_path.is_file()
        {
            return None;
        }
        let cur_src = fs::read_to_string(&node.src_path).ok()?;
        let cur_sig = splitter::extract_public_signature(&cur_src);
        if !cur_sig.is_module
            || cur_sig
                .public_signature_digest
                .starts_with("pubsig-invalid:")
        {
            return None;
        }
        let (base_pub_sig_digest, base_meta_sig_digest) = if let Some(r) = rev {
            let base_src = read_git_baseline_source(&node.src_path, r)?;
            let base_sig = splitter::extract_public_signature(&base_src);
            if !base_sig.is_module
                || base_sig
                    .public_signature_digest
                    .starts_with("pubsig-invalid:")
                || base_sig.public_signature_digest != cur_sig.public_signature_digest
            {
                return None;
            }
            (
                Some(base_sig.public_signature_digest),
                Some(base_sig.meta_signature_digest),
            )
        } else {
            (None, None)
        };
        let tiers = crate::module_builder::compute_module_artifact_tier_digests_with_policy(
            &node.olean_path,
            true,
        )
        .ok()?;
        let ir_pair_dig = read_module_ir_pair_digest(&node.olean_path);
        let lake_export_info = {
            let mut visiting = HashSet::new();
            crate::module_builder::compute_lake_export_info(
                cfg,
                dag,
                node,
                m,
                &mut pre_lake_memo,
                &mut visiting,
            )
            .ok()
        };
        let olean_pub_sig = crate::zygote::read_module_public_signature_with_zygote(
            store_root,
            cfg,
            m,
            &lean_path_env,
            &[],
            is_untrusted,
        )
        .ok()?;
        if !olean_pub_sig.is_module {
            return None;
        }
        out.insert(
            m.clone(),
            PreRebuildModuleBaseline {
                full_dig: tiers.full,
                export_dig: tiers.dep_export,
                meta_dig: tiers.dep_meta,
                lake_export_info,
                ir_pair_dig,
                olean_pub_sig,
                base_pub_sig_digest,
                base_meta_sig_digest,
                cur_pub_sig_digest: cur_sig.public_signature_digest,
                cur_meta_sig_digest: cur_sig.meta_signature_digest,
            },
        );
    }
    Some(out)
}

pub(super) fn evaluate_post_rebuild_module_cutoffs(
    store_root: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    baselines: &HashMap<String, PreRebuildModuleBaseline>,
    is_untrusted: bool,
) -> HashMap<String, ModuleCutoffVerdict> {
    let (lean_path_env, _) = crate::module_builder::build_lean_search_path(cfg, is_untrusted);
    let mut verdicts = HashMap::new();
    for (m, pre) in baselines {
        let Some(node) = dag.nodes.get(m) else {
            continue;
        };
        let Ok(tiers) = crate::module_builder::compute_module_artifact_tier_digests_with_policy(
            &node.olean_path,
            true,
        ) else {
            continue;
        };
        let _ = &pre.export_dig;
        let Ok(post_pub_sig) = crate::zygote::read_module_public_signature_with_zygote(
            store_root,
            cfg,
            m,
            &lean_path_env,
            &[],
            is_untrusted,
        ) else {
            continue;
        };
        if post_pub_sig != pre.olean_pub_sig {
            continue;
        }
        let base_pub_ok = pre
            .base_pub_sig_digest
            .as_ref()
            .is_none_or(|b| b == &pre.cur_pub_sig_digest);
        if !base_pub_ok {
            continue;
        }
        let base_meta_ok = pre
            .base_meta_sig_digest
            .as_ref()
            .is_none_or(|b| b == &pre.cur_meta_sig_digest);
        let ir_pair_unchanged = match (
            pre.ir_pair_dig,
            read_module_ir_pair_digest(&node.olean_path),
        ) {
            (Some(pre_ir), Some(post_ir)) => pre_ir == post_ir,
            _ => false,
        };
        let export_exact = tiers.dep_export == pre.export_dig;
        let has_opaque_ext = pre.olean_pub_sig.has_opaque_ext || post_pub_sig.has_opaque_ext;
        let cuts_off_public = export_exact || (!has_opaque_ext && ir_pair_unchanged);
        if !cuts_off_public {
            continue;
        }
        let cuts_off_meta = (tiers.dep_meta == pre.meta_dig
            || (!has_opaque_ext && ir_pair_unchanged))
            && base_meta_ok;
        verdicts.insert(
            m.clone(),
            ModuleCutoffVerdict {
                cuts_off_public,
                cuts_off_meta,
            },
        );
    }
    verdicts
}

pub(super) fn load_pre_rebuild_root_manifest(
    canon_dir: &Path,
) -> (
    Option<std::result::Result<crate::module_builder::VerifiedDepManifest, ()>>,
    Option<crate::module_builder::VerifiedDepManifest>,
) {
    let manifest_path = verified_sources_manifest_path(canon_dir);
    let raw = match fs::read(&manifest_path) {
        Ok(bytes) => Some(
            serde_json::from_slice::<crate::module_builder::VerifiedDepManifest>(&bytes)
                .map_err(|_| ()),
        ),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(_) => Some(Err(())),
    };
    let validated = load_verified_project_manifest(canon_dir);
    (raw, validated)
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub(super) fn compute_stage2_dependent_closure_after_cutoff(
    canon_dir: &Path,
    closure: &ProjectDependentClosure,
    dag: &crate::module_builder::ModuleDag,
    edited_standalone: &std::collections::BTreeSet<String>,
    baselines: &HashMap<String, PreRebuildModuleBaseline>,
    verdicts: &HashMap<String, ModuleCutoffVerdict>,
    pre_raw_manifest: &Option<std::result::Result<crate::module_builder::VerifiedDepManifest, ()>>,
    pre_manifest_opt: Option<&crate::module_builder::VerifiedDepManifest>,
    require_kernel_audited: Option<&TurboStore>,
) -> Result<(
    Vec<String>,
    Vec<PathBuf>,
    Vec<StandaloneModuleSpec>,
    HashMap<String, bool>,
)> {
    use crate::module_builder::{DepImportMemo, DepImportVisibility, LakeClosureCache};

    let strict_policy = require_kernel_audited.is_some();
    let edited_dag_set: HashSet<&str> = closure
        .edited_dag_modules
        .iter()
        .map(String::as_str)
        .collect();
    let matches_deleted = |dep: &str| -> bool {
        closure
            .deleted_modules
            .iter()
            .any(|x| dep == x || x.ends_with(&format!(".{}", dep)))
    };
    let shared_lib_mods: HashSet<&str> = dag
        .shared_libs
        .iter()
        .flat_map(|sl| sl.local_modules.iter().map(String::as_str))
        .collect();

    let expected_lake_inputs =
        crate::module_builder::workspace_lake_inputs_digest(&closure.cfg).ok();
    let mut closure_cache = LakeClosureCache::for_project(&closure.cfg);
    closure_cache.insert_pre_pkg_manifest(
        closure.cfg.root_pkg.pkg_root.clone(),
        strict_policy,
        pre_raw_manifest.clone(),
        pre_manifest_opt.cloned(),
    );
    for (em, v) in verdicts {
        if let (Some(en), Some(pre)) = (dag.nodes.get(em), baselines.get(em)) {
            closure_cache.seed_cutoff_module_pin(
                en.pkg_root.clone(),
                em.clone(),
                crate::module_builder::CutoffPinBaseline {
                    full_dig: pre.full_dig.clone(),
                    export_dig: pre.export_dig.clone(),
                    meta_dig: pre.meta_dig.clone(),
                    cuts_off_public: v.cuts_off_public,
                    cuts_off_meta: v.cuts_off_meta,
                },
            );
            if let Some(exp_info) = pre.lake_export_info {
                closure_cache.seed_module_export_info(
                    en.pkg_root.clone(),
                    em.clone(),
                    strict_policy,
                    exp_info,
                );
            }
        }
    }
    let dep_memo = DepImportMemo::default();
    let mut node_fresh_memo: HashMap<String, bool> = HashMap::new();
    for m in &dag.topological_order {
        if edited_dag_set.contains(m.as_str()) {
            node_fresh_memo.insert(m.clone(), false);
            continue;
        }
        let Some(node) = dag.nodes.get(m) else {
            node_fresh_memo.insert(m.clone(), false);
            continue;
        };
        let fresh = (|| -> bool {
            let Some(ref expected_inputs) = expected_lake_inputs else {
                return false;
            };
            if !node.olean_path.is_file() {
                return false;
            }
            let Ok(src_raw) = fs::read_to_string(&node.src_path) else {
                return false;
            };
            if blake3::hash(src_raw.as_bytes()).to_hex().as_str() != node.src_blake3 {
                return false;
            }
            let hdr = crate::module_builder::parse_header_info(&src_raw);
            if hdr.header_error.is_some() || hdr.is_module != node.is_module {
                return false;
            }
            let rel_slash = crate::module_builder::module_name_to_rel_slash(&node.module_name);
            let ir_dir = node
                .c_path
                .to_string_lossy()
                .strip_suffix(&format!("{rel_slash}.c"))
                .map(|s| PathBuf::from(s.trim_end_matches('/')));
            if crate::module_builder::verify_module_lake_sidecars(
                &node.olean_path,
                ir_dir.as_deref(),
                &rel_slash,
                &src_raw,
                node.is_module,
                node.needs_c,
            )
            .is_err()
            {
                return false;
            }
            for d in &node.direct_dag_deps {
                if matches_deleted(d) {
                    return false;
                }
                if !edited_dag_set.contains(d.as_str())
                    && !node_fresh_memo.get(d).copied().unwrap_or(false)
                {
                    return false;
                }
            }
            let spec_opt = if node.is_root_pkg {
                crate::module_builder::resolve_module_in_package(
                    &closure.cfg.root_pkg,
                    true,
                    &node.module_name,
                )
            } else {
                closure.cfg.dep_pkgs.iter().find_map(|dp| {
                    if dp.pkg_root == node.pkg_root {
                        crate::module_builder::resolve_module_in_package(
                            dp,
                            false,
                            &node.module_name,
                        )
                    } else {
                        None
                    }
                })
            };
            let Some(spec) = spec_opt else {
                return false;
            };
            let rel_src = crate::module_builder::spec_rel_src(&spec);
            let (raw_has_entry, entry_opt) = if node.is_root_pkg {
                if matches!(pre_raw_manifest, Some(Err(()))) {
                    return false;
                }
                let raw_has = matches!(
                    pre_raw_manifest.as_ref(),
                    Some(Ok(rm)) if rm.modules.contains_key(&rel_src)
                );
                let ent = pre_manifest_opt
                    .and_then(|pm| pm.modules.get(&rel_src))
                    .cloned();
                (raw_has, ent)
            } else {
                let Some(cm) = closure_cache.load_pkg_manifest(&closure.cfg, &spec, strict_policy)
                else {
                    return false;
                };
                let raw_has = matches!(
                    cm.raw.as_ref(),
                    Some(Ok(rm)) if rm.modules.contains_key(&rel_src)
                );
                let ent = cm
                    .validated
                    .as_ref()
                    .and_then(|vm| vm.modules.get(&rel_src))
                    .cloned();
                (raw_has, ent)
            };
            if raw_has_entry && entry_opt.is_none() {
                return false;
            }
            if let Some(entry) = entry_opt {
                if (strict_policy && node.is_root_pkg && !entry.kernel_audited)
                    || entry.lake_inputs_digest != *expected_inputs
                    || entry.src_blake3 != node.src_blake3
                    || !crate::module_builder::entry_artifacts_current(
                        &closure.cfg,
                        &node.olean_path,
                        &entry,
                    )
                    || !crate::module_builder::compute_module_raw_import_dynlibs(dag, node)
                        .is_empty()
                {
                    return false;
                }
                crate::module_builder::verified_entry_imports_current_for_header(
                    &entry,
                    &hdr,
                    |imp, pin_spec| {
                        if matches_deleted(imp) {
                            return false;
                        }
                        if edited_dag_set.contains(imp) {
                            let Some(ps) = pin_spec else {
                                return false;
                            };
                            let (Some(v), Some(pre)) = (verdicts.get(imp), baselines.get(imp))
                            else {
                                return false;
                            };
                            return match ps.tier_pin {
                                Some((DepImportVisibility::PublicExport, exp)) => {
                                    v.cuts_off_public
                                        && !exp.is_empty()
                                        && (exp == pre.export_dig || ps.full_pin == pre.full_dig)
                                }
                                Some((DepImportVisibility::MetaExport, meta)) => {
                                    v.cuts_off_meta
                                        && !meta.is_empty()
                                        && (meta == pre.meta_dig || ps.full_pin == pre.full_dig)
                                }
                                _ => false,
                            };
                        }
                        crate::module_builder::import_pin_current_with_policy(
                            &closure.cfg,
                            &dep_memo,
                            &mut closure_cache,
                            imp,
                            pin_spec,
                            strict_policy,
                        )
                    },
                )
            } else {
                if strict_policy && node.is_root_pkg {
                    return false;
                }
                if node
                    .direct_dag_deps
                    .iter()
                    .any(|d| edited_dag_set.contains(d.as_str()) && !verdicts.contains_key(d))
                {
                    return false;
                }
                for d in &node.direct_dag_deps {
                    if verdicts.contains_key(d)
                        && baselines.get(d).and_then(|b| b.lake_export_info).is_none()
                    {
                        return false;
                    }
                }
                let mut visiting = HashSet::new();
                crate::module_builder::lake_closure_export_info(
                    &closure.cfg,
                    &spec,
                    strict_policy,
                    &mut closure_cache,
                    &mut visiting,
                )
                .is_some()
            }
        })();
        node_fresh_memo.insert(m.clone(), fresh);
    }

    let dep_requires_rebuild_for_vis = |dep: &str,
                                        vis: DepImportVisibility,
                                        dag_dirty: &std::collections::BTreeSet<String>,
                                        standalone_dirty: &std::collections::BTreeSet<String>|
     -> bool {
        if matches_deleted(dep) || standalone_dirty.contains(dep) {
            return true;
        }
        if !dag_dirty.contains(dep) {
            return false;
        }
        if edited_dag_set.contains(dep) {
            if let Some(v) = verdicts.get(dep) {
                return match vis {
                    DepImportVisibility::PublicExport => !v.cuts_off_public,
                    DepImportVisibility::MetaExport => !v.cuts_off_meta,
                    DepImportVisibility::All => true,
                };
            }
        }
        true
    };

    let _ = canon_dir;
    let mut dag_dirty: std::collections::BTreeSet<String> =
        closure.edited_dag_modules.iter().cloned().collect();
    let mut standalone_dirty: std::collections::BTreeSet<String> = edited_standalone.clone();

    let mut changed = true;
    while changed {
        changed = false;
        for (m, n) in &dag.nodes {
            if dag_dirty.contains(m) {
                continue;
            }
            let (vis_map, _dep_is_mod_map) =
                crate::module_builder::compute_node_dep_visibility_map(&closure.cfg, dag, n);
            let mut dep_triggers = false;
            for d in &n.direct_dag_deps {
                let vis = if !n.is_module
                    || n.precompile_modules
                    || n.is_exe_target
                    || n.needs_dynlib
                    || shared_lib_mods.contains(m.as_str())
                {
                    DepImportVisibility::All
                } else {
                    vis_map.get(d).copied().unwrap_or(DepImportVisibility::All)
                };
                if dep_requires_rebuild_for_vis(d, vis, &dag_dirty, &standalone_dirty) {
                    dep_triggers = true;
                    break;
                }
            }
            if !dep_triggers
                && n.direct_dag_deps
                    .iter()
                    .any(|d| dag_dirty.contains(d) || standalone_dirty.contains(d))
                && !node_fresh_memo.get(m).copied().unwrap_or(false)
            {
                dep_triggers = true;
            }
            if dep_triggers {
                dag_dirty.insert(m.clone());
                changed = true;
            }
        }
        for (m, s) in &closure.standalone_all {
            if standalone_dirty.contains(m) {
                continue;
            }
            let mut dep_triggers = s.imports.iter().any(|d| {
                let vis = if !s.is_module {
                    DepImportVisibility::All
                } else {
                    s.import_visibilities
                        .get(d)
                        .copied()
                        .unwrap_or(DepImportVisibility::All)
                };
                dep_requires_rebuild_for_vis(d, vis, &dag_dirty, &standalone_dirty)
            });
            if !dep_triggers
                && s.imports
                    .iter()
                    .any(|d| dag_dirty.contains(d) || standalone_dirty.contains(d))
            {
                let imports_fresh = s.imports.iter().all(|d| {
                    if matches_deleted(d) {
                        return false;
                    }
                    if dag_dirty.contains(d) || closure.standalone_all.contains_key(d) {
                        return true;
                    }
                    if dag.nodes.contains_key(d) {
                        return node_fresh_memo.get(d).copied().unwrap_or(false);
                    }
                    crate::module_builder::import_pin_current_with_policy(
                        &closure.cfg,
                        &dep_memo,
                        &mut closure_cache,
                        d,
                        None,
                        strict_policy,
                    )
                });
                if !imports_fresh {
                    dep_triggers = true;
                }
            }
            if dep_triggers {
                standalone_dirty.insert(m.clone());
                changed = true;
            }
        }
    }

    let mut up_changed = true;
    while up_changed {
        up_changed = false;
        let current: Vec<String> = standalone_dirty.iter().cloned().collect();
        for m in current {
            if let Some(spec) = closure.standalone_all.get(&m) {
                for imp in &spec.imports {
                    if closure.standalone_all.contains_key(imp)
                        && standalone_dirty.insert(imp.clone())
                    {
                        up_changed = true;
                    }
                }
            }
        }
    }

    let stage2_dag_mods: Vec<String> = dag_dirty
        .iter()
        .filter(|m| !edited_dag_set.contains(m.as_str()))
        .cloned()
        .collect();
    let all_rechecked_mods: Vec<String> = dag_dirty.into_iter().collect();
    let all_rechecked_files: Vec<PathBuf> = all_rechecked_mods
        .iter()
        .filter_map(|m| dag.nodes.get(m).map(|n| n.src_path.clone()))
        .collect();
    let standalone_specs =
        topologically_order_standalone_modules(&closure.standalone_all, &standalone_dirty)?;
    let _ = stage2_dag_mods;
    Ok((
        all_rechecked_mods,
        all_rechecked_files,
        standalone_specs,
        node_fresh_memo,
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn refresh_cutoff_shielded_manifest_and_traces(
    canon_dir: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    rebuilt_mods: &[String],
    verdicts: &HashMap<String, ModuleCutoffVerdict>,
    node_fresh_memo: &HashMap<String, bool>,
    pre_raw_manifest: &Option<std::result::Result<crate::module_builder::VerifiedDepManifest, ()>>,
    pre_manifest_opt: Option<&crate::module_builder::VerifiedDepManifest>,
) {
    use crate::module_builder::DepImportVisibility;
    if verdicts.is_empty()
        || worktree_auto_link_disabled(canon_dir)
        || matches!(pre_raw_manifest, Some(Err(())))
    {
        return;
    }
    let Ok(expected_lake_inputs) = crate::module_builder::workspace_lake_inputs_digest(cfg) else {
        return;
    };
    let rebuilt_set: HashSet<&str> = rebuilt_mods.iter().map(String::as_str).collect();
    let shared_lib_mods: HashSet<&str> = dag
        .shared_libs
        .iter()
        .flat_map(|sl| sl.local_modules.iter().map(String::as_str))
        .collect();
    let mut olean_digests: HashMap<String, String> = HashMap::new();
    let mut tier_digests: HashMap<String, crate::module_builder::ModuleArtifactTierDigests> =
        HashMap::new();
    fn ensure_dep_digest(
        olean_digests: &mut HashMap<String, String>,
        tier_digests: &mut HashMap<String, crate::module_builder::ModuleArtifactTierDigests>,
        dep_name: &str,
        dep_olean: &Path,
    ) -> Option<()> {
        if !olean_digests.contains_key(dep_name) {
            let td = crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                dep_olean, true,
            )
            .ok()?;
            olean_digests.insert(dep_name.to_string(), td.full.clone());
            tier_digests.insert(dep_name.to_string(), td);
        }
        Some(())
    }

    for m in &dag.topological_order {
        if rebuilt_set.contains(m.as_str()) || !node_fresh_memo.get(m).copied().unwrap_or(false) {
            continue;
        }
        let Some(node) = dag.nodes.get(m) else {
            continue;
        };
        if !node.is_root_pkg
            || !node.is_module
            || node.precompile_modules
            || node.is_exe_target
            || node.needs_dynlib
            || shared_lib_mods.contains(m.as_str())
        {
            continue;
        }
        let touches_cutoff_dep = node
            .expected_all_deps
            .iter()
            .any(|d| verdicts.contains_key(d));
        if !touches_cutoff_dep {
            continue;
        }
        let (vis_map, _dep_is_mod_map) =
            crate::module_builder::compute_node_dep_visibility_map(cfg, dag, node);
        let all_deps_shielded = node.direct_dag_deps.iter().all(|d| {
            if !rebuilt_set.contains(d.as_str()) {
                return true;
            }
            let Some(v) = verdicts.get(d) else {
                return false;
            };
            match vis_map.get(d).copied().unwrap_or(DepImportVisibility::All) {
                DepImportVisibility::PublicExport => v.cuts_off_public,
                DepImportVisibility::MetaExport => v.cuts_off_meta,
                DepImportVisibility::All => false,
            }
        });
        if !all_deps_shielded {
            continue;
        }
        let rel_src = node
            .src_path
            .strip_prefix(&node.pkg_root)
            .unwrap_or(&node.src_path)
            .to_string_lossy()
            .replace('\\', "/");
        let raw_has_entry = matches!(
            pre_raw_manifest.as_ref(),
            Some(Ok(rm)) if rm.modules.contains_key(&rel_src)
        );
        let pre_entry_opt = pre_manifest_opt.and_then(|pm| pm.modules.get(&rel_src));
        if raw_has_entry && pre_entry_opt.is_none() {
            continue;
        }
        let Ok(src_now) = fs::read_to_string(&node.src_path) else {
            continue;
        };
        let actual_src_b3 = blake3::hash(src_now.as_bytes()).to_hex().to_string();
        if actual_src_b3 != node.src_blake3 {
            continue;
        }
        let rel_slash = crate::module_builder::module_name_to_rel_slash(&node.module_name);
        let ir_dir = node
            .c_path
            .to_string_lossy()
            .strip_suffix(&format!("{rel_slash}.c"))
            .map(|s| PathBuf::from(s.trim_end_matches('/')));
        if crate::module_builder::verify_module_lake_sidecars(
            &node.olean_path,
            ir_dir.as_deref(),
            &rel_slash,
            &src_now,
            node.is_module,
            node.needs_c,
        )
        .is_err()
        {
            continue;
        }
        if ensure_dep_digest(&mut olean_digests, &mut tier_digests, m, &node.olean_path).is_none() {
            continue;
        }
        let Some(actual_full_dig) = olean_digests.get(m).cloned() else {
            continue;
        };
        let should_stamp_manifest = if let Some(pre_entry) = pre_entry_opt {
            if !pre_entry.kernel_audited
                || pre_entry.lake_inputs_digest != expected_lake_inputs
                || pre_entry.src_blake3 != actual_src_b3
                || pre_entry.olean_artifact_digest != actual_full_dig
            {
                continue;
            }
            true
        } else {
            false
        };
        let mut deps_ok = true;
        for d in &node.direct_dag_deps {
            if let Some(dn) = dag.nodes.get(d) {
                if ensure_dep_digest(&mut olean_digests, &mut tier_digests, d, &dn.olean_path)
                    .is_none()
                {
                    deps_ok = false;
                    break;
                }
            } else {
                deps_ok = false;
                break;
            }
        }
        for (ext_m, ext_p) in &node.external_olean_deps {
            if ensure_dep_digest(&mut olean_digests, &mut tier_digests, ext_m, ext_p).is_none() {
                deps_ok = false;
                break;
            }
        }
        if !deps_ok {
            continue;
        }
        if crate::module_builder::write_lake_module_hashes_and_trace(
            cfg,
            dag,
            node,
            &actual_full_dig,
            Some(&actual_full_dig),
            true,
        )
        .is_ok()
            && should_stamp_manifest
        {
            crate::module_builder::record_verified_dep_source(
                cfg,
                dag,
                node,
                &actual_full_dig,
                true,
                &olean_digests,
                &tier_digests,
            );
        }
    }
}

pub(super) fn stamp_manifest_after_lake_cutoff_rebuild(
    store: &TurboStore,
    canon_dir: &Path,
    cfg: &crate::module_builder::ProjectConfig,
    dag: &crate::module_builder::ModuleDag,
    rebuilt_mods: &[String],
) -> Result<()> {
    if rebuilt_mods.is_empty() || worktree_auto_link_disabled(canon_dir) {
        return Ok(());
    }
    let manifest_path = verified_sources_manifest_path(canon_dir);
    if !manifest_path.is_file() {
        return Ok(());
    }
    let rebuilt_files: Vec<PathBuf> = rebuilt_mods
        .iter()
        .filter_map(|m| dag.nodes.get(m).map(|n| n.src_path.clone()))
        .collect();
    ensure_modules_and_imports_replayed(store, canon_dir, &rebuilt_files, rebuilt_mods)?;
    let mut olean_digests: HashMap<String, String> = HashMap::new();
    let mut tier_digests: HashMap<String, crate::module_builder::ModuleArtifactTierDigests> =
        HashMap::new();
    for m in rebuilt_mods {
        let Some(node) = dag.nodes.get(m) else {
            continue;
        };
        let hygiene = crate::module_builder::load_source_hygiene_cached(&node.src_path)
            .unwrap_or_default();
        let checking_weakening_bad =
            if crate::module_builder::node_is_git_pinned_manifest_package(cfg, node) {
                hygiene.has_checking_weakening_option
            } else {
                hygiene.effective_has_checking_weakening()
            };
        if (node.is_root_pkg
            && (hygiene.has_sorry
                || hygiene.has_axiom
                || hygiene.native_violation()
                || hygiene.has_trust_compiler))
            || checking_weakening_bad
        {
            return Ok(());
        }
        let mut record_dep = |dep_name: &str, dep_olean: &Path| -> Option<()> {
            if !olean_digests.contains_key(dep_name) {
                let td = crate::module_builder::compute_module_artifact_tier_digests_with_policy(
                    dep_olean, true,
                )
                .ok()?;
                olean_digests.insert(dep_name.to_string(), td.full.clone());
                tier_digests.insert(dep_name.to_string(), td);
            }
            Some(())
        };
        if record_dep(m, &node.olean_path).is_none() {
            return Ok(());
        }
        for d in &node.direct_dag_deps {
            if let Some(dn) = dag.nodes.get(d) {
                if record_dep(d, &dn.olean_path).is_none() {
                    return Ok(());
                }
            }
        }
        for (ext_m, ext_p) in &node.external_olean_deps {
            if record_dep(ext_m, ext_p).is_none() {
                return Ok(());
            }
        }
    }
    for m in rebuilt_mods {
        if let Some(node) = dag.nodes.get(m) {
            let mut fresh_node = node.clone();
            if let Ok(src_now) = fs::read_to_string(&fresh_node.src_path) {
                fresh_node.src_blake3 = blake3::hash(src_now.as_bytes()).to_hex().to_string();
            }
            if let Some(full_dig) = olean_digests.get(m).cloned() {
                crate::module_builder::record_verified_dep_source(
                    cfg,
                    dag,
                    &fresh_node,
                    &full_dig,
                    fresh_node.is_root_pkg,
                    &olean_digests,
                    &tier_digests,
                );
            }
        }
    }
    Ok(())
}

pub(super) fn node_is_kernel_audited_in_untrusted(
    _store: &TurboStore,
    canon_dir: &Path,
    node: &crate::module_builder::ModuleNode,
) -> bool {
    is_file_hash_verified_in_lake_build(canon_dir, &node.src_path, &node.src_blake3)
}

#[cfg(test)]
pub(crate) fn lake_recheck_dependents(
    canon_dir: &Path,
    edits: &[String],
    rev: Option<&str>,
) -> Result<(usize, Vec<PathBuf>, Vec<String>)> {
    let (count, files, mods, _overlay) =
        lake_recheck_dependents_with_store(None, canon_dir, edits, rev, false)?;
    Ok((count, files, mods))
}

#[allow(clippy::type_complexity)]
pub(crate) fn lake_recheck_dependents_with_store(
    store_opt: Option<&TurboStore>,
    canon_dir: &Path,
    edits: &[String],
    rev: Option<&str>,
    retain_standalone_oleans: bool,
) -> Result<(
    usize,
    Vec<PathBuf>,
    Vec<String>,
    Option<StandaloneOleanOverlay>,
)> {
    lake_recheck_dependents_with_store_and_options(
        store_opt,
        canon_dir,
        edits,
        rev,
        retain_standalone_oleans,
        false,
    )
}

#[allow(clippy::type_complexity)]
pub(crate) fn lake_recheck_dependents_with_store_and_options(
    store_opt: Option<&TurboStore>,
    canon_dir: &Path,
    edits: &[String],
    rev: Option<&str>,
    retain_standalone_oleans: bool,
    allow_sorry: bool,
) -> Result<(
    usize,
    Vec<PathBuf>,
    Vec<String>,
    Option<StandaloneOleanOverlay>,
)> {
    if !has_lake_config(canon_dir) {
        anyhow::bail!(
            "non-local edit in {} needs its dependents re-checked, but {} has no Lake config: refusing to pass",
            edits.join(", "),
            canon_dir.display()
        );
    }
    validate_check_layout(canon_dir)?;
    let closure = compute_project_dependent_closure(canon_dir, edits, false)?;
    if let Some(dag) = &closure.dag {
        validate_module_outputs(&closure.cfg, dag)?;
    }
    {
        let allowed = splitter::allowed_axioms();
        let assurance = crate::module_builder::discover_trusted_assurance_surface(
            canon_dir,
            &closure.cfg.root_pkg,
            &allowed,
        );
        let precheck_files: Vec<PathBuf> = collect_project_lean_files(canon_dir, false, None)
            .into_iter()
            .filter(|f| {
                let cf = f.canonicalize().unwrap_or_else(|_| f.clone());
                !assurance.canon_paths.contains(&cf)
            })
            .collect();
        crate::module_builder::reject_imported_macro_trigger_invocations_with_cfg(
            Some(&closure.cfg),
            &precheck_files,
            None,
            None,
        )?;
    }
    let edited_set: HashSet<PathBuf> = edits
        .iter()
        .map(|e| canon_dir.join(e))
        .map(|p| p.canonicalize().unwrap_or(p))
        .collect();
    let edited_standalone: std::collections::BTreeSet<String> = closure
        .standalone_all
        .iter()
        .filter(|(_, s)| edited_set.contains(&s.src_path))
        .map(|(m, _)| m.clone())
        .collect();

    let mut effective_standalone = closure.standalone_modules.clone();
    let (dag_count, files, mods) = match (closure.dag_modules.clone(), closure.dag_files.clone()) {
        // As in `ensure_project_imports_fresh_for_check`: a module whose input-bearing library is
        // not the one Lake attributes it to has to be asked for by library name, or Lake compares
        // an input-blind trace and reports it up to date.
        (Some(mods), Some(files)) if !mods.is_empty() => {
            let mut store_root_buf: Option<PathBuf> = None;
            let store_root: Option<&Path> = match store_opt {
                Some(s) => Some(s.root.as_path()),
                None => {
                    let p = std::env::temp_dir().join(format!(
                        "turbo_cutoff_probe_{}_{}",
                        std::process::id(),
                        pack::next_tmp_id()
                    ));
                    let _ = fs::create_dir_all(&p);
                    store_root_buf = Some(p);
                    store_root_buf.as_deref()
                }
            };
            let allowed = splitter::allowed_axioms();
            let assurance = crate::module_builder::discover_trusted_assurance_surface(
                canon_dir,
                &closure.cfg.root_pkg,
                &allowed,
            );
            let non_assurance_files: Vec<PathBuf> = files
                .iter()
                .filter(|f| {
                    let cf = f.canonicalize().unwrap_or_else(|_| (*f).clone());
                    !assurance.canon_paths.contains(&cf)
                })
                .cloned()
                .collect();
            crate::module_builder::reject_imported_macro_trigger_invocations_with_cfg(
                Some(&closure.cfg),
                &non_assurance_files,
                None,
                None,
            )?;
            let touches_assurance = closure
                .edited_dag_modules
                .iter()
                .any(|m| assurance.mod_names.contains(m));
            let cutoff_attempted = if !allow_sorry && !touches_assurance {
                if let (Some(sr), Some(dag)) = (store_root, closure.dag.as_ref()) {
                    let stage1_targets =
                        lake_refresh_targets(canon_dir, &closure.edited_dag_modules);
                    let stage1_only_modules = !closure.edited_dag_modules.is_empty()
                        && closure.deleted_modules.is_empty()
                        && stage1_targets == closure.edited_dag_modules;
                    if stage1_only_modules {
                        capture_pre_rebuild_module_baselines(
                            sr,
                            &closure.cfg,
                            dag,
                            &closure.edited_dag_modules,
                            rev,
                            false,
                        )
                        .map(|baselines| (sr, dag, baselines))
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };

            if let Some((sr, dag, baselines)) = cutoff_attempted {
                let (pre_raw_manifest, pre_manifest) = load_pre_rebuild_root_manifest(canon_dir);
                if let Some(s) = store_opt {
                    let mut mut_store = TurboStore::open(Some(&s.root))?;
                    crate::module_builder::build_project_modules_native(
                        &mut mut_store,
                        canon_dir,
                        &closure.edited_dag_modules,
                        "trusted",
                        0,
                        false,
                        true,
                        None,
                    )?;
                } else {
                    lake_build_modules(canon_dir, &closure.edited_dag_modules, rev)?;
                }
                let verdicts =
                    evaluate_post_rebuild_module_cutoffs(sr, &closure.cfg, dag, &baselines, false);
                let (rechecked_mods, rechecked_files, stage2_standalone, node_fresh_memo) =
                    compute_stage2_dependent_closure_after_cutoff(
                        canon_dir,
                        &closure,
                        dag,
                        &edited_standalone,
                        &baselines,
                        &verdicts,
                        &pre_raw_manifest,
                        pre_manifest.as_ref(),
                        None,
                    )?;
                let edited_dag_set: HashSet<&str> = closure
                    .edited_dag_modules
                    .iter()
                    .map(String::as_str)
                    .collect();
                let stage2_only_mods: Vec<String> = rechecked_mods
                    .iter()
                    .filter(|m| !edited_dag_set.contains(m.as_str()))
                    .cloned()
                    .collect();
                if !stage2_only_mods.is_empty() {
                    if let Some(s) = store_opt {
                        let mut mut_store = TurboStore::open(Some(&s.root))?;
                        crate::module_builder::build_project_modules_native(
                            &mut mut_store,
                            canon_dir,
                            &stage2_only_mods,
                            "trusted",
                            0,
                            false,
                            true,
                            None,
                        )?;
                    } else {
                        lake_build_modules(
                            canon_dir,
                            &lake_refresh_targets(canon_dir, &stage2_only_mods),
                            rev,
                        )?;
                    }
                }
                if !allow_sorry {
                    if let Some(s) = store_opt {
                        stamp_manifest_after_lake_cutoff_rebuild(
                            s,
                            canon_dir,
                            &closure.cfg,
                            dag,
                            &rechecked_mods,
                        )?;
                    }
                    refresh_cutoff_shielded_manifest_and_traces(
                        canon_dir,
                        &closure.cfg,
                        dag,
                        &rechecked_mods,
                        &verdicts,
                        &node_fresh_memo,
                        &pre_raw_manifest,
                        pre_manifest.as_ref(),
                    );
                }
                if let Some(ref tmp_p) = store_root_buf {
                    let _ = fs::remove_dir_all(tmp_p);
                }
                effective_standalone = stage2_standalone;
                (rechecked_mods.len(), rechecked_files, rechecked_mods)
            } else {
                lake_build_modules(canon_dir, &lake_refresh_targets(canon_dir, &mods), rev)?;
                if !allow_sorry {
                    if let (Some(s), Some(dag)) = (store_opt, closure.dag.as_ref()) {
                        let _ = stamp_manifest_after_lake_cutoff_rebuild(
                            s,
                            canon_dir,
                            &closure.cfg,
                            dag,
                            &mods,
                        );
                    }
                }
                if let Some(ref tmp_p) = store_root_buf {
                    let _ = fs::remove_dir_all(tmp_p);
                }
                (mods.len(), files, mods)
            }
        }
        (Some(_), Some(_)) => (0, Vec::new(), Vec::new()),
        _ => {
            lake_build_modules(canon_dir, &closure.lake_seeds, rev)?;
            let all_files = collect_project_lean_files(canon_dir, false, None);
            let fallback_mods: Vec<String> = all_files
                .iter()
                .filter_map(|f| f.strip_prefix(canon_dir).ok())
                .map(|r| crate::module_builder::rel_slash_to_module_name(&r.with_extension("").to_string_lossy()))
                .collect();
            (0, all_files, fallback_mods)
        }
    };
    let (standalone_files, overlay) = check_and_audit_standalone_modules(
        store_opt,
        canon_dir,
        &effective_standalone,
        false,
        None,
        rev,
        retain_standalone_oleans,
        allow_sorry,
    )?;
    let mut files = files;
    let mut mods = mods;
    if retain_standalone_oleans {
        files.extend(standalone_files);
        mods.extend(
            effective_standalone
                .iter()
                .map(|spec| spec.module_name.clone()),
        );
    }
    let standalone_count = effective_standalone.len();
    Ok((dag_count + standalone_count, files, mods, overlay))
}

pub(crate) fn ensure_modules_and_imports_replayed(
    store: &TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
    module_names: &[String],
) -> Result<usize> {
    crate::module_builder::ensure_imported_oleans_replayed_with_roots(
        store,
        canon_dir,
        target_files,
        module_names,
    )
}

pub(crate) fn untrusted_recheck_dependents(
    store: &mut TurboStore,
    canon_dir: &Path,
    edits: &[String],
    trust_domain: &str,
    json: bool,
) -> Result<(usize, bool, Option<StandaloneOleanOverlay>)> {
    if !has_lake_config(canon_dir) {
        anyhow::bail!(
            "non-local edit in {} needs its dependents re-checked, but {} has no Lake config: refusing to pass",
            edits.join(", "),
            canon_dir.display()
        );
    }
    let closure = compute_project_dependent_closure(canon_dir, edits, true)?;
    let edited_set: HashSet<PathBuf> = edits
        .iter()
        .map(|e| canon_dir.join(e))
        .map(|p| p.canonicalize().unwrap_or(p))
        .collect();
    let edited_standalone: std::collections::BTreeSet<String> = closure
        .standalone_all
        .iter()
        .filter(|(_, s)| edited_set.contains(&s.src_path))
        .map(|(m, _)| m.clone())
        .collect();

    let cfg = closure.cfg.clone();
    let cutoff_baselines = if let Some(ref dag) = closure.dag {
        if !closure.edited_dag_modules.is_empty() && closure.deleted_modules.is_empty() {
            capture_pre_rebuild_module_baselines(
                &store.root,
                &cfg,
                dag,
                &closure.edited_dag_modules,
                None,
                true,
            )
        } else {
            None
        }
    } else {
        None
    };

    let mut verified_targets = HashSet::new();
    let (dag_count, built_all, effective_standalone) = if let (Some(dag), Some(baselines)) =
        (closure.dag.as_ref(), cutoff_baselines.as_ref())
    {
        let (pre_raw_manifest, pre_manifest) = load_pre_rebuild_root_manifest(canon_dir);
        crate::module_builder::build_project_modules_native(
            store,
            canon_dir,
            &closure.edited_dag_modules,
            trust_domain,
            1,
            true,
            json,
            None,
        )
        .map_err(|e| e.context("Untrusted PR Stage-1 dependent re-check failed"))?;
        let built_stage1 = crate::module_builder::build_module_dag_with_trust(
            &cfg,
            &closure.edited_dag_modules,
            true,
        )?;
        verified_targets.extend(built_stage1.nodes.into_keys());

        let verdicts =
            evaluate_post_rebuild_module_cutoffs(&store.root, &cfg, dag, baselines, true);
        let (rechecked_mods, _rechecked_files, stage2_standalone, node_fresh_memo) =
            compute_stage2_dependent_closure_after_cutoff(
                canon_dir,
                &closure,
                dag,
                &edited_standalone,
                baselines,
                &verdicts,
                &pre_raw_manifest,
                pre_manifest.as_ref(),
                Some(store),
            )?;
        let edited_dag_set: HashSet<&str> = closure
            .edited_dag_modules
            .iter()
            .map(String::as_str)
            .collect();
        let mut stage2_targets: Vec<String> = rechecked_mods
            .iter()
            .filter(|m| !edited_dag_set.contains(m.as_str()))
            .cloned()
            .collect();

        let _ = stamp_manifest_after_lake_cutoff_rebuild(
            store,
            canon_dir,
            &cfg,
            dag,
            &closure.edited_dag_modules,
        );
        refresh_cutoff_shielded_manifest_and_traces(
            canon_dir,
            &cfg,
            dag,
            &rechecked_mods,
            &verdicts,
            &node_fresh_memo,
            &pre_raw_manifest,
            pre_manifest.as_ref(),
        );
        for (m, n) in &dag.nodes {
            if !rechecked_mods.contains(m)
                && node_is_kernel_audited_in_untrusted(store, canon_dir, n)
            {
                verified_targets.insert(m.clone());
            }
        }

        let standalone_names: HashSet<&str> = stage2_standalone.iter().map(|s| s.module_name.as_str()).collect();
        let standalone_target_imports = collect_standalone_pkg_imports(&cfg, &standalone_names, &stage2_standalone);

        for imp in standalone_target_imports {
            if !stage2_targets.contains(&imp) && !verified_targets.contains(&imp) {
                stage2_targets.push(imp);
            }
        }
        if !stage2_targets.is_empty() {
            crate::module_builder::build_project_modules_native(
                store,
                canon_dir,
                &stage2_targets,
                trust_domain,
                1,
                true,
                json,
                None,
            )
            .map_err(|e| e.context("Untrusted PR Stage-2 dependent re-check failed"))?;
            let built_stage2 =
                crate::module_builder::build_module_dag_with_trust(&cfg, &stage2_targets, true)?;
            verified_targets.extend(built_stage2.nodes.into_keys());
            let _ = stamp_manifest_after_lake_cutoff_rebuild(
                store,
                canon_dir,
                &cfg,
                dag,
                &stage2_targets,
            );
            refresh_cutoff_shielded_manifest_and_traces(
                canon_dir,
                &cfg,
                dag,
                &rechecked_mods,
                &verdicts,
                &node_fresh_memo,
                &pre_raw_manifest,
                pre_manifest.as_ref(),
            );
        }
        (rechecked_mods.len(), false, stage2_standalone)
    } else {
        let standalone_names: HashSet<&str> = closure.standalone_modules.iter().map(|s| s.module_name.as_str()).collect();
        let standalone_target_imports = collect_standalone_pkg_imports(&cfg, &standalone_names, &closure.standalone_modules);

        let (mut targets, dag_count, built_all) = match closure.dag_modules {
            Some(mods) if !mods.is_empty() => {
                let n = mods.len();
                (mods, n, false)
            }
            Some(_) => (Vec::new(), 0, false),
            None => (closure.dag_seeds, 0, true),
        };
        if !built_all {
            for imp in standalone_target_imports {
                if !targets.contains(&imp) {
                    targets.push(imp);
                }
            }
        }
        if built_all || !targets.is_empty() {
            crate::module_builder::build_project_modules_native(
                store,
                canon_dir,
                &targets,
                trust_domain,
                1,
                true,
                json,
                None,
            )
            .map_err(|e| e.context("Untrusted PR dependent re-check failed"))?;
            let built_dag =
                crate::module_builder::build_module_dag_with_trust(&cfg, &targets, true)?;
            verified_targets.extend(built_dag.nodes.into_keys());
        }
        (dag_count, built_all, closure.standalone_modules)
    };

    let (_standalone_files, overlay) = check_and_audit_standalone_modules(
        Some(store),
        canon_dir,
        &effective_standalone,
        true,
        Some(&verified_targets),
        None,
        true,
        false,
    )?;
    Ok((dag_count + effective_standalone.len(), built_all, overlay))
}

/// Build any standalone (non-target) project modules transitively imported by `target_files`
/// and return an overlay holding their audited `.olean` directory.
pub(crate) fn build_imported_standalone_modules_overlay(
    store: &mut TurboStore,
    canon_dir: &Path,
    target_files: &[PathBuf],
    is_untrusted: bool,
    trust_domain: &str,
    json: bool,
    rev: Option<&str>,
) -> Result<Option<StandaloneOleanOverlay>> {
    if !has_lake_config(canon_dir) || target_files.is_empty() {
        return Ok(None);
    }
    let cfg =
        match crate::module_builder::resolve_project_config_with_trust(canon_dir, is_untrusted) {
            Ok(c) => c,
            Err(_) if !is_untrusted => return Ok(None),
            Err(e) => return Err(e),
        };
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let target_canon_set: HashSet<PathBuf> = target_files.iter().map(|f| canon(f)).collect();
    let root_base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
    let mut seeds: Vec<String> = cfg
        .root_pkg
        .libs
        .iter()
        .filter(|l| {
            !crate::module_builder::lib_sources_all_excluded_by_cli(&cfg.root_pkg, l)
                || crate::module_builder::expand_lib_configured_modules(&cfg.root_pkg, l)
                    .is_ok_and(|pairs| {
                        pairs.iter().any(|(_, p)| target_canon_set.contains(&canon(p)))
                    })
        })
        .map(|l| format!("@{}/{}", root_base, l.name))
        .collect();
    for exe in &cfg.root_pkg.exes {
        if crate::module_builder::exe_source_excluded_by_cli(&cfg.root_pkg, exe) {
            let exe_targeted =
                crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, &exe.root)
                    .is_some_and(|spec| target_canon_set.contains(&canon(&spec.src_path)));
            if !exe_targeted {
                continue;
            }
        }
        let target = format!("@{}/{}:default", root_base, exe.name);
        if !seeds.contains(&target) {
            seeds.push(target);
        }
    }
    let dag_opt = if is_untrusted {
        Some(crate::module_builder::build_module_dag_with_trust(
            &cfg, &seeds, true,
        )?)
    } else {
        crate::module_builder::build_module_dag_with_trust(&cfg, &seeds, false).ok()
    };
    let empty_edits = HashSet::new();
    let standalone_all = discover_standalone_project_modules(
        canon_dir,
        &cfg,
        dag_opt.as_ref(),
        &empty_edits,
        is_untrusted,
        false,
    )?;
    if is_untrusted {
        for f in target_files {
            let imps = read_header_imports_from_file(f)
                .ok_or_else(|| anyhow::anyhow!("Malformed Lean header in `{}`: fail-closed", f.display()))?;
            for imp in imps {
                if !standalone_all.contains_key(&imp) {
                    verify_untrusted_standalone_import_site(&cfg, &imp)?;
                }
            }
        }
    }
    if standalone_all.is_empty() {
        return Ok(None);
    }
    let mut needed: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut worklist: Vec<String> = target_files
        .iter()
        .flat_map(|f| read_header_imports_from_file(f).unwrap_or_default())
        .collect();
    for (m, spec) in &standalone_all {
        if target_canon_set.contains(&spec.src_path) {
            for imp in &spec.imports {
                worklist.push(imp.clone());
            }
        }
        // Only treat `m` itself as an imported standalone prerequisite when another target imports `m`,
        // not when `m` is the file undergoing local per-theorem shard checks.
        let _ = m;
    }
    let mut visited = HashSet::new();
    while let Some(m) = worklist.pop() {
        if !visited.insert(m.clone()) {
            continue;
        }
        if let Some(spec) = standalone_all.get(&m) {
            needed.insert(m.clone());
            for sub in &spec.imports {
                if !visited.contains(sub) {
                    worklist.push(sub.clone());
                }
            }
        }
    }
    if needed.is_empty() {
        return Ok(None);
    }
    let ordered = topologically_order_standalone_modules(&standalone_all, &needed)?;
    let mut verified_targets_opt: Option<HashSet<String>> = None;
    if is_untrusted {
        let standalone_names: HashSet<&str> = ordered.iter().map(|s| s.module_name.as_str()).collect();
        let mut target_imports = collect_standalone_pkg_imports(&cfg, &standalone_names, &ordered);
        let mut non_standalone_target_imps: Vec<String> = Vec::new();
        for f in target_files {
            for imp in read_header_imports_from_file(f).unwrap_or_default() {
                if !standalone_names.contains(imp.as_str()) {
                    non_standalone_target_imps.push(imp.clone());
                    if is_importable_pkg_module(&cfg, &imp) {
                        target_imports.push(imp);
                    }
                }
            }
        }
        target_imports.sort();
        target_imports.dedup();
        if !target_imports.is_empty() {
            crate::module_builder::build_project_modules_native(
                store,
                canon_dir,
                &target_imports,
                trust_domain,
                1,
                true,
                json,
                None,
            )
            .context("Untrusted standalone module target-import build failed")?;
            let sub_dag =
                crate::module_builder::build_module_dag_with_trust(&cfg, &target_imports, true)?;
            verified_targets_opt = Some(sub_dag.nodes.into_keys().collect());
        } else {
            verified_targets_opt = Some(HashSet::new());
        }
        let all_standalone_names: HashSet<&str> = standalone_all.keys().map(String::as_str).collect();
        let (base_lp, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        verify_untrusted_standalone_imported_oleans(&cfg, &base_lp, &all_standalone_names, &non_standalone_target_imps)?;
    }
    let (_files, overlay) = check_and_audit_standalone_modules(
        Some(store),
        canon_dir,
        &ordered,
        is_untrusted,
        verified_targets_opt.as_ref(),
        rev,
        true,
        false,
    )?;
    Ok(overlay)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp_dir(tag: &str) -> PathBuf {
        std::env::temp_dir().join(format!(
            "turbo_lb_freshness_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ))
    }

    #[test]
    fn lake_failure_excerpt_keeps_error_lines_before_the_tail() {
        let mut lines: Vec<String> = vec!["error: Gen: some modules have bad imports".into()];
        lines.extend((0..100).map(|i| format!("info: line {i}")));
        lines.push("error: build failed".into());
        let excerpt = lake_failure_excerpt(&lines.join("\n"));
        assert!(excerpt.starts_with("error: Gen: some modules have bad imports\n...\n"));
        assert!(excerpt.ends_with("info: line 99\nerror: build failed"));
        assert_eq!(excerpt.lines().count(), 2 + 40);
        assert_eq!(excerpt.matches("error: build failed").count(), 1);
        // Nothing to add: a short log, or a long one whose errors are all in the tail.
        let short = "info: a\nerror: build failed";
        assert_eq!(lake_failure_excerpt(short), short);
        let tail_only = lines[1..].join("\n");
        assert_eq!(
            lake_failure_excerpt(&tail_only),
            lines[lines.len() - 40..].join("\n")
        );
    }

    /// Lake reports a lib whose root file is missing as soon as it resolves the lib, before
    /// thousands of lines of other modules' output; the error must reach the caller.
    #[test]
    fn lake_build_failure_reports_error_lines_beyond_the_tail() -> Result<()> {
        let dir = tmp_dir("lake_error_lines");
        fs::create_dir_all(&dir)?;
        fs::write(
            dir.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib P where\nlean_lib Gen where\n  roots := #[`Gen]\n",
        )?;
        // Unique per run, so a Lake artifact cache cannot replay `P` without its output.
        let run = dir.file_name().unwrap().to_string_lossy().into_owned();
        let chatter: String = (0..60)
            .map(|i| format!("#eval IO.println \"{run} line {i}\"\n"))
            .collect();
        fs::write(dir.join("P.lean"), chatter)?;
        let err = lake_build_modules(&dir, &["P".into(), "Gen".into()], None)
            .expect_err("Gen has no root file")
            .to_string();
        assert!(
            err.contains("error: Gen: some modules have bad imports"),
            "{err}"
        );
        assert!(err.contains("line 59"), "{err}");
        // A lib whose root exists but fails is still a failure, with its error in the report.
        fs::write(dir.join("P.lean"), "theorem bad : 1 = 2 := rfl\n")?;
        let err = lake_build_modules(&dir, &["P".into()], None)
            .expect_err("P does not elaborate")
            .to_string();
        assert!(err.contains("error:"), "{err}");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// Run `f` with `TURBO_LEAN_NO_REBUILD_UPSTREAM` forced to `enabled`, restoring the ambient
    /// value afterwards (tests run under `RUST_TEST_THREADS=1`; the lock also guards against
    /// unrelated env-toggling tests).
    fn with_no_rebuild_upstream<R>(enabled: bool, f: impl FnOnce() -> R) -> R {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env = crate::module_builder::NO_REBUILD_UPSTREAM_ENV;
        let saved = std::env::var(env).ok();
        if enabled {
            std::env::set_var(env, "1");
        } else {
            std::env::remove_var(env);
        }
        let out = f();
        match saved {
            Some(v) => std::env::set_var(env, v),
            None => std::env::remove_var(env),
        }
        out
    }

    fn fixture_pkg(
        pkg_root: &Path,
        name: &str,
        lib_glob_root: &str,
    ) -> crate::module_builder::PackageConfig {
        crate::module_builder::PackageConfig { recipes_deferred: None,
            name: name.to_string(),
            base_name: String::new(),
            pkg_root: pkg_root.to_path_buf(),
            config_file_kind: "lakefile.toml".to_string(),
            src_dir: PathBuf::from("src"),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: vec![crate::module_builder::LeanLibConfig { src_dir_refused: false,
                name: lib_glob_root.to_string(),
                src_dir: None,
                roots: Vec::new(),
                globs: vec![crate::module_builder::GlobSpec::AndSubmodules(
                    lib_glob_root.to_string(),
                )],
                more_lean_args: Vec::new(),
                weak_lean_args: Vec::new(),
                lean_options: Default::default(),
                precompile_modules: None,
                platform_independent: None,
                default_facets: Vec::new(),
                is_default_target: true,
                needs: Vec::new(),
                custom_target_needs: Vec::new(),
                unsupported: None,
                native_unsupported: None,
                lib_name: None,
                link_unsupported: None,
                refused_src_dir: None,
            }],
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: "fixture".to_string(),
            pre_recipe_config_digest: String::new(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        }
    }

    fn fixture_project_config(
        root: &crate::module_builder::PackageConfig,
    ) -> crate::module_builder::ProjectConfig {
        crate::module_builder::ProjectConfig {
            toolchain: "leanprover/lean4:v4.36.0".to_string(),
            lean_bin: PathBuf::from("lean"),
            lean_githash: "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9".to_string(),
            toolchain_lib_lean: PathBuf::from("/nonexistent/lean/library"),
            toolchain_lib: PathBuf::from("/nonexistent/lean"),
            root_pkg: root.clone(),
            manifest_packages: Vec::new(),
            dep_pkgs: Vec::new(),
            canonical_config_digest: "fixture".to_string(),
            is_untrusted: false,
        }
    }

    // ------------------------------------------------------------------
    // #442: `.ir` files participate in the standalone re-check tree.
    // ------------------------------------------------------------------

    #[test]
    fn standalone_olean_tree_rel_stem_includes_ir() {
        assert_eq!(
            standalone_olean_tree_rel_stem("Up/Base.ir").as_deref(),
            Some("Up/Base")
        );
        assert_eq!(
            standalone_olean_tree_rel_stem("Up/Base.olean").as_deref(),
            Some("Up/Base")
        );
        assert_eq!(
            standalone_olean_tree_rel_stem("Up/Base.olean.server").as_deref(),
            Some("Up/Base")
        );
        assert_eq!(
            standalone_olean_tree_rel_stem("Up/Base.olean.private").as_deref(),
            Some("Up/Base")
        );
        assert_eq!(
            standalone_olean_tree_rel_stem("Up/Base.ilean").as_deref(),
            Some("Up/Base")
        );
        // Non-search-path sidecars and foreign artifacts never merge.
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.c"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.trace"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.olean.hash"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.ir.sig"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.lean"), None);
    }

    #[test]
    fn standalone_olean_tree_rel_stem_ir_only_at_extension_boundary() {
        // `.ir` is stripped only as the whole trailing extension of the file name.
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.ir.sig"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.ir.bak"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.irx"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.olean.ir"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base.ir.ir"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/.ir"), None);
        assert_eq!(standalone_olean_tree_rel_stem(".ir"), None);
        assert_eq!(standalone_olean_tree_rel_stem("Up/Base..ir"), None);
        // A directory named like an artifact never makes its children artifacts.
        assert_eq!(standalone_olean_tree_rel_stem("Up.ir/Base.c"), None);
        assert_eq!(
            standalone_olean_tree_rel_stem("Up.ir/Base.ir").as_deref(),
            Some("Up.ir/Base")
        );
        assert_eq!(
            standalone_olean_tree_rel_stem("Up.ir").as_deref(),
            Some("Up")
        );
    }

    // ------------------------------------------------------------------
    // #483.2 / #339 (P10) review fix: CAS content-freshness fails closed.
    // ------------------------------------------------------------------

    #[test]
    fn cas_hardlink_content_fresh_requires_known_matching_source_hash() {
        let h = "a".repeat(64);
        let other = "b".repeat(64);
        // Baseline: everything present and matching.
        assert!(cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            Some(&h),
            Some(&h)
        ));
        // `cur_hash = None` (symlinked `.lean` under O_NOFOLLOW / read error): `manifest_stale`
        // is vacuously `false`, yet the bypass must fail closed.
        assert!(!cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            None,
            Some(&h)
        ));
        // Missing manifest entry / mismatched or empty hashes fail closed too.
        assert!(!cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            Some(&h),
            None
        ));
        assert!(!cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            Some(&h),
            Some(&other)
        ));
        assert!(!cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            Some(""),
            Some("")
        ));
        // Each remaining guard is required.
        for (flag, present, cas, id_stale, man_stale) in [
            (false, true, true, false, false),
            (true, false, true, false, false),
            (true, true, false, false, false),
            (true, true, true, true, false),
            (true, true, true, false, true),
        ] {
            assert!(!cas_hardlink_content_fresh_decision(
                flag,
                present,
                cas,
                id_stale,
                man_stale,
                Some(&h),
                Some(&h)
            ));
        }
    }

    #[cfg(unix)]
    #[test]
    fn cas_hardlinked_olean_with_symlinked_source_is_not_content_fresh() -> Result<()> {
        // End-to-end shape of the Opus finding: a symlinked `.lean` yields no source hash
        // (`compute_cached_source_blake3` refuses symlinks), so the CAS bypass must not fire.
        let dir = tmp_dir("cas_symlink_src");
        fs::create_dir_all(&dir)?;
        let real = dir.join("Real.lean");
        fs::write(&real, "def x := 1\n")?;
        let link = dir.join("Base.lean");
        std::os::unix::fs::symlink(&real, &link)?;
        let cur_hash = compute_cached_source_blake3(&link);
        let recorded = blake3::hash(&fs::read(&real)?).to_hex().to_string();
        assert!(
            !cas_hardlink_content_fresh_decision(
                true,
                true,
                true,
                false,
                false,
                cur_hash.as_deref(),
                Some(&recorded)
            ),
            "symlinked/unreadable source must fail closed (cur_hash = {cur_hash:?})"
        );
        let missing = compute_cached_source_blake3(&dir.join("Gone.lean"));
        assert!(missing.is_none());
        assert!(!cas_hardlink_content_fresh_decision(
            true,
            true,
            true,
            false,
            false,
            missing.as_deref(),
            Some(&recorded)
        ));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn frozen_cone_stale_error_names_every_stale_import_and_refuses_deletion() {
        let msg =
            frozen_cone_stale_upstream_error(&["Dep.Prebuilt".to_string(), "Up.A".to_string()]);
        assert!(msg.contains("--no-rebuild-upstream"));
        assert!(msg.contains("Dep.Prebuilt") && msg.contains("Up.A"));
        assert!(msg.contains("delete"));
    }

    #[test]
    fn merge_pkg_oleans_includes_ir_files_in_recheck_tree() -> Result<()> {
        let dir = tmp_dir("merge_ir");
        let pkg_root = dir.join("proj");
        let lib_lean = pkg_root.join(".lake/build/lib/lean");
        fs::create_dir_all(lib_lean.join("Up"))?;
        fs::create_dir_all(pkg_root.join("src/Up"))?;
        fs::write(pkg_root.join("src/Up.lean"), "prelude\n")?;
        fs::write(pkg_root.join("src/Up/Base.lean"), "def baseVal := 1\n")?;
        fs::write(lib_lean.join("Up.olean"), b"o1")?;
        fs::write(lib_lean.join("Up.ir"), b"ir1")?;
        fs::write(lib_lean.join("Up.ilean"), b"i1")?;
        fs::write(lib_lean.join("Up.olean.server"), b"s1")?;
        fs::write(lib_lean.join("Up.c"), b"c1")?;
        fs::write(lib_lean.join("Up.olean.hash"), b"h1")?;
        fs::write(lib_lean.join("Up/Base.olean"), b"o2")?;
        fs::write(lib_lean.join("Up/Base.ir"), b"ir2")?;
        fs::write(lib_lean.join("Stranger.olean"), b"x")?;

        let pkg = fixture_pkg(&pkg_root, "proj", "Up");
        let dst = dir.join("dst/oleans");
        fs::create_dir_all(&dst)?;
        merge_pkg_oleans_into_staging(&pkg, true, &dst, false, &HashSet::new(), false, None)?;

        // RED-then-GREEN (#442): without the `.ir` suffix in the merge stem, `Up.ir` /
        // `Up/Base.ir` are absent and Lean 4.31+ module-system imports fail with
        // `missing IR data file` once `olean_out_dir` pins module resolution.
        for f in [
            "Up.olean",
            "Up.ir",
            "Up.ilean",
            "Up.olean.server",
            "Up/Base.olean",
            "Up/Base.ir",
        ] {
            assert!(dst.join(f).is_file(), "expected merged artifact `{f}`");
        }
        assert_eq!(fs::read(dst.join("Up.ir"))?, b"ir1".to_vec());
        assert_eq!(fs::read(dst.join("Up/Base.ir"))?, b"ir2".to_vec());
        assert!(
            !dst.join("Up.c").exists(),
            "`.c` is not a search-path artifact"
        );
        assert!(!dst.join("Up.olean.hash").exists());
        assert!(
            !dst.join("Stranger.olean").exists(),
            "non-package `.olean`s are never merged"
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    // ------------------------------------------------------------------
    // #441: standalone re-check compiles honor TURBO_LEAN_MODULE_TIMEOUT_SECS.
    // ------------------------------------------------------------------

    #[test]
    fn standalone_recheck_timeout_follows_module_timeout_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved = std::env::var("TURBO_LEAN_MODULE_TIMEOUT_SECS").ok();
        let set = |v: Option<&str>| match v {
            Some(v) => std::env::set_var("TURBO_LEAN_MODULE_TIMEOUT_SECS", v),
            None => std::env::remove_var("TURBO_LEAN_MODULE_TIMEOUT_SECS"),
        };
        // Default: the historical 300 s is preserved when nothing is configured.
        set(None);
        assert_eq!(
            standalone_recheck_compile_timeout(false),
            std::time::Duration::from_secs(300)
        );
        assert_eq!(
            standalone_recheck_compile_timeout(true),
            std::time::Duration::from_secs(300)
        );
        // RED-then-GREEN (#441): the env-configured timeout now governs the re-check phase.
        set(Some("45"));
        assert_eq!(
            standalone_recheck_compile_timeout(false),
            std::time::Duration::from_secs(45)
        );
        assert_eq!(
            standalone_recheck_compile_timeout(true),
            std::time::Duration::from_secs(45)
        );
        // Untrusted-mode clamp still applies through the re-check phase.
        set(Some("5"));
        assert_eq!(
            standalone_recheck_compile_timeout(true),
            std::time::Duration::from_secs(15)
        );
        set(Some("100000"));
        assert_eq!(
            standalone_recheck_compile_timeout(true),
            std::time::Duration::from_secs(600)
        );
        match saved {
            Some(v) => std::env::set_var("TURBO_LEAN_MODULE_TIMEOUT_SECS", v),
            None => std::env::remove_var("TURBO_LEAN_MODULE_TIMEOUT_SECS"),
        }
    }

    // ------------------------------------------------------------------
    // #440: same-filesystem staging base (never copy into /dev/shm).
    // ------------------------------------------------------------------

    #[test]
    fn choose_same_fs_staging_base_prefers_hardlink_compatible_device() {
        let dev_of = |p: &Path| match p.to_str() {
            Some("shm") | Some("tmp") => Some(1),
            Some("store") | Some("proj") => Some(2),
            _ => None,
        };
        // Preferred already shares the sources' device: keep it.
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("store"),
                &[PathBuf::from("proj")],
                &[],
                &dev_of
            ),
            PathBuf::from("store")
        );
        // Cross-device preferred: the first same-device fallback wins.
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("shm"),
                &[PathBuf::from("proj")],
                &[PathBuf::from("tmp"), PathBuf::from("store")],
                &dev_of
            ),
            PathBuf::from("store")
        );
        // No same-device fallback: keep the preferred base (per-file copy fallback remains).
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("shm"),
                &[PathBuf::from("proj")],
                &[PathBuf::from("tmp")],
                &dev_of
            ),
            PathBuf::from("shm")
        );
        // Undeterminable source device: keep the preferred base.
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("shm"),
                &[PathBuf::from("nowhere")],
                &[PathBuf::from("store")],
                &dev_of
            ),
            PathBuf::from("shm")
        );
    }

    #[test]
    fn choose_same_fs_staging_base_cross_device_skips_tmpfs_temp_dir() {
        // Workspace `.olean` tree on disk (dev 2); `/dev/shm` and the system temp dir both on
        // tmpfs (dev 1, as on many CI hosts): the tmpfs temp dir must never be picked, the
        // store's same-device staging dir wins.
        let store_root = Path::new("/store");
        let tmp_candidate = private_temp_staging_candidate();
        let tmp_s = tmp_candidate.to_string_lossy().into_owned();
        let dev_of = |p: &Path| {
            let s = p.to_string_lossy();
            if s == "/dev/shm/stage" || s == tmp_s {
                Some(1)
            } else if s.starts_with("/store") || s.starts_with("/proj") {
                Some(2)
            } else {
                None
            }
        };
        let lake_scratch = Path::new("/proj/.lake/build/turbo_recheck_staging");
        let candidates = same_fs_staging_candidates(store_root, Some(lake_scratch));
        assert_eq!(
            candidates,
            vec![
                store_root.join("staging"),
                tmp_candidate.clone(),
                lake_scratch.to_path_buf()
            ]
        );
        assert!(
            candidates.iter().all(|c| c != &std::env::temp_dir()),
            "never stage directly inside raw shared temp_dir()"
        );
        assert!(
            candidates.iter().all(|c| !c.ends_with("lib/lean")),
            "never stage inside the `LEAN_PATH` `.olean` tree"
        );
        let src = [PathBuf::from("/proj/.lake/build/lib/lean")];
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("/dev/shm/stage"),
                &src,
                &candidates,
                &dev_of
            ),
            store_root.join("staging")
        );

        // Store also on tmpfs: only the `.lake` scratch shares the workspace device.
        let dev_store_tmpfs = |p: &Path| {
            let s = p.to_string_lossy();
            if s.starts_with("/proj") {
                Some(2)
            } else {
                Some(1)
            }
        };
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("/dev/shm/stage"),
                &src,
                &candidates,
                &dev_store_tmpfs
            ),
            lake_scratch.to_path_buf()
        );
        // ... and when `.lake` must stay untouched there is no same-device candidate: fall back
        // cleanly to the preferred base (per-file copy), never to the cross-device temp dir.
        let no_lake = same_fs_staging_candidates(store_root, None);
        assert_eq!(no_lake.len(), 2);
        assert_eq!(
            choose_same_fs_staging_base_with(
                Path::new("/dev/shm/stage"),
                &src,
                &no_lake,
                &dev_store_tmpfs
            ),
            PathBuf::from("/dev/shm/stage")
        );
    }

    #[cfg(unix)]
    #[test]
    fn ensure_private_dir_tightens_0755_store_staging_and_temp_fallback_for_private_scratch_dir()
    -> Result<()> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};

        let dir = tmp_dir("staging_perm_regression");
        let store_root = dir.join("store");
        let store_staging = store_root.join("staging");
        fs::create_dir_all(&store_staging)?;
        fs::set_permissions(&store_staging, fs::Permissions::from_mode(0o755))?;
        assert_eq!(
            fs::symlink_metadata(&store_staging)?.mode() & 0o777,
            0o755,
            "precondition: <store.root>/staging created with default umask 022 mode 0755"
        );
        // Prove the baseline bug: without `ensure_private_dir`, `PrivateScratchDir::create` fails
        // with PermissionDenied on a `0o755` `<store.root>/staging` directory.
        assert!(
            crate::check::PrivateScratchDir::create(&store_staging, "standalone_recheck").is_err(),
            "PrivateScratchDir::create must reject untightened 0o755 <store.root>/staging"
        );

        // Case 1: `<store.root>/staging` selected by `choose_same_fs_staging_base_with`
        // (preferred `/dev/shm` on dev 1, workspace + store on dev 2).
        let src = dir.join("proj/.lake/build/lib/lean");
        fs::create_dir_all(&src)?;
        let candidates = same_fs_staging_candidates(&store_root, None);
        let dev_store_match = |p: &Path| {
            if p == Path::new("/dev/shm/stage") {
                Some(1)
            } else if p.starts_with(&store_root) || p.starts_with(&src) {
                Some(2)
            } else {
                Some(3)
            }
        };
        let selected_store = choose_same_fs_staging_base_with(
            Path::new("/dev/shm/stage"),
            std::slice::from_ref(&src),
            &candidates,
            &dev_store_match,
        );
        assert_eq!(selected_store, store_staging);
        ensure_private_dir(&selected_store)?;
        assert_eq!(fs::symlink_metadata(&selected_store)?.mode() & 0o777, 0o700);
        let scratch_store =
            crate::check::PrivateScratchDir::create(&selected_store, "standalone_recheck")?;
        assert_eq!(
            fs::symlink_metadata(&scratch_store.path)?.mode() & 0o777,
            0o700
        );
        scratch_store.remove()?;

        // Case 2: fresh (not yet existing) `<store.root>/staging` is created with 0o700 directly.
        let fresh_staging = dir.join("fresh_store/staging");
        ensure_private_dir(&fresh_staging)?;
        assert_eq!(fs::symlink_metadata(&fresh_staging)?.mode() & 0o777, 0o700);
        let scratch_fresh =
            crate::check::PrivateScratchDir::create(&fresh_staging, "standalone_recheck")?;
        assert_eq!(
            fs::symlink_metadata(&scratch_fresh.path)?.mode() & 0o777,
            0o700
        );
        scratch_fresh.remove()?;

        // Case 3: `/tmp` fallback selects per-UID private subdir under `temp_dir()` (never raw
        // `/tmp`), tightens/creates it to 0o700, and succeeds in `PrivateScratchDir::create`.
        let tmp_candidate = private_temp_staging_candidate();
        assert_ne!(tmp_candidate, std::env::temp_dir());
        assert_eq!(tmp_candidate.parent(), Some(std::env::temp_dir().as_path()));
        assert!(
            ensure_private_dir(&std::env::temp_dir()).is_err(),
            "ensure_private_dir must refuse raw shared temp_dir()"
        );
        let dev_tmp_match = |p: &Path| {
            if p == Path::new("/dev/shm/stage") || p.starts_with(&store_root) {
                Some(1)
            } else if p == tmp_candidate || p.starts_with(&src) {
                Some(2)
            } else {
                Some(3)
            }
        };
        let selected_tmp = choose_same_fs_staging_base_with(
            Path::new("/dev/shm/stage"),
            std::slice::from_ref(&src),
            &candidates,
            &dev_tmp_match,
        );
        assert_eq!(selected_tmp, tmp_candidate);
        ensure_private_dir(&selected_tmp)?;
        assert_eq!(fs::symlink_metadata(&selected_tmp)?.mode() & 0o777, 0o700);
        let scratch_tmp =
            crate::check::PrivateScratchDir::create(&selected_tmp, "standalone_recheck")?;
        assert_eq!(
            fs::symlink_metadata(&scratch_tmp.path)?.mode() & 0o777,
            0o700
        );
        scratch_tmp.remove()?;

        // Case 4: `.lake/build/turbo_recheck_staging` pre-existing with 0o755 is tightened to 0o700.
        let lake_scratch = dir.join("proj/.lake/build/turbo_recheck_staging");
        fs::create_dir_all(&lake_scratch)?;
        fs::set_permissions(&lake_scratch, fs::Permissions::from_mode(0o755))?;
        ensure_private_dir(&lake_scratch)?;
        assert_eq!(fs::symlink_metadata(&lake_scratch)?.mode() & 0o777, 0o700);
        let scratch_lake =
            crate::check::PrivateScratchDir::create(&lake_scratch, "standalone_recheck")?;
        assert_eq!(
            fs::symlink_metadata(&scratch_lake.path)?.mode() & 0o777,
            0o700
        );
        scratch_lake.remove()?;

        // Case 5: symlinks are rejected even when pointing at an existing 0o700 directory.
        let symlink_staging = dir.join("symlink_staging");
        std::os::unix::fs::symlink(&fresh_staging, &symlink_staging)?;
        assert!(
            ensure_private_dir(&symlink_staging).is_err(),
            "ensure_private_dir must reject symlinks"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn fs_device_id_resolves_not_yet_created_candidates_via_ancestor() -> Result<()> {
        let dir = tmp_dir("devid");
        fs::create_dir_all(&dir)?;
        let dev = fs_device_id(&dir).expect("existing dir has a device");
        assert_eq!(fs_device_id(&dir.join("not/yet/created")), Some(dev));
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn choose_same_fs_staging_base_real_fs_keeps_same_device_preferred() -> Result<()> {
        let dir = tmp_dir("stagefs");
        let src = dir.join("proj/.lake/build/lib/lean");
        fs::create_dir_all(&src)?;
        let preferred = dir.join("preferred");
        fs::create_dir_all(&preferred)?;
        // /dev/shm-style fast dir on the same filesystem (as in containers without a separate
        // shm mount): the preferred base must be kept.
        assert_eq!(
            choose_same_fs_staging_base(&preferred, std::slice::from_ref(&src), &dir, None),
            preferred
        );
        // An explicit TURBO_LEAN_STAGING_DIR is honored verbatim.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved = std::env::var("TURBO_LEAN_STAGING_DIR").ok();
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &preferred);
        assert_eq!(
            choose_same_fs_staging_base(&preferred, &[src], &dir, None),
            preferred
        );
        match saved {
            Some(v) => std::env::set_var("TURBO_LEAN_STAGING_DIR", v),
            None => std::env::remove_var("TURBO_LEAN_STAGING_DIR"),
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    // ------------------------------------------------------------------
    // #483.2 / #339 (P10): frozen-cone leaf workers.
    // ------------------------------------------------------------------

    #[test]
    fn missing_target_import_oleans_names_missing_upstream_artifacts() -> Result<()> {
        let dir = tmp_dir("missing_upstream");
        let root = dir.join("root");
        let dep = dir.join("dep");
        for pkg_root in [&root, &dep] {
            let lib_lean = pkg_root.join(".lake/build/lib/lean");
            fs::create_dir_all(lib_lean.join("Up"))?;
            fs::create_dir_all(pkg_root.join("src/Up"))?;
        }
        fs::create_dir_all(dep.join(".lake/build/lib/lean/Dep"))?;
        fs::create_dir_all(dep.join("src/Dep"))?;
        fs::write(root.join("src/Up.lean"), "prelude\n")?;
        fs::write(root.join("src/Up/Base.lean"), "def baseVal := 1\n")?;
        fs::write(root.join(".lake/build/lib/lean/Up.olean"), b"o")?;
        // `Up/Base.olean` deliberately missing.
        fs::write(dep.join("src/Dep.lean"), "prelude\n")?;
        fs::write(dep.join("src/Dep/Core.lean"), "def coreVal := 1\n")?;
        fs::write(dep.join(".lake/build/lib/lean/Dep/Core.olean"), b"o")?;

        let mut cfg = fixture_project_config(&fixture_pkg(&root, "root", "Up"));
        let mut dep_pkg = fixture_pkg(&dep, "dep", "Dep");
        dep_pkg.name = "dep".to_string();
        cfg.dep_pkgs.push(dep_pkg);

        let missing = missing_target_import_oleans(
            &cfg,
            &[
                "Up".to_string(),
                "Up.Base".to_string(),
                "Dep.Core".to_string(),
            ],
        );
        assert_eq!(
            missing,
            vec![(
                "Up.Base".to_string(),
                root.join(".lake/build/lib/lean/Up/Base.olean")
            )]
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn frozen_cone_missing_upstream_olean_fails_fast_without_rebuild() -> Result<()> {
        let dir = tmp_dir("frozencone");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Up"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"fc\"\ndefaultTargets = [\"Up\"]\n[[lean_lib]]\nname = \"Up\"\nglobs = [\"Up.+\"]\n",
        )?;
        fs::write(proj.join("Up.lean"), "def upVal : Nat := 1\n")?;
        fs::write(proj.join("Up/Base.lean"), "def baseVal : Nat := 1\n")?;
        let main_lean = proj.join("Up/Main.lean");
        fs::write(
            &main_lean,
            "import Up.Base\ntheorem base_eq : baseVal = 1 := rfl\n",
        )?;

        let spec = StandaloneModuleSpec {
            module_name: "Up.Main".to_string(),
            src_path: main_lean,
            src_root: proj.join("Up"),
            is_module: false,
            imports: vec!["Up.Base".to_string()],
            import_visibilities: HashMap::new(),
        };
        let canon = proj.canonicalize()?;

        let t0 = std::time::Instant::now();
        let err = match with_no_rebuild_upstream(true, || {
            check_and_audit_standalone_modules(
                None,
                &canon,
                std::slice::from_ref(&spec),
                false,
                None,
                None,
                false,
                false,
            )
        }) {
            Ok(_) => {
                panic!("frozen-cone leaf worker must fail fast on the missing upstream `.olean`")
            }
            Err(err) => err,
        };
        let elapsed = t0.elapsed();
        let msg = format!("{err:#}");
        assert!(
            msg.contains("--no-rebuild-upstream") && msg.contains("Up.Base"),
            "unexpected error: {msg}"
        );
        assert!(
            msg.contains("Up/Base.olean"),
            "error must name the missing upstream `.olean` path: {msg}"
        );
        assert!(
            !proj.join(".lake/build/lib/lean/Up/Base.olean").exists(),
            "frozen-cone must never trigger an upstream rebuild"
        );
        // The fail-fast path is config-resolve + stat only; a Lake invocation would take far
        // longer than this generous guard.
        assert!(
            elapsed < std::time::Duration::from_secs(30),
            "fail-fast took too long: {elapsed:?}"
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cas_hardlinked_oleans_are_fresh_by_content_hash_not_mtime() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        use std::time::{Duration, SystemTime};

        // Native builds serialize on the env lock + bwrap lock (see the wave8 e2e tests); the
        // flag toggling below therefore happens without re-taking `env_test_lock`.
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());

        let dir = tmp_dir("cashash");
        let proj = dir.join("proj");
        fs::create_dir_all(proj.join("Up"))?;
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"cashash\"\ndefaultTargets = [\"Up\"]\n[[lean_lib]]\nname = \"Up\"\nglobs = [\"Up.+\"]\n",
        )?;
        let base_lean = proj.join("Up/Base.lean");
        fs::write(&base_lean, "def baseVal : Nat := 1\n")?;

        let mut store = TurboStore::open(Some(&dir.join("store")))?;
        crate::lake_build::run_build_command(
            &mut store,
            true,
            vec!["Up/Base.lean".to_string()],
            proj.clone(),
            "trusted".to_string(),
            0,
            false,
        )?;
        let base_olean = proj.join(".lake/build/lib/lean/Up/Base.olean");
        let manifest_path = proj.join(".lake/build/.turbo_verified_sources.json");
        assert!(base_olean.is_file(), "build must materialize Up/Base.olean");
        assert!(
            manifest_path.is_file(),
            "build must populate .turbo_verified_sources.json"
        );

        // Simulate the leaf-worker checkout: sources and lakefile younger than the
        // CAS-restored `.olean`.
        std::thread::sleep(Duration::from_millis(50));
        fs::write(&base_lean, fs::read(&base_lean)?)?;
        let lakefile = proj.join("lakefile.toml");
        fs::write(&lakefile, fs::read(&lakefile)?)?;

        let canon_proj = proj.canonicalize()?;
        let mut fhashes = BTreeMap::new();
        fhashes.insert(
            "Up/Base.lean".to_string(),
            blake3::hash(&fs::read(&base_lean)?).to_hex().to_string(),
        );

        // CAS-install the built `.olean`: identical bytes, past blob mtime, sealed 0444,
        // shared with a second link (the CAS blob).
        let cas_file = dir.join("cas/blob");
        fs::create_dir_all(cas_file.parent().unwrap())?;
        fs::copy(&base_olean, &cas_file)?;
        {
            let f = fs::OpenOptions::new().write(true).open(&cas_file)?;
            f.set_times(
                std::fs::FileTimes::new()
                    .set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(86_400)),
            )?;
        }
        fs::set_permissions(&cas_file, fs::Permissions::from_mode(0o444))?;
        fs::remove_file(&base_olean)?;
        fs::hard_link(&cas_file, &base_olean)?;
        assert!(crate::module_builder::olean_installed_as_cas_hardlink(
            &base_olean
        ));

        let probe = |enabled: bool| {
            let saved = std::env::var(crate::module_builder::NO_REBUILD_UPSTREAM_ENV).ok();
            if enabled {
                std::env::set_var(crate::module_builder::NO_REBUILD_UPSTREAM_ENV, "1");
            } else {
                std::env::remove_var(crate::module_builder::NO_REBUILD_UPSTREAM_ENV);
            }
            let out = are_all_project_oleans_up_to_date(&canon_proj, &fhashes);
            match saved {
                Some(v) => std::env::set_var(crate::module_builder::NO_REBUILD_UPSTREAM_ENV, v),
                None => std::env::remove_var(crate::module_builder::NO_REBUILD_UPSTREAM_ENV),
            }
            out
        };

        // Without the frozen-cone flag, mtime ordering spuriously rejects the fresh tree
        // (the `.olean` predates both the source rewrite and the lakefile bump).
        assert!(
            !probe(false),
            "mtime-based freshness must keep rejecting CAS-skewed trees without the flag"
        );

        // RED-then-GREEN (#483.2 / #339 P10): under `--no-rebuild-upstream`, content hashes
        // (source BLAKE3 + artifact digest + dep `.olean` interface pins) decide, so the
        // CAS-hardlinked tree is fresh and no upstream rebuild is triggered.
        assert!(
            probe(true),
            "CAS-hardlinked `.olean` must be fresh by content hash under --no-rebuild-upstream"
        );
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn standalone_wave_partitioning_levels_cycle_and_duplicate_fail_closed() -> Result<()> {
        let mk = |name: &str, imports: &[&str]| StandaloneModuleSpec {
            module_name: name.to_string(),
            src_root: PathBuf::from("/tmp/root"),
            src_path: PathBuf::from(format!("/tmp/root/{name}.lean")),
            is_module: false,
            imports: imports.iter().map(|s| s.to_string()).collect(),
            import_visibilities: HashMap::new(),
        };

        // Multi-level diamond DAG (external non-standalone imports like `Init` / `Verity.Core` ignored):
        // Wave 0: A, B
        // Wave 1: C (imports A, B)
        // Wave 2: D (imports C, A)
        let specs = vec![
            mk("D", &["C", "A", "Verity.Core"]),
            mk("C", &["B", "A"]),
            mk("B", &["Init"]),
            mk("A", &[]),
        ];
        let waves = partition_standalone_modules_into_waves(&specs)?;
        let wave_names: Vec<Vec<&str>> = waves
            .iter()
            .map(|w| w.iter().map(|s| s.module_name.as_str()).collect())
            .collect();
        assert_eq!(wave_names, vec![vec!["A", "B"], vec!["C"], vec!["D"]]);

        // Cycle fails closed.
        let cycle = vec![mk("X", &["Y"]), mk("Y", &["X"])];
        let err = partition_standalone_modules_into_waves(&cycle).unwrap_err();
        assert!(
            err.to_string().contains("cycle"),
            "expected cycle error, got: {err}"
        );

        // Self-import fails closed.
        let self_imp = vec![mk("SelfMod", &["SelfMod"])];
        let err = partition_standalone_modules_into_waves(&self_imp).unwrap_err();
        assert!(
            err.to_string().contains("cycle"),
            "expected self-import cycle error, got: {err}"
        );

        // Duplicate module name fails closed.
        let dup = vec![mk("Dup", &[]), mk("Dup", &[])];
        let err = partition_standalone_modules_into_waves(&dup).unwrap_err();
        assert!(
            err.to_string().contains("Duplicate"),
            "expected duplicate error, got: {err}"
        );
        Ok(())
    }

    #[test]
    fn standalone_wave_parallel_compile_publishes_all_waves_and_fails_atomically() -> Result<()> {
        let _env_guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let saved_jobs = std::env::var_os("TURBO_LEAN_JOBS");
        let saved_mem = std::env::var_os("TURBO_LEAN_MAX_MEMORY_MB");
        struct EnvGuard {
            jobs: Option<std::ffi::OsString>,
            mem: Option<std::ffi::OsString>,
        }
        impl Drop for EnvGuard {
            fn drop(&mut self) {
                match self.jobs.take() {
                    Some(v) => std::env::set_var("TURBO_LEAN_JOBS", v),
                    None => std::env::remove_var("TURBO_LEAN_JOBS"),
                }
                match self.mem.take() {
                    Some(v) => std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", v),
                    None => std::env::remove_var("TURBO_LEAN_MAX_MEMORY_MB"),
                }
            }
        }
        let _env_restore = EnvGuard {
            jobs: saved_jobs,
            mem: saved_mem,
        };
        std::env::set_var("TURBO_LEAN_JOBS", "2");
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "16384");
        if std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1) >= 2 {
            assert_eq!(standalone_recheck_worker_count(2), 2);
        }

        let dir = tmp_dir("standalone_waves_parallel");
        let _ = fs::remove_dir_all(&dir);
        let proj = dir.join("proj");
        let store_dir = dir.join("store");
        fs::create_dir_all(&proj)?;
        fs::create_dir_all(&store_dir)?;
        fs::write(
            proj.join("lean-toolchain"),
            include_str!("../../../../lean/lean-toolchain"),
        )?;
        fs::write(
            proj.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage demo\n",
        )?;
        fs::write(proj.join("S0A.lean"), "def s0a : Nat := 10\n")?;
        fs::write(proj.join("S0B.lean"), "def s0b : Nat := 20\n")?;
        fs::write(
            proj.join("S1.lean"),
            "import S0A\nimport S0B\ntheorem s1_sum : s0a + s0b = 30 := rfl\n",
        )?;

        let canon_proj = fs::canonicalize(&proj)?;
        let Ok(cfg) = crate::module_builder::resolve_project_config(&canon_proj) else {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        };
        if cfg.lean_githash.len() != 40 || cfg.lean_githash == "lean-not-installed" {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        }
        let store = TurboStore::open(Some(&store_dir))?;

        // Pass modules out of topological order to confirm internal wave recomputation works:
        // Wave 0 = [S0A, S0B] (compiled in parallel), Wave 1 = [S1].
        let mk_spec = |name: &str, imports: &[&str]| StandaloneModuleSpec {
            module_name: name.to_string(),
            src_root: canon_proj.clone(),
            src_path: canon_proj.join(format!("{name}.lean")),
            is_module: false,
            imports: imports.iter().map(|s| s.to_string()).collect(),
            import_visibilities: HashMap::new(),
        };
        let specs = vec![
            mk_spec("S1", &["S0A", "S0B"]),
            mk_spec("S0B", &[]),
            mk_spec("S0A", &[]),
        ];
        let (files, overlay_opt) = check_and_audit_standalone_modules(
            Some(&store),
            &canon_proj,
            &specs,
            false,
            None,
            None,
            true,
            false,
        )?;
        assert_eq!(files.len(), 3);
        let overlay = overlay_opt.expect("retain_oleans=true must return overlay");
        for m in ["S0A", "S0B", "S1"] {
            assert!(
                overlay.olean_dir.join(format!("{m}.olean")).is_file(),
                "published overlay must contain {m}.olean"
            );
        }
        drop(overlay);

        // Failed wave must fail closed and publish nothing from the wave.
        fs::write(
            canon_proj.join("Bad.lean"),
            "theorem bad : 1 = 2 := rfl\n",
        )?;
        let failing_specs = vec![mk_spec("S0A", &[]), mk_spec("Bad", &[])];
        let err = check_and_audit_standalone_modules(
            Some(&store),
            &canon_proj,
            &failing_specs,
            false,
            None,
            None,
            true,
            false,
        )
        .err()
        .expect("wave containing Bad.lean must fail");
        assert!(
            err.to_string().contains("Bad"),
            "error must name failing module Bad, got: {err}"
        );

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
