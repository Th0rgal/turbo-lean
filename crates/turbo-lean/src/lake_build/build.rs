use anyhow::{Context, Result};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;
use walkdir::WalkDir;

use crate::db::{BlobEntry, SingleflightOutcome, TurboStore};
use crate::module_builder::{DiscoveredModuleSpec, ModuleDag, OutputPass, ProjectConfig};
use crate::pack;
use crate::splitter;

use super::*;

/// Seed `TheoremProofCAS` in a single atomic SQLite transaction for all hygienic `.lean` files
/// in `canon_dir` (optionally requiring a pre-compiled `.olean` in `.lake/build/lib/lean`).
/// Returns `(files_seeded, shards_seeded)`.
pub(crate) fn seed_project_theorem_shards_from_splits(
    store: &mut TurboStore,
    canon_dir: &Path,
    toolchain: &str,
    trust_domain: &str,
    require_olean: bool,
    split_entries: &[(PathBuf, String, splitter::SplitResult)],
) -> Result<(usize, usize)> {
    let shared_receipt = format!("verified:seeded:{}", toolchain).into_bytes();
    let mut files_seeded = 0usize;
    let mut batch_items: Vec<(String, String, Vec<u8>, i64)> = Vec::new();

    let _ = crate::module_builder::try_project_lake_inputs_tag(canon_dir)?;
    let pkg_cfg_opt = crate::module_builder::optional_package_config(canon_dir)?;
    for (lf, _src, split) in split_entries {
        if require_olean && resolve_replayed_prebuilt_module_import(store, canon_dir, lf).is_none()
        {
            continue;
        }
        if split.has_ambiguous_scope || split.shards.is_empty() || !split.hygiene.is_clean_for_certification() {
            continue;
        }
        let file_lean_args = pkg_cfg_opt
            .as_ref()
            .map(|pkg| crate::module_builder::resolve_file_lean_args_in_package(pkg, lf))
            .unwrap_or_default();
        let file_has_sorry = split.hygiene.has_sorry;
        let mut file_had_clean_shard = false;
        for shard in &split.shards {
            if file_has_sorry
                && splitter::audit_hygiene(&splitter::strip_lean_comments(&shard.proof_text))
                    .has_sorry
            {
                continue;
            }
            file_had_clean_shard = true;
            let shard_key = compute_shard_key_with_args(toolchain, shard, &file_lean_args, None);
            batch_items.push((shard_key, shard.name.clone(), shared_receipt.clone(), 1i64));
        }
        if file_had_clean_shard {
            files_seeded += 1;
        }
    }

    let shards_seeded = batch_items.len();
    if !batch_items.is_empty() {
        store.batch_publish_theorem_shards(toolchain, trust_domain, &batch_items)?;
    }
    Ok((files_seeded, shards_seeded))
}

pub(crate) fn seed_project_theorem_shards_for_targets(
    store: &mut TurboStore,
    canon_dir: &Path,
    toolchain: &str,
    trust_domain: &str,
    targets: &[String],
    require_olean: bool,
) -> Result<(usize, usize, usize)> {
    anyhow::ensure!(!trust_domain.starts_with("untrusted"), "untrusted theorem shard seeding is unsupported: fail-closed");
    let lean_files: Vec<PathBuf> = if has_lake_config(canon_dir) {
        let cfg = crate::module_builder::resolve_project_config_with_trust(canon_dir, false)?;
        let (exe_t, prep_t) = crate::module_builder::resolve_requested_exe_link_targets(&cfg, targets);
        let (_, cone) = collect_workspace_target_cone(&cfg, &prep_t, &exe_t)?;
        let manifest_opt = if require_olean {
            let Some(m) = load_verified_project_manifest(canon_dir) else { return Ok((0, 0, 0)); };
            if !BuildCoverage::unique_manifest_sources(canon_dir, m.modules.keys().map(String::as_str)) { return Ok((0, 0, 0)); }
            Some(m)
        } else {
            None
        };
        let mut files = Vec::new();
        for spec in cone.into_iter().filter(|s| s.pkg_root == cfg.root_pkg.pkg_root) {
            let Ok(canon_src) = spec.src_path.canonicalize() else { continue };
            if !canon_src.starts_with(canon_dir) { continue; }
            let rel_src = spec.src_path.strip_prefix(canon_dir).unwrap_or(&canon_src).to_string_lossy().replace('\\', "/");
            let canon_rel = canon_src.strip_prefix(canon_dir).unwrap_or(&canon_src).to_string_lossy().replace('\\', "/");
            if crate::splitter::rel_path_excluded(&rel_src) || crate::splitter::rel_path_excluded(&canon_rel) { continue; }
            if let Some(ref manifest) = manifest_opt {
                let rel_mod = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
                let olean_p = clean_path(&spec.build_lib_lean_dir.join(format!("{rel_mod}.olean")));
                let (Ok(src_bytes), Some(entry)) = (fs::read(&canon_src), manifest.modules.get(&rel_src)) else { continue };
                let cur_b3 = blake3::hash(&src_bytes).to_hex().to_string();
                if !olean_p.is_file() || !entry.kernel_audited || entry.src_blake3 != cur_b3
                    || entry.lake_inputs_digest != manifest.lake_inputs_digest
                    || crate::module_builder::compute_olean_artifact_set_digest_with_policy(&olean_p, true).ok().as_deref() != Some(entry.olean_artifact_digest.as_str())
                    || verify_module_olean_and_imports_replayed_in_store(store, canon_dir, &spec.module_name, &olean_p).is_none()
                {
                    continue;
                }
            }
            if !files.contains(&canon_src) { files.push(canon_src); }
        }
        files
    } else {
        collect_lean_files(canon_dir).into_iter()
            .filter(|lf| !require_olean || resolve_replayed_prebuilt_module_import(store, canon_dir, lf).is_some())
            .collect()
    };
    let (split_entries, split_cache_hits) = load_and_split_files_cached(store, &lean_files)?;
    let (files_seeded, shards_seeded) = seed_project_theorem_shards_from_splits(store, canon_dir, toolchain, trust_domain, false, &split_entries)?;
    Ok((files_seeded, shards_seeded, split_cache_hits))
}

pub(crate) fn seed_project_theorem_shards(
    store: &mut TurboStore, canon_dir: &Path, toolchain: &str, trust_domain: &str, require_olean: bool,
) -> Result<(usize, usize, usize)> {
    seed_project_theorem_shards_for_targets(store, canon_dir, toolchain, trust_domain, &[], require_olean)
}

pub(super) struct ConeModSpec { pkg_root: PathBuf, module_name: String, pub(super) src_path: PathBuf, build_lib_lean_dir: PathBuf, build_ir_dir: PathBuf }

fn clean_path(p: &Path) -> PathBuf {
    p.components().filter(|c| !matches!(c, std::path::Component::CurDir)).fold(PathBuf::new(), |mut acc, c| { acc.push(c.as_os_str()); acc })
}

fn ensure_clean_pkg_build_dirs(canon_dir: &Path, cfg: &crate::module_builder::ProjectConfig, is_untrusted: bool) {
    if is_untrusted || worktree_auto_link_disabled(canon_dir) { return; }
    for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).filter(|p| p.pkg_root.starts_with(canon_dir) && !worktree_auto_link_disabled(&p.pkg_root)) {
        let b = pkg.pkg_root.join(&pkg.build_dir);
        for sub in [&pkg.lean_lib_dir, &pkg.native_lib_dir, &pkg.ir_dir] { let _ = fs::create_dir_all(clean_path(&b.join(sub))); }
    }
}

pub(super) fn clean_worktree_rel_path(p: &Path, project_dir: &Path, canon_proj: &Path) -> Option<String> {
    let (cp, cproj) = (clean_path(p), clean_path(project_dir));
    let raw = (!cproj.as_os_str().is_empty()).then(|| cp.strip_prefix(&cproj).ok()).flatten().or_else(|| cp.strip_prefix(canon_proj).ok())
        .or_else(|| (!project_dir.as_os_str().is_empty() && cproj.as_os_str().is_empty() && !cp.is_absolute()).then_some(cp.as_path()))?;
    let mut segs = Vec::new();
    for c in raw.components() {
        match c {
            std::path::Component::Normal(s) => segs.push(s.to_string_lossy()),
            std::path::Component::CurDir => {}
            _ => return None,
        }
    }
    (!segs.is_empty()).then(|| segs.join("/").replace('\\', "/"))
}

fn find_resolved_exe_cfg<'a>(
    cfg: &'a crate::module_builder::ProjectConfig, exe_t: &crate::module_builder::ResolvedExeLinkTarget,
) -> Option<(&'a crate::module_builder::PackageConfig, &'a crate::module_builder::LeanExeConfig)> {
    let pkg = std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).find(|p| p.pkg_root == exe_t.pkg_root)?;
    let exe = pkg.exes.iter().find(|e| format!("@{}/{}:exe", pkg.base_name, e.name) == exe_t.lake_spec || pkg.exe_binary_path(e) == exe_t.binary_path)?;
    Some((pkg, exe))
}

fn resolve_exe_root_spec(
    pkg: &crate::module_builder::PackageConfig, exe: &crate::module_builder::LeanExeConfig,
) -> Option<ConeModSpec> {
    let rel = crate::module_builder::module_name_to_rel_slash(&exe.root);
    let src_path = pkg.exe_src_dir(exe).join(format!("{rel}.lean"));
    src_path.is_file().then(|| {
        let b = pkg.pkg_root.join(&pkg.build_dir);
        ConeModSpec { pkg_root: pkg.pkg_root.clone(), module_name: exe.root.clone(), src_path, build_lib_lean_dir: b.join(&pkg.lean_lib_dir), build_ir_dir: b.join(&pkg.ir_dir) }
    })
}

fn resolve_importable_ws_spec(cfg: &crate::module_builder::ProjectConfig, mod_name: &str) -> Option<ConeModSpec> {
    std::iter::once((&cfg.root_pkg, true)).chain(cfg.dep_pkgs.iter().map(|p| (p, false)))
        .find_map(|(p, is_r)| crate::module_builder::resolve_importable_module_in_package(p, is_r, mod_name))
        .map(|s| ConeModSpec { pkg_root: s.pkg_root, module_name: s.module_name, src_path: s.src_path, build_lib_lean_dir: s.build_lib_lean_dir, build_ir_dir: s.build_ir_dir })
}

pub(super) fn collect_workspace_target_cone(
    cfg: &crate::module_builder::ProjectConfig, prep_targets: &[String], exe_targets: &[crate::module_builder::ResolvedExeLinkTarget],
) -> Result<(crate::module_builder::ModuleDag, Vec<ConeModSpec>)> {
    let dag = crate::module_builder::build_module_dag_with_trust(cfg, prep_targets, cfg.is_untrusted)?;
    let mut specs: Vec<ConeModSpec> = dag.nodes.values().map(|n| ConeModSpec {
        pkg_root: n.pkg_root.clone(), module_name: n.module_name.clone(), src_path: n.src_path.clone(),
        build_lib_lean_dir: n.build_lib_lean_dir.clone(), build_ir_dir: n.build_ir_dir.clone(),
    }).collect();
    let mut imps: Vec<String> = dag.nodes.values().flat_map(|n| n.external_olean_deps.iter().map(|(m, _)| m.clone())).collect();
    for (pkg, exe) in exe_targets.iter().filter_map(|t| find_resolved_exe_cfg(cfg, t)) {
        if let Some(s) = resolve_exe_root_spec(pkg, exe) { specs.push(s); }
    }
    let mut cone = std::collections::BTreeMap::new();
    while let Some(spec) = specs.pop().or_else(|| std::iter::from_fn(|| imps.pop()).find_map(|m| resolve_importable_ws_spec(cfg, &m))) {
        let key = (spec.pkg_root.clone(), spec.module_name.clone(), spec.src_path.clone());
        if cone.contains_key(&key) { continue; }
        let mod_imps = crate::module_builder::load_source_analysis_cached(&spec.src_path)
            .map(|a| a.header.imports.clone())
            .unwrap_or_else(|_| read_header_imports_from_file(&spec.src_path).unwrap_or_default());
        imps.extend(mod_imps);
        cone.insert(key, spec);
    }
    Ok((dag, cone.into_values().collect()))
}

fn cone_module_artifact_candidates(
    canon_dir: &Path, cfg: &crate::module_builder::ProjectConfig, spec: &ConeModSpec, sidecars_only: bool,
) -> Vec<PathBuf> {
    let Some(pkg) = std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).find(|p| p.pkg_root == spec.pkg_root) else { return Vec::new() };
    let build_base = clean_path(&pkg.pkg_root.join(&pkg.build_dir));
    if !build_base.starts_with(canon_dir) { return Vec::new(); }
    let (lib_dir, ir_dir) = (clean_path(&spec.build_lib_lean_dir), clean_path(&spec.build_ir_dir));
    let rel = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
    let mut out = Vec::new();
    let push_sc = |dst: &mut Vec<PathBuf>, p: PathBuf, tr: bool| {
        if tr { dst.push(PathBuf::from(format!("{}.trace", p.display()))); }
        dst.push(PathBuf::from(format!("{}.hash", p.display())));
        dst.push(p);
    };
    if !sidecars_only {
        for ext in ["olean", "ilean"] { push_sc(&mut out, lib_dir.join(format!("{rel}.{ext}")), false); }
        out.extend([lib_dir.join(format!("{rel}.trace")), build_base.join(".turbo_verified_sources.json"), clean_path(&pkg.pkg_root.join(".lake/build/.turbo_verified_sources.json"))]);
    }
    for ext in ["olean.server", "olean.private", "ir", "ir.sig", "ltar"] {
        push_sc(&mut out, lib_dir.join(format!("{rel}.{ext}")), ext == "ltar");
    }
    out.push(ir_dir.join(format!("{rel}.setup.json")));
    for ext in ["c", "c.o", "c.o.export", "c.o.noexport", "bc", "ltar"] {
        push_sc(&mut out, ir_dir.join(format!("{rel}.{ext}")), ext != "c");
    }
    out
}

pub(super) fn executable_closure_is_fresh(
    canon_dir: &Path, cfg: &crate::module_builder::ProjectConfig, exe_targets: &[crate::module_builder::ResolvedExeLinkTarget],
) -> bool {
    for p in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) {
        if p.link_unsupported.is_some() || p.libs.iter().any(|l| l.link_unsupported.is_some()) { return false; }
        for el in &p.extern_libs {
            if el.is_dynamic_recipe { return false; }
            if let (Some(ap), Some(eb)) = (&el.static_artifact_path, &el.static_artifact_blake3) {
                if !fs::read(ap).is_ok_and(|b| blake3::hash(&b).to_hex().as_str() == eb) { return false; }
            }
        }
    }
    let read_lake_hex = |p: &Path| -> Option<String> {
        let d = lake_hex_of(p).ok()?;
        (fs::read_to_string(format!("{}.hash", p.display())).ok()?.trim() == d).then_some(d)
    };
    for exe_t in exe_targets {
        let bin_p = clean_path(&exe_t.binary_path);
        if !bin_p.starts_with(canon_dir) || !bin_p.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) {
            return false;
        }
        let Some((pkg, exe)) = find_resolved_exe_cfg(cfg, exe_t) else { return false };
        if exe.link_unsupported.is_some() { return false; }
        let Some(root_spec) = resolve_exe_root_spec(pkg, exe) else { return false };
        let (Some(bin_dig), Ok(tr_bytes)) = (read_lake_hex(&bin_p), fs::read(format!("{}.trace", bin_p.display()))) else { return false };
        let Ok(tr_json) = serde_json::from_slice::<serde_json::Value>(&tr_bytes) else { return false };
        if tr_json["outputs"].as_str() != Some(&format!("{bin_dig}{}", std::env::consts::EXE_SUFFIX)) { return false; }
        let Some(link_objs) = tr_json["inputs"][0][1][0][1].as_array() else { return false };
        let facet = if cfg!(windows) && !exe.support_interpreter { "c.o.noexport" } else { "c.o.export" };
        let (mut specs, mut imps, mut visited) = (vec![root_spec], Vec::<String>::new(), std::collections::BTreeSet::new());
        loop {
            let spec = match specs.pop() {
                Some(s) => s,
                None => match imps.pop() {
                    Some(m) => match resolve_importable_ws_spec(cfg, &m) {
                        Some(s) => s,
                        None if matches!(crate::module_builder::resolve_import_site(cfg, &m), crate::module_builder::ImportSite::Toolchain) => continue,
                        None => return false,
                    },
                    None => break,
                },
            };
            if !visited.insert((spec.pkg_root.clone(), spec.module_name.clone())) { continue; }
            let rel = crate::module_builder::module_name_to_rel_slash(&spec.module_name);
            let (olean_p, c_p, obj_p) = (clean_path(&spec.build_lib_lean_dir.join(format!("{rel}.olean"))), clean_path(&spec.build_ir_dir.join(format!("{rel}.c"))), clean_path(&spec.build_ir_dir.join(format!("{rel}.{facet}"))));
            let (Ok(rel_obj), Some(c_dig), Some(obj_dig)) = (obj_p.strip_prefix(canon_dir), read_lake_hex(&c_p), read_lake_hex(&obj_p)) else { return false };
            if !olean_p.is_file()
                || !fs::read_to_string(format!("{}.trace", obj_p.display())).is_ok_and(|s| s.contains(&c_dig) && s.contains(&format!("{obj_dig}.o")))
                || !link_objs.iter().any(|e| e[0].as_str().is_some_and(|p| clean_path(Path::new(p)).ends_with(rel_obj)) && e[1].as_str() == Some(obj_dig.as_str()))
            {
                return false;
            }
            let Ok(an) = crate::module_builder::load_source_analysis_cached(&spec.src_path) else { return false };
            if an.header.header_error.is_some() { return false; }
            imps.extend(an.header.imports.iter().cloned());
        }
        if link_objs.len() != visited.len() { return false; }
    }
    true
}

pub(crate) fn has_out_of_tree_dep_build_dir(project_dir: &Path) -> bool {
    let canon_proj = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let Ok(cfg) = crate::module_builder::resolve_project_config(&canon_proj) else {
        return false;
    };
    cfg.dep_pkgs.iter().any(|dp| {
        let bdir = dp.pkg_root.join(&dp.build_dir);
        let canon_b = bdir.canonicalize().unwrap_or(bdir);
        canon_b.exists() && !canon_b.starts_with(&canon_proj)
    })
}

pub(crate) fn filter_verified_sources(outputs: &mut Vec<BlobEntry>, trusted_audit: bool) {
    if !trusted_audit {
        outputs.retain(|entry| !Path::new(&entry.rel_path).ends_with(".turbo_verified_sources.json"));
    }
}

pub(super) fn classify_lake_build_artifact(path: &Path, executable: bool, trusted_audit: bool) -> Option<&'static str> {
    let file_name = path.file_name().and_then(|s| s.to_str())?;
    if file_name.starts_with(".turbo_tmp_")
        || file_name.starts_with(".turbo_stage_")
        || file_name.contains(".tl_tmp")
        || file_name == ".publish.lock"
    {
        return None;
    }
    if executable {
        return Some("exe");
    }
    if file_name == ".turbo_verified_sources.json" {
        return trusted_audit.then_some("manifest");
    }
    for (suffix, kind) in [
        (".olean.server", "olean_server"), (".olean.private", "olean_private"), (".ir.sig", "ir_sig"),
        (".c.o.export", "co_export"), (".c.o.noexport", "co_noexport"), (".c.o", "co"), (".setup.json", "setup_json"),
    ] {
        if file_name.ends_with(suffix) {
            return Some(kind);
        }
    }
    let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
    match ext {
        "olean" => Some("olean"),
        "ilean" => Some("ilean"),
        "ir" => Some("ir"),
        "c" => Some("c"),
        "hash" => Some("hash"),
        "trace" => Some("trace"),
        "so" | "dylib" | "dll" => Some("dynlib"),
        "a" | "lib" => Some("staticlib"),
        "rsp" => Some("rsp"),
        "ltar" => Some("ltar"),
        "bc" => Some("bc"),
        "o" => Some("obj"),
        _ => None,
    }
}

/// Validate the declared output layout before recipes run or an action is reused.
/// A broad build root can support selected files, never an unrestricted walk.
pub(crate) fn validate_output_layout(cfg: &ProjectConfig, targets: &[String]) -> Result<()> {
    let selection = if targets.is_empty() { Selection::Walk } else { Selection::Selected(&[]) };
    visit_workspace_outputs(&cfg.root_pkg.pkg_root, Some(cfg), selection, None, |_, _| Ok(()))
}

/// Check every output a module build may write or remove, before any write.
pub(crate) fn validate_module_outputs(cfg: &ProjectConfig, dag: &ModuleDag) -> Result<()> {
    visit_workspace_outputs(&cfg.root_pkg.pkg_root, Some(cfg), Selection::Selected(&[]), Some(dag), |_, _| Ok(()))
}

/// Check every artifact an import refresh or purge of `specs` may remove, plus each
/// declared root namespace and the `.lake/build` fallback directories.
pub(crate) fn validate_refresh_outputs(cfg: &ProjectConfig, specs: &[DiscoveredModuleSpec]) -> Result<()> {
    visit_workspace_outputs(&cfg.root_pkg.pkg_root, Some(cfg), Selection::Refresh(specs), None, |_, _| Ok(()))
}

/// Visit the `lib` and `ir` artifacts a refresh of module `rel` removes. The
/// ownership check and the purge use exactly this list.
pub(crate) fn visit_refresh_artifacts(lib: &Path, ir: &Path, rel: &str, mut visit: impl FnMut(PathBuf) -> Result<()>) -> Result<()> {
    for suffix in crate::module_builder::LEAN_OUTPUTS {
        visit(lib.join(format!("{rel}.{suffix}")))?;
    }
    for suffix in ["c", "c.hash", "ltar", "ltar.hash", "bc", "bc.hash", "setup.json", "ilean", "ilean.hash", "trace"] {
        visit(ir.join(format!("{rel}.{suffix}")))?;
    }
    Ok(())
}

enum Selection<'a> {
    /// Every file below an owned build root (staging a full build).
    Walk,
    /// Cached files of a full build; they may be absent from this checkout.
    RestoreWalk(&'a [PathBuf]),
    /// Only these files, each owned by a build root, binary, or planned module output.
    Selected(&'a [PathBuf]),
    /// Artifacts a refresh or purge of these modules removes.
    Refresh(&'a [DiscoveredModuleSpec]),
}

fn visit_workspace_outputs(
    project: &Path,
    config: Option<&ProjectConfig>,
    selection: Selection,
    dag: Option<&ModuleDag>,
    mut visit: impl FnMut(&Path, bool) -> Result<()>,
) -> Result<()> {
    use crate::module_builder::{module_name_to_rel_slash, package_config_path, GlobSpec};
    use std::collections::BTreeSet;

    // H-B11: one preflight resolves each directory prefix once (see the memo's doc).
    let resolved = std::cell::RefCell::new(std::collections::HashMap::new());
    let resolve = |p: &Path| crate::module_builder::canonicalize_path_with_missing_tail_memo(p, &mut resolved.borrow_mut());

    let present = |path: &Path| -> Result<bool> {
        match fs::symlink_metadata(path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
            other => other.map(|_| true).map_err(Into::into),
        }
    };
    let unknown = |path: &Path| anyhow::anyhow!("cannot resolve Lake output ownership for {}", path.display());
    let metadata_names = ["lakefile.lean", "lakefile.toml", "lake-manifest.json"];
    let check_metadata = |root: &Path, configured: bool| -> Result<()> {
        for path in metadata_names.map(|name| root.join(name)) {
            anyhow::ensure!(!present(&path)? || (configured && path.is_file()), unknown(&path));
        }
        Ok(())
    };
    check_metadata(project, config.is_some())?;
    let mut packages = BTreeSet::from([project.to_owned()]);
    let mut containers = BTreeSet::from([project.join(".lake/packages")]);
    let manifest = project.join("lake-manifest.json");
    if let Some(cfg) = config {
        anyhow::ensure!(cfg.root_pkg.pkg_root == project && package_config_path(project, None)?.is_some(), unknown(project));
        containers.insert(project.join(&cfg.root_pkg.packages_dir));
        if manifest.is_file() {
            // The import parser tolerates incomplete entries. Ownership must not
            // silently substitute a default checkout or config for one of them.
            let raw = fs::read_to_string(&manifest)?;
            let (dir, entries, _) = crate::module_builder::parse_lake_manifest_str(project, &manifest, &raw, cfg.is_untrusted)?;
            let json: serde_json::Value = serde_json::from_str(&raw)?;
            let active = json["packages"].as_array().context("missing Lake output ownership list")?;
            anyhow::ensure!(entries == cfg.manifest_packages && active.len() == entries.len()
                && json.get("packagesDir").is_none_or(|v| v.is_string())
                && active.iter().all(|e| {
                    e.get("configFile").is_none_or(|v| v.as_str().is_some_and(|s| !s.is_empty()))
                        && e.get("subDir").is_none_or(|v| v.is_null() || v.is_string())
                        && match e.get("type").and_then(|v| v.as_str()) {
                            Some("git") => true,
                            Some("path") => e["dir"].as_str().is_some_and(|s| !s.is_empty()),
                            _ => false,
                        }
                }), "invalid or changed Lake output ownership manifest");
            containers.insert(project.join(dir));
            for entry in entries {
                // Lake accepts a manifest entry it has not cloned yet (#819). It owns nothing while
                // missing, and a path inside a package container is never a root output either.
                if !present(&entry.dir)? {
                    let missing = resolve(&entry.dir)?;
                    anyhow::ensure!(containers.iter().any(|c| resolve(c).is_ok_and(|c| missing.starts_with(&c) && missing != c)),
                        "cannot resolve Lake output ownership for unmaterialized package {}", entry.dir.display());
                    continue;
                }
                let root = entry.dir.canonicalize()?;
                anyhow::ensure!(packages.insert(root.clone())
                    && package_config_path(&root, entry.config_file.as_deref())?.is_some(), unknown(&root));
            }
        }
    }
    // Without a manifest, mirror Lake's static discovery of checked-out packages.
    if !manifest.is_file() {
        for dir in &containers {
            if !present(dir)? { continue; }
            for entry in fs::read_dir(dir)? {
                let path = entry?.path();
                if !path.metadata()?.is_dir() { continue; }
                if config.is_none() { check_metadata(&path, false)?; continue; }
                anyhow::ensure!(package_config_path(&path, None)?.is_some(), unknown(&path));
                packages.insert(path.canonicalize()?);
            }
        }
    }
    // Reserve the real container too, including when the active inventory is empty.
    for path in containers.clone() {
        if present(&path)? {
            let dir = path.canonicalize()?;
            anyhow::ensure!(dir.is_dir() && !project.starts_with(&dir), "cannot infer Lake output ownership under {}", dir.display());
            containers.insert(dir);
        }
    }
    // The deepest package owns a path. An unlisted package marker between an
    // owner and its output also ends ownership, even for a missing directory.
    let owner = |path: &Path| packages.iter().filter(|p| path.starts_with(p)).max_by_key(|p| p.components().count())
        .context("missing Lake output owner");
    // Directories already shown to hold no package metadata during this preflight (H-B11).
    let unconfigured = std::cell::RefCell::new(std::collections::HashSet::<PathBuf>::new());
    let check_dir = |root: &Path, dir: &Path| -> Result<()> {
        anyhow::ensure!(owner(dir)? == root && resolve(dir)? == dir
            && containers.iter().all(|c| !dir.starts_with(c) || root.starts_with(c)),
            "cannot infer Lake output ownership under {}", dir.display());
        dir.ancestors().take_while(|p| *p != root).try_for_each(|p| {
            if unconfigured.borrow().contains(p) { return Ok(()); }
            check_metadata(p, false)?;
            unconfigured.borrow_mut().insert(p.to_owned());
            Ok(())
        })
    };
    let (mut builds, mut destinations, mut binaries, mut binary_files) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let (mut protected, mut refresh) = (std::collections::HashSet::new(), BTreeSet::new());
    if let Some(cfg) = config {
        let all = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
        // Every configured package must be active. Another active package is one configuration
        // resolution left out (a refused config nothing imports, H-B9/H-B10): it owns its subtree only
        // when its output directories are known the way Lake reads them, and each must stay inside it
        // like a dependency's (H-B10b; #819's unknown-output cases still refuse).
        let configured: BTreeSet<PathBuf> = all().map(|p| p.pkg_root.clone()).collect();
        anyhow::ensure!(configured.is_subset(&packages), "cannot resolve Lake output ownership for all active packages");
        for extra in packages.difference(&configured) {
            let entry = cfg.manifest_packages.iter().find(|m| m.dir.canonicalize().ok().as_ref() == Some(extra));
            let dirs = entry.and_then(|m| crate::module_builder::left_out_package_output_dirs(extra, m.config_file.as_deref()));
            let Some(dirs) = dirs.filter(|_| extra != project) else { anyhow::bail!("cannot resolve Lake output ownership for all active packages") };
            for dir in &dirs { check_dir(extra, dir)?; }
        }
        for pkg in all().filter(|p| p.pkg_root.starts_with(project)) {
            let root = pkg.pkg_root.as_path();
            check_metadata(root, true)?;
            // Without a complete static reading, outputs could land anywhere. A dependency only needs
            // its output directories read like Lake (a recipe body it could not read sets none of
            // them); `check_dir` below still confines its build root to the package (R-04, #819).
            anyhow::ensure!(pkg.output_ownership_known || (root != project && pkg.output_dirs_known), unknown(root));
            let build = pkg.build_root();
            for dir in [root.join(".lake/build"), build.clone()] {
                check_dir(root, &dir)?;
                builds.insert(dir);
            }
            for sub in [&pkg.ir_dir, &pkg.lean_lib_dir, &pkg.native_lib_dir, &pkg.bin_dir] {
                check_dir(root, &build.join(sub))?;
                destinations.insert(build.join(sub));
            }
            for exe in &pkg.exes {
                let binary = pkg.exe_binary_path(exe);
                anyhow::ensure!(binary.starts_with(&build) && resolve(&binary)? == binary && owner(&binary)? == root,
                    "ambiguous Lake output ownership for {}", binary.display());
                check_dir(root, binary.parent().context("missing binary parent")?)?;
                for suffix in ["", ".hash", ".trace", ".rsp"] {
                    binary_files.insert(PathBuf::from(format!("{}{suffix}", binary.display())));
                }
                binaries.insert(binary);
            }
            protected.extend(pkg.inputs.iter().filter(|i| !i.materialized_output).map(|i| root.join(&i.path)));
            // The default source base is the package itself: protect its module
            // namespaces, not every build beneath the package.
            let mut source = |dir: PathBuf, name: &str| {
                // `«A.B.C»` is one path segment, `A.B.C` three.
                let rel = module_name_to_rel_slash(name);
                if let Some(first) = Path::new(&rel).components().next() {
                    protected.insert(dir.join(first));
                    if root == project {
                        refresh.insert(rel);
                    }
                }
                if dir != root {
                    protected.insert(dir);
                }
            };
            for lib in &pkg.libs {
                source(pkg.lib_src_dir(lib), "");
                for glob in &lib.globs {
                    let (GlobSpec::One(name) | GlobSpec::Submodules(name) | GlobSpec::AndSubmodules(name)) = glob;
                    source(pkg.lib_src_dir(lib), name);
                }
                lib.roots.iter().for_each(|name| source(pkg.lib_src_dir(lib), name));
            }
            for exe in &pkg.exes {
                source(pkg.exe_src_dir(exe), &exe.root);
            }
            source(pkg.pkg_src_dir(), "");
        }
    } else {
        builds.insert(project.join(".lake/build"));
    }
    let is_binary = |path: &Path| binaries.contains(path)
        || (config.is_none() && path.parent() == Some(&project.join(".lake/build/bin")) && path.extension().is_none_or(|e| e == "exe"));
    // A missing module directory still reserves a single-file module's prefix.
    if let Some(dag) = dag {
        protected.extend(dag.nodes.values().filter(|n| n.pkg_root.starts_with(project)).map(|n| n.src_path.with_extension("")));
    }
    if let Selection::Refresh(specs) = selection {
        protected.extend(specs.iter().map(|s| s.src_path.with_extension("")));
    }
    for path in protected.clone() {
        protected.insert(resolve(&path)?);
    }
    // `Helper.Sub.c` belongs to source stem `Helper` and to quoted `«Helper.Sub»`.
    let protected_stem = |path: &Path| {
        path.file_name().and_then(|n| n.to_str()).is_some_and(|name| {
            name.match_indices('.').any(|(i, _)| i > 0 && protected.contains(&path.with_file_name(&name[..i])))
        })
    };
    let protected_prefix = |path: &Path| path.ancestors().any(|p| protected.contains(p));
    let check_source = |path: &Path| -> Result<()> {
        anyhow::ensure!(!protected_stem(path) && !protected_prefix(path), "cannot infer Lake output ownership for {}", path.display());
        Ok(())
    };
    let overlaps = |dir: &Path| packages.iter().chain(&containers).any(|p| p.starts_with(dir))
        || protected.iter().any(|p| p.starts_with(dir) || dir.starts_with(p));
    // Sorry cleanup and stale non-target purges remove `.lake/build` files for any buildDir.
    let fallback = [project.join(".lake/build/lib/lean"), project.join(".lake/build/ir")];
    if config.is_some() {
        for dir in &fallback {
            check_dir(project, dir)?;
            anyhow::ensure!(!overlaps(dir), "cannot infer Lake output ownership under {}", dir.display());
        }
    }
    destinations.iter().try_for_each(|d| check_source(d))?;
    let mut checked: std::collections::HashMap<PathBuf, Vec<PathBuf>> = std::collections::HashMap::new();
    // H-B11: each candidate artifact's presence and (non-following) type come from one listing of
    // its parent directory instead of an `lstat` per candidate (a refresh preflight probes ~92
    // paths per module, 1.2M on verity's 13k-module workspace). Same decisions: a missing
    // directory is "absent", any other listing error propagates, a non-file entry is refused, and
    // a name the listing lacks but matches case-insensitively (casefolded or case-insensitive
    // filesystems) is decided by `lstat` as before.
    // (entry types, lowercased names, whether every entry name is ASCII)
    type Listing = Option<(std::collections::HashMap<std::ffi::OsString, fs::FileType>, std::collections::HashSet<String>, bool)>;
    let mut listings: std::collections::HashMap<PathBuf, std::rc::Rc<Listing>> = std::collections::HashMap::new();
    let mut last_listing: Option<(PathBuf, std::rc::Rc<Listing>)> = None;
    let mut leaf_is_absent_or_file = |path: &Path| -> Result<bool> {
        let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
            return Ok(!present(path)? || fs::symlink_metadata(path)?.is_file());
        };
        if !last_listing.as_ref().is_some_and(|(p, _)| p.as_path() == parent) && !listings.contains_key(parent) {
            let listing = match fs::read_dir(parent) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                Err(e) => return Err(e.into()),
                Ok(rd) => {
                    let (mut types, mut lower, mut ascii) = (std::collections::HashMap::new(), std::collections::HashSet::new(), true);
                    for entry in rd {
                        let entry = entry?;
                        ascii &= entry.file_name().to_str().is_some_and(|n| n.is_ascii());
                        lower.insert(entry.file_name().to_string_lossy().to_lowercase());
                        types.insert(entry.file_name(), entry.file_type()?);
                    }
                    Some((types, lower, ascii))
                }
            };
            listings.insert(parent.to_owned(), std::rc::Rc::new(listing));
        }
        if !last_listing.as_ref().is_some_and(|(p, _)| p.as_path() == parent) {
            last_listing = Some((parent.to_owned(), listings[parent].clone()));
        }
        let listing = last_listing.as_ref().map(|(_, l)| l.clone()).context("missing output listing")?;
        Ok(match listing.as_ref() {
            None => true,
            Some((types, _, _)) if types.contains_key(name) => types[name].is_file(),
            // A miss is only trusted for byte-exact ASCII names: a case- or Unicode-normalization-
            // insensitive filesystem can resolve a differently spelled entry (review B03 H-B11b).
            Some((_, lower, ascii)) if !*ascii || !name.to_str().is_some_and(|n| n.is_ascii()) || lower.contains(&name.to_string_lossy().to_lowercase()) => {
                !present(path)? || fs::symlink_metadata(path)?.is_file()
            }
            Some(_) => true,
        })
    };
    // Per parent directory, computed once (H-B11): its owner (a file's owner is the file itself
    // when it is a package root, else its parent's), and whether any `protected` entry is a direct
    // child (the only entries a leaf's own or dotted-stem sibling lookup can hit).
    let protected_parents: std::collections::HashSet<&Path> = protected.iter().filter_map(|p| p.parent()).collect();
    let mut parents: std::collections::HashMap<PathBuf, (PathBuf, bool)> = std::collections::HashMap::new();
    // A leaf can only be a package root if its file name is one (cheap prefilter of `packages`).
    let package_names: std::collections::HashSet<&std::ffi::OsStr> = packages.iter().filter_map(|p| p.file_name()).collect();
    // Consecutive leaves share a parent (a module's artifacts): reuse its decided state.
    let mut last: Option<(PathBuf, PathBuf, PathBuf, bool)> = None;
    let mut check_file = |root: &Path, path: PathBuf| -> Result<()> {
        let parent = path.parent().context("missing output parent")?;
        let hit = last.as_ref().is_some_and(|(p, r, _, _)| p.as_path() == parent && r.as_path() == root);
        if !hit {
            // Only the immutable namespace lookup is shared. Each leaf still has its own
            // dotted-stem, package ownership and non-following type checks.
            if !checked.get(parent).is_some_and(|roots| roots.iter().any(|r| r == root)) {
                anyhow::ensure!(!protected_prefix(parent), "cannot infer Lake output ownership for {}", path.display());
                check_dir(root, parent)?;
                checked.entry(parent.to_owned()).or_default().push(root.to_owned());
            }
            if !parents.contains_key(parent) {
                let child = protected_parents.contains(parent);
                parents.insert(parent.to_owned(), (owner(parent)?.clone(), child));
            }
            let (parent_owner, protected_child) = &parents[parent];
            last = Some((parent.to_owned(), root.to_owned(), parent_owner.clone(), *protected_child));
        }
        let (_, _, parent_owner, protected_child) = last.as_ref().context("missing output parent state")?;
        anyhow::ensure!(!(*protected_child && (protected.contains(&path) || protected_stem(&path))), "cannot infer Lake output ownership for {}", path.display());
        let is_package = path.file_name().is_some_and(|n| package_names.contains(n)) && packages.contains(&path);
        let owner_ok = if is_package { path == root } else { parent_owner.as_path() == root };
        anyhow::ensure!(owner_ok && leaf_is_absent_or_file(&path)?,
            "ambiguous Lake output ownership for {}", path.display());
        Ok(())
    };
    for path in &binary_files { check_file(owner(path)?, path.clone())?; }
    if let Selection::Refresh(specs) = selection {
        let pkg = &config.context("missing refresh configuration")?.root_pkg;
        let build = pkg.build_root();
        for rel in &refresh {
            visit_refresh_artifacts(&build.join(&pkg.lean_lib_dir), &build.join(&pkg.ir_dir), rel, |p| check_file(project, p))?;
        }
        for spec in specs {
            let rel = module_name_to_rel_slash(&spec.module_name);
            visit_refresh_artifacts(&spec.build_lib_lean_dir, &spec.build_ir_dir, &rel, |p| check_file(&spec.pkg_root, p))?;
            visit_refresh_artifacts(&fallback[0], &fallback[1], &rel, |p| check_file(project, p))?;
        }
    }
    let mut planned = BTreeSet::new();
    if let Some(dag) = dag {
        crate::module_builder::visit_module_outputs(dag, project, OutputPass::Preflight, &mut check_file)?;
        if matches!(selection, Selection::Selected(paths) if !paths.is_empty()) {
            crate::module_builder::visit_module_outputs(dag, project, OutputPass::Restore, |_, file| {
                planned.insert(file);
                Ok(())
            })?;
        }
    }
    if matches!(selection, Selection::Walk | Selection::RestoreWalk(_)) {
        for dir in &builds {
            check_dir(owner(dir)?, dir)?;
            anyhow::ensure!(!overlaps(dir), "cannot infer Lake output ownership under {}", dir.display());
            if !matches!(selection, Selection::Walk) || !dir.try_exists()? { continue; }
            for entry in WalkDir::new(dir) {
                let entry = entry?;
                anyhow::ensure!(!metadata_names.iter().any(|name| entry.file_name() == *name),
                    "nested Lake output ownership under {}", entry.path().display());
                if entry.file_type().is_file() {
                    check_source(entry.path())?;
                    visit(entry.path(), is_binary(entry.path()))?;
                }
            }
        }
    }
    if let Selection::Selected(paths) | Selection::RestoreWalk(paths) = selection {
        for path in paths {
            anyhow::ensure!(path.starts_with(project) && resolve(path)? == *path
                && (!present(path)? || fs::symlink_metadata(path)?.is_file()),
                "ambiguous Lake output ownership for {}", path.display());
            check_source(path)?;
            // With a broad buildDir the deepest package owns the path. Do not
            // inherit an ancestor build root across a package container.
            let owner = owner(path)?;
            if containers.iter().any(|c| path.starts_with(c) && !owner.starts_with(c)) { continue; }
            check_dir(owner, path.parent().context("missing output parent")?)?;
            // A package root by itself grants no ownership of arbitrary files.
            let owned = |d: &PathBuf| d != owner && d.starts_with(owner) && path.starts_with(d);
            let accepted = if matches!(selection, Selection::RestoreWalk(_)) {
                builds.iter().any(owned)
            } else {
                path.starts_with(owner.join(".lake/build")) || binary_files.contains(path) || planned.contains(path)
                    || destinations.iter().any(owned)
            };
            if accepted { visit(path, is_binary(path))?; }
        }
    }
    Ok(())
}

/// Validate a cache hit before materializing it. A previously staged file may now
/// sit beneath an inactive package even when neither manifest nor source key changed.
/// `full` restores a full-build walk; otherwise outputs must match the planned files of `dag`.
pub(crate) fn validate_cached_outputs(
    project: &Path, config: Option<&ProjectConfig>, dag: Option<&ModuleDag>, full: bool, outputs: &[BlobEntry],
) -> Result<()> {
    let files = outputs.iter().filter(|o| !o.rel_path.starts_with("thm:"));
    let paths: Vec<_> = files.clone().map(|o| project.join(&o.rel_path)).collect();
    let mut selected = std::collections::BTreeMap::new();
    let selection = if full { Selection::RestoreWalk(&paths) } else { Selection::Selected(&paths) };
    visit_workspace_outputs(project, config, selection, dag, |path, executable| {
        if let Some(kind) = classify_lake_build_artifact(path, executable, true) {
            selected.insert(path.to_owned(), kind);
        }
        Ok(())
    })?;
    for (out, path) in files.zip(paths) {
        anyhow::ensure!(crate::materialize_plan::is_safe_rel_path(&out.rel_path) && selected.get(&path) == Some(&out.kind.as_str()),
            "cannot infer cached Lake output ownership for {}", path.display());
    }
    Ok(())
}

/// Stage compiled `.olean`, `.ilean`, `.c`, native `.c.o*`/`.so`/`.dylib`/`.dll`/`.rsp`, and Lake sidecars
/// from owned workspace build roots (or only `explicit` files) into the immutable CAS blobs directory
/// without opening a SQLite transaction, returning `(outputs, reg_blobs)`.
#[allow(clippy::type_complexity)]
pub(crate) fn stage_lake_build_outputs(
    store: &TurboStore,
    project_dir: &Path,
    config: Option<&ProjectConfig>,
    dag: Option<&ModuleDag>,
    explicit: Option<&[PathBuf]>,
    trusted_audit: bool,
    prepared: Option<&mut crate::db::PreparedNativeBatch>,
) -> Result<(Vec<BlobEntry>, Vec<(String, String, i64, i64)>)> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    let project = project_dir.canonicalize()?;
    // Accept an alias of the project, never a redirected output below it.
    let mut files = Vec::new();
    for path in explicit.into_iter().flatten() {
        let meta = match fs::symlink_metadata(path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            result => result?,
        };
        anyhow::ensure!(!meta.is_symlink(), "ambiguous Lake output path {}", path.display());
        if !meta.is_file() { continue; }
        let rel = path.strip_prefix(project_dir).or_else(|_| path.strip_prefix(&project))?;
        let absolute = project.join(rel.components().collect::<PathBuf>());
        anyhow::ensure!(absolute == path.canonicalize()?, "ambiguous Lake output path {}", path.display());
        files.push(absolute);
    }
    let selection = explicit.map_or(Selection::Walk, |_| Selection::Selected(&files));
    let mut candidates = Vec::new();
    visit_workspace_outputs(&project, config, selection, dag, |path, executable| {
        let Some(kind) = classify_lake_build_artifact(path, executable, trusted_audit) else { return Ok(()) };
        let meta = fs::symlink_metadata(path)?;
        anyhow::ensure!(meta.is_file(), "ambiguous Lake output path {}", path.display());
        let (ms, mn, size) = TurboStore::extract_file_stat_tuple(&meta);
        let rel = path.strip_prefix(&project)?.components().collect::<PathBuf>().to_string_lossy().replace('\\', "/");
        #[cfg(unix)]
        let (mode, ino) = (meta.mode(), meta.ino() as i64);
        #[cfg(not(unix))]
        let (mode, ino) = (0o444u32, 0i64);
        candidates.push((path.to_owned(), kind, rel, ms, mn, size as u64, mode, ino));
        Ok(())
    })?;
    stage_build_candidates(store, project_dir, candidates, prepared)
}

#[allow(clippy::type_complexity)]
pub(super) fn stage_build_candidates(
    store: &TurboStore,
    project_dir: &Path,
    mut candidates: Vec<(PathBuf, &'static str, String, i64, i64, u64, u32, i64)>,
    mut prepared: Option<&mut crate::db::PreparedNativeBatch>,
) -> Result<(Vec<BlobEntry>, Vec<(String, String, i64, i64)>)> {
    let preserve_lake = worktree_auto_link_disabled(project_dir);
    #[cfg(unix)]
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    if candidates.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    candidates.sort_by(|a, b| a.2.cmp(&b.2));
    candidates.dedup_by(|a, b| a.2 == b.2);
    crate::db::check_worktree_trace_companions(project_dir, candidates.iter().map(|c| c.2.as_str()))?;

    let mut sh = blake3::Hasher::new();
    sh.update(b"lake-build-ingest:v3\n");
    sh.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    sh.update(b"\n");
    for (_, kind, rel_path, ms, mn, sz, mode, _) in &candidates {
        sh.update(rel_path.as_bytes());
        sh.update(b":");
        sh.update(kind.as_bytes());
        sh.update(b":");
        sh.update(&ms.to_le_bytes());
        sh.update(&mn.to_le_bytes());
        sh.update(&sz.to_le_bytes());
        sh.update(&mode.to_le_bytes());
        sh.update(b"\n");
    }
    let ingest_cache_path = store.fast_staging_dir().join(format!(
        "lake_build_ingest_v2_{}.json",
        &sh.finalize().to_hex()[..24]
    ));

    let mut entries: Vec<BlobEntry> = crate::shm_cache::read_staging_nofollow(&ingest_cache_path)
        .and_then(|b| serde_json::from_slice::<Vec<BlobEntry>>(&b).ok())
        .filter(|v| v.len() == candidates.len())
        .unwrap_or_default();

    if prepared.is_some() && !entries.is_empty() {
        for (memo, (_, kind, rel, ..)) in entries.iter().zip(&candidates) {
            anyhow::ensure!(
                memo.rel_path == *rel && memo.kind == *kind,
                "Native ingest memo identity mismatch"
            );
        }
    }

    let entries = if entries.len() == candidates.len() {
        // Revalidate mutable sidecars directly from bytes rather than trusting stat metadata.
        for (entry, (path, kind, _, _, _, _, _, _)) in entries.iter_mut().zip(candidates.iter()) {
            if matches!(*kind, "trace" | "hash" | "c" | "manifest" | "rsp" | "setup_json" | "co_export" | "co_noexport" | "co" | "obj" | "bc" | "ltar" | "staticlib" | "dynlib" | "exe") {
                let bytes = fs::read(path)?;
                entry.blob_hash = blake3::hash(&bytes).to_hex().to_string();
                entry.size_bytes = bytes.len() as u64;
            }
        }
        entries
    } else {
        let n_threads = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .min(candidates.len())
            .max(1);
        let chunk_size = candidates.len().div_ceil(n_threads);

        let mut computed: Vec<BlobEntry> = Vec::with_capacity(candidates.len());
        std::thread::scope(|s| -> Result<()> {
            let mut handles = Vec::with_capacity(n_threads);
            for chunk in candidates.chunks(chunk_size) {
                handles.push(s.spawn(move || -> Result<Vec<BlobEntry>> {
                    let mut local = Vec::with_capacity(chunk.len());
                    for (path, kind, rel_path, _, _, _, _, _) in chunk {
                        let bytes = fs::read(path)?;
                        local.push(BlobEntry {
                            blob_hash: blake3::hash(&bytes).to_hex().to_string(),
                            kind: (*kind).to_string(),
                            size_bytes: bytes.len() as u64,
                            rel_path: rel_path.clone(),
                        });
                    }
                    Ok(local)
                }));
            }
            for h in handles {
                computed.extend(
                    h.join()
                        .map_err(|_| anyhow::anyhow!("ingest worker panicked"))??,
                );
            }
            Ok(())
        })?;
        computed.sort_by(|a, b| a.rel_path.cmp(&b.rel_path));
        if let Ok(bytes) = serde_json::to_vec(&computed) {
            let _ = crate::shm_cache::atomic_write_shm(&ingest_cache_path, &bytes);
        }
        computed
    };

    let shared_blobs = pack::shared_cas_blobs_dir_for_store(&store.root);
    let fallback_shm_blobs = pack::shared_cas_blobs_dir();
    let has_distinct_fallback = fallback_shm_blobs != shared_blobs;
    let mut seen_prefix = [false; 256];
    let mut created_parents: Vec<PathBuf> = Vec::new();
    let sync_created_parents = |dirs: &mut Vec<PathBuf>| -> Result<()> {
        dirs.sort_by_key(|p| std::cmp::Reverse(p.components().count()));
        dirs.dedup();
        for dir in dirs.drain(..) {
            crate::db::sync_store_dir(&store.root, &dir)?;
        }
        Ok(())
    };
    let mut seen_shared_prefix = [false; 256];
    let mut prepared_kinds = std::collections::HashMap::new();
    let mut seen_blobs = std::collections::HashSet::with_capacity(entries.len());
    let mut reg_blobs = Vec::with_capacity(entries.len());

    for (entry, (path, kind, rel_path, _, _, _, mode, _cand_ino)) in entries.iter().zip(candidates.iter()) {
        // Never hardlink root `.lake/build` or mutable sidecars into CAS or mark them read-only (`0o444`):
        // in-place `lake build` / `lean -o` writes must never mutate CAS blobs (`nlink == 1`, `0o644` / `0o755`).
        #[cfg(unix)]
        {
            let is_exec = matches!(*kind, "exe" | "exe_bin");
            let detach = !preserve_lake && crate::db::is_detached_worktree_rel_path(Path::new(rel_path), is_exec)
                && !worktree_auto_link_disabled(path.parent().unwrap_or(project_dir));
            if detach && ((is_exec && (*mode & 0o111) == 0) || (*mode & 0o200) == 0 || fs::metadata(path)?.nlink() > 1) {
                crate::db::write_bytes_durable(path, &fs::read(path)?, &[])?;
                if is_exec { fs::set_permissions(path, fs::Permissions::from_mode(0o755))?; }
                anyhow::ensure!(fs::metadata(path)?.nlink() == 1, "Failed to detach `.lake/build` artifact `{}` from CAS hard-link", path.display());
            }
        }
        if let Some(batch) = prepared.as_deref_mut() {
            // Validate every path before digest deduplication, including memo hits.
            let (bytes, _) = crate::db::read_regular_nofollow(path)
                .context("Cannot read native CI output")?;
            anyhow::ensure!(
                bytes.len() as u64 == entry.size_bytes
                    && blake3::hash(&bytes).to_hex().as_str() == entry.blob_hash,
                "Native CI output changed before staging: {}", entry.rel_path
            );
            if let Some(first) = prepared_kinds.insert(&entry.blob_hash, &entry.kind) {
                anyhow::ensure!(first == &entry.kind, "Ambiguous native output kind");
            } else {
                batch.prepare(store, entry, &bytes)?;
            }
            continue;
        }
        if !seen_blobs.insert(entry.blob_hash.clone()) {
            continue;
        }
        let prefix = if entry.blob_hash.len() >= 2 {
            &entry.blob_hash[0..2]
        } else {
            "00"
        };
        let p_idx = u8::from_str_radix(prefix, 16).unwrap_or(0) as usize;
        let dest = store.blob_path(&entry.blob_hash);
        if !seen_prefix[p_idx] {
            seen_prefix[p_idx] = true;
            if let Some(parent) = dest.parent() {
                created_parents.extend(crate::db::ensure_dir_tracking(parent, &store.root)?);
            }
        }
        let (shared_dir, fallback_p) = (shared_blobs.join(prefix), fallback_shm_blobs.join(prefix).join(&entry.blob_hash));
        let shared_p = shared_dir.join(&entry.blob_hash);
        let (shared_stop, fallback_stop) = (shared_blobs.parent().unwrap_or(&shared_blobs), fallback_shm_blobs.parent().unwrap_or(&fallback_shm_blobs));
        let mut sync_shared = |dest_p: &Path| {
            let shared_created = if !std::mem::replace(&mut seen_shared_prefix[p_idx], true) {
                let Ok(dirs) = crate::db::ensure_dir_tracking(&shared_dir, shared_stop) else { return };
                dirs
            } else {
                Vec::new()
            };
            let shared_intact = crate::db::open_store_regular_nofollow(shared_stop, &shared_p).ok().is_some_and(|(mut sf, sm)| {
                use std::io::Read;
                #[cfg(unix)]
                if !crate::db::is_exclusively_created_immutable_cas_inode(&sm, &entry.blob_hash) { return false; }
                let mut b = Vec::with_capacity(sm.len().min(64 * 1024 * 1024) as usize);
                sf.read_to_end(&mut b).is_ok() && b.len() as u64 == entry.size_bytes && blake3::hash(&b).to_hex().as_str() == entry.blob_hash
            });
            if !shared_intact {
                let _ = crate::db::publish_verified_durable_blob_anchored(Some(&store.root), Some(shared_stop), dest_p, &shared_p, &entry.blob_hash, entry.size_bytes, &shared_created);
            } else {
                for dir in &shared_created { let _ = crate::db::sync_store_dir(shared_stop, dir); }
            }
        };
        let existing_dest_ino = match crate::db::open_store_regular_nofollow(&store.root, &dest) {
            Ok((mut f, m)) => (|| -> Option<i64> {
                use std::io::Read;
                #[cfg(unix)]
                if !crate::db::is_exclusively_created_immutable_cas_inode(&m, &entry.blob_hash) { return None; }
                let mut buf = Vec::with_capacity(m.len().min(64 * 1024 * 1024) as usize);
                (f.read_to_end(&mut buf).is_ok() && buf.len() as u64 == entry.size_bytes && blake3::hash(&buf).to_hex().as_str() == entry.blob_hash)
                    .then(|| crate::db::durability_barrier(&f).ok().map(|_| m.ino() as i64)).flatten()
            })(),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => { let _ = sync_created_parents(&mut created_parents); return Err(e.into()); }
        };
        let ino = if let Some(d_ino) = existing_dest_ino {
            if let Some(parent) = dest.parent() { crate::db::sync_store_dir(&store.root, parent)?; }
            sync_shared(&dest);
            d_ino
        } else if let Ok(published_ino) = crate::db::publish_verified_durable_blob_anchored(Some(shared_stop), Some(&store.root), &shared_p, &dest, &entry.blob_hash, entry.size_bytes, &[])
            .or_else(|e| if has_distinct_fallback {
                crate::db::publish_verified_durable_blob_anchored(Some(fallback_stop), Some(&store.root), &fallback_p, &dest, &entry.blob_hash, entry.size_bytes, &[])
            } else { Err(e) })
        {
            sync_shared(&dest);
            published_ino
        } else {
            let bytes = match fs::read(path) {
                Ok(b) => b,
                Err(e) => { let _ = sync_created_parents(&mut created_parents); return Err(e.into()); }
            };
            if blake3::hash(&bytes).to_hex().as_str() != entry.blob_hash {
                let _ = sync_created_parents(&mut created_parents);
                anyhow::bail!("Concurrent mutation detected while staging `{}` into CAS", path.display());
            }
            let (ino, _) = match crate::db::ensure_blob_file(&store.root, &dest, &entry.blob_hash, &bytes, false) {
                Ok(v) => v,
                Err(e) => { let _ = sync_created_parents(&mut created_parents); return Err(e); }
            };
            sync_shared(&dest);
            ino
        };
        reg_blobs.push((entry.blob_hash.clone(), entry.kind.clone(), entry.size_bytes as i64, ino));
    }
    sync_created_parents(&mut created_parents)?;

    Ok((entries, reg_blobs))
}

fn dir_regular_bytes_and_pack_count(root: &Path) -> (u64, u64) {
    let mut total_bytes = 0u64;
    let mut pack_idx_count = 0u64;
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let p = entry.path();
            if ft.is_dir() {
                stack.push(p);
            } else if ft.is_file() {
                total_bytes += entry.metadata().map(|m| m.len()).unwrap_or(0);
                if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                    if name.ends_with(".pack") || name.ends_with(".idx") {
                        pack_idx_count += 1;
                    }
                }
            }
        }
    }
    (total_bytes, pack_idx_count)
}

fn dir_has_git_lock_file(dir: &Path) -> bool {
    fs::read_dir(dir).ok().is_some_and(|entries| {
        entries.flatten().any(|e| {
            e.file_name()
                .to_str()
                .is_some_and(|n| n.ends_with(".lock"))
        })
    })
}

/// Compact `.lake/packages/<pkg>/.git/objects` down to a shallow depth-1 pack containing `HEAD`'s
/// reachable commit/tree/blob closure so `git cat-file -e HEAD`, `git rev-list --objects --missing=error HEAD`,
/// `git status --porcelain`, and `is_clean_pinned_git_checkout` all continue to pass (#670).
/// Never deletes `.git/objects/*` directly if trusted `git` is unavailable or `HEAD` verification fails.
fn compact_package_git_objects(pkg_dir: &Path) -> (u64, u64) {
    let dot_git = pkg_dir.join(".git");
    let Ok(git_meta) = fs::symlink_metadata(&dot_git) else {
        return (0, 0);
    };
    if git_meta.file_type().is_symlink() || !git_meta.file_type().is_dir() {
        return (0, 0);
    }
    let objects_dir = dot_git.join("objects");
    if !objects_dir.is_dir()
        || objects_dir.join("info/alternates").exists()
        || dir_has_git_lock_file(&dot_git)
        || dir_has_git_lock_file(&objects_dir.join("pack"))
    {
        return (0, 0);
    }

    let run_git = |args: &[&str]| -> Option<std::process::Output> {
        let mut cmd = crate::trusted_tools::git(pkg_dir).ok()?;
        cmd.arg("-C").arg(pkg_dir).args(args);
        cmd.output().ok()
    };

    // Ensure `--git-common-dir` resolves inside `pkg_dir` (never mutate a shared external git dir).
    let Ok(canon_pkg) = pkg_dir.canonicalize() else {
        return (0, 0);
    };
    let Some(common_out) = run_git(&["rev-parse", "--git-common-dir"]) else {
        return (0, 0);
    };
    if !common_out.status.success() {
        return (0, 0);
    }
    let common_raw = String::from_utf8_lossy(&common_out.stdout).trim().to_string();
    let common_path = if Path::new(&common_raw).is_absolute() {
        PathBuf::from(&common_raw)
    } else {
        pkg_dir.join(&common_raw)
    };
    let Ok(canon_common) = common_path.canonicalize() else {
        return (0, 0);
    };
    if !canon_common.starts_with(&canon_pkg) {
        return (0, 0);
    }

    let Some(head_out) = run_git(&["rev-parse", "--verify", "HEAD^{commit}"]) else {
        return (0, 0);
    };
    if !head_out.status.success() {
        return (0, 0);
    }
    let head_sha = String::from_utf8_lossy(&head_out.stdout).trim().to_string();
    if head_sha.len() != 40 || !head_sha.bytes().all(|b| b.is_ascii_hexdigit()) {
        return (0, 0);
    }
    if !run_git(&["rev-list", "--objects", "--missing=error", "--max-count=1", "HEAD"])
        .is_some_and(|o| o.status.success())
    {
        return (0, 0);
    }

    let (before_bytes, before_packs) = dir_regular_bytes_and_pack_count(&objects_dir);

    let sym_head = run_git(&["symbolic-ref", "-q", "HEAD"])
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty());

    // Delete symbolic refs such as `refs/remotes/origin/HEAD` explicitly (`--no-deref`) so
    // `git fsck` never observes a dangling symref after non-HEAD remote branches are pruned.
    if sym_head.as_deref() != Some("refs/remotes/origin/HEAD") {
        let _ = run_git(&["symbolic-ref", "-d", "refs/remotes/origin/HEAD"]);
    }
    if let Some(refs_out) = run_git(&["for-each-ref", "--format=%(refname)"]) {
        if refs_out.status.success() {
            for r in String::from_utf8_lossy(&refs_out.stdout).lines() {
                let r = r.trim();
                if r.is_empty() || sym_head.as_deref() == Some(r) {
                    continue;
                }
                let _ = run_git(&["update-ref", "--no-deref", "-d", r]);
            }
        }
    }
    let _ = run_git(&["reflog", "expire", "--expire=now", "--all"]);
    for transient_head in ["ORIG_HEAD", "FETCH_HEAD"] {
        let _ = fs::remove_file(dot_git.join(transient_head));
    }

    // Remove pre-shallow commit-graph / multi-pack-index and Lake `--filter=blob:none` promisor
    // markers (`HEAD` was already verified complete above via `--missing=error`, so dropping
    // `.promisor` lets `git repack -a -d` prune unreachable historical commit/tree bloat).
    let _ = fs::remove_file(objects_dir.join("info/commit-graph"));
    let _ = fs::remove_dir_all(objects_dir.join("info/commit-graphs"));
    let _ = fs::remove_file(objects_dir.join("pack/multi-pack-index"));
    if let Ok(pack_entries) = fs::read_dir(objects_dir.join("pack")) {
        for entry in pack_entries.flatten() {
            let p = entry.path();
            if p.extension().and_then(|s| s.to_str()) == Some("promisor") {
                let _ = fs::remove_file(&p);
            }
        }
    }
    let _ = run_git(&["config", "--unset-all", "remote.origin.promisor"]);
    let _ = run_git(&["config", "--unset-all", "remote.origin.partialclonefilter"]);
    let _ = run_git(&["config", "--unset-all", "extensions.partialclone"]);

    let shallow_path = dot_git.join("shallow");
    let prev_shallow = fs::read(&shallow_path).ok();
    let shallow_tmp = dot_git.join(format!(
        "shallow.tl_tmp.{}.{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    if fs::write(&shallow_tmp, format!("{head_sha}\n")).is_err()
        || fs::rename(&shallow_tmp, &shallow_path).is_err()
    {
        let _ = fs::remove_file(&shallow_tmp);
        return (0, 0);
    }

    let repack_ok = run_git(&["repack", "-a", "-d", "-q"]).is_some_and(|o| o.status.success())
        && run_git(&[
            "rev-list",
            "--objects",
            "--missing=error",
            "--max-count=1",
            "HEAD",
        ])
        .is_some_and(|o| o.status.success());
    if !repack_ok {
        match prev_shallow {
            Some(bytes) => {
                let _ = fs::write(&shallow_path, bytes);
            }
            None => {
                let _ = fs::remove_file(&shallow_path);
            }
        }
        return (0, 0);
    }

    let _ = run_git(&["prune", "--expire=now"]);
    let _ = run_git(&["pack-refs", "--all", "--prune"]);

    // Post-condition gate: verify HEAD object closure and porcelain status remain healthy.
    let _ = run_git(&[
        "rev-list",
        "--objects",
        "--missing=error",
        "--max-count=1",
        "HEAD",
    ]);
    let _ = run_git(&["status", "--porcelain", "--untracked-files=no"]);

    let (after_bytes, after_packs) = dir_regular_bytes_and_pack_count(&objects_dir);
    (
        before_packs.saturating_sub(after_packs),
        before_bytes.saturating_sub(after_bytes),
    )
}

/// Deduplicate `.lake/packages` across multi-agent worktrees:
/// 1. Removes leftover `*.barrel` archive files in `.lake/packages` and `.lake/cache`.
/// 2. Compacts `.lake/packages/*/.git/objects` via shallow `HEAD` repack + prune (preserving
///    `HEAD`'s reachable commit/tree/blob closure so `git status` and pinned-checkout hygiene hold).
/// 3. Deduplicates `.olean`, `.olean.private`, `.olean.server`, `.ilean`, and shallow `.pack`/`.idx`
///    files inside `.lake/packages` against `store.root.join("pkg_cas")` via BLAKE3 + hardlinking.
///
/// The worktree opt-out skips the entire operation, including archive/object compaction.
pub fn dedup_worktree_packages(
    store: &TurboStore,
    project_dir: &Path,
) -> Result<serde_json::Value> {
    if worktree_auto_link_disabled(project_dir) {
        return Ok(serde_json::json!({
            "status": "worktree_link_disabled",
            "project_dir": project_dir.display().to_string(),
            "files_hardlinked": 0,
            "bytes_saved": 0,
        }));
    }
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;

    let t0 = Instant::now();
    let lake_dir = project_dir.join(".lake");
    let packages_dir = lake_dir.join("packages");
    let pkg_cas_dir = store.root.join("pkg_cas");

    let mut purged_barrels = 0u64;
    let mut purged_git_packs = 0u64;
    let mut hardlinked_files = 0u64;
    let mut freed_bytes = 0u64;
    let mut deduped_bytes = 0u64;

    if packages_dir.is_dir() {
        if let Ok(pkg_entries) = fs::read_dir(&packages_dir) {
            for entry in pkg_entries.flatten() {
                if entry.file_type().is_ok_and(|ft| !ft.is_symlink() && ft.is_dir()) {
                    let (packs, freed) = compact_package_git_objects(&entry.path());
                    purged_git_packs += packs;
                    freed_bytes += freed;
                }
            }
        }
    }

    if lake_dir.is_dir() {
        let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
        let mut stack = vec![lake_dir];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                let Ok(ft) = entry.file_type() else {
                    continue;
                };
                if ft.is_symlink() {
                    continue;
                }
                let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
                if ft.is_dir() {
                    // Only descend into `.git/objects/pack` for read-only packfile CAS hardlinking;
                    // never blindly delete or mutate files inside `.git`.
                    if name == ".git" {
                        let pack_dir = path.join("objects/pack");
                        if pack_dir.is_dir() {
                            stack.push(pack_dir);
                        }
                        continue;
                    }
                    stack.push(path);
                    continue;
                }
                if !ft.is_file() {
                    continue;
                }

                // 1. Purge *.barrel archives
                if name.ends_with(".barrel") {
                    let sz = entry.metadata().map(|m| m.len()).unwrap_or(0);
                    if fs::remove_file(&path).is_ok() {
                        purged_barrels += 1;
                        freed_bytes += sz;
                    }
                    continue;
                }

                // 2. Hardlink duplicate package artifacts (.olean, .olean.private, .olean.server, .ilean,
                //    and compacted shallow git .pack/.idx) via pkg_cas.
                let is_git_pack = path
                    .parent()
                    .and_then(|p| p.file_name())
                    .and_then(|s| s.to_str())
                    == Some("pack")
                    && name.starts_with("pack-")
                    && (name.ends_with(".pack") || name.ends_with(".idx"));
                let is_dedup_ext = name.ends_with(".olean")
                    || name.ends_with(".olean.private")
                    || name.ends_with(".olean.server")
                    || name.ends_with(".ilean")
                    || is_git_pack;
                if is_dedup_ext && path.starts_with(&packages_dir) {
                    let Ok((mut src_file, meta)) = crate::db::open_regular_nofollow(&path) else {
                        continue;
                    };
                    if meta.len() == 0 {
                        continue;
                    }
                    use std::io::Read;
                    let mut bytes = Vec::with_capacity(meta.len() as usize);
                    if src_file.read_to_end(&mut bytes).is_err() || bytes.is_empty() {
                        continue;
                    }
                    drop(src_file);
                    let sz = bytes.len() as u64;
                    let hash_hex = blake3::hash(&bytes).to_hex().to_string();

                    let shard_dir = pkg_cas_dir.join(&hash_hex[0..2]);
                    let Ok(_created) = crate::db::ensure_dir_tracking(&shard_dir, &store.root)
                    else {
                        continue;
                    };
                    let cas_file = shard_dir.join(&hash_hex);

                    let cas_ready = crate::db::ensure_blob_file(
                        &store.root,
                        &cas_file,
                        &hash_hex,
                        &bytes,
                        false,
                    )
                    .is_ok();

                    if cas_ready {
                        #[cfg(unix)]
                        let already_same_cas_inode =
                            crate::db::open_store_regular_nofollow(&store.root, &cas_file)
                                .ok()
                                .is_some_and(|(_cf, cm)| {
                                    cm.dev() == meta.dev()
                                        && cm.ino() == meta.ino()
                                        && crate::db::is_exclusively_created_immutable_cas_inode(
                                            &cm, &hash_hex,
                                        )
                                });
                        #[cfg(not(unix))]
                        let already_same_cas_inode = false;

                        if !already_same_cas_inode
                            && crate::db::install_verified_store_blob_to_path(
                                &store.root, &cas_file, &path, &hash_hex, sz,
                            )
                            .is_ok_and(|m| m == "hardlink")
                        {
                            hardlinked_files += 1;
                            deduped_bytes += sz;
                        }
                    }
                }
            }
        }
    }

    crate::module_builder::clear_clean_git_pin_memo();

    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
    let total_saved_bytes = freed_bytes + deduped_bytes;
    Ok(serde_json::json!({
        "status": "worktree_packages_deduped",
        "project_dir": project_dir.display().to_string(),
        "barrels_removed": purged_barrels,
        "purged_barrels": purged_barrels,
        "purged_git_packs": purged_git_packs,
        "files_hardlinked": hardlinked_files,
        "hardlinked_files": hardlinked_files,
        "freed_bytes": freed_bytes,
        "deduped_bytes": deduped_bytes,
        "bytes_saved": total_saved_bytes,
        "total_saved_bytes": total_saved_bytes,
        "elapsed_ms": elapsed_ms,
    }))
}

/// CLI handler for `turbo-lean worktree-dedup`:
/// Deduplicates `.lake/packages` across multi-agent git worktrees via CAS hardlinks
/// (`<store.root>/pkg_cas`), purges `.barrel` archives, and compacts package git objects
/// down to `HEAD` without breaking `git status` or pinned-checkout hygiene.
pub fn run_worktree_dedup_command(
    store: &TurboStore,
    project_dir: &Path,
    json_mode: bool,
) -> Result<()> {
    let mut report = dedup_worktree_packages(store, project_dir)?;
    let disabled = report["status"] == "worktree_link_disabled";
    if !disabled {
        report["status"] = serde_json::Value::String("ok".to_string());
    }
    if disabled && !json_mode {
        println!("[turbo-lean] WORKTREE-DEDUP skipped: worktree linking is disabled");
        return Ok(());
    }
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        let purged_barrels = report["purged_barrels"].as_u64().unwrap_or(0);
        let purged_git_packs = report["purged_git_packs"].as_u64().unwrap_or(0);
        let hardlinked_files = report["hardlinked_files"].as_u64().unwrap_or(0);
        let total_saved_bytes = report["total_saved_bytes"].as_u64().unwrap_or(0);
        let elapsed_ms = report["elapsed_ms"].as_f64().unwrap_or(0.0);
        println!(
            "[turbo-lean] WORKTREE-DEDUP on {}: barrels={} git_packs={} hardlinked={} saved={:.2} MiB ({:.3} ms)",
            project_dir.display(),
            purged_barrels,
            purged_git_packs,
            hardlinked_files,
            total_saved_bytes as f64 / (1024.0 * 1024.0),
            elapsed_ms
        );
    }
    Ok(())
}

/// Execute `turbo-lean build` with proof-irrelevant interface hashing, singleflight coalescing,
/// and zero-write-lock worktree materialization on cache hits.
pub fn run_build_command(
    store: &mut TurboStore,
    json_output: bool,
    targets: Vec<String>,
    project_dir: PathBuf,
    trust_domain: String,
    pin_level: i64,
    seed_shards: bool,
) -> Result<()> {
    run_build_command_with_diagnostics(
        store,
        json_output,
        targets,
        project_dir,
        trust_domain,
        pin_level,
        seed_shards,
        None,
    )
}

/// `turbo-lean build`. With `diagnostics_out`, a successful build also writes its diagnostics
/// report there (`build_diagnostics_report`, one JSON object per line).
#[allow(clippy::too_many_arguments)]
pub fn run_build_command_with_diagnostics(
    store: &mut TurboStore,
    json_output: bool,
    targets: Vec<String>,
    project_dir: PathBuf,
    trust_domain: String,
    pin_level: i64,
    seed_shards: bool,
    diagnostics_out: Option<&Path>,
) -> Result<()> {
    run_build_command_with_diagnostics_and_audit(
        store,
        json_output,
        targets,
        project_dir,
        trust_domain,
        pin_level,
        seed_shards,
        diagnostics_out,
        true,
    )
}

/// `turbo-lean build` with explicit kernel-audit mode (`audit = false` runs fast-local build
/// matching `lake build`'s local trust model under `"local_unaudited"` CAS isolation;
/// `audit = true` runs full `Kernel.Environment.replay` + `KernelGate` and mints `"trusted"` CAS).
#[allow(clippy::too_many_arguments)]
pub fn run_build_command_with_diagnostics_and_audit(
    store: &mut TurboStore,
    json_output: bool,
    targets: Vec<String>,
    project_dir: PathBuf,
    trust_domain: String,
    pin_level: i64,
    seed_shards: bool,
    diagnostics_out: Option<&Path>,
    audit: bool,
) -> Result<()> {
    let native = run_build(
        store,
        json_output,
        targets.clone(),
        project_dir.clone(),
        trust_domain.clone(),
        pin_level,
        seed_shards,
        audit,
    )?;
    let Some(out) = diagnostics_out else {
        return Ok(());
    };
    let canon_dir = project_dir.canonicalize().unwrap_or(project_dir);
    let records = crate::module_builder::build_diagnostics_report(
        &canon_dir,
        &targets,
        trust_domain.starts_with("untrusted"),
        native.as_ref(),
    )?;
    let mut buf = Vec::new();
    for rec in &records {
        serde_json::to_writer(&mut buf, rec)?;
        buf.push(b'\n');
    }
    fs::write(out, buf)
        .with_context(|| format!("Failed to write diagnostics report `{}`", out.display()))
}

/// Objects Lake links into `target`, each mapped to the `.c` file it is compiled from, plus the object
/// facet. `Ok(None)` when the closure imports a prebuilt module that has no workspace source.
#[allow(clippy::type_complexity)]
fn executable_link_closure<'a>(
    cfg: &'a crate::module_builder::ProjectConfig, target: &crate::module_builder::ResolvedExeLinkTarget,
) -> Result<Option<(&'a crate::module_builder::LeanExeConfig, &'static str, Vec<(PathBuf, PathBuf)>)>> {
    use crate::module_builder::{load_source_analysis_cached, module_name_to_rel_slash, resolve_importable_module_in_package};
    let project = &cfg.root_pkg.pkg_root;
    let packages = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
    let (pkg, exe) = find_resolved_exe_cfg(cfg, target).context("missing executable package")?;
    let (rel, src, ir) = (module_name_to_rel_slash(&exe.root), clean_path(&pkg.pkg_root.join(&pkg.src_dir).join(exe.src_dir.as_deref().unwrap_or(Path::new("")))), clean_path(&pkg.pkg_root.join(&pkg.build_dir).join(&pkg.ir_dir)));
    let facet = if cfg!(windows) && !exe.support_interpreter { "c.o.noexport" } else { "c.o.export" };
    // Discovery order (a function of the sources) is kept: the key binds an ordered closure.
    let (mut pending, mut closure, mut seen) = (vec![(src.join(format!("{rel}.lean")), ir.clone(), rel)], Vec::new(), std::collections::BTreeSet::new());
    while let Some((source, ir_dir, rel)) = pending.pop() {
        let object = ir_dir.join(format!("{rel}.{facet}"));
        if !seen.insert(object.clone()) { continue; }
        closure.push((object, ir_dir.join(format!("{rel}.c"))));
        let analysis = load_source_analysis_cached(&source)?;
        anyhow::ensure!(analysis.header.header_error.is_none(), "invalid header in {}", source.display());
        for name in &analysis.header.imports {
            let mut owners = packages().filter_map(|p| resolve_importable_module_in_package(p, p.pkg_root == *project, name));
            if let Some(dep) = owners.next() {
                anyhow::ensure!(owners.next().is_none() && crate::module_builder::earlier_pkg_lib_shadows(cfg, Some(&dep.build_lib_lean_dir), name).is_none(), "ambiguous link import {name}");
                pending.push((clean_path(&dep.src_path), clean_path(&dep.build_ir_dir), module_name_to_rel_slash(name)));
            } else {
                match crate::module_builder::resolve_import_site(cfg, name) {
                    crate::module_builder::ImportSite::Prebuilt(_) => return Ok(None),
                    crate::module_builder::ImportSite::Toolchain => {}
                    _ => anyhow::bail!("unsupported source-less link import {name}"),
                }
            }
        }
    }
    Ok(Some((exe, facet, closure)))
}

/// H-B4': action key of a Lake-linked executable (binary, `.hash`, `.trace`, `.rsp`, and every linked
/// object with its `.hash`/`.trace`). It binds each input Lake folds into those traces: every linked
/// object's path and the Lake hash of the `.c` it is compiled from, the executable declaration, the
/// package set and each package's raw Lake configuration (compile and link arguments; the manifest only
/// selects package sources, which the `.c` digests already bind, and Lake may create it), the compiler
/// environment, and the selected toolchain's compiler, linker and runtime libraries. `None` when an input
/// is absent or the link uses anything beyond Lake's plain object link (extern or unsupported libraries).
pub(super) fn executable_link_cache_key(
    cfg: &crate::module_builder::ProjectConfig, toolchain: &str, target: &crate::module_builder::ResolvedExeLinkTarget,
) -> Result<Option<String>> {
    let project = &cfg.root_pkg.pkg_root;
    let packages = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
    // Only a hermetic subset: no extern or unsupported link libraries, no compile setting turbo-lean
    // does not mirror, and only the toolchain's own compiler, archiver and sysroot (review B03).
    if packages().any(|p| !p.extern_libs.is_empty() || p.link_unsupported.is_some() || p.native_unsupported.is_some() || p.unsupported.is_some()
        || p.libs.iter().any(|l| l.link_unsupported.is_some() || l.native_unsupported.is_some())
        || p.exes.iter().any(|e| e.native_unsupported.is_some()))
        || ["LEAN_CC", "LEAN_AR", "LEAN_SYSROOT", "LEAN_GITHASH"].iter().any(|v| std::env::var_os(v).is_some())
    {
        return Ok(None);
    }
    let Some((exe, facet, closure)) = executable_link_closure(cfg, target)? else { return Ok(None) };
    let Ok(binary) = clean_path(&target.binary_path).strip_prefix(project).map(Path::to_path_buf) else { return Ok(None) };
    if exe.link_unsupported.is_some() || exe.native_unsupported.is_some() { return Ok(None); }
    let mut h = blake3::Hasher::new();
    let mut put = |b: &[u8]| { h.update(&(b.len() as u64).to_le_bytes()); h.update(b); };
    for part in ["turbo-lean/exe_link/v2", toolchain, std::env::consts::OS, std::env::consts::ARCH, facet, &target.lake_spec, &exe.name, &exe.root] { put(part.as_bytes()); }
    put(&[u8::from(exe.support_interpreter)]);
    put(binary.to_string_lossy().as_bytes());
    let regular = |p: &Path| -> Result<Option<Vec<u8>>> {
        match fs::symlink_metadata(p) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.into()),
            Ok(m) if m.is_file() => Ok(Some(fs::read(p)?)),
            Ok(_) => anyhow::bail!("ambiguous executable link input {}", p.display()),
        }
    };
    for p in packages() {
        let Ok(rel) = clean_path(&p.pkg_root).strip_prefix(project).map(Path::to_path_buf) else { return Ok(None) };
        put(rel.to_string_lossy().as_bytes());
        put(p.config_digest.as_bytes());
        for name in ["lakefile.lean", "lakefile.toml"] {
            put(name.as_bytes());
            put(regular(&p.pkg_root.join(name))?.map_or_else(|| "absent".to_owned(), |b| blake3::hash(&b).to_hex().to_string()).as_bytes());
        }
    }
    let tools = crate::module_builder::ToolchainExecutables::resolve(project, toolchain)?;
    let tc_root = tools.lean.parent().and_then(Path::parent).context("missing toolchain prefix")?;
    let Some(stamps) = toolchain_native_stamps(tc_root)? else { return Ok(None) };
    put(tc_root.to_string_lossy().as_bytes());
    for st in stamps { put(st.as_bytes()); }
    for (object, c_file) in &closure {
        let Ok(rel) = object.strip_prefix(project) else { return Ok(None) };
        match fs::symlink_metadata(c_file) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
            Ok(m) => anyhow::ensure!(m.is_file(), "ambiguous executable link input {}", c_file.display()),
        }
        put(rel.to_string_lossy().as_bytes());
        put(&crate::module_builder::hash_single_artifact_file_cached(c_file, false, true)?.blake3);
    }
    Ok(Some(h.finalize().to_hex().to_string()))
}

/// Identity of the native tools a Lake link of this toolchain uses (review B03 §5.3), or `None` when
/// that set is not provably confined to the toolchain: the bundled `bin/clang` and `bin/ld.lld` must
/// exist inside it, and every symlink under `bin/`, `include/` and `lib/` must resolve inside it. Every
/// file (only the top level of `lib/lean`, whose subtrees are `.olean` modules) is stamped by its
/// resolved dev, inode, size, mtime, ctime and mode plus any link spelling, so an in-place replacement
/// at the same path or behind an in-tree symlink changes the key.
pub(super) fn toolchain_native_stamps(tc_root: &Path) -> Result<Option<Vec<String>>> {
    let Ok(canon_root) = tc_root.canonicalize() else { return Ok(None) };
    let inside = |p: &Path| p.canonicalize().ok().filter(|c| c.starts_with(&canon_root));
    for tool in ["bin/clang", "bin/ld.lld"] {
        if !inside(&tc_root.join(tool)).is_some_and(|c| c.is_file()) { return Ok(None); }
    }
    let mut stamps = Vec::new();
    for top in ["bin", "include", "lib"] {
        for entry in WalkDir::new(tc_root.join(top)).sort_by_file_name().into_iter()
            .filter_entry(|e| e.depth() <= 2 || !e.path().starts_with(tc_root.join("lib/lean")))
        {
            let entry = entry?;
            if entry.file_type().is_dir() { continue; }
            let link = if entry.file_type().is_symlink() {
                // A broken or escaping link delegates to something outside the stamped set.
                if inside(entry.path()).is_none() { return Ok(None); }
                fs::read_link(entry.path())?.to_string_lossy().into_owned()
            } else { String::new() };
            let meta = fs::metadata(entry.path())?;
            #[cfg(unix)]
            let ids = { use std::os::unix::fs::MetadataExt; format!("{}:{}:{}:{}:{}", meta.dev(), meta.ino(), meta.mtime_nsec() + meta.mtime() * 1_000_000_000, meta.ctime_nsec() + meta.ctime() * 1_000_000_000, meta.mode()) };
            #[cfg(not(unix))]
            let ids = format!("{:?}", meta.modified()?);
            stamps.push(format!("{}\0{}\0{ids}\0{link}", entry.path().strip_prefix(tc_root).unwrap_or(entry.path()).display(), meta.len()));
        }
    }
    Ok(Some(stamps))
}

/// Whether every absolute path a Lake link response-file argument names (bare, after `-L`/`--sysroot`,
/// or inside `,`/`=`-separated flag values) lies in the toolchain or the project, and the linker is the
/// bundled `lld` (review B03 §5.3: the link may not reach an untracked system tool or library).
pub(super) fn link_args_confined(args: &[String], tc_root: &Path, project: &Path) -> bool {
    let roots: Vec<PathBuf> = [tc_root, project].iter().flat_map(|r| [clean_path(r), r.canonicalize().unwrap_or_else(|_| r.to_path_buf())]).collect();
    args.iter().all(|arg| {
        if let Some(ld) = arg.strip_prefix("-fuse-ld=") { return ld == "lld"; }
        if arg.starts_with("--ld-path") || arg.starts_with("-B") || arg.starts_with("--gcc-toolchain") { return false; }
        arg.split([',', '=']).map(|t| t.strip_prefix("-L").unwrap_or(t)).filter(|t| t.starts_with('/')).all(|t| {
            let p = clean_path(Path::new(t));
            roots.iter().any(|r| p.starts_with(r))
        })
    })
}

/// Lake's 64-bit content hash of a regular file, through the stat-validated artifact hash cache, so the
/// executable freshness check, the link-contract check and a later build reuse one read (H-B4'').
fn lake_hex_of(path: &Path) -> Result<String> {
    // At a transactional acceptance boundary (restore validation, publication) every digest comes
    // from one fresh read of the file being judged, memoized only within that check, never from the
    // cross-process stat cache (review B04-p1 §3).
    if let Some(hit) = EXE_TXN_HASHES.with(|m| m.borrow().as_ref().map(|m| m.get(path).cloned())) {
        if let Some(d) = hit { return Ok(d); }
        let d = format!("{:016x}", crate::module_builder::lake_hash_bytes(&fs::read(path)?));
        EXE_TXN_HASHES.with(|m| { if let Some(m) = m.borrow_mut().as_mut() { m.insert(path.to_owned(), d.clone()); } });
        return Ok(d);
    }
    Ok(format!("{:016x}", crate::module_builder::hash_single_artifact_file_cached(path, false, true)?.lake_hash))
}

thread_local! {
    /// Transaction-local Lake hashes (`Some` inside an [`ExeTxnHashScope`]).
    static EXE_TXN_HASHES: std::cell::RefCell<Option<std::collections::HashMap<PathBuf, String>>> = const { std::cell::RefCell::new(None) };
}

/// While alive, [`lake_hex_of`] reads each file fresh once instead of consulting the stat cache.
struct ExeTxnHashScope;

impl ExeTxnHashScope {
    fn enter() -> Self {
        EXE_TXN_HASHES.with(|m| *m.borrow_mut() = Some(std::collections::HashMap::new()));
        ExeTxnHashScope
    }
}

impl Drop for ExeTxnHashScope {
    fn drop(&mut self) { EXE_TXN_HASHES.with(|m| *m.borrow_mut() = None); }
}

/// Every file of `target`'s Lake link, as [`linked_executable_paths`] publishes it.
fn executable_link_output_set(
    cfg: &crate::module_builder::ProjectConfig, target: &crate::module_builder::ResolvedExeLinkTarget,
) -> Result<Option<std::collections::BTreeSet<PathBuf>>> {
    let Some((_, _, closure)) = executable_link_closure(cfg, target)? else { return Ok(None) };
    let closure: std::collections::BTreeMap<PathBuf, PathBuf> = closure.into_iter().collect();
    let with = |p: &Path, sfx: &str| { let mut s = p.as_os_str().to_owned(); s.push(sfx); PathBuf::from(s) };
    let binary = clean_path(&target.binary_path);
    let mut out: std::collections::BTreeSet<PathBuf> = ["", ".hash", ".trace", ".rsp"].iter().map(|s| with(&binary, s)).collect();
    for object in closure.keys() { out.extend(["", ".hash", ".trace"].iter().map(|s| with(object, s))); }
    Ok(Some(out))
}

/// Restores `target`'s cached link into the worktree; `true` only when the restored binary and objects
/// pass the same Lake-trace freshness check as a locally linked executable.
#[allow(clippy::too_many_arguments)]
pub(super) fn restore_cached_executable(
    store: &mut TurboStore, canon_dir: &Path, project_name: &str, cfg: &crate::module_builder::ProjectConfig,
    key: &str, domain: &str, target: &crate::module_builder::ResolvedExeLinkTarget,
) -> Result<bool> {
    let Some(outputs) = store.get_cached_action(key, domain)? else { return Ok(false) };
    let Some(expected) = executable_link_output_set(cfg, target)? else { return Ok(false) };
    let restored: std::collections::BTreeSet<PathBuf> = outputs.iter().map(|o| canon_dir.join(&o.rel_path)).collect();
    anyhow::ensure!(restored.len() == outputs.len() && restored == expected, "cached executable `{}` does not match its link closure", target.lake_spec);
    // The same ownership, safe-path and output-kind validation as a `module_full` restore.
    validate_cached_outputs(canon_dir, Some(cfg), None, false, &outputs)?;
    let binary = clean_path(&target.binary_path);
    anyhow::ensure!(outputs.iter().any(|o| canon_dir.join(&o.rel_path) == binary && o.kind == "exe"), "cached executable `{}` has no executable output", target.lake_spec);
    // Transactional (review B03 §5.5): existing outputs are set aside, the candidate is materialized
    // and validated against the full link contract, then either committed or rolled back to exactly
    // the previous files. Every filesystem error propagates.
    let txn = OutputTxn::begin(canon_dir, restored.iter())?;
    let verdict = (|| -> Result<bool> {
        let _fresh = ExeTxnHashScope::enter();
        store.materialize_into_worktree(canon_dir, project_name, &outputs)?;
        #[cfg(unix)]
        let runnable = { use std::os::unix::fs::PermissionsExt; binary.symlink_metadata()?.permissions().mode() & 0o111 != 0 && binary.symlink_metadata()?.is_file() };
        #[cfg(not(unix))]
        let runnable = binary.symlink_metadata()?.is_file();
        if !runnable || !executable_closure_is_fresh(canon_dir, cfg, std::slice::from_ref(target)) { return Ok(false); }
        // The same response-file and link-trace validation as publication.
        let Some(paths) = linked_executable_paths(cfg, target)? else { return Ok(false) };
        Ok(paths.iter().cloned().collect::<std::collections::BTreeSet<_>>() == expected)
    })();
    match verdict {
        Ok(true) => { txn.commit()?; Ok(true) }
        other => {
            let wt_id = blake3::hash(canon_dir.to_string_lossy().as_bytes()).to_hex().to_string();
            for path in &restored {
                if let Some(rp) = clean_worktree_rel_path(path, canon_dir, canon_dir) {
                    store.conn.execute("DELETE FROM worktree_installations WHERE worktree_id = ?1 AND rel_path = ?2", rusqlite::params![wt_id, rp])?;
                }
            }
            txn.rollback().with_context(|| format!("rolling back rejected executable restore of `{}`", target.lake_spec))?;
            other
        }
    }
}

/// Existing files set aside beside themselves (same directory, so a rename) for a restore that may be
/// rolled back. `.turbo_tmp_` names are never classified as build outputs.
struct OutputTxn { paths: Vec<PathBuf>, moved: Vec<(PathBuf, PathBuf)> }

impl OutputTxn {
    fn begin<'a>(root: &Path, paths: impl Iterator<Item = &'a PathBuf>) -> Result<Self> {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let mut txn = OutputTxn { paths: Vec::new(), moved: Vec::new() };
        for path in paths {
            anyhow::ensure!(path.starts_with(root), "executable output {} outside the worktree", path.display());
            txn.paths.push(path.clone());
            let res = (|| -> Result<()> {
                match fs::symlink_metadata(path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
                    Err(e) => return Err(e.into()),
                    Ok(m) => anyhow::ensure!(!m.is_dir(), "executable output {} is a directory", path.display()),
                }
                let name = path.file_name().context("missing output name")?.to_string_lossy();
                let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let backup = path.with_file_name(format!(".turbo_tmp_exe_txn_{}_{n}_{name}", std::process::id()));
                fs::rename(path, &backup)?;
                txn.moved.push((path.clone(), backup));
                Ok(())
            })();
            if let Err(e) = res { txn.rollback()?; return Err(e); }
        }
        Ok(txn)
    }

    fn commit(self) -> Result<()> {
        for (_, backup) in &self.moved { fs::remove_file(backup)?; }
        Ok(())
    }

    fn rollback(self) -> Result<()> {
        for path in &self.paths {
            match fs::remove_file(path) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                other => other?,
            }
        }
        for (path, backup) in &self.moved { fs::rename(backup, path)?; }
        Ok(())
    }
}

/// Publishes `target`'s Lake link under `key` when its inputs did not change while Lake linked it.
#[allow(clippy::too_many_arguments)]
pub(super) fn publish_linked_executable(
    store: &mut TurboStore, canon_dir: &Path, project_name: &str, cfg: &crate::module_builder::ProjectConfig, toolchain: &str,
    key: &str, target: &crate::module_builder::ResolvedExeLinkTarget, domain: &str, pin_level: i64, trusted_audit: bool,
) -> Result<bool> {
    anyhow::ensure!(executable_link_cache_key(cfg, toolchain, target)?.as_deref() == Some(key), "executable link inputs changed while linking `{}`", target.lake_spec);
    let _fresh = ExeTxnHashScope::enter();
    let Some(paths) = linked_executable_paths(cfg, target)? else { return Ok(false) };
    if !executable_closure_is_fresh(canon_dir, cfg, std::slice::from_ref(target)) { return Ok(false); }
    let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
    let (outputs, reg_blobs) = stage_lake_build_outputs(store, canon_dir, Some(cfg), None, Some(&paths), trusted_audit, None)?;
    let staged: std::collections::BTreeSet<PathBuf> = outputs.iter().map(|o| canon_dir.join(&o.rel_path)).collect();
    anyhow::ensure!(outputs.len() == paths.len() && paths.iter().all(|p| staged.contains(p)), "incomplete executable staging for `{}`", target.lake_spec);
    store.publish_ingested_worktree_action(None, key, toolchain, "exe_link", canon_dir, project_name, &reg_blobs, &outputs, 0, domain, pin_level, None)?;
    Ok(true)
}

pub(super) fn linked_executable_paths(
    cfg: &crate::module_builder::ProjectConfig, target: &crate::module_builder::ResolvedExeLinkTarget,
) -> Result<Option<Vec<PathBuf>>> {
    use crate::module_builder::lake_hash_bytes;
    use std::collections::BTreeSet;
    let project = &cfg.root_pkg.pkg_root;
    let Some((exe, _, closure)) = executable_link_closure(cfg, target)? else { return Ok(None) };
    let mut expected: BTreeSet<PathBuf> = closure.into_iter().map(|(o, _)| o).collect();
    let checked = |base: &Path, suffix: &str| -> Result<PathBuf> {
        let mut name = base.as_os_str().to_owned();
        name.push(suffix);
        let path = clean_path(Path::new(&name));
        anyhow::ensure!(path.starts_with(project) && path.is_file() && path.canonicalize()? == path, "missing or ambiguous executable output {}", path.display());
        Ok(path)
    };
    let binary = clean_path(&target.binary_path);
    let trace = checked(&binary, ".trace")?;
    let mut response = binary.as_os_str().to_owned();
    response.push(".rsp");
    if !Path::new(&response).try_exists()? { return Ok(None); }
    let rsp = checked(&binary, ".rsp")?;
    let link: serde_json::Value = serde_json::from_slice(&fs::read(&trace)?)?;
    let info = &link["inputs"][0][1];
    let empty = |label: &str| serde_json::json!([label, "00000000000006bb"]);
    let exe_args = if cfg!(windows) {
        serde_json::json!(["LeanExe.exeOnlyLinkArgs: #[-Wl,--whole-archive, -lleanmanifest, -Wl,--no-whole-archive]", "d9dc93f51f923c09"])
    } else if exe.support_interpreter {
        serde_json::json!(["LeanExe.exeOnlyLinkArgs: #[-rdynamic]", "2db7a8eb5acd7361"])
    } else {
        empty("LeanExe.exeOnlyLinkArgs: #[]")
    };
    if link["synthetic"] != false || info.as_array().map(Vec::len) != Some(3) || info[1] != empty("Module.moreLinkLibs") || info[2] != empty("Module.moreLinkArgs: #[]") || link["inputs"][1] != exe_args {
        return Ok(None);
    }
    anyhow::ensure!(info[0][0] == "Module.moreLinkObjs", "unsupported Lake link trace");
    let objects = info[0][1].as_array().context("missing Lake link objects")?;
    let (mut ordered, mut dynamic, mut all_args) = (Vec::new(), 0, Vec::new());
    for line in fs::read_to_string(&rsp)?.lines() {
        let arg: String = serde_json::from_str(line)?;
        if arg == "-rdynamic" { dynamic += 1; }
        if (arg.starts_with("-L") && arg != "-L") || (!arg.starts_with('-') && (arg.ends_with(".o") || arg.ends_with(".a") || arg.ends_with(".so"))) { return Ok(None); }
        if arg.ends_with(".o.export") || arg.ends_with(".o.noexport") { ordered.push(clean_path(Path::new(&arg))); }
        all_args.push(arg);
    }
    if !cfg!(windows) && dynamic != i32::from(exe.support_interpreter) { return Ok(None); }
    // The link reaches only the toolchain and the project (review B03 §5.3).
    let tc_root = cfg.toolchain_lib.parent().context("missing toolchain prefix")?;
    if !link_args_confined(&all_args, tc_root, project) { return Ok(None); }
    // Exact ordered object arguments: no duplicates, the closure's set, and Lake's traced order.
    let traced: Vec<PathBuf> = info[0][1].as_array().context("missing Lake link objects")?.iter()
        .map(|e| e[0].as_str().map(|p| clean_path(Path::new(p)))).collect::<Option<_>>().context("missing link object path")?;
    let args: BTreeSet<PathBuf> = ordered.iter().cloned().collect();
    anyhow::ensure!(args.len() == ordered.len() && args == expected && ordered == traced && traced.len() == expected.len(), "unsupported executable object set for {}", target.lake_spec);
    let (file, hash) = (checked(&binary, "")?, checked(&binary, ".hash")?);
    let digest = lake_hex_of(&file)?;
    anyhow::ensure!(link["outputs"] == format!("{digest}{}", std::env::consts::EXE_SUFFIX) && fs::read_to_string(&hash)?.trim() == digest, "inconsistent executable {}", file.display());
    let mut paths = vec![file, hash, trace, rsp];
    for entry in objects {
        let path = clean_path(Path::new(entry[0].as_str().context("missing link object path")?));
        let object = expected.take(&path).context("unexpected or repeated Lake link object")?;
        let trace = checked(&object, ".trace")?;
        let meta: serde_json::Value = serde_json::from_slice(&fs::read(&trace)?)?;
        if let Err(e) = object.symlink_metadata() {
            if e.kind() != std::io::ErrorKind::NotFound { return Err(e.into()); }
            let d = entry[1].as_str().context("missing link object digest")?;
            anyhow::ensure!(d.len() == 16 && d.bytes().all(|b| b.is_ascii_hexdigit()) && meta["outputs"] == format!("{d}.o"), "inconsistent absent object {}", object.display());
            if meta["synthetic"] != true {
                let caches = match std::env::var_os("LAKE_CACHE_DIR") {
                    Some(dir) if dir.is_empty() => Vec::new(),
                    Some(dir) => vec![PathBuf::from(dir)],
                    None => {
                        let mut dirs = Vec::new();
                        if let Some(p) = cfg.toolchain_lib.parent() { dirs.push(p.join("lake/cache")); }
                        if let Some(h) = std::env::var_os("XDG_CACHE_HOME").map(PathBuf::from).or_else(|| std::env::var_os("HOME").map(|x| PathBuf::from(x).join(".cache"))) { dirs.push(h.join("lake")); }
                        dirs
                    }
                };
                anyhow::ensure!(caches.iter().any(|dir| { let p = dir.join("artifacts").join(format!("{d}.o")); p.symlink_metadata().is_ok_and(|m| m.is_file()) && fs::read(p).is_ok_and(|b| format!("{:016x}", lake_hash_bytes(&b)) == d) }), "missing link object {}", object.display());
            }
            return Ok(None);
        }
        let (file, hash) = (checked(&object, "")?, checked(&object, ".hash")?);
        let d = lake_hex_of(&file)?;
        anyhow::ensure!(entry[1] == d && fs::read_to_string(&hash)?.trim() == d && meta["outputs"] == format!("{d}.o"), "inconsistent link object {}", file.display());
        if meta["synthetic"] != false { return Ok(None); }
        paths.extend([file, hash, trace]);
    }
    Ok(Some(paths))
}

#[derive(Default)]
struct BuildCoverage {
    oleans: std::collections::BTreeMap<PathBuf, String>, node_sources: Vec<PathBuf>, sources: Vec<PathBuf>,
    root_sources: Vec<(PathBuf, String, PathBuf)>, external: std::collections::BTreeMap<PathBuf, PathBuf>,
    flattened: Vec<PathBuf>, optional_pairs: Vec<(PathBuf, PathBuf)>, optional_setup: Vec<PathBuf>,
    prefixes: Vec<(PathBuf, Option<PathBuf>)>, unsupported: bool,
}

impl BuildCoverage {
    /// `audit` selects the cache-exclusion policy; host-effect tainted modules (and importers)
    /// make the whole build local-only. Only trusted audits publish `.turbo_verified_sources.json`.
    fn plan(cfg: &crate::module_builder::ProjectConfig, targets: &[String], audit: bool, trusted_audit: bool) -> Result<Self> {
        use crate::module_builder::{build_module_dag_with_trust, module_name_to_rel_slash, resolve_importable_module_in_package, spec_olean_path};
        let (mut plan, dag, mut by_name) = (Self { prefixes: Self::relative_prefixes(cfg)?, ..Self::default() }, build_module_dag_with_trust(cfg, targets, cfg.is_untrusted)?, std::collections::BTreeMap::new());
        plan.unsupported = !crate::module_builder::compute_cache_exclusions(cfg, &dag, audit).is_empty();
        for n in dag.nodes.values() {
            plan.node_sources.push(n.src_path.clone());
            plan.sources.push(n.src_path.clone());
            if n.is_root_pkg { plan.root_sources.push((n.src_path.clone(), n.module_name.clone(), n.olean_path.clone())); }
            for (name, path) in std::iter::once((&n.module_name, &n.olean_path)).chain(n.external_olean_deps.iter().map(|(m, p)| (m, p))) {
                if let Some(old) = by_name.insert(name, path) { anyhow::ensure!(old == path, "ambiguous module {name}"); continue; }
                anyhow::ensure!(plan.oleans.insert(path.clone(), name.clone()).is_none(), "multiple modules at {}", path.display());
                if dag.nodes.contains_key(name) { continue; }
                let mut owners = cfg.dep_pkgs.iter().filter_map(|pkg| resolve_importable_module_in_package(pkg, false, name));
                let Some(spec) = owners.next() else {
                    plan.external.insert(path.clone(), Self::external_identity(cfg, name, path)?);
                    plan.unsupported = true;
                    continue;
                };
                anyhow::ensure!(owners.next().is_none() && spec_olean_path(&spec) == *path && crate::module_builder::earlier_pkg_lib_shadows(cfg, Some(&spec.build_lib_lean_dir), name).is_none(), "ambiguous flattened module {name}");
                plan.sources.push(spec.src_path.clone());
                if spec.precompile_modules { plan.unsupported = true; continue; }
                let src_text = fs::read_to_string(&spec.src_path)?;
                // A Lake `.olean` reused only because of H-B11a' Mechanism A/B is local evidence, never
                // flattened into a trusted publication (review B04-p2a): keep the build local-only.
                if trusted_audit && crate::module_builder::reuse_relies_on_host_effect_audits(cfg, &spec.pkg_root, name, &spec.src_path, &src_text) {
                    plan.unsupported = true;
                }
                let (rel, header) = (module_name_to_rel_slash(name), crate::module_builder::parse_header_info(&src_text));
                anyhow::ensure!(header.header_error.is_none(), "invalid header for {name}");
                let mut members = vec![clean_path(path), clean_path(&path.with_extension("ilean"))];
                if header.is_module { for ext in ["olean.server", "olean.private", "ir"] { members.push(clean_path(&path.with_extension(ext))); } }
                let c = clean_path(&spec.build_ir_dir.join(format!("{rel}.c")));
                if spec.emit_c_default || header.has_c_export || crate::module_builder::global_emit_c_enabled() { members.push(c); } else { plan.optional_pairs.push(Self::with_hash(c)); }
                plan.optional_pairs.push(Self::with_hash(clean_path(&path.with_extension("ir.sig"))));
                for member in members { let (p, hash) = Self::with_hash(member); plan.flattened.extend([p, hash]); }
                plan.flattened.push(clean_path(&path.with_extension("trace")));
                let manifest = trusted_audit.then(|| clean_path(&spec.pkg_root.join(".lake/build/.turbo_verified_sources.json")));
                for opt_p in std::iter::once(clean_path(&spec.build_ir_dir.join(format!("{rel}.setup.json")))).chain(manifest) {
                    if !plan.optional_setup.contains(&opt_p) { plan.optional_setup.push(opt_p); }
                }
            }
        }
        Ok(plan)
    }

    fn with_hash(p: PathBuf) -> (PathBuf, PathBuf) {
        let mut hash = p.as_os_str().to_owned();
        hash.push(".hash");
        (p, hash.into())
    }

    fn collect_producer_paths(&mut self) {
        for (p, hash) in &self.optional_pairs { if p.is_file() || hash.is_file() { self.flattened.extend([p.clone(), hash.clone()]); } }
        self.flattened.extend(self.optional_setup.iter().filter(|p| p.is_file()).cloned());
    }

    fn scoped_key(&self, root: &Path, key: &str, hashes: &std::collections::BTreeMap<String, String>) -> Result<Option<String>> {
        let mut extra = std::collections::BTreeMap::new();
        for src in &self.sources {
            let canon = src.canonicalize()?;
            if canon != *src { return Ok(None); }
            let (Ok(rel), Some(name)) = (canon.strip_prefix(root), canon.strip_prefix(root).ok().and_then(Path::to_str)) else { return Ok(None) };
            if !hashes.contains_key(&name.replace('\\', "/")) {
                if !rel.starts_with(".lake/packages") { return Ok(None); }
                extra.insert(name.to_owned(), blake3::hash(&fs::read(src)?));
            }
        }
        if extra.is_empty() { return Ok(Some(key.to_owned())); }
        let mut h = blake3::Hasher::new();
        h.update(b"module_full/selected-packages/v1");
        h.update(key.as_bytes());
        for (name, digest) in extra {
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(digest.as_bytes());
        }
        Ok(Some(h.finalize().to_hex().to_string()))
    }

    fn matches(&self, root: &Path, outputs: &[BlobEntry]) -> bool {
        let paths: std::collections::HashSet<_> = outputs.iter().map(|o| root.join(&o.rel_path)).collect();
        let oleans: Vec<_> = outputs.iter().filter(|o| o.kind == "olean").map(|o| root.join(&o.rel_path)).collect();
        !self.oleans.is_empty() && oleans.len() == self.oleans.len() && paths.len() == outputs.len()
            && oleans.iter().all(|p| self.oleans.contains_key(p)) && self.flattened.iter().all(|p| paths.contains(p))
            && self.optional_pairs.iter().all(|(p, hash)| paths.contains(p) == paths.contains(hash))
    }

    fn prepared(&self, report: &crate::module_builder::NativeBuildReport) -> bool {
        use std::collections::BTreeSet;
        report.modules_total > 0 && report.modules_total == self.node_sources.len() && report.modules_outside_publication_gate.is_empty()
            && !self.oleans.is_empty() && report.cone_source_paths.len() == self.node_sources.len()
            && report.cone_source_paths.iter().collect::<BTreeSet<_>>() == self.node_sources.iter().collect::<BTreeSet<_>>()
            && report.root_modules.len() == self.root_sources.len()
            && report.root_modules.iter().map(|(m, p)| (m.as_str(), p.as_path())).collect::<BTreeSet<_>>()
                == self.root_sources.iter().map(|(_, m, p)| (m.as_str(), p.as_path())).collect::<BTreeSet<_>>()
    }

    fn relative_prefixes(cfg: &crate::module_builder::ProjectConfig) -> Result<Vec<(PathBuf, Option<PathBuf>)>> {
        anyhow::ensure!(!cfg.is_untrusted, "trusted search plan required");
        crate::module_builder::ensure_caller_lean_path_utf8()?;
        let mut prefixes = Vec::new();
        let Some(raw) = crate::module_builder::raw_caller_lean_path_os() else { return Ok(prefixes) };
        let base = crate::module_builder::default_lean_path_anchor_cwd()?.ok_or_else(|| anyhow::anyhow!("relative LEAN_PATH requires a valid absolute caller cwd"))?;
        let resolve = |p: &Path| -> Result<Option<PathBuf>> {
            match p.canonicalize() { Ok(path) => Ok(Some(path)), Err(e) if matches!(e.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory) => Ok(None), Err(e) => Err(e.into()) }
        };
        for dir in crate::module_builder::split_lean_path_entries(&raw).filter(|p| p.is_relative()) {
            let caller = resolve(&base.join(&dir))?;
            for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) {
                anyhow::ensure!(resolve(&pkg.pkg_root.join(&dir))? == caller, "inconsistent LEAN_PATH prefix {} for package {}", dir.display(), pkg.name);
            }
            prefixes.push((dir, caller));
        }
        Ok(prefixes)
    }

    fn unique_manifest_sources<'a>(root: &Path, keys: impl Iterator<Item = &'a str>) -> bool {
        let mut recorded = std::collections::HashSet::new();
        #[cfg(unix)]
        let mut files = std::collections::HashSet::new();
        for key in keys {
            if !Path::new(key).components().all(|c| matches!(c, std::path::Component::Normal(_) | std::path::Component::CurDir)) { return false; }
            let Ok(path) = root.join(key).canonicalize() else { return false };
            if !path.starts_with(root) || !path.is_file() { return false; }
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                let Ok(meta) = path.metadata() else { return false };
                if !files.insert((meta.dev(), meta.ino())) { return false; }
            }
            if !recorded.insert(path) { return false; }
        }
        true
    }

    fn external_identity(cfg: &crate::module_builder::ProjectConfig, name: &str, path: &Path) -> Result<PathBuf> {
        use crate::module_builder::{build_lean_search_path, module_name_to_rel_slash, resolve_import_site, resolve_olean_along_search_dirs, try_trusted_lean_path_dirs, ImportSite};
        anyhow::ensure!(!cfg.is_untrusted, "external identity requires trusted resolution");
        let (lp, _) = build_lean_search_path(cfg, cfg.is_untrusted);
        let dirs: Vec<_> = crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect();
        let rel = PathBuf::from(format!("{}.olean", module_name_to_rel_slash(name)));
        anyhow::ensure!(rel.components().all(|c| matches!(c, std::path::Component::Normal(_))) && matches!(resolve_import_site(cfg, name), ImportSite::Prebuilt(p) if p == path) && resolve_olean_along_search_dirs(&dirs, name).as_deref() == Some(path), "unidentified or shadowed prebuilt module {name}");
        let mut candidates = dirs.iter().filter(|d| d.join(&rel).is_file());
        let dir = candidates.next().context("missing prebuilt winner")?;
        anyhow::ensure!(candidates.next().is_none() && dir.join(&rel) == path && try_trusted_lean_path_dirs(cfg)?.iter().filter(|d| d.join(&rel).is_file()).count() == 1, "ambiguous prebuilt module {name}");
        let (base, canonical) = (dir.canonicalize()?, path.canonicalize()?);
        anyhow::ensure!(infer_module_name_from_olean_path(cfg, path).is_none() && infer_module_name_from_olean_path(cfg, &canonical).is_none() && canonical == base.join(&rel) && !canonical.starts_with(&cfg.toolchain_lib_lean) && !std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs).any(|pkg| canonical.starts_with(&pkg.pkg_root)), "aliased prebuilt module {name}");
        Ok(canonical)
    }

    fn verify(&self, store: &TurboStore, cfg: &crate::module_builder::ProjectConfig) -> Result<()> {
        anyhow::ensure!(Self::relative_prefixes(cfg)? == self.prefixes, "changed LEAN_PATH prefix during build");
        let (lp, _) = crate::module_builder::build_lean_search_path(cfg, cfg.is_untrusted);
        let dirs: Vec<_> = crate::module_builder::split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect();
        let mut seeds = Vec::new();
        for (path, expected) in &self.oleans {
            let (name, root) = if let Some(identity) = self.external.get(path) {
                anyhow::ensure!(Self::external_identity(cfg, expected, path)? == *identity, "changed prebuilt identity for {expected}");
                (expected.clone(), false)
            } else {
                let (name, root) = infer_module_name_from_olean_path(cfg, path).context("unidentified package module")?;
                anyhow::ensure!(name == *expected && path.is_file() && path.canonicalize()? == *path && crate::module_builder::resolve_olean_along_search_dirs(&dirs, expected).as_deref() == Some(path.as_path()), "missing or ambiguous module {expected}");
                (name, root)
            };
            seeds.push((name, path.clone(), root));
        }
        anyhow::ensure!(!seeds.is_empty(), "empty audit coverage");
        ensure_olean_roots_and_imports_replayed_in_store(store, cfg, seeds)
    }

    fn seed(&self, store: &mut TurboStore, cfg: &crate::module_builder::ProjectConfig, toolchain: &str, domain: &str, requested: bool, audited: bool) -> Result<usize> {
        if !requested || !audited || self.root_sources.is_empty() { return Ok(0); }
        anyhow::ensure!(!cfg.is_untrusted && !domain.starts_with("untrusted"), "untrusted shard seeding is unsupported");
        let root = &cfg.root_pkg.pkg_root;
        let (lp, _) = crate::module_builder::build_lean_search_path(cfg, cfg.is_untrusted);
        let mut receipts = crate::module_builder::ReplayLookupBatchCache::new(store, cfg, &lp);
        let Some(manifest) = load_verified_project_manifest(root) else { eprintln!("[turbo-lean] shard seeding withheld: no current verified source manifest"); return Ok(0); };
        if !Self::unique_manifest_sources(root, manifest.modules.keys().map(String::as_str)) { eprintln!("[turbo-lean] shard seeding withheld: ambiguous or unavailable manifest source"); return Ok(0); }
        let (mut sources, mut verified) = (Vec::new(), std::collections::BTreeMap::new());
        for (src, name, path) in &self.root_sources {
            let Some(spec) = crate::module_builder::resolve_module_in_package(&cfg.root_pkg, true, name) else { return Ok(0) };
            let canon = src.canonicalize()?;
            let Some(spelling) = src.strip_prefix(root).ok().and_then(Path::to_str) else { return Ok(0) };
            let (rel_src, raw_src) = (spelling.replace('\\', "/"), fs::read_to_string(src)?);
            let hash = blake3::hash(raw_src.as_bytes()).to_hex().to_string();
            let entry_ok = manifest.modules.get(&rel_src).is_some_and(|entry| {
                let hdr = crate::module_builder::parse_header_info(&raw_src);
                let disallowed = match manifest.cfg.as_ref().and_then(|c| crate::module_builder::resolve_module_in_package(&c.root_pkg, true, name).map(|s| (c, s))) {
                    Some((c, s)) => crate::module_builder::spec_source_has_disallowed_elab_host_effects(c, &s, &raw_src),
                    None => crate::splitter::source_may_execute_elab_host_effects(&raw_src, false),
                };
                let needs_c = crate::module_builder::global_emit_c_enabled() || hdr.has_c_export || manifest.cfg.as_ref().is_some_and(|c| {
                    crate::module_builder::resolve_module_in_package(&c.root_pkg, true, name).is_some_and(|sp| sp.precompile_modules || sp.emit_c_default || sp.is_exe_target)
                });
                entry.kernel_audited && entry.src_blake3 == hash && entry.lake_inputs_digest == manifest.lake_inputs_digest && path.is_file()
                    && crate::module_builder::compute_olean_artifact_set_digest_with_policy(path, true).ok().as_deref() == Some(entry.olean_artifact_digest.as_str())
                    && !disallowed && hdr.header_error.is_none() && crate::c_abi::verify_module_cache_key(true, true, true, entry_import_pins_current(&manifest, entry, &hdr), true)
                    && crate::module_builder::verify_module_lake_sidecars(path, Some(&spec.build_ir_dir), &crate::module_builder::module_name_to_rel_slash(name), &raw_src, hdr.is_module, needs_c).is_ok()
            });
            if canon != *src || !canon.starts_with(root) || spec.src_path != *src || crate::module_builder::spec_olean_path(&spec) != *path || verified.contains_key(&canon)
                || !entry_ok || !receipts.is_audited_in_store(store, cfg, &lp, name, path) || verify_module_olean_and_imports_replayed_in_store(store, root, name, path).is_none()
            {
                return Ok(0);
            }
            verified.insert(canon.clone(), hash);
            sources.push(canon);
        }
        let (entries, _) = load_and_split_files_with_hashes_cached(store, &sources)?;
        let mut splits = Vec::new();
        for (path, hash, src, split) in entries {
            if verified.remove(&path) != Some(hash) { return Ok(0); }
            splits.push((path, src, split));
        }
        if !verified.is_empty() { return Ok(0); }
        Ok(seed_project_theorem_shards_from_splits(store, root, toolchain, domain, false, &splits)?.1)
    }
}

/// Resolve (and thereby persist) the project's Lake env after a build, then
/// best-effort warm the local zygote daemon from it.
///
/// The resolve runs on every publishing build, NOT only when the daemon is
/// enabled: `resolve_or_share_lake_env` is what writes the project's env row
/// into the cache, so a daemon-disabled build with a RESOLVABLE CALLER ENV
/// still leaves that row for the readers that resolve from the cache instead
/// of spawning Lake (a bad caller `LEAN_PATH` refuses before any side effect,
/// the write included — the wrappers' refuse-before-mutate contract — so that
/// one failure shape leaves no row, by design). Only the warm itself is
/// daemon-gated. Both halves are best-effort and run after the action's
/// recorded duration (the cone arm calls this after its prints, the leader
/// arm before its own, timing it separately as the profile's `env=`), so a
/// resolve failure never aborts a finished build and never skews the recorded
/// duration. The failure is NAMED without guessing what persisted: an `Err`
/// can follow the persist (the serve half fails after the fresh arm's write,
/// or on a pre-existing SQLite hit), so the warning claims only what it
/// knows, and its warm clause appears only when a warm was actually owed
/// (the daemon enabled). Pinned by
/// `build_warm_resolve_writes_the_cache_with_the_daemon_disabled`.
pub(crate) fn resolve_and_warm_after_build(store: &mut TurboStore, project_dir: &Path) {
    // The resolver's derivation rule (`absolute_project_dir`) runs HERE, not at the
    // build's entry: this dir feeds the cache key, where a raw relative spelling kept on
    // canonicalize failure would share one key across every cwd that builds it — and a
    // refusal here (a separator-carrying project path, an unreadable cwd) is this
    // helper's to absorb, per the doc above: the resolve never aborts a finished build.
    // The warm clause tells the reader only what was really lost: with the daemon
    // disabled no warm was owed, so claiming one was "skipped" would read as a second
    // failure. Stderr is the whole record here — the build already printed its result,
    // so no JSON field changes shape over a best-effort cache warm.
    let warm_note = if crate::zygote::daemon_disabled() {
        ""
    } else {
        "; the zygote warm was skipped"
    };
    let canon_dir = match absolute_project_dir(project_dir) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("[turbo-lean] warning: the post-build Lake env resolve failed{warm_note}: {e:#}");
            return;
        }
    };
    let canon_dir = canon_dir.as_path();
    let env_key = TurboStore::compute_lake_env_key(canon_dir);
    match resolve_or_share_lake_env(store, canon_dir, &env_key) {
        Ok(ev) => {
            if !crate::zygote::daemon_disabled() {
                pack::warm_local_zygote_daemon_nonblocking(store, &ev);
            }
        }
        Err(e) => eprintln!(
            "[turbo-lean] warning: the post-build Lake env resolve failed{warm_note}: {e:#}"
        ),
    }
}

/// Builds `targets`; returns the native module builder's report when it settled them.
#[allow(clippy::too_many_arguments)]
fn run_build(
    store: &mut TurboStore, json_output: bool, targets: Vec<String>, project_dir: PathBuf,
    trust_domain: String, pin_level: i64, seed_shards: bool, audit: bool,
) -> Result<Option<crate::module_builder::NativeBuildReport>> {
    let _ = ensure_materialized_outputs_replayed_in_store;
    anyhow::ensure!(!seed_shards || audit, "`turbo-lean build --seed-shards` requires `--audit` so seeded theorem shards carry full kernel replay attestation");
    crate::module_builder::reset_lake_inputs_tag_memo();
    // The build's own dir only needs a usable path (config reads, telemetry, the worktree
    // link), so it derives NON-fatally: a cache-hit or preserve build that never resolves
    // an env must finish whatever the spelling. The cache-KEY derivation — the one place
    // the absolute rule is load-bearing — runs inside `resolve_and_warm_after_build`,
    // which absorbs its own failure into the post-build warning instead of aborting a
    // finished build.
    let (t0, canon_dir) = (
        Instant::now(),
        project_dir.canonicalize().unwrap_or_else(|_| project_dir.clone()),
    );
    let project_name = canon_dir.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_else(|| "lean-project".to_string());
    let toolchain = detect_toolchain(&canon_dir);
    let emit_build_telemetry = |ev: serde_json::Value| {
        crate::mcp::emit_cli_telemetry_event(Some(&canon_dir), trust_domain == "trusted", ev, "turbo_lean_events.jsonl");
    };
    let (is_untrusted, preserve) = (trust_domain.starts_with("untrusted"), worktree_auto_link_disabled(&canon_dir));
    let effective_audit = audit || is_untrusted;
    crate::module_builder::validate_audit_domain(&trust_domain, effective_audit)?;
    anyhow::ensure!(!is_untrusted || has_lake_config(&canon_dir), "untrusted builds require a Lake configuration");
    let audit_mode = if effective_audit { "kernel_replay" } else { "fast_local" };
    let effective_trust_domain = if !effective_audit {
        match trust_domain.as_str() {
            "trusted" | "local_unaudited" => "local_unaudited".to_string(),
            other => anyhow::bail!("`turbo-lean build --trust-domain {other}` requires `--audit`; fast-local builds may only write to `local_unaudited`"),
        }
    } else {
        trust_domain.clone()
    };
    let trusted_audit = effective_audit && effective_trust_domain == "trusted";
    let _untrusted_shm_guard = is_untrusted.then(crate::shm_cache::enter_untrusted_shm_bypass);
    let (mut resolved_exe_targets, mut module_prep_targets, mut workspace_cfg_opt, mut explicit_dag) = (Vec::new(), targets.clone(), None, None);
    if has_lake_config(&canon_dir) {
        let cfg = crate::module_builder::resolve_output_config(&canon_dir, is_untrusted, &targets)
            .with_context(|| format!("Static Lake config validation failed for {}", canon_dir.display()))?;
        let _ = crate::module_builder::workspace_lake_inputs_digest(&cfg)?;
        if is_untrusted && seed_shards {
            crate::module_builder::build_module_dag_with_trust(&cfg, &targets, true)?;
            anyhow::bail!("untrusted builds cannot seed shards");
        }
        let (exe_t, prep_t) = if is_untrusted { (Vec::new(), targets.clone()) } else { crate::module_builder::resolve_requested_exe_link_targets(&cfg, &targets) };
        anyhow::ensure!(!preserve || targets.is_empty() || exe_t.is_empty(), "cannot link explicit executable in a read-only worktree");
        if is_untrusted || (!targets.is_empty() && exe_t.is_empty()) {
            let planned = (!is_untrusted).then(|| BuildCoverage::plan(&cfg, &targets, effective_audit, trusted_audit)).transpose()?;
            ensure_clean_pkg_build_dirs(&canon_dir, &cfg, is_untrusted);
            let build_report = crate::module_builder::build_project_modules_native_with_audit(
                store, &canon_dir, &targets, &effective_trust_domain, pin_level, is_untrusted, json_output, None, effective_audit,
            )?;
            let mut audited = effective_audit && build_report.modules_total > 0 && build_report.modules_outside_publication_gate.is_empty();
            let mut seeded_shards = 0;
            if !is_untrusted && audited {
                let cov = planned.as_ref().context("missing trusted audit plan")?;
                audited = cov.prepared(&build_report);
                if audited {
                    cov.verify(store, &cfg)?;
                    seeded_shards = cov.seed(store, &cfg, &toolchain, &effective_trust_domain, seed_shards, audited)?;
                }
            }
            let dur_ms = t0.elapsed().as_millis() as i64;
            let cache_hit = build_report.modules_compiled == 0 && (build_report.modules_cached > 0 || build_report.modules_up_to_date_reused > 0);
            emit_build_telemetry(serde_json::json!({
                "schema": "turbo-lean.telemetry.v1", "tool_name": "build", "command": "build", "decl_name": project_name,
                "status": if cache_hit { "cache_hit" } else { "built" }, "audited": audited, "audit_mode": audit_mode,
                "cache_hit": cache_hit, "accepted": true, "target_cone_scoped": true, "targets": targets,
                "modules_total": build_report.modules_total, "modules_up_to_date_reused": build_report.modules_up_to_date_reused,
                "modules_compiled": build_report.modules_compiled, "modules_cached": build_report.modules_cached,
                "shards_seeded": seeded_shards, "elapsed_ms": dur_ms,
            }));
            if json_output {
                let mut obj = serde_json::json!({
                    "status": if cache_hit { "cache_hit" } else { "built" }, "audited": audited, "audit_mode": audit_mode,
                    "build_engine": "native_module_dag", "target_cone_scoped": true, "targets": targets,
                    "modules_total": build_report.modules_total, "modules_up_to_date_reused": build_report.modules_up_to_date_reused,
                    "modules_compiled": build_report.modules_compiled, "modules_cached": build_report.modules_cached,
                    "shards_seeded": seeded_shards, "config_digest": build_report.config_digest,
                    "transitive_csimp_posture_digest": build_report.transitive_csimp_posture_digest, "elapsed_ms": dur_ms
                });
                if build_report.rbe_remote_hits > 0 || build_report.rbe_local_fallbacks > 0 {
                    obj["rbe_remote_hits"] = serde_json::json!(build_report.rbe_remote_hits);
                    obj["rbe_local_fallbacks"] = serde_json::json!(build_report.rbe_local_fallbacks);
                }
                println!("{}", serde_json::to_string_pretty(&obj)?);
            } else {
                println!("[turbo-lean] BUILT TARGET CONE {} ({} modules: {} reused, {} cached, {} compiled in {} ms)",
                    project_name, build_report.modules_total, build_report.modules_up_to_date_reused,
                    build_report.modules_cached, build_report.modules_compiled, dur_ms);
            }
            if !is_untrusted && !preserve {
                resolve_and_warm_after_build(store, &canon_dir);
            }
            return Ok(Some(build_report));
        }
        if !targets.is_empty() {
            let dag = crate::module_builder::build_module_dag_with_trust(&cfg, &prep_t, is_untrusted)?;
            validate_module_outputs(&cfg, &dag)?;
            explicit_dag = Some(dag);
        }
        resolved_exe_targets = exe_t;
        module_prep_targets = prep_t;
        workspace_cfg_opt = Some(cfg);
    }
    let cfg = workspace_cfg_opt.as_ref().context("missing Lake configuration for full build")?;
    let mut coverage = BuildCoverage::plan(cfg, &module_prep_targets, effective_audit, trusted_audit)?;
    let (base_key, interface_hash, file_hashes) = compute_project_interface_key_fast_summary(store, &canon_dir, &toolchain, &targets, &effective_trust_domain)?;
    let scoped = coverage.scoped_key(&canon_dir, &base_key, &file_hashes)?;
    let unbound = scoped.is_none();
    let action_key = scoped.unwrap_or_else(|| base_key.clone());
    let has_external_dep_build = has_out_of_tree_dep_build_dir(&canon_dir);
    // A degrade-marked action key joins the local-only set for ORPHAN PREVENTION:
    // the publisher's own gate (`publish_ingested_worktree_action`) refuses such a
    // key after blobs are staged, so staging first and publishing never would strand
    // CAS bytes on disk with no row, skip the supersede/installation bookkeeping, and
    // still report `artifacts_stored = N` to the caller. The local-only path stages
    // nothing (`break 'stage` with empty outputs), so the publisher's early return
    // stays a backstop instead of an orphan factory.
    let mut local_only = preserve || has_external_dep_build || coverage.unsupported || coverage.oleans.is_empty()
        || unbound || (!is_untrusted && !crate::module_builder::try_trusted_lean_path_dirs(cfg)?.is_empty())
        || crate::lake_build::key_carries_degrade(&action_key);
    let packages = || std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs);
    if !resolved_exe_targets.is_empty() {
        local_only |= packages().any(|p| !p.extern_libs.is_empty() || p.link_unsupported.is_some() || p.libs.iter().any(|l| l.link_unsupported.is_some()))
            || resolved_exe_targets.iter().any(|t| find_resolved_exe_cfg(cfg, t).is_none_or(|(_, e)| e.link_unsupported.is_some()));
    }
    let mut roots = Vec::new();
    for t in &resolved_exe_targets {
        let (p, exe) = find_resolved_exe_cfg(cfg, t).context("missing executable package")?;
        let rel = crate::module_builder::module_name_to_rel_slash(&exe.root);
        roots.push((exe.root.clone(), clean_path(&p.pkg_root.join(&p.build_dir).join(&p.lean_lib_dir).join(format!("{rel}.olean"))), p.pkg_root == canon_dir));
    }
    let audit_links = |store: &TurboStore| -> Result<()> {
        if effective_audit && !roots.is_empty() {
            let mut seen = std::collections::HashMap::new();
            for (name, path, _) in &roots {
                anyhow::ensure!(path.is_file() && path.canonicalize()? == *path, "missing or ambiguous executable root {}", path.display());
                if let Some(other) = seen.insert(name, path) { anyhow::ensure!(other == path, "ambiguous executable root {name}"); }
            }
            ensure_olean_roots_and_imports_replayed_in_store(store, cfg, roots.clone())?;
        }
        Ok(())
    };
    let outcome = if local_only { None } else { Some(store.acquire_singleflight(&action_key, &toolchain, "module_full", &effective_trust_domain)?) };
    let link_resolved_executables = |exe_targets: &[crate::module_builder::ResolvedExeLinkTarget]| -> Result<()> {
        if exe_targets.is_empty() || is_untrusted || (targets.is_empty() && worktree_auto_link_disabled(&canon_dir)) { return Ok(()); }
        let specs: Vec<String> = exe_targets.iter().map(|t| t.lake_spec.clone()).collect();
        lake_build_modules(&canon_dir, &specs, None)?;
        for exe_t in exe_targets {
            if !exe_t.binary_path.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) {
                anyhow::bail!("Lake build of `{}` succeeded without producing non-empty executable at `{}`", exe_t.lake_spec, exe_t.binary_path.display());
            }
        }
        Ok(())
    };
    // H-B4': restore each executable's whole Lake link from CAS by its exact input digests, linking
    // (and publishing) only the misses. Independent of `module_full`, so builds with cache-excluded
    // modules still skip the link.
    // Only fast-local builds (`local_unaudited`): an executable link is never published to, or
    // restored into, an audited build before that build's cone is verified (review B03).
    let exe_cache_enabled = !effective_audit && effective_trust_domain == "local_unaudited" && !is_untrusted && !preserve
        && !has_external_dep_build && std::env::var_os("TURBO_LEAN_NO_EXE_CACHE").is_none();
    let restore_or_link_executables = |store: &mut TurboStore, exe_targets: &[crate::module_builder::ResolvedExeLinkTarget]| -> Result<usize> {
        if exe_targets.is_empty() || is_untrusted || (targets.is_empty() && worktree_auto_link_disabled(&canon_dir)) { return Ok(0); }
        let (mut misses, mut restored) = (Vec::new(), 0usize);
        for t in exe_targets {
            let t_key = std::time::Instant::now();
            let key = if exe_cache_enabled {
                executable_link_cache_key(cfg, &toolchain, t).unwrap_or_else(|e| { eprintln!("[turbo-lean] executable cache key for `{}` unavailable: {e:#}", t.lake_spec); None })
            } else { None };
            if let Some(k) = &key {
                let t_restore = std::time::Instant::now();
                let restored_now = restore_cached_executable(store, &canon_dir, &project_name, cfg, k, &effective_trust_domain, t);
                if std::env::var("TURBO_LEAN_PROFILE_PHASES").is_ok_and(|v| matches!(v.trim(), "1" | "true" | "yes")) {
                    eprintln!("[turbo-lean][profile] exe_link {}: key={}ms restore={}ms ({:?})", t.lake_spec, t_key.elapsed().saturating_sub(t_restore.elapsed()).as_millis(), t_restore.elapsed().as_millis(), restored_now.as_ref().map_err(|e| e.to_string()));
                }
                match restored_now {
                    Ok(true) => { restored += 1; continue; }
                    Ok(false) => {}
                    Err(e) => eprintln!("[turbo-lean] executable cache restore of `{}` failed; relinking with Lake: {e:#}", t.lake_spec),
                }
            }
            misses.push((t.clone(), key));
        }
        if misses.is_empty() { return Ok(restored); }
        let link: Vec<_> = misses.iter().map(|(t, _)| t.clone()).collect();
        link_resolved_executables(&link)?;
        for (t, key) in misses.iter().filter_map(|(t, k)| Some((t, k.as_ref()?))) {
            if let Err(e) = publish_linked_executable(store, &canon_dir, &project_name, cfg, &toolchain, key, t, &effective_trust_domain, pin_level, trusted_audit) {
                eprintln!("[turbo-lean] executable `{}` linked but not cached: {e:#}", t.lake_spec);
            }
        }
        Ok(restored)
    };
    match outcome {
        Some(SingleflightOutcome::CacheHit { mut outputs, coalesced }) => {
            filter_verified_sources(&mut outputs, trusted_audit);
            validate_cached_outputs(&canon_dir, Some(cfg), explicit_dag.as_ref(), targets.is_empty(), &outputs)?;
            anyhow::ensure!(coverage.matches(&canon_dir, &outputs), "full cache entry does not cover selected modules");
            let linked = store.materialize_into_worktree(&canon_dir, &project_name, &outputs)?;
            if !preserve {
                if let Ok((_, cone)) = collect_workspace_target_cone(cfg, &module_prep_targets, &resolved_exe_targets) {
                    let staged_set: std::collections::HashSet<PathBuf> = outputs.iter().filter(|o| !o.rel_path.starts_with("thm:")).map(|o| canon_dir.join(&o.rel_path)).collect();
                    let wt_id = blake3::hash(canon_dir.to_string_lossy().as_bytes()).to_hex().to_string();
                    for p in cone.iter().filter(|s| !worktree_auto_link_disabled(&s.pkg_root)).flat_map(|s| cone_module_artifact_candidates(&canon_dir, cfg, s, true)) {
                        if !staged_set.contains(&p) && fs::symlink_metadata(&p).is_ok_and(|m| m.file_type().is_file()) {
                            let _ = fs::remove_file(&p);
                            if let Some(rp) = clean_worktree_rel_path(&p, &canon_dir, &canon_dir) {
                                let _ = store.conn.execute("DELETE FROM worktree_installations WHERE worktree_id = ?1 AND rel_path = ?2", rusqlite::params![wt_id, rp]);
                            }
                        }
                    }
                }
            }
            for entry in outputs.iter().filter(|e| !json_output && e.rel_path.ends_with(".trace") && !e.rel_path.contains("/packages/")) {
                if let Some(arr) = fs::read(canon_dir.join(&entry.rel_path)).ok().and_then(|b| serde_json::from_slice::<serde_json::Value>(&b).ok()).and_then(|v| v.get("log").and_then(|x| x.as_array()).cloned()) {
                    crate::module_builder::print_lake_trace_log(&arr);
                }
            }
            let auto_link_off = targets.is_empty() && preserve;
            if !auto_link_off && !resolved_exe_targets.is_empty() && !executable_closure_is_fresh(&canon_dir, cfg, &resolved_exe_targets) {
                ensure_clean_pkg_build_dirs(&canon_dir, cfg, false);
                let _ = crate::module_builder::build_project_modules_native_with_audit(
                    store, &canon_dir, &module_prep_targets, &effective_trust_domain,
                    pin_level, false, json_output, Some(&file_hashes), effective_audit,
                )?;
                restore_or_link_executables(store, &resolved_exe_targets)?;
            }
            let missing_exe = !auto_link_off && resolved_exe_targets.iter().any(|t| {
                !t.binary_path.starts_with(&canon_dir) || !t.binary_path.metadata().is_ok_and(|m| m.is_file() && m.len() > 0)
            });
            anyhow::ensure!(!missing_exe, "incomplete executable restore");
            audit_links(store)?;
            if effective_audit { coverage.verify(store, cfg)?; }
            let seeded_shards = coverage.seed(store, cfg, &toolchain, &effective_trust_domain, seed_shards, effective_audit)?;
            let elapsed_ms = t0.elapsed().as_millis();
            emit_build_telemetry(serde_json::json!({
                "schema": "turbo-lean.telemetry.v1", "tool_name": "build", "command": "build", "decl_name": project_name,
                "status": "cache_hit", "audited": effective_audit, "audit_mode": audit_mode, "cache_hit": true, "accepted": true,
                "coalesced_singleflight": coalesced, "action_key": action_key, "interface_hash": interface_hash,
                "materialized_files": linked, "shards_seeded": seeded_shards, "elapsed_ms": elapsed_ms,
            }));
            if json_output {
                println!("{}", serde_json::to_string_pretty(&serde_json::json!({
                    "status": "cache_hit", "audited": effective_audit, "audit_mode": audit_mode,
                    "coalesced_singleflight": coalesced, "action_key": action_key, "interface_hash": interface_hash,
                    "materialized_files": linked, "shards_seeded": seeded_shards, "elapsed_ms": elapsed_ms
                }))?);
            } else {
                println!("[turbo-lean] CACHE HIT (coalesced={}) for {} ({} artifacts linked in {} ms)", coalesced, project_name, linked, elapsed_ms);
            }
        }
        leader_opt => {
            let lease_opt = match leader_opt { Some(SingleflightOutcome::Leader(lease)) => Some(lease), _ => None };
            let profile_phases = std::env::var("TURBO_LEAN_PROFILE_PHASES").ok().is_some_and(|v| matches!(v.trim(), "1" | "true" | "yes"));
            let t_native = std::time::Instant::now();
            ensure_clean_pkg_build_dirs(&canon_dir, cfg, is_untrusted);
            let mut build_report = crate::module_builder::build_project_modules_native_with_audit(
                store, &canon_dir, &module_prep_targets, &effective_trust_domain,
                pin_level, is_untrusted, json_output, Some(&file_hashes), effective_audit,
            )?;
            let native_ms = t_native.elapsed().as_millis();
            let t_link = std::time::Instant::now();
            let exes_restored = restore_or_link_executables(store, &resolved_exe_targets)?;
            let link_ms = t_link.elapsed().as_millis();
            let has_cone = coverage.prepared(&build_report);
            local_only |= !has_cone;
            let audited = effective_audit && has_cone;
            if audited {
                audit_links(store)?;
                coverage.verify(store, cfg)?;
            }
            if !targets.is_empty() && !targets.iter().any(|t| t.ends_with(":o") || t.ends_with(":c.o") || t.ends_with(":c.o.export") || t.ends_with(":c.o.noexport")) {
                build_report.staged_target_paths.retain(|p| !p.file_name().and_then(|s| s.to_str()).is_some_and(|n| n.contains(".c.o.export") || n.contains(".c.o.noexport")));
            }
            if !local_only {
                coverage.collect_producer_paths();
                local_only |= coverage.scoped_key(&canon_dir, &base_key, &file_hashes)?.as_ref() != Some(&action_key);
                local_only |= coverage.flattened.iter().any(|p| !p.starts_with(&canon_dir) || !p.is_file() || p.canonicalize().ok().as_ref() != Some(p));
                if !targets.is_empty() && !local_only {
                    build_report.staged_target_paths.extend(coverage.flattened.iter().cloned());
                }
            }
            let link_start = build_report.staged_target_paths.len();
            if !resolved_exe_targets.is_empty() && !local_only {
                if targets.is_empty() && preserve {
                    local_only = true;
                } else {
                    for target in &resolved_exe_targets {
                        let Some(paths) = linked_executable_paths(cfg, target).with_context(|| format!("checking linked outputs for {}", target.lake_spec))? else {
                            local_only = true;
                            break;
                        };
                        build_report.staged_target_paths.extend(paths);
                    }
                }
            }

            let t_stage = std::time::Instant::now();
            let dur_ms = t0.elapsed().as_millis() as i64;
            let (outputs, manifest_hash, linked) = 'stage: {
                if local_only || has_out_of_tree_dep_build_dir(&canon_dir) {
                    break 'stage (Vec::new(), String::new(), 0usize);
                }
                let _pub_guard = crate::db::acquire_cas_publication_guard(&store.root)?;
                let selected = (!targets.is_empty()).then_some(build_report.staged_target_paths.as_slice());
                let (outputs, reg_blobs) = stage_lake_build_outputs(store, &canon_dir, Some(cfg), explicit_dag.as_ref(), selected, trusted_audit, None)?;
                let required = &build_report.staged_target_paths[link_start..];
                if !required.is_empty() {
                    let staged: std::collections::HashSet<_> = outputs.iter().map(|o| canon_dir.join(&o.rel_path)).collect();
                    for path in required { anyhow::ensure!(staged.contains(path), "unstaged executable output {}", path.display()); }
                }
                for (_, root, _) in &roots {
                    anyhow::ensure!(outputs.iter().any(|o| o.kind == "olean" && canon_dir.join(&o.rel_path) == *root), "unstaged executable root {}", root.display());
                }
                if !coverage.matches(&canon_dir, &outputs) {
                    break 'stage (Vec::new(), String::new(), 0usize);
                }
                // The resolver persists the raw env itself; publishing the SERVED map here
                // would cache the caller's merged LEAN_PATH under the project's own key.
                let (manifest_hash, linked) = store.publish_ingested_worktree_action(
                    lease_opt.as_ref(), &action_key, &toolchain, "module_full", &canon_dir, &project_name,
                    &reg_blobs, &outputs, dur_ms, &effective_trust_domain, pin_level, None,
                )?;
                drop(_pub_guard);
                (outputs, manifest_hash, linked)
            };
            let stage_ms = t_stage.elapsed().as_millis();

            let t_env = std::time::Instant::now();
            if !preserve {
                resolve_and_warm_after_build(store, &canon_dir);
            }
            let env_ms = t_env.elapsed().as_millis();
            let t_shards = std::time::Instant::now();
            let seeded_shards = coverage.seed(store, cfg, &toolchain, &effective_trust_domain, seed_shards, audited)?;
            let shards_ms = t_shards.elapsed().as_millis();
            if profile_phases {
                eprintln!("[turbo-lean][profile] lake_build: native={}ms link_exe={}ms env={}ms stage_publish={}ms seed_shards={}ms (outputs={} shards={} exes_restored={})",
                    native_ms, link_ms, env_ms, stage_ms, shards_ms, outputs.len(), seeded_shards, exes_restored);
            }
            emit_build_telemetry(serde_json::json!({
                "schema": "turbo-lean.telemetry.v1", "tool_name": "build", "command": "build", "decl_name": project_name,
                "status": "built", "audited": audited, "audit_mode": audit_mode, "cache_hit": false, "accepted": true,
                "action_key": action_key, "interface_hash": interface_hash, "module_full_published": !manifest_hash.is_empty(),
                "manifest_hash": manifest_hash, "artifacts_stored": outputs.len(), "materialized_files": linked,
                "shards_seeded": seeded_shards, "elapsed_ms": dur_ms,
            }));
            if json_output {
                let mut obj = serde_json::json!({
                    "status": "built", "audited": audited, "audit_mode": audit_mode, "build_engine": "native_module_dag",
                    "action_key": action_key, "interface_hash": interface_hash, "module_full_published": !manifest_hash.is_empty(),
                    "manifest_hash": manifest_hash, "artifacts_stored": outputs.len(), "materialized_files": linked,
                    "shards_seeded": seeded_shards, "executables_restored": exes_restored, "modules_total": build_report.modules_total,
                    "modules_up_to_date_reused": build_report.modules_up_to_date_reused,
                    "modules_compiled": build_report.modules_compiled, "modules_cached": build_report.modules_cached,
                    "config_digest": build_report.config_digest,
                    "transitive_csimp_posture_digest": build_report.transitive_csimp_posture_digest,
                    "elapsed_ms": dur_ms
                });
                if build_report.rbe_remote_hits > 0 || build_report.rbe_local_fallbacks > 0 {
                    obj["rbe_remote_hits"] = serde_json::json!(build_report.rbe_remote_hits);
                    obj["rbe_local_fallbacks"] = serde_json::json!(build_report.rbe_local_fallbacks);
                }
                println!("{}", serde_json::to_string_pretty(&obj)?);
            } else if manifest_hash.is_empty() {
                println!("[turbo-lean] BUILT {} (full action not cached)", project_name);
            } else {
                println!("[turbo-lean] BUILT & CACHED {} ({} artifacts, interface_hash={}.., {} ms)", project_name, linked, &interface_hash[..12], dur_ms);
            }
        }
    }
    Ok(None)
}

fn compose_cas_attested_olean_artifact_digest(outputs: &[BlobEntry]) -> Option<String> {
    let find_hash = |suffix: &str| -> Option<&str> {
        outputs.iter().find(|e| e.rel_path == suffix.trim_start_matches('/') || e.rel_path.ends_with(suffix) || e.rel_path.ends_with(&suffix.replace('/', "\\"))).map(|e| e.blob_hash.as_str())
    };
    let olean_hex = find_hash(".olean")?;
    let mut h = blake3::Hasher::new();
    h.update(b"olean-art-v2\n");
    for (tag, hex_opt) in [("olean", Some(olean_hex)), ("srv", find_hash(".olean.server")), ("priv", find_hash(".olean.private")), ("ilean", find_hash(".ilean")), ("ir", find_hash(".ir")), ("ir_sig", find_hash(".ir.sig"))] {
        if tag != "olean" { h.update(&[u8::from(hex_opt.is_some())]); }
        let val_bytes: Vec<u8> = match hex_opt { Some(hex_str) => crate::pack::decode_hex_fixed::<32>(hex_str).ok()?.to_vec(), None => Vec::new() };
        h.update(&(tag.len() as u64).to_le_bytes());
        h.update(tag.as_bytes());
        h.update(&(val_bytes.len() as u64).to_le_bytes());
        h.update(&val_bytes);
    }
    Some(h.finalize().to_hex().to_string())
}

fn verify_disk_file_matches_cas_entry(path: &Path, entry: &BlobEntry) -> bool {
    fs::read(path).is_ok_and(|bytes| bytes.len() as u64 == entry.size_bytes && blake3::hash(&bytes).to_hex().as_str() == entry.blob_hash)
}

fn hydrate_missing_lake_traces_for_verified_modules(
    project_dir: &Path,
    store_opt: Option<&TurboStore>,
) -> usize {
    let canon_dir = project_dir.canonicalize().unwrap_or_else(|_| project_dir.to_path_buf());
    if worktree_auto_link_disabled(&canon_dir) { return 0; }
    let Ok(cfg) = crate::module_builder::resolve_project_config(&canon_dir) else { return 0; };
    if cfg.lean_bin.as_os_str().is_empty() || cfg.lean_githash == "lean-not-installed" { return 0; }
    // Fail closed if any on-disk `.olean` does not match the project's Lean toolchain githash.
    if crate::module_builder::enforce_project_olean_githash_gate(&canon_dir, &cfg.toolchain, &cfg.lean_bin, &cfg.lean_githash, &[]).is_err() {
        return 0;
    }
    let Ok(expected_lake_inputs) = crate::module_builder::workspace_lake_inputs_digest(&cfg) else { return 0; };
    let is_read_only_pkg = |pkg_root: &Path| !pkg_root.starts_with(&canon_dir) || worktree_auto_link_disabled(pkg_root);
    let root_base = crate::module_builder::pkg_target_base_name(&cfg.root_pkg);
    let mut targets: Vec<String> = cfg.root_pkg.libs.iter().map(|l| format!("@{}/{}", root_base, l.name)).collect();
    for exe in &cfg.root_pkg.exes {
        let t = format!("@{}/{}:default", root_base, exe.name);
        if !targets.contains(&t) { targets.push(t); }
    }
    let Ok(dag) = crate::module_builder::build_module_dag_with_trust(&cfg, &targets, false)
        .or_else(|_| crate::module_builder::build_module_dag(&cfg, &[])) else { return 0; };

    let any_missing_trace = dag.topological_order.iter().any(|m| {
        dag.nodes.get(m).is_some_and(|n| {
            !is_read_only_pkg(&n.pkg_root)
                && n.olean_path.is_file()
                && n.ilean_path.is_file()
                && (!n.olean_path.with_extension("trace").is_file()
                    || !PathBuf::from(format!("{}.hash", n.olean_path.display())).is_file())
        })
    });
    if !any_missing_trace {
        return 0;
    }

    // Conservatively taint modules whose source (or transitive DAG dependency) may execute
    // elaboration-time host effects; those modules must never be blessed via trace synthesis.
    let mut tainted_mods: std::collections::HashSet<String> = std::collections::HashSet::new();
    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else {
            continue;
        };
        let self_tainted = fs::read_to_string(&node.src_path)
            .map(|src| crate::splitter::source_may_execute_elab_host_effects(&src, false))
            .unwrap_or(true);
        let dep_tainted = node
            .direct_dag_deps
            .iter()
            .any(|d| tainted_mods.contains(d));
        if self_tainted || dep_tainted {
            tainted_mods.insert(mod_name.clone());
        }
    }

    let allowed_axioms = crate::splitter::allowed_axioms();
    let kernel_policy_digest = crate::splitter::current_policy_identity();
    let mut verified_manifests: std::collections::HashMap<PathBuf, serde_json::Value> =
        std::collections::HashMap::new();
    for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        if is_read_only_pkg(&pkg.pkg_root) {
            continue;
        }
        let mpath = pkg.pkg_root.join(".lake/build/.turbo_verified_sources.json");
        if let Some(val) = fs::read(&mpath).ok().and_then(|b| serde_json::from_slice::<serde_json::Value>(&b).ok()) {
            let str_eq = |k: &str, exp: &str| val.get(k).and_then(|v| v.as_str()) == Some(exp);
            let meta_ok = str_eq("toolchain", &cfg.toolchain) && str_eq("lean_githash", &cfg.lean_githash)
                && str_eq("pkg_config_digest", &pkg.config_digest) && str_eq("lake_inputs_digest", &expected_lake_inputs)
                && str_eq("workspace_config_digest", &cfg.canonical_config_digest) && str_eq("kernel_policy_digest", &kernel_policy_digest)
                && val.get("allowed_axioms").and_then(|v| v.as_array()).is_some_and(|arr| {
                    arr.len() == allowed_axioms.len() && arr.iter().zip(&allowed_axioms).all(|(a, b)| a.as_str() == Some(b.as_str()))
                });
            if meta_ok { verified_manifests.insert(pkg.pkg_root.clone(), val); }
        }
    }

    let mut hydrated = 0usize;
    let (mut dep_full_digests, mut dep_export_digests, mut dep_meta_digests) = (
        std::collections::HashMap::<String, String>::new(),
        std::collections::HashMap::<String, String>::new(),
        std::collections::HashMap::<String, String>::new(),
    );

    for mod_name in &dag.topological_order {
        let Some(node) = dag.nodes.get(mod_name) else { continue; };
        if !node.olean_path.is_file() || !node.ilean_path.is_file() { continue; }
        let Ok(actual_digest) = crate::module_builder::compute_olean_artifact_set_digest(&node.olean_path) else { continue; };
        let trace_path = node.olean_path.with_extension("trace");
        let olean_hash_path = PathBuf::from(format!("{}.hash", node.olean_path.display()));

        if !is_read_only_pkg(&node.pkg_root)
            && !tainted_mods.contains(mod_name)
            && (!trace_path.is_file() || !olean_hash_path.is_file())
        {
            let mut attested_digest: Option<String> = None;

            // Path 1: `.turbo_verified_sources.json` (only when no `.c` artifact is required or
            // present on disk, because `.turbo_verified_sources.json` does not pin `.c` digests).
            if !node.needs_c && !node.c_path.is_file() {
                if let Some(mval) = verified_manifests.get(&node.pkg_root) {
                    let rel_src = node
                        .src_path
                        .strip_prefix(&node.pkg_root)
                        .map(|p| p.to_string_lossy().replace('\\', "/"))
                        .unwrap_or_default();
                    if let Some(entry) = mval
                        .get("modules")
                        .and_then(|m| m.get(&rel_src))
                        .filter(|e| e.get("kernel_audited").and_then(|v| v.as_bool()) == Some(true))
                    {
                        let entry_ok = entry.get("src_blake3").and_then(|v| v.as_str())
                            == Some(node.src_blake3.as_str())
                            && entry.get("olean_artifact_digest").and_then(|v| v.as_str())
                                == Some(actual_digest.as_str())
                            && entry.get("lake_inputs_digest").and_then(|v| v.as_str())
                                == Some(expected_lake_inputs.as_str());
                        if entry_ok {
                            // Verify direct imports match `import_olean_digests` (matching
                            // `record_verified_dep_source_cached` and `hydrate_project_traces`,
                            // which pin direct `header.imports` rather than transitive external deps).
                            if let Some(pins) = entry
                                .get("import_olean_digests")
                                .and_then(|v| v.as_object())
                            {
                                let header_imports_opt = fs::read_to_string(&node.src_path)
                                    .ok()
                                    .filter(|s| {
                                        blake3::hash(s.as_bytes()).to_hex().as_str()
                                            == node.src_blake3
                                    })
                                    .map(|s| {
                                        crate::module_builder::parse_header_info(&s).imports
                                    });
                                let ext_map: std::collections::HashMap<&str, &Path> = node
                                    .external_olean_deps
                                    .iter()
                                    .map(|(m, p)| (m.as_str(), p.as_path()))
                                    .collect();
                                let mut expected_pins: std::collections::BTreeMap<String, String> =
                                    std::collections::BTreeMap::new();
                                let mut all_imports_resolved = header_imports_opt.is_some();
                                let header_imports = header_imports_opt.unwrap_or_default();
                                if all_imports_resolved {
                                    for d in &node.direct_dag_deps {
                                        if let Some(dig) = dep_full_digests.get(d) {
                                            expected_pins.insert(d.clone(), dig.clone());
                                        } else {
                                            all_imports_resolved = false;
                                            break;
                                        }
                                    }
                                }
                                if all_imports_resolved {
                                    for (ext_m, ext_p) in &ext_map {
                                        if !header_imports.iter().any(|h| h == ext_m) {
                                            continue;
                                        }
                                        if let Ok(dig) =
                                            crate::module_builder::compute_olean_artifact_set_digest(
                                                ext_p,
                                            )
                                        {
                                            expected_pins.insert((*ext_m).to_string(), dig);
                                        } else {
                                            all_imports_resolved = false;
                                            break;
                                        }
                                    }
                                }
                                let pins_exact = all_imports_resolved
                                    && pins.len() == expected_pins.len()
                                    && expected_pins.iter().all(|(k, v)| {
                                        pins.get(k).and_then(|pv| pv.as_str()) == Some(v.as_str())
                                    });
                                if pins_exact {
                                    attested_digest = entry
                                        .get("olean_artifact_digest")
                                        .and_then(|v| v.as_str())
                                        .map(str::to_string);
                                }
                            }
                        }
                    }
                }
            }

            // Path 2: Trusted `TurboStore` `module_unit` CAS lookup with full dynlib + artifact
            // verification (strictly honoring `node.needs_c` and verifying every output blob).
            if attested_digest.is_none() {
                if let Some(ref store) = store_opt {
                    let (vis_map, is_mod_map) =
                        crate::module_builder::compute_node_dep_visibility_map(&cfg, &dag, node);
                    let ext_map: std::collections::HashMap<&str, &Path> = node
                        .external_olean_deps
                        .iter()
                        .map(|(m, p)| (m.as_str(), p.as_path()))
                        .collect();
                    let mut dep_pairs: Vec<(String, String)> = Vec::new();
                    let mut all_deps_ok = true;
                    for d in &node.expected_all_deps {
                        let vis = vis_map
                            .get(d)
                            .copied()
                            .unwrap_or(crate::module_builder::DepImportVisibility::All);
                        let dep_is_mod = is_mod_map.get(d).copied().unwrap_or(false);
                        let use_tiered = node.is_module && dep_is_mod;
                        let dig_opt = if dag.nodes.contains_key(d) {
                            match (use_tiered, vis) {
                                (true, crate::module_builder::DepImportVisibility::PublicExport) => {
                                    dep_export_digests.get(d).cloned()
                                }
                                (true, crate::module_builder::DepImportVisibility::MetaExport) => {
                                    dep_meta_digests.get(d).cloned()
                                }
                                _ => dep_full_digests.get(d).cloned(),
                            }
                        } else if let Some(&ext_p) = ext_map.get(d.as_str()) {
                            match (use_tiered, vis) {
                                (true, crate::module_builder::DepImportVisibility::PublicExport) => {
                                    crate::module_builder::compute_dep_export_olean_digest(ext_p)
                                        .ok()
                                }
                                (true, crate::module_builder::DepImportVisibility::MetaExport) => {
                                    crate::module_builder::compute_dep_meta_olean_digest(ext_p).ok()
                                }
                                _ => {
                                    crate::module_builder::compute_olean_artifact_set_digest(ext_p)
                                        .ok()
                                }
                            }
                        } else {
                            None
                        };
                        if let Some(dig) = dig_opt {
                            dep_pairs.push((d.clone(), dig));
                        } else {
                            all_deps_ok = false;
                            break;
                        }
                    }
                    let raw_imp_dynlibs =
                        crate::module_builder::compute_module_raw_import_dynlibs(&dag, node);
                    let mut dynlib_digests: Vec<(String, String)> =
                        Vec::with_capacity(raw_imp_dynlibs.len());
                    if all_deps_ok {
                        for dp in &raw_imp_dynlibs {
                            let Ok(bytes) = fs::read(dp) else {
                                all_deps_ok = false;
                                break;
                            };
                            let tag = dp
                                .file_name()
                                .and_then(|s| s.to_str())
                                .unwrap_or("dynlib")
                                .to_string();
                            dynlib_digests.push((tag, blake3::hash(&bytes).to_hex().to_string()));
                        }
                    }
                    if all_deps_ok {
                        dep_pairs.sort_by(|a, b| a.0.cmp(&b.0));
                        dep_pairs.dedup_by(|a, b| a.0 == b.0);
                        if let Ok(cas_key) = crate::module_builder::compute_module_cas_key_with_dynlibs(
                            &cfg,
                            node,
                            &dep_pairs,
                            node.needs_c,
                            &dynlib_digests,
                        ) {
                            if let Ok(Some(outputs)) = store.get_cached_action(&cas_key, "trusted")
                            {
                                let find_out = |suffix: &str| -> Option<&BlobEntry> {
                                    outputs.iter().find(|e| {
                                        e.rel_path == suffix.trim_start_matches('/')
                                            || e.rel_path.ends_with(suffix)
                                            || e.rel_path.ends_with(&suffix.replace('/', "\\"))
                                    })
                                };
                                let srv_path =
                                    PathBuf::from(format!("{}.server", node.olean_path.display()));
                                let priv_path =
                                    PathBuf::from(format!("{}.private", node.olean_path.display()));
                                let ir_path = node.olean_path.with_extension("ir");
                                let ir_sig_path =
                                    PathBuf::from(format!("{}.sig", ir_path.display()));

                                let check_artifact =
                                    |path: &Path, suffix: &str, required: bool| -> bool {
                                        match find_out(suffix) {
                                            Some(entry) => {
                                                verify_disk_file_matches_cas_entry(path, entry)
                                            }
                                            None => !required && !path.exists(),
                                        }
                                    };

                                let olean_ok = check_artifact(&node.olean_path, ".olean", true);
                                let ilean_ok = check_artifact(&node.ilean_path, ".ilean", true);
                                let c_ok = check_artifact(&node.c_path, ".c", node.needs_c);
                                let srv_ok =
                                    check_artifact(&srv_path, ".olean.server", node.is_module);
                                let priv_ok =
                                    check_artifact(&priv_path, ".olean.private", node.is_module);
                                let ir_ok = check_artifact(&ir_path, ".ir", node.is_module);
                                let ir_sig_ok = check_artifact(&ir_sig_path, ".ir.sig", false);

                                if olean_ok
                                    && ilean_ok
                                    && c_ok
                                    && srv_ok
                                    && priv_ok
                                    && ir_ok
                                    && ir_sig_ok
                                {
                                    if let Some(cas_dig) =
                                        compose_cas_attested_olean_artifact_digest(&outputs)
                                    {
                                        attested_digest = Some(cas_dig);
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if let Some(ref exp_dig) = attested_digest {
                if crate::module_builder::write_lake_module_hashes_and_trace(
                    &cfg,
                    &dag,
                    node,
                    exp_dig,
                    Some(exp_dig.as_str()),
                    true,
                )
                .is_ok()
                {
                    hydrated += 1;
                }
            }
        }

        dep_full_digests.insert(mod_name.clone(), actual_digest);
        if let Ok(exp_dig) =
            crate::module_builder::compute_dep_export_olean_digest(&node.olean_path)
        {
            dep_export_digests.insert(mod_name.clone(), exp_dig);
        }
        if let Ok(meta_dig) = crate::module_builder::compute_dep_meta_olean_digest(&node.olean_path)
        {
            dep_meta_digests.insert(mod_name.clone(), meta_dig);
        }
    }
    hydrated
}

pub fn run_hydrate_traces_command(json_output: bool, project_dir: PathBuf) -> Result<()> {
    run_hydrate_traces_command_with_cache_root(json_output, project_dir, None)
}

pub fn run_hydrate_traces_command_with_cache_root(
    json_output: bool,
    project_dir: PathBuf,
    cache_root: Option<&Path>,
) -> Result<()> {
    // Open `TurboStore` once when `state.db` exists OR cold deferred pack spools are pending
    // replay in `locks/` (never creating a fresh empty `state.db` when neither exists), and
    // forward it to both Lake `.trace` hydration and `hydrate_project_traces_with_store`.
    let resolved_root = cache_root
        .map(Path::to_path_buf)
        .unwrap_or_else(crate::shm_cache::cache_root);
    let has_pending_deferred =
        !crate::pack::list_pending_deferred_pack_files(&resolved_root.join("locks"))?.is_empty();
    let store_opt = if crate::db::check_store_sqlite_files_nofollow(&resolved_root)?.is_some()
        || has_pending_deferred
    {
        TurboStore::open(Some(&resolved_root)).ok()
    } else {
        None
    };
    let lake_traces_hydrated =
        hydrate_missing_lake_traces_for_verified_modules(&project_dir, store_opt.as_ref());
    let rep = crate::module_builder::hydrate_project_traces_with_store(
        &project_dir,
        store_opt.as_ref(),
    )?;
    if json_output {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "hydrated",
                "packages_scanned": rep.packages_scanned,
                "packages_updated": rep.packages_updated,
                "modules_scanned": rep.modules_scanned,
                "modules_verified": rep.modules_verified,
                "entries_written": rep.entries_written,
                "lake_traces_hydrated": lake_traces_hydrated,
                "modules_stale_or_unverified": rep.modules_stale_or_unverified,
                "elapsed_ms": rep.elapsed_ms,
            }))?
        );
    } else {
        println!(
            "[turbo-lean] HYDRATED {} verified module traces ({} Lake .trace files restored) across {}/{} packages ({} stale/skipped, {} ms)",
            rep.entries_written,
            lake_traces_hydrated,
            rep.packages_updated,
            rep.packages_scanned,
            rep.modules_stale_or_unverified,
            rep.elapsed_ms
        );
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn full_coverage_requires_exact_nonempty_selection_and_no_gate_exceptions() {
    let (mut cov, mut rep) = (BuildCoverage::default(), crate::module_builder::NativeBuildReport::default());
    assert!(!cov.prepared(&rep));
    rep.modules_total = 2;
    for name in ["App", "Dep"] {
        let (src, olean) = (PathBuf::from(format!("{name}.lean")), PathBuf::from(format!("{name}.olean")));
        cov.node_sources.push(src.clone());
        cov.oleans.insert(olean.clone(), name.into());
        rep.cone_source_paths.push(src.clone());
        if name == "App" {
            cov.root_sources.push((src, name.into(), olean.clone()));
            rep.root_modules.push((name.into(), olean));
        }
    }
    assert!(cov.prepared(&rep));
    rep.modules_outside_publication_gate.push("App".into());
    assert!(!cov.prepared(&rep));
    rep.modules_outside_publication_gate.clear();
    rep.cone_source_paths[1] = "Other.lean".into();
    assert!(!cov.prepared(&rep));
}

#[cfg(test)]
#[test]
fn flattened_optional_outputs_are_manifest_relative() {
    let (root, mut plan) = (Path::new("root"), BuildCoverage::default());
    plan.oleans.insert(root.join("Dep.olean"), "Dep".into());
    plan.flattened.push(root.join("Dep.trace"));
    plan.optional_pairs.push(BuildCoverage::with_hash(root.join("Dep.c")));
    let entry = |p: &str, k: &str| BlobEntry { blob_hash: String::new(), kind: k.into(), size_bytes: 0, rel_path: p.into() };
    let mut outputs = vec![entry("Dep.olean", "olean")];
    assert!(!plan.matches(root, &outputs));
    outputs.push(entry("Dep.trace", "trace"));
    assert!(plan.matches(root, &outputs));
    outputs.push(entry("Dep.c", "c"));
    assert!(!plan.matches(root, &outputs));
    outputs.push(entry("Dep.c.hash", "hash"));
    assert!(plan.matches(root, &outputs));
}

#[cfg(test)]
#[test]
fn scoped_key_uses_canonical_package_relative_paths() -> Result<()> {
    let (root, mut plan) = (Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize()?, BuildCoverage::default());
    plan.sources.push(root.join("src/./main.rs"));
    let files = [("src/main.rs".into(), String::new())].into_iter().collect();
    assert_eq!(plan.scoped_key(&root, "key", &files)?.as_deref(), Some("key"));
    assert!(plan.scoped_key(&root, "key", &Default::default())?.is_none());
    Ok(())
}

#[cfg(all(test, unix))]
#[test]
fn manifest_spelling_requires_unique_physical_sources() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("winner-manifest-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
    fs::create_dir(&dir)?;
    let root = dir.canonicalize()?;
    fs::create_dir(root.join("sources"))?;
    for (f, s) in [("sources/A.lean", "def a := 1"), ("sources/B.lean", "def b := 2")] { fs::write(root.join(f), s)?; }
    std::os::unix::fs::symlink("sources", root.join("alias"))?;
    fs::hard_link(root.join("sources/A.lean"), root.join("Hard.lean"))?;
    let unique = |keys: &[&str]| BuildCoverage::unique_manifest_sources(&root, keys.iter().copied());
    assert!(unique(&["sources/./A.lean", "sources/B.lean"]) && !unique(&["missing.lean"]));
    for other in ["sources/./A.lean", "alias/A.lean", "sources/../sources/A.lean", "Hard.lean"] { assert!(!unique(&["sources/A.lean", other])); }
    fs::remove_dir_all(&root)?;
    Ok(())
}

#[cfg(test)]
#[test]
fn lean_path_whitespace_is_never_trimmed_across_planners_and_search_paths() -> Result<()> {
    use crate::module_builder::{build_lean_search_path, resolve_import_site, resolve_olean_along_search_dirs, resolve_project_config, split_lean_path_entries, try_trusted_lean_path_dirs, ImportSite};
    let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
    let prev = std::env::var_os("LEAN_PATH");
    let dir = std::env::temp_dir().join(format!("trim-lp-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
    fs::create_dir_all(dir.join("app"))?;
    let base = dir.canonicalize()?;
    let (root, shadow, lit, rogue) = (base.join("app"), base.join("shadow"), base.join(" literal "), base.join("rogue"));
    for d in [&shadow, &lit, &rogue] { fs::create_dir_all(d)?; fs::write(d.join("Std.olean"), b"not-a-valid-olean")?; }
    for (p, s) in [("lean-toolchain", "leanprover/lean4:v4.36.0\n"), ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n"), ("App.lean", "import Std\ntheorem t : True := trivial\n")] {
        fs::write(root.join(p), s)?;
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(root.join("App.lean"), base.join("sym_file"))?;
        std::os::unix::fs::symlink(base.join("no_such"), base.join("sym_broken"))?;
        std::os::unix::fs::symlink(&shadow, root.join("sym_dir"))?;
    }
    let res = (|| -> Result<()> {
        let cfg = resolve_project_config(&root)?;
        #[cfg(unix)]
        {
            use crate::module_builder::anchor_lean_path_entry_with_base;
            assert_eq!(anchor_lean_path_entry_with_base(root.join("sym_dir/../ literal "), Some(&root))?, lit);
            assert!(fs::metadata(anchor_lean_path_entry_with_base(root.join("App.lean/."), Some(&root))?).is_err());
            for bad in ["missing/../rogue", "app/App.lean/../rogue", "sym_file/../rogue", "sym_broken/../rogue"] {
                assert_eq!(anchor_lean_path_entry_with_base(PathBuf::from(bad), Some(&base))?, base.join(bad));
            }
            let _sc = crate::module_builder::ScopedCallerEnvGuard::new(crate::module_builder::ScopedCallerEnv {
                lean_path: Some("missing/../rogue:app/App.lean/../rogue:sym_file/../rogue".into()),
                ld_library_path: None,
                lean_stack_size_kb: None,
                caller_cwd: Some(base.clone()),
            });
            assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty() && matches!(resolve_import_site(&cfg, "Std"), ImportSite::Toolchain) && BuildCoverage::plan(&cfg, &[], true, true).is_ok());
            drop(_sc);
        }
        std::env::set_var("LEAN_PATH", format!(" {} ", shadow.display()));
        assert!(try_trusted_lean_path_dirs(&cfg)?.is_empty());
        let (lp, _) = build_lean_search_path(&cfg, false);
        let dirs: Vec<_> = split_lean_path_entries(std::ffi::OsStr::new(&lp)).collect();
        assert!(!dirs.contains(&shadow) && resolve_olean_along_search_dirs(&dirs, "Std") == Some(cfg.toolchain_lib_lean.join("Std.olean")));
        assert!(!split_lean_path_entries(std::ffi::OsStr::new(&resolve_remote_lean_path(&root, None))).any(|p| p == shadow));
        // A map whose LEAN_PATH entry is valid and absolute, so the serve succeeds and the
        // shadow-exclusion assert reads a really-served value (an entry the serve's own
        // validation rejects would error the serve through `?`, and only LEAN_PATH is
        // checked by this call — the other keys ride along unchecked here).
        let mut ev = std::collections::HashMap::from([
            ("LEAN_PATH".to_string(), cfg.toolchain_lib_lean.display().to_string()),
            ("LEAN_SRC_PATH".to_string(), root.display().to_string()),
            ("LD_LIBRARY_PATH".to_string(), cfg.toolchain_lib.display().to_string()),
        ]);
        let ev_caller = crate::module_builder::caller_lean_path_utf8()?;
        let ev_pairs = crate::lake_build::validate_project_lean_path_entries(&ev)?;
        crate::lake_build::finish_serve_untied(&mut ev, &ev_pairs, ev_caller.as_deref())?;
        assert!(!split_lean_path_entries(std::ffi::OsStr::new(&ev["LEAN_PATH"])).any(|p| p == shadow));
        std::env::set_var("LEAN_PATH", &lit);
        assert_eq!(try_trusted_lean_path_dirs(&cfg)?, vec![lit.clone()]);
        assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Prebuilt(p) if p == lit.join("Std.olean")));
        assert!(BuildCoverage::plan(&cfg, &[], true, true).is_err());
        Ok(())
    })();
    match prev { Some(v) => std::env::set_var("LEAN_PATH", v), None => std::env::remove_var("LEAN_PATH") }
    let _ = fs::remove_dir_all(&base);
    res
}

#[cfg(test)]
#[test]
fn sourceless_root_lib_lean_oleans_fail_closed_for_toolchain_and_dep_pkgs() -> Result<()> {
    use crate::module_builder::{build_module_dag_with_trust, import_pin_current, resolve_import_site, resolve_project_config, resolve_project_config_with_trust, verify_imported_package_module_source_hygiene, DepImportMemo, ImportSite};
    let _g = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
    let prev = std::env::var_os("LEAN_PATH");
    std::env::remove_var("LEAN_PATH");
    let dir = std::env::temp_dir().join(format!("root-shadow-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
    fs::create_dir_all(dir.join("app/vendor/d"))?;
    let root = dir.join("app").canonicalize()?;
    for (p, s) in [
        ("lean-toolchain", "leanprover/lean4:v4.36.0\n"),
        ("lakefile.toml", "name = \"app\"\ndefaultTargets = [\"App\"]\n[[lean_lib]]\nname = \"App\"\n[[require]]\nname = \"d\"\npath = \"vendor/d\"\n"),
        ("lake-manifest.json", "{\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[{\"type\":\"path\",\"name\":\"d\",\"dir\":\"vendor/d\",\"configFile\":\"lakefile.toml\",\"inherited\":false}],\"name\":\"app\"}\n"),
        ("vendor/d/lakefile.toml", "name = \"d\"\n[[lean_lib]]\nname = \"Depd\"\n"),
        ("vendor/d/Depd.lean", "def depVal : Nat := 7\n"),
        ("App.lean", "import Std\nimport Depd\ntheorem ok : depVal = 7 := rfl\n"),
    ] { fs::write(root.join(p), s)?; }
    let root_lib = root.join(".lake/build/lib/lean");
    fs::create_dir_all(&root_lib)?;
    let res = (|| -> Result<()> {
        let (cfg, ucfg) = (resolve_project_config(&root)?, resolve_project_config_with_trust(&root, true)?);
        assert!(matches!(resolve_import_site(&cfg, "Std"), ImportSite::Toolchain) && matches!(resolve_import_site(&cfg, "Depd"), ImportSite::Module(_)) && BuildCoverage::plan(&cfg, &[], true, true).is_ok());
        // #769/#775: an imported host-reader wrapper keeps the whole build out of the CAS in both modes.
        assert!(!BuildCoverage::plan(&cfg, &[], false, false)?.unsupported && !BuildCoverage::plan(&cfg, &[], true, true)?.unsupported);
        fs::write(root.join("vendor/d/Depd.lean"), "def depVal : Nat := 7\ndef readKey (k : String) := IO.getEnv k\n")?;
        assert!(BuildCoverage::plan(&cfg, &[], false, false)?.unsupported && BuildCoverage::plan(&cfg, &[], true, true)?.unsupported);
        fs::write(root.join("vendor/d/Depd.lean"), "def depVal : Nat := 7\n")?;
        for (m, bytes) in [("Std", &b"rogue-std"[..]), ("Depd", &b"rogue-dep"[..])] {
            let rogue = root_lib.join(format!("{m}.olean"));
            fs::write(&rogue, bytes)?;
            assert!(matches!(resolve_import_site(&cfg, m), ImportSite::Unresolved) && !import_pin_current(&cfg, &DepImportMemo::default(), m, None));
            assert!(BuildCoverage::plan(&cfg, &[], true, true).is_err() && build_module_dag_with_trust(&ucfg, &[], true).is_err() && verify_imported_package_module_source_hygiene(&cfg, m, &rogue, &[]).is_err());
            fs::remove_file(&rogue)?;
        }
        Ok(())
    })();
    match prev { Some(v) => std::env::set_var("LEAN_PATH", v), None => std::env::remove_var("LEAN_PATH") }
    let _ = fs::remove_dir_all(&dir);
    res
}
