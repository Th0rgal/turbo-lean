use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::splitter::{self, split_lean_source};
pub use crate::splitter::{build_decl_cone_index, DeclConeEntry, DeclConeIndex};

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclConeDiff {
    pub local_edited_decls: Vec<String>,
    /// Declarations whose downstream constant signature or computational body changed
    /// (`(sig_blake3, body_blake3)` differs; empty for `Prop` tactic-only proof edits!).
    pub exported_changed_decls: Vec<String>,
    pub deleted_decls: Vec<String>,
    pub global_effects_changed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclConeImpactSummary {
    pub local_edited_decls: Vec<String>,
    pub exported_changed_decls: Vec<String>,
    pub invalidated_decls_by_module: std::collections::BTreeMap<String, Vec<String>>,
    pub fallback_full_cone: bool,
}

pub fn diff_decl_cone_index(base: &DeclConeIndex, cur: &DeclConeIndex) -> DeclConeDiff {
    let mut local_edited = std::collections::BTreeSet::new();
    let mut exported_changed = std::collections::BTreeSet::new();
    let mut deleted = Vec::new();

    for (name, b_ent) in &base.decls {
        if !cur.decls.contains_key(name) {
            deleted.push(name.clone());
            local_edited.insert(name.clone());
            exported_changed.insert(name.clone());
        } else {
            let _ = b_ent;
        }
    }
    for (name, c_ent) in &cur.decls {
        match base.decls.get(name) {
            None => {
                local_edited.insert(name.clone());
                exported_changed.insert(name.clone());
            }
            Some(b_ent) => {
                let sig_diff = b_ent.sig_blake3 != c_ent.sig_blake3 || b_ent.kind != c_ent.kind;
                let body_diff = b_ent.body_blake3 != c_ent.body_blake3;
                let prop_proof_diff = b_ent.prop_proof_blake3 != c_ent.prop_proof_blake3;
                if sig_diff || body_diff || prop_proof_diff {
                    local_edited.insert(name.clone());
                }
                // `Prop` theorems (`body_blake3 == None`) whose `sig_blake3` is unchanged emit 0
                // downstream constant invalidation even when `prop_proof_blake3` changed!
                if sig_diff || body_diff {
                    exported_changed.insert(name.clone());
                }
            }
        }
    }
    let global_effects_changed =
        base.global_effects_blake3 != cur.global_effects_blake3 || !deleted.is_empty();
    DeclConeDiff {
        local_edited_decls: local_edited.into_iter().collect(),
        exported_changed_decls: exported_changed.into_iter().collect(),
        deleted_decls: deleted,
        global_effects_changed,
    }
}

pub fn decl_ref_matches_const(ref_tok: &str, const_name: &str) -> bool {
    if ref_tok == const_name {
        return true;
    }
    if const_name.len() > ref_tok.len()
        && const_name.ends_with(ref_tok)
        && const_name.as_bytes()[const_name.len() - ref_tok.len() - 1] == b'.'
    {
        return true;
    }
    if ref_tok.len() > const_name.len()
        && ref_tok.starts_with(const_name)
        && ref_tok.as_bytes()[const_name.len()] == b'.'
    {
        return true;
    }
    false
}

/// Propagate fine-grained constant-level invalidation from `root_module` across `module_indices`
/// (`module -> DeclConeIndex`) and `module_direct_imports` (`module -> imported modules`).
pub fn propagate_decl_cone_across_modules(
    module_indices: &std::collections::BTreeMap<String, DeclConeIndex>,
    module_direct_imports: &std::collections::BTreeMap<String, Vec<String>>,
    root_module: &str,
    diff: &DeclConeDiff,
) -> (
    std::collections::BTreeMap<String, Vec<String>>,
    std::collections::BTreeSet<String>,
    bool,
) {
    // Compute all transitive dependents of `root_module`.
    let mut dependents: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (m, imps) in module_direct_imports {
            if m == root_module || dependents.contains(m) {
                continue;
            }
            if imps.iter().any(|d| d == root_module || dependents.contains(d)) {
                dependents.insert(m.clone());
                changed = true;
            }
        }
    }

    if diff.global_effects_changed {
        let mut all_aff = dependents;
        all_aff.insert(root_module.to_string());
        let mut by_mod = std::collections::BTreeMap::new();
        for m in &all_aff {
            let names: Vec<String> = module_indices
                .get(m)
                .map(|idx| idx.decls.keys().cloned().collect())
                .unwrap_or_default();
            by_mod.insert(m.clone(), names);
        }
        return (by_mod, all_aff, true);
    }

    // Per-module sets of (all invalidated decls, exported-fingerprint-invalidated decls).
    let mut mod_local_dirty: std::collections::BTreeMap<String, std::collections::BTreeSet<String>> =
        std::collections::BTreeMap::new();
    let mut mod_exported_dirty: std::collections::BTreeMap<
        String,
        std::collections::BTreeSet<String>,
    > = std::collections::BTreeMap::new();

    if !diff.local_edited_decls.is_empty() || !diff.exported_changed_decls.is_empty() {
        mod_local_dirty.insert(
            root_module.to_string(),
            diff.local_edited_decls.iter().cloned().collect(),
        );
        mod_exported_dirty.insert(
            root_module.to_string(),
            diff.exported_changed_decls.iter().cloned().collect(),
        );
    }

    // Transitive import closure helper per module so transitive constant uses (`C` imports `B`
    // imports `A`, `C` uses `A.def`) are always visible!
    let mut trans_imports: std::collections::HashMap<String, std::collections::BTreeSet<String>> =
        std::collections::HashMap::new();
    for m in module_indices.keys() {
        let mut vis = std::collections::BTreeSet::new();
        let mut stack: Vec<String> = module_direct_imports.get(m).cloned().unwrap_or_default();
        while let Some(dep) = stack.pop() {
            if vis.insert(dep.clone()) {
                if let Some(sub) = module_direct_imports.get(&dep) {
                    stack.extend(sub.iter().cloned());
                }
            }
        }
        trans_imports.insert(m.clone(), vis);
    }

    // Monotone fixed-point across modules and intra-module declaration DAGs.
    let mut progressed = true;
    while progressed {
        progressed = false;
        for (m, idx) in module_indices {
            if m != root_module && !dependents.contains(m) {
                continue;
            }
            let mut visible_exported: Vec<String> = mod_exported_dirty
                .get(m)
                .into_iter()
                .flatten()
                .cloned()
                .collect();
            if let Some(imps) = trans_imports.get(m) {
                for imp in imps {
                    if let Some(exp) = mod_exported_dirty.get(imp) {
                        visible_exported.extend(exp.iter().cloned());
                    }
                }
            }
            if visible_exported.is_empty() {
                continue;
            }
            for (d_name, entry) in &idx.decls {
                let refs_dirty = entry.refs.iter().any(|r| {
                    visible_exported
                        .iter()
                        .any(|dirty_c| decl_ref_matches_const(r, dirty_c))
                });
                if refs_dirty {
                    if mod_local_dirty
                        .entry(m.clone())
                        .or_default()
                        .insert(d_name.clone())
                    {
                        progressed = true;
                    }
                    // Computational definitions (`body_blake3.is_some()`) propagate downstream;
                    // `Prop` theorems (`body_blake3.is_none()`) only propagate if an upstream
                    // constant changed (conservatively propagate if their signature could depend on
                    // a changed type/def, while proof-only edits on `Prop` theorems never entered
                    // `visible_exported` in the first place!).
                    if entry.body_blake3.is_some()
                        && mod_exported_dirty
                            .entry(m.clone())
                            .or_default()
                            .insert(d_name.clone())
                    {
                        progressed = true;
                    }
                }
            }
        }
    }

    let mut affected_modules = std::collections::BTreeSet::new();
    let mut by_mod = std::collections::BTreeMap::new();
    for (m, ds) in mod_local_dirty {
        if !ds.is_empty() {
            affected_modules.insert(m.clone());
            by_mod.insert(m, ds.into_iter().collect());
        }
    }
    (by_mod, affected_modules, false)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImpactReport {
    pub file: String,
    pub module_name: Option<String>,
    pub base_rev: Option<String>,
    pub is_module: bool,
    pub edit_class: String,
    pub public_signature_changed: bool,
    pub meta_signature_changed: bool,
    pub public_signature_digest: String,
    pub meta_signature_digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_public_signature_digest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub baseline_meta_signature_digest: Option<String>,
    pub direct_dependents: Vec<String>,
    pub transitive_dependents: Vec<String>,
    pub pruned_dependents: Vec<String>,
    pub affected_modules: Vec<String>,
    pub affected_files: Vec<String>,
    pub estimated_declarations: usize,
    pub total_downstream_declarations: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decl_cone: Option<DeclConeImpactSummary>,
}

pub fn compute_impact_report(
    file: PathBuf,
    project_dir: Option<PathBuf>,
    rev: Option<String>,
) -> Result<ImpactReport> {
    compute_impact_report_with_options(file, project_dir, rev, false)
}

pub fn compute_impact_report_decl_cone(
    file: PathBuf,
    project_dir: Option<PathBuf>,
    rev: Option<String>,
) -> Result<ImpactReport> {
    compute_impact_report_with_options(file, project_dir, rev, true)
}

pub fn compute_impact_report_with_options(
    file: PathBuf,
    project_dir: Option<PathBuf>,
    rev: Option<String>,
    decl_cone: bool,
) -> Result<ImpactReport> {
    let target_canon = file
        .canonicalize()
        .with_context(|| format!("Target file does not exist: {}", file.display()))?;
    anyhow::ensure!(
        target_canon.is_file(),
        "`turbo-lean impact` expects a `.lean` file path, got directory: {}",
        target_canon.display()
    );
    let root_guess = match project_dir {
        Some(p) => p,
        None => find_project_root(&target_canon),
    };
    let canon_dir = root_guess
        .canonicalize()
        .unwrap_or_else(|_| root_guess.clone());
    let rel_file = target_canon
        .strip_prefix(&canon_dir)
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_else(|_| target_canon.to_string_lossy().replace('\\', "/"));

    let cur_src = fs::read_to_string(&target_canon)
        .with_context(|| format!("Failed to read {}", target_canon.display()))?;
    let cur_sig = splitter::extract_public_signature(&cur_src);
    let cur_split = split_lean_source(&cur_src, &[]);

    let explicit_rev = rev.is_some();
    let effective_rev = match rev {
        Some(r) => Some(r),
        None => {
            if canon_dir.join(".git").exists()
                || target_canon.ancestors().any(|a| a.join(".git").exists())
            {
                Some("HEAD".to_string())
            } else {
                None
            }
        }
    };
    let baseline_src = match effective_rev.as_deref() {
        Some(r) => read_git_baseline_source_checked(&target_canon, r, explicit_rev)?,
        None => None,
    };

    let (
        edit_class,
        pub_changed,
        meta_changed,
        base_pub_dig,
        base_meta_dig,
        cuts_off_pub,
        cuts_off_meta,
    ) = if let Some(ref b_src) = baseline_src {
        if b_src == &cur_src {
            (
                "unchanged".to_string(),
                false,
                false,
                Some(cur_sig.public_signature_digest.clone()),
                Some(cur_sig.meta_signature_digest.clone()),
                true,
                true,
            )
        } else {
            let base_split = split_lean_source(b_src, &[]);
            let base_sig = splitter::extract_public_signature(b_src);
            let proof_body_only = base_split.interface_hash == cur_split.interface_hash
                && base_split.shards.len() == cur_split.shards.len()
                && base_split
                    .shards
                    .iter()
                    .zip(cur_split.shards.iter())
                    .all(|(a, b)| a.decl_name() == b.decl_name() && a.stmt_hash == b.stmt_hash)
                && !cur_sig
                    .public_signature_digest
                    .starts_with("pubsig-invalid:")
                && !base_sig
                    .public_signature_digest
                    .starts_with("pubsig-invalid:")
                && cur_sig.public_signature_digest == base_sig.public_signature_digest
                && cur_sig.meta_signature_digest == base_sig.meta_signature_digest;
            if proof_body_only {
                (
                    "proof_body_only".to_string(),
                    false,
                    false,
                    Some(base_sig.public_signature_digest),
                    Some(base_sig.meta_signature_digest),
                    true,
                    true,
                )
            } else if cur_sig.is_module
                && base_sig.is_module
                && !cur_sig
                    .public_signature_digest
                    .starts_with("pubsig-invalid:")
                && !base_sig
                    .public_signature_digest
                    .starts_with("pubsig-invalid:")
                && cur_sig.public_signature_digest == base_sig.public_signature_digest
            {
                let meta_same = cur_sig.meta_signature_digest == base_sig.meta_signature_digest;
                let cls = if meta_same {
                    "private_module_edit"
                } else {
                    "meta_only_module_edit"
                };
                (
                    cls.to_string(),
                    false,
                    !meta_same,
                    Some(base_sig.public_signature_digest),
                    Some(base_sig.meta_signature_digest),
                    true,
                    meta_same,
                )
            } else {
                let pub_diff = cur_sig.public_signature_digest != base_sig.public_signature_digest;
                let meta_diff = cur_sig.meta_signature_digest != base_sig.meta_signature_digest;
                let cls = if cur_sig.is_module {
                    "public_signature_edit"
                } else {
                    "non_module_interface_edit"
                };
                (
                    cls.to_string(),
                    pub_diff || !cur_sig.is_module,
                    meta_diff || !cur_sig.is_module,
                    Some(base_sig.public_signature_digest),
                    Some(base_sig.meta_signature_digest),
                    false,
                    false,
                )
            }
        }
    } else {
        let cls = if cur_sig.is_module {
            "unbaselined_module"
        } else {
            "unbaselined_non_module"
        };
        (cls.to_string(), true, true, None, None, false, false)
    };

    let mut module_name: Option<String> = None;
    let mut direct_dependents: Vec<String> = Vec::new();
    let mut full_dependents: Vec<String> = Vec::new();
    let mut active_dependents: Vec<String> = Vec::new();
    let mut pruned_dependents: Vec<String> = Vec::new();
    let mut affected_modules: Vec<String> = Vec::new();
    let mut affected_files: Vec<String> = Vec::new();
    let mut mod_to_path: HashMap<String, PathBuf> = HashMap::new();

    if has_lake_config(&canon_dir) {
        let closure = compute_project_dependent_closure_inner(
            &canon_dir,
            std::slice::from_ref(&rel_file),
            false,
            true,
        )?;
        if let Some(m) = closure.edited_dag_modules.first() {
            module_name = Some(m.clone());
        } else {
            for (m, s) in &closure.standalone_all {
                if s.src_path == target_canon {
                    module_name = Some(m.clone());
                    break;
                }
            }
        }
        if let Some(ref dag) = closure.dag {
            for (m, n) in &dag.nodes {
                mod_to_path.insert(m.clone(), n.src_path.clone());
            }
        }
        for (m, s) in &closure.standalone_all {
            mod_to_path
                .entry(m.clone())
                .or_insert_with(|| s.src_path.clone());
        }

        let target_mod_opt = module_name.clone();
        if let Some(ref target_mod) = target_mod_opt {
            if let Some(ref dag) = closure.dag {
                for (m, n) in &dag.nodes {
                    if m != target_mod && n.direct_dag_deps.iter().any(|d| d == target_mod) {
                        direct_dependents.push(m.clone());
                    }
                }
            }
            for (m, s) in &closure.standalone_all {
                if m != target_mod && s.imports.iter().any(|d| d == target_mod) {
                    direct_dependents.push(m.clone());
                }
            }
            direct_dependents.sort();
            direct_dependents.dedup();
        }

        let mut full_set: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        if let Some(ref mods) = closure.dag_modules {
            for m in mods {
                if module_name.as_deref() != Some(m.as_str()) {
                    full_set.insert(m.clone());
                }
            }
        }
        for s in &closure.standalone_modules {
            if module_name.as_deref() != Some(s.module_name.as_str()) {
                full_set.insert(s.module_name.clone());
            }
        }
        full_dependents = full_set.iter().cloned().collect();

        if edit_class == "unchanged" {
            pruned_dependents = full_dependents.clone();
        } else if edit_class == "proof_body_only" {
            if let Some(ref tm) = target_mod_opt {
                affected_modules.push(tm.clone());
            }
            affected_files.push(rel_file.clone());
            pruned_dependents = full_dependents.clone();
        } else if let Some(dag) = closure
            .dag
            .as_ref()
            .filter(|_| cuts_off_pub && !closure.edited_dag_modules.is_empty())
        {
            let mut verdicts = HashMap::new();
            for m in &closure.edited_dag_modules {
                verdicts.insert(
                    m.clone(),
                    ModuleCutoffVerdict {
                        cuts_off_public: cuts_off_pub,
                        cuts_off_meta,
                    },
                );
            }
            // For static blast-radius prediction in `impact`, evaluate import-visibility graph
            // pruning purely from source headers (without requiring prebuilt on-disk `.olean`s).
            let shared_lib_mods: HashSet<&str> = dag
                .shared_libs
                .iter()
                .flat_map(|sl| sl.local_modules.iter().map(String::as_str))
                .collect();
            let edited_dag_set: HashSet<&str> = closure
                .edited_dag_modules
                .iter()
                .map(String::as_str)
                .collect();
            let mut dag_dirty: std::collections::BTreeSet<String> =
                closure.edited_dag_modules.iter().cloned().collect();
            let mut standalone_dirty: std::collections::BTreeSet<String> =
                std::collections::BTreeSet::new();
            let mut changed = true;
            while changed {
                changed = false;
                for (m, n) in &dag.nodes {
                    if dag_dirty.contains(m) {
                        continue;
                    }
                    let (vis_map, _) = crate::module_builder::compute_node_dep_visibility_map(
                        &closure.cfg,
                        dag,
                        n,
                    );
                    let trig = n.direct_dag_deps.iter().any(|d| {
                        if standalone_dirty.contains(d) {
                            return true;
                        }
                        if !dag_dirty.contains(d) {
                            return false;
                        }
                        let vis = if !n.is_module
                            || n.precompile_modules
                            || n.is_exe_target
                            || n.needs_dynlib
                            || shared_lib_mods.contains(m.as_str())
                        {
                            crate::module_builder::DepImportVisibility::All
                        } else {
                            vis_map
                                .get(d)
                                .copied()
                                .unwrap_or(crate::module_builder::DepImportVisibility::All)
                        };
                        if edited_dag_set.contains(d.as_str()) {
                            if let Some(v) = verdicts.get(d) {
                                return match vis {
                                    crate::module_builder::DepImportVisibility::PublicExport => {
                                        !v.cuts_off_public
                                    }
                                    crate::module_builder::DepImportVisibility::MetaExport => {
                                        !v.cuts_off_meta
                                    }
                                    crate::module_builder::DepImportVisibility::All => true,
                                };
                            }
                        }
                        true
                    });
                    if trig {
                        dag_dirty.insert(m.clone());
                        changed = true;
                    }
                }
                for (m, s) in &closure.standalone_all {
                    if standalone_dirty.contains(m) {
                        continue;
                    }
                    let trig = s.imports.iter().any(|d| {
                        if standalone_dirty.contains(d) {
                            return true;
                        }
                        if !dag_dirty.contains(d) {
                            return false;
                        }
                        let vis = if !s.is_module {
                            crate::module_builder::DepImportVisibility::All
                        } else {
                            s.import_visibilities
                                .get(d)
                                .copied()
                                .unwrap_or(crate::module_builder::DepImportVisibility::All)
                        };
                        if edited_dag_set.contains(d.as_str()) {
                            if let Some(v) = verdicts.get(d) {
                                return match vis {
                                    crate::module_builder::DepImportVisibility::PublicExport => {
                                        !v.cuts_off_public
                                    }
                                    crate::module_builder::DepImportVisibility::MetaExport => {
                                        !v.cuts_off_meta
                                    }
                                    crate::module_builder::DepImportVisibility::All => true,
                                };
                            }
                        }
                        true
                    });
                    if trig {
                        standalone_dirty.insert(m.clone());
                        changed = true;
                    }
                }
            }
            let mut active_set: std::collections::BTreeSet<String> =
                std::collections::BTreeSet::new();
            for m in dag_dirty.into_iter().chain(standalone_dirty) {
                affected_modules.push(m.clone());
                if module_name.as_deref() != Some(m.as_str()) {
                    active_set.insert(m);
                }
            }
            affected_modules.sort();
            affected_modules.dedup();
            active_dependents = active_set.iter().cloned().collect();
            pruned_dependents = full_set.difference(&active_set).cloned().collect();
        } else {
            if let Some(ref tm) = target_mod_opt {
                affected_modules.push(tm.clone());
            }
            for d in &full_dependents {
                affected_modules.push(d.clone());
            }
            affected_modules.sort();
            affected_modules.dedup();
            active_dependents = full_dependents.clone();
        }
    } else if edit_class != "unchanged" {
        affected_files.push(rel_file.clone());
    }

    if affected_files.is_empty() && !affected_modules.is_empty() {
        for m in &affected_modules {
            // Dependency checkouts (`.lake/packages/*`, out-of-tree paths) are never project
            // files to rebuild or purge: they stay in `affected_modules` only.
            if let Some(p) = mod_to_path
                .get(m)
                .filter(|p| crate::module_builder::path_in_project(&canon_dir, p))
            {
                let rel = p
                    .strip_prefix(&canon_dir)
                    .map(|r| r.to_string_lossy().replace('\\', "/"))
                    .unwrap_or_else(|_| p.to_string_lossy().replace('\\', "/"));
                affected_files.push(rel);
            }
        }
        affected_files.sort();
        affected_files.dedup();
    }

    let mut decl_cone_summary: Option<DeclConeImpactSummary> = None;
    if decl_cone {
        let cur_idx = build_decl_cone_index(&cur_src, module_name.as_deref());
        if let Some(ref b_src) = baseline_src {
            let base_idx = build_decl_cone_index(b_src, module_name.as_deref());
            let diff = diff_decl_cone_index(&base_idx, &cur_idx);
            if let Some(ref root_mod) = module_name {
                let mut indices = std::collections::BTreeMap::new();
                let mut imports = std::collections::BTreeMap::new();
                indices.insert(root_mod.clone(), cur_idx);
                imports.insert(root_mod.clone(), Vec::new());
                let mut unindexed_dep = false;
                for m in &full_dependents {
                    if let Some(p) = mod_to_path.get(m) {
                        if let Ok(src) = fs::read_to_string(p) {
                            let hdr = crate::module_builder::parse_header_info(&src);
                            let imps: Vec<String> =
                                hdr.import_specs.into_iter().map(|s| s.module).collect();
                            let m_idx = build_decl_cone_index(&src, Some(m.as_str()));
                            // Fail closed for modules with top-level `#eval`/`example`/anonymous
                            // instances when upstream exported constants changed.
                            let empty_global = build_decl_cone_index("", Some(m.as_str()))
                                .global_effects_blake3;
                            if !diff.exported_changed_decls.is_empty()
                                && (m_idx.decls.is_empty()
                                    || m_idx.global_effects_blake3 != empty_global)
                            {
                                // Check whether raw source mentions any changed constant; if empty
                                // aggregator (`import`s only), keep unaffected unless global cmd!
                                if m_idx.global_effects_blake3 != empty_global {
                                    unindexed_dep = true;
                                }
                            }
                            imports.insert(m.clone(), imps);
                            indices.insert(m.clone(), m_idx);
                        } else {
                            unindexed_dep = true;
                        }
                    }
                }
                if !unindexed_dep && !diff.global_effects_changed {
                    let (by_mod, cone_affected, fallback) = propagate_decl_cone_across_modules(
                        &indices, &imports, root_mod, &diff,
                    );
                    if !fallback {
                        let base_affected_set: std::collections::BTreeSet<String> =
                            affected_modules.iter().cloned().collect();
                        let refined: Vec<String> = cone_affected
                            .intersection(&base_affected_set)
                            .cloned()
                            .collect();
                        affected_modules = refined;
                        active_dependents = affected_modules
                            .iter()
                            .filter(|m| Some(m.as_str()) != module_name.as_deref())
                            .cloned()
                            .collect();
                        let active_set: std::collections::BTreeSet<String> =
                            active_dependents.iter().cloned().collect();
                        pruned_dependents = full_dependents
                            .iter()
                            .filter(|m| !active_set.contains(*m))
                            .cloned()
                            .collect();
                        affected_files.clear();
                        for m in &affected_modules {
                            if let Some(p) = mod_to_path
                                .get(m)
                                .filter(|p| crate::module_builder::path_in_project(&canon_dir, p))
                            {
                                let rel = p
                                    .strip_prefix(&canon_dir)
                                    .map(|r| r.to_string_lossy().replace('\\', "/"))
                                    .unwrap_or_else(|_| p.to_string_lossy().replace('\\', "/"));
                                affected_files.push(rel);
                            }
                        }
                        affected_files.sort();
                        affected_files.dedup();
                    }
                    decl_cone_summary = Some(DeclConeImpactSummary {
                        local_edited_decls: diff.local_edited_decls,
                        exported_changed_decls: diff.exported_changed_decls,
                        invalidated_decls_by_module: by_mod,
                        fallback_full_cone: fallback,
                    });
                } else {
                    decl_cone_summary = Some(DeclConeImpactSummary {
                        local_edited_decls: diff.local_edited_decls,
                        exported_changed_decls: diff.exported_changed_decls,
                        invalidated_decls_by_module: std::collections::BTreeMap::new(),
                        fallback_full_cone: true,
                    });
                }
            } else {
                let mut by_mod = std::collections::BTreeMap::new();
                if !diff.local_edited_decls.is_empty() {
                    by_mod.insert(rel_file.clone(), diff.local_edited_decls.clone());
                }
                decl_cone_summary = Some(DeclConeImpactSummary {
                    local_edited_decls: diff.local_edited_decls,
                    exported_changed_decls: diff.exported_changed_decls,
                    invalidated_decls_by_module: by_mod,
                    fallback_full_cone: diff.global_effects_changed,
                });
            }
        }
    }

    let count_decls_in_path = |p: &Path| -> usize {
        fs::read_to_string(p)
            .ok()
            .map(|s| split_lean_source(&s, &[]).shards.len())
            .unwrap_or(0)
    };
    let mut total_downstream_declarations = 0usize;
    for m in &full_dependents {
        if let Some(p) = mod_to_path.get(m) {
            total_downstream_declarations += count_decls_in_path(p);
        }
    }
    let estimated_declarations = if let Some(dc) = decl_cone_summary.as_ref().filter(|d| !d.fallback_full_cone) {
        dc.invalidated_decls_by_module
            .values()
            .map(Vec::len)
            .sum()
    } else if edit_class == "unchanged" {
        0
    } else if edit_class == "proof_body_only" {
        if let Some(ref b_src) = baseline_src {
            let base_split = split_lean_source(b_src, &[]);
            base_split
                .shards
                .iter()
                .zip(cur_split.shards.iter())
                .filter(|(a, b)| a.proof_hash != b.proof_hash)
                .count()
        } else {
            cur_split.shards.len()
        }
    } else if !affected_modules.is_empty() {
        affected_modules
            .iter()
            .filter_map(|m| mod_to_path.get(m))
            .map(|p| count_decls_in_path(p))
            .sum()
    } else {
        cur_split.shards.len()
    };

    Ok(ImpactReport {
        file: rel_file,
        module_name,
        base_rev: effective_rev,
        is_module: cur_sig.is_module,
        edit_class,
        public_signature_changed: pub_changed,
        meta_signature_changed: meta_changed,
        public_signature_digest: cur_sig.public_signature_digest,
        meta_signature_digest: cur_sig.meta_signature_digest,
        baseline_public_signature_digest: base_pub_dig,
        baseline_meta_signature_digest: base_meta_dig,
        direct_dependents,
        transitive_dependents: active_dependents,
        pruned_dependents,
        affected_modules,
        affected_files,
        estimated_declarations,
        total_downstream_declarations,
        decl_cone: decl_cone_summary,
    })
}

/// Strictly read-only blast-radius and public-signature impact analyzer (`turbo-lean impact <file>`).
/// Never mutates the worktree, `.lake/build`, or `TurboStore`.
pub fn run_impact_command(
    json: bool,
    file: PathBuf,
    project_dir: Option<PathBuf>,
    rev: Option<String>,
) -> Result<()> {
    run_impact_command_with_options(json, file, project_dir, rev, false)
}

pub fn run_impact_command_with_options(
    json: bool,
    file: PathBuf,
    project_dir: Option<PathBuf>,
    rev: Option<String>,
    decl_cone: bool,
) -> Result<()> {
    let report = compute_impact_report_with_options(file, project_dir, rev, decl_cone)?;
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "[turbo-lean] impact: {} (module: {}, edit_class: {})",
            report.file,
            report.module_name.as_deref().unwrap_or("<standalone>"),
            report.edit_class
        );
        println!(
            "  public_signature_changed: {} | meta_signature_changed: {} | is_module: {}",
            report.public_signature_changed, report.meta_signature_changed, report.is_module
        );
        println!(
            "  dependents: {} direct, {} active transitive ({} pruned by cutoff), ~{} declarations affected ({} total downstream)",
            report.direct_dependents.len(),
            report.transitive_dependents.len(),
            report.pruned_dependents.len(),
            report.estimated_declarations,
            report.total_downstream_declarations
        );
    }
    Ok(())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DiffImpactReport {
    pub base_rev: String,
    pub project_dir: String,
    pub full_project_invalidated: bool,
    pub changed_files: Vec<String>,
    pub changed_lean_files: Vec<String>,
    pub changed_lake_inputs: Vec<String>,
    pub affected_modules: Vec<String>,
    pub affected_files: Vec<String>,
    pub direct_dependents: Vec<String>,
    pub transitive_dependents: Vec<String>,
    pub pruned_dependents: Vec<String>,
    pub cone_arg: String,
    pub file_reports: Vec<ImpactReport>,
}

fn is_lake_input_rel_path(rel: &str) -> bool {
    let fname = Path::new(rel)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    fname == "lean-toolchain"
        || fname == "lake-manifest.json"
        || fname == "turbo-lean.toml"
        || fname.starts_with("lakefile.")
}

fn has_dot_lake_or_git_component(rel: &str) -> bool {
    Path::new(rel)
        .components()
        .any(|c| c.as_os_str() == ".lake" || c.as_os_str() == ".git")
}

fn collect_changed_project_files_since_rev(
    canon_dir: &Path,
    rev: &str,
    external_dep_roots: &[PathBuf],
    protected_lean_paths: &HashSet<PathBuf>,
    protected_module_names: &HashSet<String>,
    source_roots: &[PathBuf],
    root_pkg: Option<&crate::module_builder::PackageConfig>,
    closure_failed: bool,
) -> Result<(Vec<String>, Vec<String>)> {
    let trimmed = rev.trim();
    anyhow::ensure!(
        !trimmed.is_empty() && !trimmed.starts_with('-'),
        "Invalid git revision `{rev}`"
    );
    let run_git = |args: &[&str]| -> Result<std::process::Output> {
        crate::trusted_tools::git(canon_dir)?
            .arg("-C")
            .arg(canon_dir)
            .args(args)
            .output()
            .with_context(|| format!("Failed to invoke git in {}", canon_dir.display()))
    };
    let rev_tree = format!("{trimmed}^{{tree}}");
    let verified = run_git(&["rev-parse", "--verify", "--end-of-options", &rev_tree])?;
    if !verified.status.success() {
        let detail = String::from_utf8_lossy(&verified.stderr);
        let detail = detail.trim();
        if detail.is_empty() {
            anyhow::bail!("Invalid git revision `{rev}` in {}", canon_dir.display());
        }
        anyhow::bail!(
            "Invalid git revision `{rev}` in {}: {detail}",
            canon_dir.display()
        );
    }

    let top_out = run_git(&["rev-parse", "--show-toplevel"])?;
    anyhow::ensure!(
        top_out.status.success(),
        "Failed to determine git repository root for {}",
        canon_dir.display()
    );
    let git_root = PathBuf::from(String::from_utf8_lossy(&top_out.stdout).trim());
    let git_root_canon = git_root.canonicalize().unwrap_or(git_root);

    // Track `turbo-lean.toml` in `canon_dir` and any ancestor directory up to `git_root_canon`,
    // and identify the nearest existing config directory for `[project] exclude` prefix rebasing.
    let mut ancestor_configs: HashSet<PathBuf> = HashSet::new();
    let mut nearest_config_dir: Option<PathBuf> = None;
    for anc in canon_dir.ancestors() {
        let cfg_p = anc.join("turbo-lean.toml");
        if nearest_config_dir.is_none() && cfg_p.is_file() {
            nearest_config_dir = Some(anc.to_path_buf());
        }
        ancestor_configs.insert(cfg_p);
        if anc == git_root_canon {
            break;
        }
    }
    let config_root = nearest_config_dir.unwrap_or_else(|| canon_dir.to_path_buf());

    let mut raw_rel_paths: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut external_input_changes: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();

    let mut ingest_repo_rel = |repo_rel: &str| {
        let abs = git_root_canon.join(repo_rel);
        if ancestor_configs.contains(&abs) {
            if let Ok(proj_rel) = abs.strip_prefix(canon_dir) {
                raw_rel_paths.insert(proj_rel.to_string_lossy().replace('\\', "/"));
            } else {
                external_input_changes.insert(repo_rel.replace('\\', "/"));
            }
            return;
        }
        if let Ok(proj_rel) = abs.strip_prefix(canon_dir) {
            let rel_s = proj_rel.to_string_lossy().replace('\\', "/");
            if !rel_s.is_empty() && !has_dot_lake_or_git_component(&rel_s) {
                raw_rel_paths.insert(rel_s);
            }
            return;
        }
        // Fail closed when a changed file falls inside any local path dependency outside `canon_dir`.
        for dep_root in external_dep_roots {
            if let Ok(dep_rel) = abs.strip_prefix(dep_root) {
                let dep_rel_s = dep_rel.to_string_lossy().replace('\\', "/");
                if !dep_rel_s.is_empty() && !has_dot_lake_or_git_component(&dep_rel_s) {
                    external_input_changes.insert(repo_rel.replace('\\', "/"));
                    break;
                }
            }
        }
    };

    let diff_out = run_git(&[
        "diff",
        "--name-only",
        "--no-renames",
        "--no-relative",
        "-z",
        trimmed,
        "--",
    ])?;
    anyhow::ensure!(
        diff_out.status.success(),
        "`git diff --name-only {}` failed: {}",
        trimmed,
        String::from_utf8_lossy(&diff_out.stderr).trim()
    );
    for entry in diff_out.stdout.split(|&b| b == 0).filter(|s| !s.is_empty()) {
        let repo_rel = String::from_utf8_lossy(entry);
        ingest_repo_rel(repo_rel.as_ref());
    }

    let mut ls_pathspecs: Vec<String> = Vec::new();
    if let Ok(rel_proj) = canon_dir.strip_prefix(&git_root_canon) {
        let s = rel_proj.to_string_lossy().replace('\\', "/");
        ls_pathspecs.push(if s.is_empty() { ".".to_string() } else { s });
    }
    for dep_root in external_dep_roots {
        if let Ok(rel_dep) = dep_root.strip_prefix(&git_root_canon) {
            let s = rel_dep.to_string_lossy().replace('\\', "/");
            if !s.is_empty() && !ls_pathspecs.contains(&s) {
                ls_pathspecs.push(s);
            }
        }
    }
    for anc_cfg in &ancestor_configs {
        if let Ok(rel_cfg) = anc_cfg.strip_prefix(&git_root_canon) {
            let s = rel_cfg.to_string_lossy().replace('\\', "/");
            if !s.is_empty() && !ls_pathspecs.contains(&s) {
                ls_pathspecs.push(s);
            }
        }
    }
    let mut untracked_cmd = crate::trusted_tools::git(&git_root_canon)?;
    untracked_cmd
        .current_dir(&git_root_canon)
        .args(["ls-files", "--others", "--exclude-standard", "--full-name", "-z"]);
    if !ls_pathspecs.is_empty() {
        untracked_cmd.arg("--");
        for ps in &ls_pathspecs {
            untracked_cmd.arg(ps);
        }
    }
    let untracked_out = untracked_cmd
        .output()
        .with_context(|| format!("Failed to invoke git in {}", git_root_canon.display()))?;
    if untracked_out.status.success() {
        for entry in untracked_out
            .stdout
            .split(|&b| b == 0)
            .filter(|s| !s.is_empty())
        {
            let repo_rel = String::from_utf8_lossy(entry);
            ingest_repo_rel(repo_rel.as_ref());
        }
    }

    let mut lean_files = Vec::new();
    let mut lake_inputs: Vec<String> = external_input_changes.into_iter().collect();
    for rel in raw_rel_paths {
        if is_lake_input_rel_path(&rel) {
            lake_inputs.push(rel);
            continue;
        }
        if !rel.ends_with(".lean") {
            // Non-`.lean` project files (e.g. `extern_lib` C/H sources, `include_str`, `input_file`)
            // can affect any module even under `[project] exclude`: fail closed into full invalidation.
            lake_inputs.push(rel);
            continue;
        }
        let abs = canon_dir.join(&rel);
        let canon_abs = abs.canonicalize().unwrap_or_else(|_| abs.clone());
        let is_excluded = crate::splitter::rel_path_excluded(&rel)
            || (config_root != canon_dir
                && abs
                    .strip_prefix(&config_root)
                    .ok()
                    .map(|p| p.to_string_lossy().replace('\\', "/"))
                    .is_some_and(|cfg_rel| crate::splitter::rel_path_excluded(&cfg_rel)));
        if is_excluded && !closure_failed {
            // Never drop an excluded `.lean` file that is actually built by a `lean_lib`/`lean_exe`
            // target or imported into `dag.nodes`.
            let candidate_mods: Vec<String> = source_roots
                .iter()
                .filter_map(|root| {
                    abs.strip_prefix(root)
                        .ok()
                        .map(|r| crate::module_builder::rel_slash_to_module_name(&r.with_extension("").to_string_lossy()))
                        .filter(|m| !m.is_empty())
                })
                .collect();
            let in_dag = protected_lean_paths.contains(&canon_abs)
                || candidate_mods
                    .iter()
                    .any(|m| protected_module_names.contains(m));
            let buildable_by_target = root_pkg.is_some_and(|pkg| {
                candidate_mods.iter().any(|m| {
                    pkg.exes.iter().any(|e| e.root == *m)
                        || pkg.libs.iter().any(|l| {
                            l.globs.is_empty() || crate::module_builder::lib_can_build_module(l, m)
                        })
                })
            });
            if !in_dag && !buildable_by_target {
                continue;
            }
        }
        lean_files.push(rel);
    }
    lake_inputs.sort();
    lake_inputs.dedup();
    Ok((lean_files, lake_inputs))
}

/// Strictly read-only multi-file git diff impact analyzer (`turbo-lean impact --changed-from <rev>`).
/// Computes the exact union of `affected_modules` across all `.lean` and Lake input files changed
/// since `changed_from` (including committed, staged, unstaged, deleted, and untracked files).
pub fn compute_changed_from_impact_report(
    changed_from: String,
    project_dir: Option<PathBuf>,
) -> Result<DiffImpactReport> {
    compute_changed_from_impact_report_with_options(changed_from, project_dir, false)
}

pub fn compute_changed_from_impact_report_decl_cone(
    changed_from: String,
    project_dir: Option<PathBuf>,
) -> Result<DiffImpactReport> {
    compute_changed_from_impact_report_with_options(changed_from, project_dir, true)
}

pub fn compute_changed_from_impact_report_with_options(
    changed_from: String,
    project_dir: Option<PathBuf>,
    decl_cone: bool,
) -> Result<DiffImpactReport> {
    let root_guess = match project_dir {
        Some(p) => p,
        None => std::env::current_dir().context("Failed to resolve current working directory")?,
    };
    let canon_dir = root_guess
        .canonicalize()
        .with_context(|| format!("Project directory does not exist: {}", root_guess.display()))?;

    let mut external_dep_roots: Vec<PathBuf> = Vec::new();
    let mut protected_lean_paths: HashSet<PathBuf> = HashSet::new();
    let mut protected_module_names: HashSet<String> = HashSet::new();
    let mut source_roots: Vec<PathBuf> = Vec::new();
    let mut root_pkg_opt: Option<crate::module_builder::PackageConfig> = None;
    let mut closure_opt = None;
    let mut config_failed = false;
    let mut dag_closure_failed = false;
    if has_lake_config(&canon_dir) {
        match crate::module_builder::resolve_project_config_with_trust(&canon_dir, false) {
            Ok(cfg) => {
                for dp in &cfg.dep_pkgs {
                    let canon_dp = dp
                        .pkg_root
                        .canonicalize()
                        .unwrap_or_else(|_| dp.pkg_root.clone());
                    if !canon_dp.starts_with(&canon_dir) && !external_dep_roots.contains(&canon_dp)
                    {
                        external_dep_roots.push(canon_dp);
                    }
                }
                source_roots = package_source_roots(&canon_dir, &cfg.root_pkg);
                root_pkg_opt = Some(cfg.root_pkg);
            }
            Err(_) => {
                config_failed = true;
            }
        }
        match compute_project_dependent_closure_inner(&canon_dir, &[], false, true) {
            Ok(closure) => {
                if let Some(ref dag) = closure.dag {
                    for (m, n) in &dag.nodes {
                        protected_module_names.insert(m.clone());
                        for d in &n.direct_dag_deps {
                            protected_module_names.insert(d.clone());
                        }
                        for d in &n.expected_all_deps {
                            protected_module_names.insert(d.clone());
                        }
                        for imp in &n.import_specs {
                            protected_module_names.insert(imp.module.clone());
                        }
                        let cp = n
                            .src_path
                            .canonicalize()
                            .unwrap_or_else(|_| n.src_path.clone());
                        protected_lean_paths.insert(cp);
                    }
                }
                closure_opt = Some(closure);
            }
            Err(_) => {
                dag_closure_failed = true;
            }
        }
    }
    let closure_failed = config_failed || dag_closure_failed;

    let (changed_lean_files, changed_lake_inputs) = collect_changed_project_files_since_rev(
        &canon_dir,
        &changed_from,
        &external_dep_roots,
        &protected_lean_paths,
        &protected_module_names,
        &source_roots,
        root_pkg_opt.as_ref(),
        closure_failed,
    )?;

    let mut changed_files: Vec<String> = changed_lake_inputs
        .iter()
        .chain(changed_lean_files.iter())
        .cloned()
        .collect();
    changed_files.sort();
    changed_files.dedup();

    let mut affected_modules_set: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut affected_files_set: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut direct_deps_set: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut trans_deps_set: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut pruned_deps_set: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut file_reports: Vec<ImpactReport> = Vec::new();
    let force_full = config_failed
        || !changed_lake_inputs.is_empty()
        || (dag_closure_failed && !changed_lean_files.is_empty());
    let mut full_project_invalidated = force_full;

    if force_full {
        full_project_invalidated = true;
        let fallback_roots: Vec<PathBuf> = if source_roots.is_empty() {
            vec![canon_dir.clone()]
        } else {
            source_roots.clone()
        };
        let mut best_closure = None;
        if has_lake_config(&canon_dir) {
            best_closure = closure_opt.take().or_else(|| {
                compute_project_dependent_closure_inner(&canon_dir, &[], false, false).ok()
            });
            if let Some(ref closure) = best_closure {
                if let Some(ref dag) = closure.dag {
                    for (m, n) in &dag.nodes {
                        affected_modules_set.insert(m.clone());
                        if crate::module_builder::path_in_project(&canon_dir, &n.src_path) {
                            if let Ok(rel) = n.src_path.strip_prefix(&canon_dir) {
                                affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                            }
                        }
                    }
                }
                for (m, s) in &closure.standalone_all {
                    affected_modules_set.insert(m.clone());
                    if crate::module_builder::path_in_project(&canon_dir, &s.src_path) {
                        if let Ok(rel) = s.src_path.strip_prefix(&canon_dir) {
                            affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                        }
                    }
                }
            }
        }
        // When no full DAG was built (e.g. uncloned `.lake/packages` git deps or deleted imported
        // module), `discover_standalone_project_modules` skips root `lean_lib`/`lean_exe` files;
        // enumerate root targets and surviving project `.lean` files directly so full-project
        // invalidation never under-approximates `affected_modules`/`affected_files`/`cone_arg`.
        if best_closure
            .as_ref()
            .and_then(|c| c.dag.as_ref())
            .is_none()
        {
            if let Some(ref pkg) = root_pkg_opt {
                for lib in &pkg.libs {
                    if let Ok(mods) = crate::module_builder::expand_lib_configured_modules(pkg, lib)
                    {
                        for (m, p) in mods {
                            affected_modules_set.insert(m);
                            let cp = p.canonicalize().unwrap_or(p);
                            if crate::module_builder::path_in_project(&canon_dir, &cp) {
                                if let Ok(rel) = cp.strip_prefix(&canon_dir) {
                                    let rel_s = rel.to_string_lossy().replace('\\', "/");
                                    if !rel_s.is_empty() && !has_dot_lake_or_git_component(&rel_s) {
                                        affected_files_set.insert(rel_s);
                                    }
                                }
                            }
                        }
                    }
                }
                for exe in &pkg.exes {
                    if exe.root.is_empty() {
                        continue;
                    }
                    if let Some(spec) =
                        crate::module_builder::resolve_module_in_package(pkg, true, &exe.root)
                    {
                        affected_modules_set.insert(spec.module_name);
                        let cp = spec.src_path.canonicalize().unwrap_or(spec.src_path);
                        if crate::module_builder::path_in_project(&canon_dir, &cp) {
                            if let Ok(rel) = cp.strip_prefix(&canon_dir) {
                                let rel_s = rel.to_string_lossy().replace('\\', "/");
                                if !rel_s.is_empty() && !has_dot_lake_or_git_component(&rel_s) {
                                    affected_files_set.insert(rel_s);
                                }
                            }
                        }
                    }
                }
            }
            for p in super::collect_project_lean_files(&canon_dir, false, None) {
                let cp = p.canonicalize().unwrap_or(p);
                let Ok(rel) = cp.strip_prefix(&canon_dir) else {
                    continue;
                };
                let rel_s = rel.to_string_lossy().replace('\\', "/");
                if rel_s.is_empty() || has_dot_lake_or_git_component(&rel_s) {
                    continue;
                }
                affected_files_set.insert(rel_s);
                for root in &fallback_roots {
                    if let Ok(r) = cp.strip_prefix(root) {
                        let m = crate::module_builder::rel_slash_to_module_name(&r.with_extension("").to_string_lossy());
                        if !m.is_empty() {
                            affected_modules_set.insert(m);
                            break;
                        }
                    }
                }
            }
        }
        for lf in &changed_lean_files {
            let abs = canon_dir.join(lf);
            if abs.is_file() {
                affected_files_set.insert(lf.clone());
            }
            for root in &fallback_roots {
                if let Ok(r) = abs.strip_prefix(root) {
                    let m = crate::module_builder::rel_slash_to_module_name(&r.with_extension("").to_string_lossy());
                    if !m.is_empty() {
                        affected_modules_set.insert(m);
                        break;
                    }
                }
            }
        }
    } else {
        let mut deleted_lean_files: Vec<String> = Vec::new();
        for rel in &changed_lean_files {
            let abs = canon_dir.join(rel);
            if abs.is_file() {
                let rep = compute_impact_report_with_options(
                    abs,
                    Some(canon_dir.clone()),
                    Some(changed_from.clone()),
                    decl_cone,
                )?;
                for m in &rep.affected_modules {
                    affected_modules_set.insert(m.clone());
                }
                for f in &rep.affected_files {
                    affected_files_set.insert(f.clone());
                }
                for d in &rep.direct_dependents {
                    direct_deps_set.insert(d.clone());
                }
                for d in &rep.transitive_dependents {
                    trans_deps_set.insert(d.clone());
                }
                for d in &rep.pruned_dependents {
                    pruned_deps_set.insert(d.clone());
                }
                file_reports.push(rep);
            } else {
                deleted_lean_files.push(rel.clone());
            }
        }
        if !deleted_lean_files.is_empty() && has_lake_config(&canon_dir) {
            let closure = compute_project_dependent_closure_inner(
                &canon_dir,
                &deleted_lean_files,
                false,
                true,
            )?;
            let mut mod_to_path: HashMap<String, PathBuf> = HashMap::new();
            if let Some(ref dag) = closure.dag {
                for (m, n) in &dag.nodes {
                    mod_to_path.insert(m.clone(), n.src_path.clone());
                }
            }
            for (m, s) in &closure.standalone_all {
                mod_to_path
                    .entry(m.clone())
                    .or_insert_with(|| s.src_path.clone());
            }
            if !closure.deleted_modules.is_empty() {
                // Deleting a project module cannot be represented by `--cone` alone (the deleted
                // module is absent from the new DAG and globbed libraries change membership).
                full_project_invalidated = true;
                for m in &closure.deleted_modules {
                    affected_modules_set.insert(m.clone());
                }
                if let Some(ref dag) = closure.dag {
                    for (m, n) in &dag.nodes {
                        affected_modules_set.insert(m.clone());
                        if crate::module_builder::path_in_project(&canon_dir, &n.src_path) {
                            if let Ok(rel) = n.src_path.strip_prefix(&canon_dir) {
                                affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                            }
                        }
                    }
                }
                for (m, s) in &closure.standalone_all {
                    affected_modules_set.insert(m.clone());
                    if crate::module_builder::path_in_project(&canon_dir, &s.src_path) {
                        if let Ok(rel) = s.src_path.strip_prefix(&canon_dir) {
                            affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                        }
                    }
                }
            }
            if let Some(ref mods) = closure.dag_modules {
                for m in mods {
                    affected_modules_set.insert(m.clone());
                    trans_deps_set.insert(m.clone());
                    if let Some(p) = mod_to_path
                        .get(m)
                        .filter(|p| crate::module_builder::path_in_project(&canon_dir, p))
                    {
                        if let Ok(rel) = p.strip_prefix(&canon_dir) {
                            affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                        }
                    }
                }
            }
            for s in &closure.standalone_modules {
                affected_modules_set.insert(s.module_name.clone());
                trans_deps_set.insert(s.module_name.clone());
                if crate::module_builder::path_in_project(&canon_dir, &s.src_path) {
                    if let Ok(rel) = s.src_path.strip_prefix(&canon_dir) {
                        affected_files_set.insert(rel.to_string_lossy().replace('\\', "/"));
                    }
                }
            }
        }
        // Any module affected by at least one changed file is not pruned overall.
        for m in &affected_modules_set {
            pruned_deps_set.remove(m);
        }
    }

    let affected_modules: Vec<String> = affected_modules_set.into_iter().collect();
    let affected_files: Vec<String> = affected_files_set.into_iter().collect();
    let direct_dependents: Vec<String> = direct_deps_set.into_iter().collect();
    let transitive_dependents: Vec<String> = trans_deps_set.into_iter().collect();
    let pruned_dependents: Vec<String> = pruned_deps_set.into_iter().collect();
    let cone_arg = affected_modules.join(",");

    Ok(DiffImpactReport {
        base_rev: changed_from,
        project_dir: canon_dir.display().to_string(),
        full_project_invalidated,
        changed_files,
        changed_lean_files,
        changed_lake_inputs,
        affected_modules,
        affected_files,
        direct_dependents,
        transitive_dependents,
        pruned_dependents,
        cone_arg,
        file_reports,
    })
}

pub fn run_impact_changed_from_command(
    json: bool,
    changed_from: String,
    project_dir: Option<PathBuf>,
) -> Result<()> {
    run_impact_changed_from_command_with_options(json, changed_from, project_dir, false)
}

pub fn run_impact_changed_from_command_with_options(
    json: bool,
    changed_from: String,
    project_dir: Option<PathBuf>,
    decl_cone: bool,
) -> Result<()> {
    let report =
        compute_changed_from_impact_report_with_options(changed_from, project_dir, decl_cone)?;
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!(
            "[turbo-lean] impact --changed-from {}: {} changed files ({} .lean, {} Lake inputs) -> {} affected modules (full_project_invalidated={})",
            report.base_rev,
            report.changed_files.len(),
            report.changed_lean_files.len(),
            report.changed_lake_inputs.len(),
            report.affected_modules.len(),
            report.full_project_invalidated
        );
        if !report.affected_modules.is_empty() {
            println!("  affected_modules: {}", report.affected_modules.join(", "));
        }
    }
    Ok(())
}
