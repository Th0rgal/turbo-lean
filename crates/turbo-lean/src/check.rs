//! Incremental theorem-level (`--decl`), file-level, and directory-wide (`check <dir>`)
//! verification with `/dev/shm` stat-split singleflight, local Zygote CoW prefix reuse,
//! and cross-file coalesced shard batching.

mod diagnostics;
mod directory;
mod identity;
mod remote;
mod single_decl;
mod single_file;
#[cfg(test)]
mod tests;

use anyhow::{Context, Result};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::process::Command;
use std::time::Instant;

use crate::db;
use crate::db::TurboStore;
use crate::lake_build::{
    collect_lean_files, compact_split_for_shm_cache, compute_imported_olean_interface_hashes,
    compute_single_stat_hash, detect_toolchain, shm_file_splits_dir, split_and_audit_cached,
    ShmCachedFileSplit,
};
use crate::pr_verify::{try_fast_split_single_file, try_fast_split_single_file_from_path};
use crate::splitter::{self, split_lean_source};

pub use diagnostics::{
    extract_goal_state, extract_mismatch_diagnostics, lean4_error_hints, truncate_at_char_boundary,
};
pub(crate) use identity::{
    confirm_decl_identity, confirm_decl_identity_with_budget,
    confirm_file_decl_identities_with_budget, confirm_file_decl_identities_with_extra_dirs,
    create_readonly_private_file, freeze_private_dir, resolve_scope_identities, stage_isolated_module_artifacts,
    thaw_private_dir_tree, verified_private_temp_scratch_base, PrivateScratchDir,
};
#[cfg(test)]
pub(crate) use identity::{
    confirm_decl_identity_with_trust, create_private_file, read_single_isolated_olean,
};
pub use remote::try_stateless_remote_check;
use single_decl::store_has_provenanced_subshard;
#[cfg(test)]
pub(crate) use single_decl::{compute_fission_store_key, compute_fission_store_key_with_args};

use directory::check_directory;
use remote::resolve_check_project_and_target;
use single_decl::check_single_decl;
use single_file::check_single_file;

/// The project directory `turbo-lean check <file>` runs in: `--project-dir`, or, when that is
/// the default `.`, the Lean project containing `file`.
pub(crate) fn check_project_dir(file: &Path, project_dir: &Path) -> PathBuf {
    resolve_check_project_and_target(file, project_dir).0
}

/// Cheap static gates run before the proof worker build, import hydration and replay (#815):
/// a project with a lakefile whose target imports anything must resolve its Lake config (the
/// import freshness gate needs it anyway), and `--decl` must name a declaration of the file or
/// of its workspace imports. Anything the splitter cannot decide (ambiguous scopes) is left to
/// the full check, so this only rejects what `check` would reject after the replay.
pub(crate) fn check_static_preflight(
    file: &Path,
    project_dir: &Path,
    decl: Option<&str>,
) -> Result<()> {
    let (canon_dir, resolved_file) = resolve_check_project_and_target(file, project_dir);
    let Ok(src) = fs::read_to_string(&resolved_file) else {
        return Ok(());
    };
    let split = split_lean_source(&src, &[]);
    let has_lakefile = ["lakefile.lean", "lakefile.toml"]
        .iter()
        .any(|name| canon_dir.join(name).is_file());
    if has_lakefile
        && !crate::module_builder::parse_header_imports(&split.imports_header).is_empty()
    {
        crate::module_builder::resolve_project_config(&canon_dir).with_context(|| {
            format!(
                "Failed to resolve Lean options and workspace configuration in {}",
                canon_dir.display()
            )
        })?;
    }
    let Some(target) = decl else {
        return Ok(());
    };
    let in_file = splitter::find_decl_shard_index(&split.shards, target);
    if split.has_ambiguous_scope || !matches!(in_file, Ok(None)) {
        return Ok(());
    }
    let mut needs_lean = false;
    let imported =
        resolve_workspace_imported_decl_submodule(&canon_dir, &resolved_file, target, |_, _, _| {
            needs_lean = true;
            anyhow::bail!("deferred to the full check")
        });
    if needs_lean || !matches!(imported, Ok(None)) {
        return Ok(());
    }
    anyhow::bail!(decl_not_found_message(target, file, &split.shards))
}

/// The `--decl` miss error, with up to 3 nearby declaration names of the file: a name that
/// differs by leading namespaces (`Nat.add_comm` / `Chapter2.Nat.add_comm`), then the same last
/// component, then the smallest edit distance of the last component.
pub(crate) fn decl_not_found_message(
    target: &str,
    file: &Path,
    shards: &[splitter::TheoremShard],
) -> String {
    let last = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
    let bare = target.trim_start_matches("_root_.");
    let target_last = last(bare);
    let max_distance = 2 + (target_last.chars().count() / 3).max(1);
    let mut ranked: Vec<(usize, &str)> = shards
        .iter()
        .map(|shard| shard.decl_name())
        .filter_map(|name| {
            let rank = if name.ends_with(&format!(".{bare}")) || bare.ends_with(&format!(".{name}"))
            {
                0
            } else if last(name) == target_last {
                1
            } else {
                2 + edit_distance(&last(name), &target_last)
            };
            (rank <= max_distance).then_some((rank, name))
        })
        .collect();
    ranked.sort();
    ranked.dedup_by(|a, b| a.1 == b.1);
    ranked.truncate(3);
    let mut msg = format!(
        "Declaration `{target}` not found in {} (found {} theorem shards)",
        file.display(),
        shards.len()
    );
    if !ranked.is_empty() {
        let names: Vec<String> = ranked.iter().map(|(_, n)| format!("`{n}`")).collect();
        msg.push_str(&format!("; did you mean {}?", names.join(", ")));
    }
    msg
}

fn edit_distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut diag = row[0];
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let next = (diag + usize::from(ca != *cb))
                .min(row[j] + 1)
                .min(row[j + 1] + 1);
            diag = row[j + 1];
            row[j + 1] = next;
        }
    }
    row[b.len()]
}

pub(crate) fn make_shard_receipt_bytes(
    decl: &str,
    prefix_env_hash: &str,
    stmt_hash: &str,
    proof_hash: &str,
    verified_at: i64,
) -> Result<Vec<u8>> {
    make_attested_shard_receipt_bytes(
        decl,
        prefix_env_hash,
        stmt_hash,
        proof_hash,
        verified_at,
        None,
    )
}

pub(crate) fn make_attested_shard_receipt_bytes(
    decl: &str,
    prefix_env_hash: &str,
    stmt_hash: &str,
    proof_hash: &str,
    verified_at: i64,
    kernel_type_hash: Option<&str>,
) -> Result<Vec<u8>> {
    let mut obj = serde_json::json!({
        "decl": decl,
        "prefix_env_hash": prefix_env_hash,
        "stmt_hash": stmt_hash,
        "proof_hash": proof_hash,
        "verified_at": verified_at,
        "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
        "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION
    });
    if let Some(kth) = kernel_type_hash {
        obj["kernel_type_hash"] = serde_json::Value::String(kth.to_string());
    }
    Ok(serde_json::to_vec(&obj)?)
}

pub(super) fn write_shm_cached_split(
    st_path: &Path,
    split_key: String,
    src_blake3: String,
    split: &splitter::SplitResult,
    prefix_src: String,
    known_modified: bool,
    dep_hashes: Vec<String>,
) {
    // The ONE shm-split persist gate: every single-row writer funnels here, and the
    // slice writers (`Vec<ShmCachedFileSplit>` rows in `lake_build::cache`) apply the
    // same predicate inline. A degraded dep list's belt entry is unique to its call, so
    // a row stamped with it can never match a later read, only crowds the cache, and
    // shadows the healthy write a later run would make at the same key. The check that
    // produced the split still runs fail-closed; only its persist is skipped.
    if crate::lake_build::split_row_degraded(&dep_hashes, split.deps_degraded) {
        return;
    }
    let entry = ShmCachedFileSplit {
        split_key,
        src_blake3,
        split: compact_split_for_shm_cache(split),
        prefix_src,
        known_modified,
        dep_hashes,
    };
    if let Ok(bytes) = serde_json::to_vec(&entry) {
        let _ = crate::shm_cache::atomic_write_shm(st_path, &bytes);
    }
}

pub(super) fn cache_shm_stat_split_with_prefix(
    store: &TurboStore,
    canon_file: &Path,
    src_b3: &str,
    split: &splitter::SplitResult,
    prefix_src: String,
    dep_hashes: Vec<String>,
) {
    if let Ok(meta) = fs::metadata(canon_file) {
        let (ms, mn, sz) = TurboStore::extract_file_stat_tuple(&meta);
        let pk = canon_file.to_string_lossy();
        let st_hash = compute_single_stat_hash(&pk, ms, mn, sz);
        let st_path = shm_file_splits_dir(store).join(format!("st_{}.json", &st_hash[..24]));
        write_shm_cached_split(
            &st_path,
            TurboStore::compute_file_split_key_from_src_hash(src_b3),
            src_b3.to_string(),
            split,
            prefix_src,
            false,
            dep_hashes,
        );
    }
}

fn cache_shm_stat_split(
    store: &TurboStore,
    canon_file: &Path,
    active_src: &str,
    split: &splitter::SplitResult,
    dep_hashes: Vec<String>,
) {
    let src_b3 = blake3::hash(active_src.as_bytes()).to_hex().to_string();
    cache_shm_stat_split_with_prefix(store, canon_file, &src_b3, split, String::new(), dep_hashes);
}

fn default_parallel_jobs(jobs: Option<usize>) -> usize {
    match jobs {
        Some(j) => j.max(1),
        None => {
            let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
            if governor.is_low_memory_mode() {
                governor.recommended_parallel_workers(512)
            } else {
                std::thread::available_parallelism()
                    .map(|n| n.get())
                    .unwrap_or(4)
            }
            .max(1)
        }
    }
}

/// Execute `turbo-lean check` in-process and return the structured JSON value without printing to stdout.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_check_command_value(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
) -> Result<serde_json::Value> {
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        db_warm_on_open,
        false,
        false,
        false,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        false,
    )
}

/// Evaluate `turbo-lean check` in-process (`emit_stdout: false`) and return its JSON payload.
pub fn evaluate_check_command_value(
    store: &mut TurboStore,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
) -> Result<serde_json::Value> {
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        true,
        false,
        false,
        false,
        file,
        decl,
        project_dir,
        None,
        true,
        None,
        false,
    )
}

/// Execute `turbo-lean check` on a directory, a single file, or a specific `--decl` theorem.
#[allow(clippy::too_many_arguments)]
pub fn run_check_command(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
) -> Result<()> {
    run_check_command_with_options(
        store,
        db_warm_on_open,
        json_output,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        false,
        false,
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub fn run_check_command_with_opts(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    emit_olean: bool,
) -> Result<()> {
    run_check_command_with_options(
        store,
        db_warm_on_open,
        json_output,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        emit_olean,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn run_check_command_with_options(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    emit_olean: bool,
    allow_sorry: bool,
) -> Result<()> {
    // One top-level command, one Lake-input memo window.
    crate::module_builder::reset_lake_inputs_tag_memo();
    run_check_command_inner(
        store,
        db_warm_on_open,
        json_output,
        true,
        emit_olean,
        file,
        decl,
        project_dir,
        jobs,
        parallel_shards,
        remote_http,
        allow_sorry,
    )
    .map(|_| ())
}

fn prepare_check_imports(
    store: &mut TurboStore,
    root: &Path,
    file: &PathBuf,
    allow_sorry: bool,
    jobs: Option<usize>,
) -> Result<()> {
    let files = std::slice::from_ref(file);
    let build_missing = !crate::lake_build::worktree_auto_link_disabled(root)
        && crate::lake_build::has_lake_config(root);
    let result = crate::lake_build::ensure_project_imports_fresh_for_check_with_options(
        root, files, build_missing, jobs,
    ).and_then(|_| crate::module_builder::ensure_imported_oleans_replayed_with_options(
        store, root, files, allow_sorry,
    ));
    if result.is_err() && allow_sorry {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(root, files);
    }
    result.map(|_| ())
}

fn resolve_workspace_imported_decl_submodule(
    canon_dir: &Path,
    initial_file: &Path,
    target_decl: &str,
    mut resolve: impl FnMut(&Path, &str, &mut splitter::SplitResult) -> Result<()>,
) -> Result<Option<PathBuf>> {
    let Ok(initial_src) = fs::read_to_string(initial_file) else {
        return Ok(None);
    };
    // A matching short name is only a reason to ask Lean. Resolve all
    // plausible candidates before selecting a module or declaring a tie.
    let mut candidate = |file: &Path, src: &str, split: &mut splitter::SplitResult| -> Result<bool> {
        if split.has_ambiguous_scope {
            let target = splitter::host_name_components(target_decl.trim_start_matches("_root_."));
            if !split.shards.iter().any(|sh| {
                let name = splitter::host_name_components(sh.name.trim_start_matches("_root_."));
                name.ends_with(&target) || target.ends_with(&name)
            }) {
                return Ok(false);
            }
            resolve(file, src, split)?;
        }
        Ok(splitter::find_decl_shard_index(&split.shards, target_decl)?.is_some())
    };
    let mut initial_split = split_lean_source(&initial_src, &[]);
    if candidate(initial_file, &initial_src, &mut initial_split)? {
        return Ok(None);
    }
    let root_pkg_opt = crate::module_builder::optional_package_config(canon_dir)
        .ok()
        .flatten();
    let resolve_mod_src = |mod_name: &str| -> Option<PathBuf> {
        if mod_name == "Init" {
            return None;
        }
        if let Some(ref pkg) = root_pkg_opt {
            if let Some(spec) =
                crate::module_builder::resolve_module_in_package(pkg, true, mod_name)
            {
                if spec.src_path.is_file() {
                    return Some(spec.src_path);
                }
            }
        }
        let rel_slash = crate::module_builder::module_name_to_rel_slash(mod_name);
        crate::lake_build::resolve_project_lean_source(canon_dir, &rel_slash).or_else(|| {
            let direct = canon_dir.join(format!("{rel_slash}.lean"));
            direct.is_file().then_some(direct)
        })
    };

    let mut queue = std::collections::VecDeque::new();
    let mut visited = std::collections::HashSet::new();
    let initial_canon = initial_file
        .canonicalize()
        .unwrap_or_else(|_| initial_file.to_path_buf());
    visited.insert(initial_canon);
    for imp in crate::module_builder::parse_header_imports(&initial_split.imports_header) {
        if let Some(p) = resolve_mod_src(&imp) {
            let cp = p.canonicalize().unwrap_or_else(|_| p.clone());
            if visited.insert(cp) {
                queue.push_back(p);
            }
        }
    }

    let mut found = None;
    while let Some(cand_path) = queue.pop_front() {
        let Ok(cand_src) = fs::read_to_string(&cand_path) else {
            continue;
        };
        let mut cand_split = split_lean_source(&cand_src, &[]);
        if candidate(&cand_path, &cand_src, &mut cand_split)? {
            anyhow::ensure!(
                found.is_none(),
                "Ambiguous declaration `{target_decl}` in imported modules: {} and {}",
                found
                    .as_ref()
                    .map_or_else(String::new, |p: &PathBuf| p.display().to_string()),
                cand_path.display()
            );
            found = Some(cand_path.clone());
        }
        for imp in crate::module_builder::parse_header_imports(&cand_split.imports_header) {
            if let Some(p) = resolve_mod_src(&imp) {
                let cp = p.canonicalize().unwrap_or_else(|_| p.clone());
                if visited.insert(cp) {
                    queue.push_back(p);
                }
            }
        }
    }
    Ok(found)
}

fn file_suffix_after_prefix_is_comment_only(canon_file: &Path, prefix_len: usize) -> bool {
    let Ok(bytes) = fs::read(canon_file) else {
        return false;
    };
    if prefix_len >= bytes.len() {
        return true;
    }
    let Ok(suffix_str) = std::str::from_utf8(&bytes[prefix_len..]) else {
        return false;
    };
    splitter::strip_lean_comments(suffix_str).trim().is_empty()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_check_command_inner(
    store: &mut TurboStore,
    db_warm_on_open: bool,
    json_output: bool,
    emit_stdout: bool,
    emit_olean: bool,
    mut file: PathBuf,
    decl: Option<String>,
    project_dir: PathBuf,
    jobs: Option<usize>,
    parallel_shards: bool,
    remote_http: Option<String>,
    allow_sorry: bool,
) -> Result<serde_json::Value> {
    if emit_olean && decl.is_some() {
        anyhow::bail!(
            "`--emit-olean` cannot be combined with `--decl` (must check a full module file)"
        );
    }
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    let phase_timer = crate::phase_timing::active_phase_timer().unwrap_or_default();
    let _phase_guard = crate::phase_timing::activate_phase_timer(&phase_timer);
    let setup_started = Instant::now();
    check_static_preflight(&file, &project_dir, decl.as_deref())?;
    let _lifecycle = crate::zygote::lifecycle_lock(false)?;
    let t0 = phase_timer.started_at();
    let (canon_dir, mut resolved_file) = resolve_check_project_and_target(&file, &project_dir);
    // Every mode may refresh imports, purge artifacts or recheck dependents: check all
    // outputs those can touch before any of them, any elaboration, or any CAS write.
    crate::lake_build::validate_check_layout(&crate::lake_build::check_lake_root(&canon_dir, &resolved_file))?;
    crate::module_builder::try_project_lake_inputs_tag(&canon_dir)?;
    let toolchain = detect_toolchain(&canon_dir);
    let mut kernel_prov = crate::kernel::resolve_kernel_engine_in_workspace(
        crate::kernel::resolve_kernel_selection_from_env(None)?,
        &toolchain,
        emit_olean.then_some(canon_dir.as_path()),
    )?;

    if resolved_file.is_dir() && decl.is_none() {
        if emit_olean {
            anyhow::bail!(
                "`--emit-olean` requires a single `.lean` module file, not directory `{}`",
                resolved_file.display()
            );
        }
        phase_timer.record_span_since("setup", setup_started);
        return {
            let dir_res = check_directory(
                store,
                json_output,
                emit_stdout && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_dir,
                &toolchain,
                jobs,
                remote_http.as_deref(),
                allow_sorry,
            );
            if dir_res.is_err() && allow_sorry {
                let dir_files = collect_lean_files(&resolved_file);
                crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                    &canon_dir, &dir_files,
                );
            }
            let mut out_json = dir_res?;
            phase_timer.attach_to_json(&mut out_json);
            if emit_stdout && json_output {
                println!("{}", serde_json::to_string_pretty(&out_json)?);
            }
            Ok(out_json)
        };
    }

    if let Some(target_decl) = decl.as_deref() {
        if resolved_file.is_file() {
            if let Some(sub_path) =
                resolve_workspace_imported_decl_submodule(
                    &canon_dir, &resolved_file, target_decl, |path, src, sp| {
                        anyhow::ensure!(sp.hygiene.is_clean_or_deferred_to_kernel_gate()
                            || (allow_sorry && sp.hygiene.is_clean_modulo_sorry()),
                            "Uncertifiable extension module {}", path.display());
                        prepare_check_imports(store, &canon_dir, &path.canonicalize()?, allow_sorry, jobs)?;
                        resolve_scope_identities(src, &mut sp.shards, &canon_dir, path, false, allow_sorry, &[], Some(t0))?;
                        Ok(())
                    },
                )?
            {
                file = sub_path
                    .strip_prefix(&canon_dir)
                    .map(PathBuf::from)
                    .unwrap_or_else(|_| sub_path.clone());
                resolved_file = sub_path;
            }
        }
    }

    let canon_resolved_initial = resolved_file
        .canonicalize()
        .unwrap_or_else(|_| resolved_file.clone());
    phase_timer.record_span_since("setup", setup_started);
    if canon_resolved_initial.is_file() && !emit_olean {
        crate::lake_build::ensure_no_statement_changes_for_check(&canon_dir, &resolved_file)?;
    }
    if canon_resolved_initial.is_file() {
        let hygiene_started = Instant::now();
        if !allow_sorry {
            let hygiene = crate::module_builder::load_source_analysis_cached(&canon_resolved_initial)
                .map(|an| an.hygiene.clone())
                .or_else(|_| crate::module_builder::load_source_hygiene_cached(&canon_resolved_initial))
                .or_else(|_| {
                    let s = fs::read_to_string(&canon_resolved_initial)?;
                    Ok::<_, anyhow::Error>(splitter::audit_hygiene(&splitter::strip_lean_comments(&s)))
                })?;
            if !hygiene.is_clean_or_deferred_to_kernel_gate() {
                let source = fs::read_to_string(&canon_resolved_initial)?;
                let violations = if let Some(target) = decl.as_deref() {
                    let split = split_lean_source(&source, &[]);
                    if split.has_ambiguous_scope {
                        hygiene.disallowed_items()
                    } else if let Some(idx) = splitter::find_decl_shard_index(&split.shards, target)? {
                        let cone = single_decl::audited_cone_source(&source, &split.shards[idx])?;
                        splitter::audit_hygiene(&splitter::strip_lean_comments(&cone))
                            .disallowed_items()
                    } else {
                        Vec::new()
                    }
                } else {
                    hygiene.disallowed_items()
                };
                let violations: Vec<_> = violations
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
                    "Soundness hygiene violation in {}: {}",
                    file.display(),
                    violations.join(", ")
                );
            }
        }
        phase_timer.record_span_since("split_and_hygiene", hygiene_started);
        let import_started = Instant::now();
        crate::phase_timing::set_check_activity("refreshing upstream imports");
        prepare_check_imports(store, &canon_dir, &canon_resolved_initial, allow_sorry, jobs)?;
        crate::phase_timing::set_check_activity("");
        phase_timer.record_span_since("import_refresh", import_started);
    }
    let _lean_phase = crate::zygote::LeanPhaseGuard::start();
    let split_started = Instant::now();
    let file_stat_tuple: Option<(i64, i64, i64)> = fs::metadata(&canon_resolved_initial)
        .ok()
        .map(|m| TurboStore::extract_file_stat_tuple(&m));

    let splits_dir = shm_file_splits_dir(store);
    let st_paths_opt = file_stat_tuple.map(|(ms, mn, sz)| {
        let pk = canon_resolved_initial.to_string_lossy();
        let st_hash = compute_single_stat_hash(&pk, ms, mn, sz);
        let st_path = splits_dir.join(format!("st_{}.json", &st_hash[..24]));
        let lock_path = splits_dir.join(format!("st_{}.lock", &st_hash[..24]));
        (st_path, lock_path)
    });

    let disk_spill_dir = store.root.join("disk_spill");
    let read_valid_stat_split = |st_path: &Path| -> Option<ShmCachedFileSplit> {
        crate::shm_cache::read_shm_or_disk_spill(st_path, Some(&disk_spill_dir))
            .and_then(|bytes| serde_json::from_slice::<ShmCachedFileSplit>(&bytes).ok())
            .filter(|c| {
                compute_imported_olean_interface_hashes(&c.split.imports_header, &canon_dir, None)
                    == c.dep_hashes
                    && (!c.src_blake3.is_empty()
                        || (!c.prefix_src.is_empty()
                            && file_suffix_after_prefix_is_comment_only(
                                &canon_resolved_initial,
                                c.prefix_src.len(),
                            )))
            })
    };
    let mut stat_cached_entry = st_paths_opt
        .as_ref()
        .and_then(|(st_path, _)| read_valid_stat_split(st_path));

    let mut held_split_lock: Option<crate::shm_cache::FlockGuard> = None;
    if stat_cached_entry.is_none() {
        if let Some((ref st_path, ref lock_path)) = st_paths_opt {
            if let Ok(Some(g)) = crate::shm_cache::acquire_flock(lock_path, true, true) {
                held_split_lock = Some(g);
            } else if let Ok(_sh) = crate::shm_cache::acquire_flock(lock_path, false, false) {
                stat_cached_entry = read_valid_stat_split(st_path);
            }
        }
    }

    let mut known_modified_vs_head = false;
    let (mut src, mut cached_file_blake3, mut split, single_split_hits) = if let Some(c) =
        stat_cached_entry
    {
        known_modified_vs_head = c.known_modified;
        let cb3 = (!c.src_blake3.is_empty()).then_some(c.src_blake3);
        (c.prefix_src, cb3, c.split, 1usize)
    } else if let Some((pref_src, fast_sp, 0, fast_deps)) = file_stat_tuple
        .filter(|(_, _, sz)| *sz > 64 * 1024)
        .and_then(|(_, _, sz)| {
            try_fast_split_single_file_from_path(
                store,
                &canon_dir,
                &canon_resolved_initial,
                sz,
                &toolchain,
            )
        })
        .filter(|(pref_src, _, _, _)| {
            file_suffix_after_prefix_is_comment_only(&canon_resolved_initial, pref_src.len())
        })
    {
        known_modified_vs_head = true;
        if let Some((ref st_path, _)) = st_paths_opt {
            // Through the ONE shm-split persist gate, like every other writer: a direct
            // row mint here would persist a degraded dep list or split that the funnel's
            // degrade skip exists to keep out of the store.
            write_shm_cached_split(
                st_path,
                String::new(),
                String::new(),
                &fast_sp,
                pref_src.clone(),
                true,
                fast_deps,
            );
        }
        (pref_src, None, fast_sp, 0usize)
    } else {
        let mut loaded_src = fs::read_to_string(&resolved_file)
            .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
        let dep_hashes = compute_imported_olean_interface_hashes(&loaded_src, &canon_dir, None);
        let mut opt_src_b3: Option<String> = None;
        let (sp, hits) = if loaded_src.len() <= 64 * 1024 {
            let sp = split_lean_source(&loaded_src, &dep_hashes);
            let src_b3 = blake3::hash(loaded_src.as_bytes()).to_hex().to_string();
            if let Some((ref st_path, _)) = st_paths_opt {
                write_shm_cached_split(
                    st_path,
                    TurboStore::compute_file_split_key_from_src_hash(&src_b3),
                    src_b3.clone(),
                    &sp,
                    String::new(),
                    false,
                    dep_hashes.clone(),
                );
            }
            opt_src_b3 = Some(src_b3);
            (sp, usize::from(db_warm_on_open))
        } else if let Some(fast_res) = try_fast_split_single_file(
            store,
            &canon_dir,
            &canon_resolved_initial,
            &loaded_src,
            &toolchain,
            &dep_hashes,
        )
        .filter(|(_, _, cur_prefix_len)| {
            *cur_prefix_len >= loaded_src.len()
                || splitter::strip_lean_comments(&loaded_src[*cur_prefix_len..])
                    .trim()
                    .is_empty()
        }) {
            if fast_res.1 == 0 {
                known_modified_vs_head = true;
            }
            if let Some((ref st_path, _)) = st_paths_opt {
                let (src_b3, pref_src) = if fast_res.1 > 0 {
                    (
                        blake3::hash(loaded_src.as_bytes()).to_hex().to_string(),
                        String::new(),
                    )
                } else {
                    (String::new(), loaded_src[..fast_res.2].to_string())
                };
                if !src_b3.is_empty() {
                    opt_src_b3 = Some(src_b3.clone());
                }
                let split_key = if src_b3.is_empty() {
                    String::new()
                } else {
                    TurboStore::compute_file_split_key_from_src_hash(&src_b3)
                };
                write_shm_cached_split(
                    st_path,
                    split_key,
                    src_b3,
                    &fast_res.0,
                    pref_src,
                    fast_res.1 == 0,
                    dep_hashes.clone(),
                );
            }
            if fast_res.2 > 0 && fast_res.2 < loaded_src.len() {
                loaded_src.truncate(fast_res.2);
            }
            (fast_res.0, fast_res.1)
        } else {
            let src_b3 = blake3::hash(loaded_src.as_bytes()).to_hex().to_string();
            let split_key =
                crate::lake_build::compute_file_split_key_with_deps(&src_b3, &dep_hashes);
            let fk_path = crate::lake_build::shm_file_splits_dir(store)
                .join(format!("fk_{}.json", &split_key[..24]));
            let (sp, hits) = if let Some(sp) = crate::shm_cache::read_staging_nofollow(&fk_path)
                .and_then(|b| serde_json::from_slice::<splitter::SplitResult>(&b).ok())
            {
                (sp, 1usize)
            } else {
                let (mut single_parsed, hits) =
                    split_and_audit_cached(store, &[(resolved_file.clone(), loaded_src.clone())])?;
                (
                    single_parsed
                        .pop()
                        .map(|(_, _, sp)| sp)
                        .unwrap_or_else(|| split_lean_source(&loaded_src, &dep_hashes)),
                    hits,
                )
            };
            if let Some((ref st_path, _)) = st_paths_opt {
                write_shm_cached_split(
                    st_path,
                    split_key,
                    src_b3.clone(),
                    &sp,
                    String::new(),
                    false,
                    dep_hashes.clone(),
                );
            }
            opt_src_b3 = Some(src_b3);
            (sp, hits)
        };
        (loaded_src, opt_src_b3, sp, hits)
    };

    drop(held_split_lock);
    phase_timer.record_span_since("split_and_hygiene", split_started);

    let decl_mode = decl.is_some();
    let res_or_err: Result<serde_json::Value> = (|| {
        if let Some(target_decl) = decl.as_deref().filter(|_| !split.has_ambiguous_scope) {
            check_single_decl(
                store,
                db_warm_on_open,
                json_output,
                emit_stdout && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_resolved_initial,
                &canon_dir,
                &toolchain,
                target_decl,
                src,
                &mut cached_file_blake3,
                &mut split,
                known_modified_vs_head,
                single_split_hits,
                remote_http.as_deref(),
                allow_sorry,
            )
        } else {
            if emit_olean {
                anyhow::ensure!(
                    !allow_sorry,
                    "`--emit-olean` cannot be combined with `--allow-sorry`"
                );
            }
            let defer_con_leche_shards = emit_olean && kernel_prov.shard_cache_digest().is_some();
            let mut deferred_shards: Vec<single_file::DeferredShardPublish> = Vec::new();
            let mut out_json = check_single_file(
                store,
                db_warm_on_open,
                json_output,
                emit_stdout && !emit_olean && !json_output,
                &kernel_prov,
                &t0,
                &file,
                &resolved_file,
                &canon_resolved_initial,
                &canon_dir,
                &toolchain,
                &mut src,
                cached_file_blake3.as_deref(),
                &split,
                single_split_hits,
                jobs,
                parallel_shards,
                remote_http.as_deref(),
                allow_sorry,
                defer_con_leche_shards.then_some(&mut deferred_shards),
                decl.as_deref(),
            )?;
            if emit_olean {
                let emit_olean_started = Instant::now();
                anyhow::ensure!(
                    !crate::lake_build::worktree_auto_link_disabled(&canon_dir),
                    "Worktree opt-out prevents `--emit-olean` from writing `.lake/build` artifacts in {}",
                    canon_dir.display()
                );
                anyhow::ensure!(
                    split.hygiene.is_clean_for_certification(),
                    "Refusing `--emit-olean` for `{}`: source is not clean for certification (contains sorry/axiom/weakening directives)",
                    file.display()
                );
                let cfg = crate::module_builder::resolve_project_config(&canon_dir).with_context(
                    || {
                        format!(
                            "`--emit-olean` requires a valid Lake workspace in {}",
                            canon_dir.display()
                        )
                    },
                )?;
                let (target_spec, mod_spec) =
                    crate::module_builder::resolve_lean_file_to_workspace_target(
                        &cfg,
                        &canon_resolved_initial,
                    )
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "`--emit-olean` could not resolve `{}` to a Lake library/executable module in `{}`",
                            file.display(),
                            canon_dir.display()
                        )
                    })?;
                let olean_path = mod_spec.build_lib_lean_dir.join(format!(
                    "{}.olean",
                    crate::module_builder::module_name_to_rel_slash(&mod_spec.module_name)
                ));
                crate::lake_build::recheck_dependents_if_nonlocal(
                    store,
                    &canon_dir,
                    &resolved_file,
                )?;
                // Re-run `build_project_modules_native` after any Lake dependent refresh so the target's
                // `.turbo_verified_sources.json` entry (`kernel_audited = true` + exact `.olean` digest)
                // stays synchronized with the final on-disk artifact set.
                let build_rep = crate::module_builder::build_project_modules_native(
                    store,
                    &canon_dir,
                    std::slice::from_ref(&target_spec),
                    "trusted",
                    1,
                    false,
                    true,
                    None,
                )?;
                let built_count = build_rep.modules_compiled
                    + build_rep.modules_cached
                    + build_rep.modules_up_to_date_reused;
                if build_rep.modules_total == 0 || built_count != build_rep.modules_total {
                    anyhow::bail!(
                        "`--emit-olean` target `{}` resolved an incomplete module build ({}/{} modules materialized)",
                        target_spec,
                        built_count,
                        build_rep.modules_total
                    );
                }
                let (_, emitted_gh) =
                    crate::module_builder::read_olean_header_version_and_githash_confined(
                        &mod_spec.pkg_root,
                        &olean_path,
                    )
                    .ok_or_else(|| {
                        anyhow::anyhow!(
                            "`--emit-olean` failed to materialize confined regular `.olean` artifact at `{}`",
                            olean_path.display()
                        )
                    })?;
                let exp_gh = cfg.lean_githash.trim();
                if !exp_gh.is_empty()
                    && exp_gh != "lean-not-installed"
                    && !emitted_gh.eq_ignore_ascii_case(exp_gh)
                {
                    anyhow::bail!(
                        "`--emit-olean` emitted `.olean` githash `{}` != active compiler `{}` at `{}`",
                        emitted_gh,
                        exp_gh,
                        olean_path.display()
                    );
                }
                if matches!(
                    kernel_prov.kernel_engine,
                    crate::kernel::ResolvedKernelEngine::ConLeche
                        | crate::kernel::ResolvedKernelEngine::Both
                ) {
                    let (lp, _ldp) = crate::module_builder::try_build_lean_search_path(&cfg, false)?;
                    let search_paths: Vec<PathBuf> = std::env::split_paths(&lp)
                        .filter(|p| !p.as_os_str().is_empty())
                        .collect();
                    let ctx_label = format!("`--emit-olean` module `{}`", mod_spec.module_name);
                    match crate::kernel::verify_and_run_con_leche_olean(
                        &kernel_prov,
                        &search_paths,
                        std::slice::from_ref(&mod_spec.module_name),
                        &[],
                        None,
                        None,
                        &ctx_label,
                    )? {
                        crate::kernel::ConLecheExecutionOutcome::Accepted(_) => {
                            if !deferred_shards.is_empty() {
                                let batch_items: Vec<(String, String, Vec<u8>, i64)> =
                                    deferred_shards
                                        .into_iter()
                                        .map(|d| (d.con_leche_key, d.decl_name, d.receipt, d.dur_ms))
                                        .collect();
                                store.batch_publish_theorem_shards(
                                    &toolchain,
                                    "trusted",
                                    &batch_items,
                                )?;
                            }
                        }
                        crate::kernel::ConLecheExecutionOutcome::FallbackToStandard {
                            downgraded,
                            ..
                        } => {
                            // Standard Lean kernel already built and verified the emitted `.olean`.
                            // Publish deferred shards ONLY under their `Standard` keys (`digest = None`),
                            // never under the declined `con-leche` key (kills M7).
                            kernel_prov = downgraded;
                            kernel_prov.insert_json_fields(&mut out_json);
                            if !deferred_shards.is_empty() {
                                let batch_items: Vec<(String, String, Vec<u8>, i64)> =
                                    deferred_shards
                                        .into_iter()
                                        .map(|d| (d.standard_key, d.decl_name, d.receipt, d.dur_ms))
                                        .collect();
                                store.batch_publish_theorem_shards(
                                    &toolchain,
                                    "trusted",
                                    &batch_items,
                                )?;
                            }
                        }
                    }
                } else if matches!(
                    kernel_prov.kernel_engine,
                    crate::kernel::ResolvedKernelEngine::Alien | crate::kernel::ResolvedKernelEngine::BothAlien
                ) {
                    let (lp, _) = crate::module_builder::try_build_lean_search_path(&cfg, false)?;
                    let search_paths: Vec<PathBuf> = std::env::split_paths(&lp).collect();
                    crate::kernel::verify_and_run_alien_olean(
                        &mut kernel_prov, Some(&canon_dir), &search_paths, std::slice::from_ref(&mod_spec.module_name),
                        None, &format!("`--emit-olean` module `{}`", mod_spec.module_name),
                    )?;
                    // The deferred hand-off's honesty: the verifier reported its
                    // receipts as persisted on the promise that THIS caller publishes
                    // the deferred shards (the deferral fires for every engine whose
                    // shard_cache_digest is Some, the alien engines included), and the
                    // alien arms never publish — their receipts would need keys under
                    // the alien digest, a publish shape nothing defines yet. Overwrite
                    // the claim with what happened; the shards verify again next run.
                    if !deferred_shards.is_empty() {
                        note_receipts_persisted(&mut out_json, false, None);
                    }
                }
                let total_ms = t0.elapsed().as_millis() as i64;
                if let Some(obj) = out_json.as_object_mut() {
                    obj.insert("olean_emitted".to_string(), serde_json::json!(true));
                    obj.insert(
                        "olean_path".to_string(),
                        serde_json::json!(olean_path.display().to_string()),
                    );
                    obj.insert(
                        "module_name".to_string(),
                        serde_json::json!(mod_spec.module_name),
                    );
                    obj.insert(
                        "olean_cached".to_string(),
                        serde_json::json!(
                            build_rep.modules_cached > 0 && build_rep.modules_compiled == 0
                        ),
                    );
                    if let Some(ref posture) = build_rep.transitive_csimp_posture_digest {
                        obj.insert(
                            "transitive_csimp_posture_digest".to_string(),
                            serde_json::json!(posture),
                        );
                    }
                    obj.insert("elapsed_ms".to_string(), serde_json::json!(total_ms));
                }
                phase_timer.record_span_since("emit_olean", emit_olean_started);
                if emit_stdout && !json_output {
                    println!(
                        "[turbo-lean] VERIFIED & EMITTED OLEAN {} -> {} ({} ms)",
                        file.display(),
                        olean_path.display(),
                        total_ms
                    );
                }
            }
            Ok(out_json)
        }
    })();
    let decl_with_sorry_siblings = decl_mode && split.hygiene.has_sorry;
    if res_or_err.is_err() && (allow_sorry || decl_with_sorry_siblings) {
        crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
            &canon_dir,
            std::slice::from_ref(&canon_resolved_initial),
        );
    }
    let mut res = res_or_err?;
    if !emit_olean {
        let recheck_started = Instant::now();
        let recheck_res = crate::lake_build::recheck_dependents_if_nonlocal_for_check(
            store,
            &canon_dir,
            &resolved_file,
            allow_sorry,
            decl_mode,
            decl_with_sorry_siblings,
            true,
        );
        if recheck_res.is_err() && (allow_sorry || decl_with_sorry_siblings) {
            crate::lake_build::purge_sorry_artifacts_after_allow_sorry_failure(
                &canon_dir,
                std::slice::from_ref(&canon_resolved_initial),
            );
        }
        recheck_res?;
        phase_timer.record_span_since("dependent_recheck", recheck_started);
    }
    phase_timer.attach_to_json(&mut res);
    if emit_stdout && json_output {
        println!("{}", serde_json::to_string_pretty(&res)?);
    }
    Ok(res)
}

impl TurboStore {
    #[cfg(test)]
    pub fn has_theorem_shard(&self, shard_key: &str) -> bool {
        self.has_cached_action_readonly(shard_key, "trusted")
            .unwrap_or(false)
    }
    pub fn put_theorem_shard(
        &mut self,
        toolchain: &str,
        shard_key: &str,
        decl_name: &str,
        receipt_bytes: &[u8],
        duration_ms: i64,
    ) -> Result<()> {
        let items = [(
            shard_key.to_string(),
            decl_name.to_string(),
            receipt_bytes.to_vec(),
            duration_ms.max(1),
        )];
        self.batch_publish_theorem_shards(toolchain, "trusted", &items)
    }
    pub fn batch_put_theorem_shards(
        &mut self,
        toolchain: &str,
        items: &[(String, String, Vec<u8>, i64)],
    ) -> Result<()> {
        self.batch_publish_theorem_shards(toolchain, "trusted", items)
    }
}

/// Replay `subshards` (`(step_label, receipt_key, decl_source)`) one by one over `prefix_source`,
/// minting a provenance-pinned receipt per replay; a key with a current receipt is a hit and is
/// not replayed. Returns `(hits, newly_verified)`. Receipt keys are trusted input.
#[cfg(test)]
pub fn verify_subshards_out_of_core(
    store: &mut TurboStore,
    toolchain: &str,
    lean_path: &str,
    env_vars: &HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    subshards: &[(String, String, String)],
) -> Result<(usize, usize)> {
    let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
    if governor.is_low_memory_mode() {
        let shm_dir = store.fast_staging_dir();
        let disk_spill_dir = store.root.join("disk_spill");
        let _ = crate::shm_cache::spill_shm_to_disk_dir(
            &shm_dir,
            &disk_spill_dir,
            governor.recommended_shm_quota_bytes(),
        );
    }
    let prefix_env_hash = blake3::hash(prefix_source.as_bytes()).to_hex().to_string();
    let (mut disk_cached_hits, mut newly_verified) = (0usize, 0usize);
    for (step_label, sub_shard_key, sub_decl_source) in subshards {
        if store_has_provenanced_subshard(store, sub_shard_key) {
            disk_cached_hits += 1;
            continue;
        }
        let step_t0 = Instant::now();
        let reply = crate::zygote::eval_shard_via_zygote(
            store,
            toolchain,
            lean_path,
            env_vars,
            lean_bin,
            prefix_source,
            sub_decl_source,
            &[],
        )?;
        if !reply.import_ok || !reply.ok {
            anyhow::bail!(
                "Out-of-core sub-shard `{}` ({}) verification failed: {}",
                step_label,
                sub_shard_key,
                reply.errors.join("; ")
            );
        }
        let dur_ms = (step_t0.elapsed().as_millis() as i64).max(1);
        let sub_hash = blake3::hash(sub_decl_source.as_bytes())
            .to_hex()
            .to_string();
        let receipt = serde_json::to_vec(&serde_json::json!({
            "decl": step_label, "sub_shard_key": sub_shard_key, "prefix_env_hash": prefix_env_hash,
            "stmt_hash": sub_hash, "proof_hash": sub_hash, "verified_at": db::now_unix(),
            "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
            "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
        }))?;
        store.put_theorem_shard(toolchain, sub_shard_key, step_label, &receipt, dur_ms)?;
        newly_verified += 1;
    }
    Ok((disk_cached_hits, newly_verified))
}

/// What a verified set shows; every other outcome is an `Err`.
#[allow(dead_code)]
#[derive(Debug)]
pub(crate) struct UntrustedCutsVerdict {
    pub(crate) shards_verified: usize,
    /// Shards reused from a current-provenance receipt instead of replayed.
    pub(crate) hits: usize,
    /// Kernel `statement-v1` hash of the original statement, attested with no shard in scope.
    pub(crate) original_kernel_type_hash: String,
}

/// The summary's truth about PERSISTENCE, shared by every check arm that prints one:
/// `persisted` is the SAME condition that guarded the arm's publishes, so the JSON can
/// never claim a store that did not happen (a hygiene-deferred whole-file publish and a
/// degraded split's skipped mints both read false here). A degrade also prints one
/// stderr line naming the KNOWN reason tag — without it the next run's silent full
/// re-verify has no explanation. Returns the flag so each arm's human-readable line can
/// say which. (Children of `check` see this without a `pub`.)
fn note_receipts_persisted(
    out_json: &mut serde_json::Value,
    persisted: bool,
    degrade_reason: Option<&str>,
) -> bool {
    out_json["receipts_persisted"] = serde_json::Value::Bool(persisted);
    if !persisted {
        if let Some(reason) = degrade_reason {
            eprintln!(
                "[turbo-lean] warning: receipts for this run were NOT persisted (the olean search dirs did not resolve: {reason}); the next run re-verifies this file"
            );
        }
    }
    persisted
}

/// The degrade reason a split carries on its marked shards (the split writes
/// `<PREFIX>:<reason>:<hex>` onto each), for the summary helper above.
fn split_degrade_reason(split: &splitter::SplitResult) -> Option<&str> {
    split
        .shards
        .iter()
        .find_map(|s| crate::lake_build::degraded_search_reason(&s.prefix_env_hash))
}

/// Receipt key of one element of an untrusted set, derived from what its replay depended on: the
/// toolchain, the text it replayed over (`env_source`), the digests of the modules that text
/// imports (`imports`, as the check path feeds the splitter) and the element itself. The `trusted`
/// receipt table is one flat key space and a current receipt skips the replay, so a key the planner
/// chose could alias another consumer's receipt, and one blind to the imports would hit after an
/// imported module changed. The replays pass no Lean options, so that component stays empty. The
/// `v5` prefix excludes both pre-sandbox receipts and experimental v4 receipts
/// produced without the effects gate.
pub(crate) fn untrusted_cut_store_key(
    toolchain: &str,
    imports: &[String],
    env_source: &str,
    label: &str,
    source: &str,
) -> String {
    let hash = |text: &str| blake3::hash(text.as_bytes()).to_hex().to_string();
    let fission = single_decl::compute_fission_store_key_with_args;
    let env = format!("{}:{}", hash(&imports.join("\n")), hash(env_source));
    let step = format!("{label}:{}", hash(source));
    let key = fission(toolchain, &env, &step, &[]);
    let base = format!("untrusted-cuts-v5:{key}");
    // The import-digest hash above would destroy the degraded marker the digests
    // carry; re-prepend it so THE KEY STAYS THE CARRIER — with the list's own reason
    // tag riding along, so a reader of the derived key names the cause: the store's
    // gates refuse it, and the replay's own economy skip reads the same marker off the
    // same bytes.
    if let Some(reason) = crate::lake_build::hashes_degrade_reason(imports) {
        return format!(
            "{}:{reason}:{base}",
            crate::lake_build::INVALID_SEARCH_DIRS_PREFIX
        );
    }
    base
}

/// Replay `items` (`(step_label, receipt_key, decl_source)`) one by one over `env_source` with no
/// `sorry` stub exempt: `allow_stub` is off, so a `… := sorry` in `env_source` is never admitted as
/// a checkpoint, and every declaration of the item must report its real transitive axioms
/// (`Lean.collectAxioms`) with none outside `{propext, Quot.sound, Classical.choice}`. A cut that
/// reaches `sorryAx` through a prefix lemma (`theorem premise : False := sorry`) is rejected, where
/// `verify_subshards_out_of_core` would accept it modulo the prefix stubs. Mints a receipt per
/// replay; a key with a current receipt is a hit. With `pinned` (`(declaration, kernel type hash)`)
/// each replay's own reply must also elaborate that declaration to that hash, the receipt records
/// the hash, and only a receipt that carries it is a hit. Returns `(hits, newly_verified)`.
///
/// The text is untrusted, so each replay runs in a worker under `bwrap` (`sandbox`), never in the
/// shared pool: elaboration can run code, and the worker is all that stands between it and the host.
///
/// A key carrying the degrade marker verifies without storing its receipt: the marker
/// means the key was built over a DEGRADED import-hash list, whose per-call belt entry no
/// later run can re-derive — such a receipt would never be read back and only crowd the
/// store (the hit probe above also never fires for one, for the same reason). THE KEY IS
/// THE CARRIER (`untrusted_cut_store_key` re-prepends the marker), so the skip here is
/// the same rule the store's lease and batch gates enforce, derived from the same bytes —
/// not a flag a caller could thread inconsistently.
#[allow(clippy::too_many_arguments)]
fn replay_untrusted_cuts_audited(
    store: &mut TurboStore,
    toolchain: &str,
    lean_path: &str,
    env_vars: &HashMap<String, String>,
    lean_bin: &Path,
    sandbox: &crate::zygote::UntrustedSandboxSpec,
    env_source: &str,
    items: &[(String, String, String)],
    pinned: Option<&(String, String)>,
) -> Result<(usize, usize)> {
    let env_hash = blake3::hash(env_source.as_bytes()).to_hex().to_string();
    let namespace = splitter::open_namespace_prefix(env_source);
    let (mut hits, mut verified) = (0usize, 0usize);
    for (label, key, source) in items {
        let hit = pinned.map_or_else(
            || store_has_provenanced_subshard(store, key),
            |(_, hash)| store.has_attested_decl_receipt(key, "trusted", label, hash),
        );
        if hit {
            hits += 1;
            continue;
        }
        let scoped = format!("{namespace}{source}");
        let targets: Vec<String> = split_lean_source(&scoped, &[])
            .shards
            .iter()
            .map(|shard| shard.rooted_name())
            .collect();
        anyhow::ensure!(!targets.is_empty(), "`{label}` declares nothing to audit");
        let combined = if env_source.trim().is_empty() {
            format!("{}\n", source.trim_end())
        } else {
            format!("{}\n\n{}\n", env_source.trim_end(), source.trim_start())
        };
        let started = Instant::now();
        let reply = crate::zygote::eval_with_zygote_pool_for_target_axiom_audit(
            store,
            toolchain,
            lean_path,
            env_vars,
            lean_bin,
            &combined,
            &targets,
            None,
            &[],
            Some(sandbox),
        )?;
        anyhow::ensure!(
            reply.import_ok && reply.ok && !reply.crashed && !reply.timed_out,
            "`{label}` ({key}) failed kernel replay: {}",
            reply.errors.join("; ")
        );
        let expected = pinned.map(std::slice::from_ref).unwrap_or_default();
        crate::zygote::verify_attested_decl_types(&reply.decl_types, expected)?;
        let axioms = reply.target_axioms.as_deref().with_context(|| {
            format!("`{label}`: the worker reported no transitive axioms (fail-closed)")
        })?;
        let audit = crate::mcp::audit_target_axioms(axioms);
        anyhow::ensure!(
            !audit.has_disallowed(),
            "`{label}` transitively depends on disallowed axioms {:?} (sorryAx: {})",
            audit.disallowed_axioms,
            audit.sorry_ax
        );
        let dur_ms = (started.elapsed().as_millis() as i64).max(1);
        let source_hash = blake3::hash(source.as_bytes()).to_hex().to_string();
        let mut receipt = serde_json::json!({
            "decl": label, "sub_shard_key": key, "prefix_env_hash": env_hash,
            "stmt_hash": source_hash, "proof_hash": source_hash, "verified_at": db::now_unix(),
            "target_axioms": axioms, "axiom_audit": "strict",
            "scanner_version": crate::zygote::ZYGOTE_SCANNER_VERSION,
            "replay_version": crate::zygote::ZYGOTE_REPLAY_VERSION,
        });
        if let Some((_, hash)) = pinned {
            receipt["kernel_type_hash"] = hash.as_str().into();
        }
        let receipt = serde_json::to_vec(&receipt)?;
        if !crate::lake_build::key_carries_degrade(key) {
            store.put_theorem_shard(toolchain, key, label, &receipt, dur_ms)?;
        }
        verified += 1;
    }
    Ok((hits, verified))
}

/// Bounds on an untrusted set, checked before any text is built from it: the discharge probe grows
/// with the square of the shard count, and every shard is one replay.
const MAX_CUT_SHARDS: usize = 256;
const MAX_CUT_SOURCE_BYTES: usize = 1 << 20;

fn cuts_rejected(stage: &str) -> String {
    format!("Untrusted subgoal cuts rejected at the {stage} stage")
}

/// Text gates on one shard, before anything is replayed: the hygiene scan, then "exactly one
/// `theorem <label> ...`" with none of the splitter's command words after it, nor `where` or
/// `rec` (auxiliary declarations), even inside the proof. A `.` belongs to a name, so `theorem
/// cut_0.evil` is not `cut_0`. So a shard cannot declare another name, open a scope or add a macro
/// or elaborator that would change how the shards and the probe replayed after it elaborate.
fn gate_cut_shard(label: &str, source: &str, name: &str) -> Result<()> {
    let clean = splitter::strip_lean_comments(source);
    let blocked = splitter::audit_hygiene(&clean).disallowed_items();
    let (hygiene, parse) = (cuts_rejected("hygiene"), cuts_rejected("parse"));
    anyhow::ensure!(
        blocked.is_empty(),
        "{hygiene}: shard `{label}` is not clean: {blocked:?}"
    );
    reject_cut_shard_effects(label, source)?;
    let word_break = |c: char| !(c.is_alphanumeric() || "_'!?.#".contains(c));
    let mut words = clean.split(word_break).filter(|word| !word.is_empty());
    let plain = label != name && !label.contains(['.', '#']);
    anyhow::ensure!(
        plain && words.next() == Some("theorem") && words.next() == Some(label),
        "{parse}: shard `{label}` must start with `theorem {label}`, a plain name other than `{name}`"
    );
    let extra = words.find(|word| {
        word.contains('#') || ["where", "rec"].contains(word) || splitter::COMMAND_START_WORDS.contains(word)
    });
    anyhow::ensure!(
        extra.is_none(),
        "{parse}: shard `{label}` holds more than its theorem (`{}`)",
        extra.unwrap_or_default()
    );
    Ok(())
}

/// Identifier segments that run or reach host code during elaboration, beyond what
/// `source_may_execute_elab_host_effects` and `source_may_read_host_state` already detect.
const CUT_SHARD_EFFECT_SEGMENTS: &[&str] = &[
    "run_tac",
    "run_cmd",
    "run_elab",
    "run_meta",
    "liftIO",
    "unsafe",
    "implemented_by",
    "extern",
    "initialize",
    "builtin_initialize",
    "IO",
    "BaseIO",
    "EIO",
    "evalExpr",
    "evalDecl",
];

/// Bubblewrap confines host effects. It cannot authenticate the worker's stdout:
/// arbitrary elaborator code could forge a successful reply and hence a CAS receipt.
/// Trust the toolchain, imported elaborators and source-of-record prefix/signature.
/// Admit only plain cuts, scanning even signatures before any cache lookup. This
/// conservative filter is defense in depth, not a verifier for arbitrary Lean plugins.
fn reject_cut_shard_effects(label: &str, source: &str) -> Result<()> {
    let clean = splitter::strip_lean_comments(source);
    let effect = CUT_SHARD_EFFECT_SEGMENTS
        .iter()
        .find(|seg| splitter::contains_lean_ident_segment(&clean, seg))
        .map(|seg| format!("`{seg}`"))
        .or_else(|| clean.contains("#eval").then(|| "`#eval`".to_string()))
        .or_else(|| {
            let runs = splitter::source_may_execute_elab_host_effects(source, true);
            let reads = splitter::source_may_read_host_state(source);
            (runs || reads).then(|| "elaboration-time code".to_string())
        });
    anyhow::ensure!(
        effect.is_none(),
        "{}: shard `{label}` could run {} during elaboration",
        cuts_rejected("effects"),
        effect.unwrap_or_default()
    );
    Ok(())
}

/// The discharge probe: the original signature, verbatim, proved by applying the shards in order,
/// each to the original binders by name and to every earlier cut (the promoted-hypothesis shape
/// `splitter::fission_theorem_have_blocks` emits), the last one, the conclusion, to all of them.
/// The kernel then checks the implication chain and the outer signature in one pass. A binder, an
/// instance binder included, named like a shard or `hcut<digits>` would shadow one in the probe's
/// body, so such a signature has no probe.
fn cut_discharge_probe(signature: &str, name: &str, labels: &[&str]) -> Result<String> {
    let stage = cuts_rejected("probe");
    let (declared, binders, instances) = splitter::theorem_signature_arg_names(signature)
        .with_context(|| format!("{stage}: `{name}` has no deterministic argument list"))?;
    let hcut_like = |b: &String| b.starts_with("hcut") && b[4..].parse::<usize>().is_ok();
    let shadows = |b: &String| hcut_like(b) || labels.contains(&b.as_str());
    anyhow::ensure!(
        declared == name && !binders.iter().chain(&instances).any(shadows),
        "{stage}: the signature must declare `{name}`, and no binder may shadow a shard or probe name"
    );
    let no_shards = || format!("{stage}: no shards");
    let (conclusion, cuts) = labels.split_last().with_context(no_shards)?;
    let args: String = binders.iter().map(|b| format!(" ({b} := {b})")).collect();
    let hyps = |count: usize| (0..count).map(|j| format!(" hcut{j}")).collect::<String>();
    let mut body = String::new();
    for (i, cut) in cuts.iter().enumerate() {
        body += &format!("  have hcut{i} := {cut}{args}{}\n", hyps(i));
    }
    body += &format!("  exact {conclusion}{args}{}\n", hyps(cuts.len()));
    Ok(format!("{} := by\n{body}", signature.trim_end()))
}

/// The environment the probe replays in (the prefix, then every shard in order) and the probe as a
/// replay item: `(step_label, receipt_key, source)`.
fn cut_discharge_item(
    toolchain: &str,
    imports: &[String],
    prefix: &str,
    name: &str,
    shards: &[(String, String)],
    probe: String,
) -> (String, (String, String, String)) {
    let mut chain = prefix.trim_end().to_string();
    for (_, source) in shards {
        chain += &format!("\n\n{}", source.trim());
    }
    let label = format!("{name}__discharge");
    let key = untrusted_cut_store_key(toolchain, imports, &chain, &label, &probe);
    (chain, (label, key, probe))
}

/// The single elaboration environment of an untrusted cut set, derived from its project the way
/// the sandboxed identity probe derives its own (`pr_verify::probe_lean_project_env` with
/// `is_untrusted`): the probe compiles under `lean_bin` with `LEAN_PATH = lean_path`, and every
/// replay runs that same `lean_bin` with `env_vars`, whose `LEAN_PATH` is `lean_path` and nothing
/// else, so the kernel hash the probe attests and the declarations the replays check live over
/// the same import closure.
#[derive(Debug)]
pub(crate) struct UntrustedCutEnv {
    pub(crate) toolchain: String,
    pub(crate) lean_path: String,
    pub(crate) env_vars: HashMap<String, String>,
    pub(crate) lean_bin: PathBuf,
}

impl UntrustedCutEnv {
    /// Resolve the environment of `project_dir`, failing closed when `file` would elaborate under
    /// Lean options: the probe applies them, the replays do not.
    pub(crate) fn resolve(project_dir: &Path, file: &Path) -> Result<Self> {
        let (cfg, lean_path, _) = crate::pr_verify::probe_lean_project_env(project_dir, true)?;
        let args = crate::module_builder::resolve_file_lean_args_in_package(&cfg.root_pkg, file);
        let options = crate::module_builder::filter_allowed_lean_args(args);
        anyhow::ensure!(
            options.is_empty(),
            "the project elaborates `{}` under Lean options {options:?} the replays do not apply",
            file.display()
        );
        let tools = crate::module_builder::ToolchainExecutables::from_lean(&cfg.lean_bin)?;
        let mut env_vars = HashMap::from([("LEAN_PATH".to_string(), lean_path.clone())]);
        tools.apply_env(&mut env_vars);
        Ok(Self {
            toolchain: cfg.toolchain,
            lean_path,
            env_vars,
            lean_bin: tools.lean,
        })
    }
}

/// Verify an UNTRUSTED, externally planned subgoal-cut shard set against the original theorem:
/// every shard replays in the kernel with no `sorry` stub exempt and a transitive axiom audit
/// (0 sorryAx even through a prefix lemma, provenance-pinned receipts), and a generated
/// discharge probe re-proves the original statement verbatim from the shard chain, so the kernel
/// checks the implication chain and the outer signature rather than a text heuristic.
///
/// `shards` are `(step_label, source)` pairs in chain order, the last the conclusion: each one
/// `theorem <step_label> <original binders> <earlier cuts as hypotheses> : <statement> := <proof>`
/// that replays alone over `prefix`. `signature` is `theorem <name> <binders> : <goal>` and
/// `prefix` the source before it, both as in the source of record; `project_dir` is its Lean
/// project. Fails closed, naming the first rejecting stage: `size` (over 256 shards or 1 MiB of
/// source), `hygiene`, `effects`, `parse`, `probe`, `env` (the project has no single replay environment, or
/// sets Lean options), `identity` (the sandboxed probe, which needs `bwrap`, cannot attest the
/// statement with no shard in scope), `shard replay`, `identity pin` (beside the shards the
/// statement has another kernel hash) and `discharge` (whose own reply must carry that hash too).
/// Receipt keys bind the digests of the modules `prefix` imports.
///
/// Elaborating untrusted text can run code, so every elaboration of it runs under `bwrap`: the
/// identity probe, and the shard replays, the identity pin and the discharge each in a fresh worker
/// spawned in a sandbox of its own ([`crate::zygote::UntrustedSandboxSpec`]) with the toolchain,
/// a read-only import snapshot, a fresh `/tmp`, no network and no caller
/// environment. Without a working `bwrap` the replays fail closed. The text gates in front defend
/// the logic of the chain, and the sandbox defends the host.
///
/// The probe, the shard replays and the discharge all elaborate in ONE environment, resolved here
/// from `project_dir` exactly as the sandboxed probe resolves it ([`UntrustedCutEnv`]): the
/// toolchain `lean-toolchain` pins, its `lean`, and the project's own `LEAN_PATH` with no caller
/// entry, so a caller cannot replay the shards over modules other than the ones the statement was
/// attested against. Replays run without the file's `leanOptions`, which the identity probe
/// applies: a project that sets elaboration options is rejected, never accepted.
#[allow(dead_code)]
pub(crate) fn verify_untrusted_subgoal_cuts(
    store: &mut TurboStore,
    project_dir: &Path,
    prefix: &str,
    signature: &str,
    name: &str,
    shards: &[(String, String)],
) -> Result<UntrustedCutsVerdict> {
    let bytes: usize = shards.iter().map(|(_, source)| source.len()).sum();
    anyhow::ensure!(
        shards.len() <= MAX_CUT_SHARDS && bytes <= MAX_CUT_SOURCE_BYTES,
        "{}: {} shards and {bytes} bytes exceed {MAX_CUT_SHARDS} shards or {MAX_CUT_SOURCE_BYTES} bytes",
        cuts_rejected("size"),
        shards.len()
    );
    for (label, source) in shards {
        gate_cut_shard(label, source, name)?;
    }
    let labels: Vec<&str> = shards.iter().map(|(label, _)| label.as_str()).collect();
    let probe = cut_discharge_probe(signature, name, &labels)?;
    let file = project_dir.join("UntrustedSubgoalCuts.lean");
    let env = UntrustedCutEnv::resolve(project_dir, &file).with_context(|| cuts_rejected("env"))?;
    let UntrustedCutEnv {
        toolchain,
        lean_path,
        env_vars,
        lean_bin,
    } = &env;
    let (toolchain, lean_path, lean_bin) = (toolchain.as_str(), lean_path.as_str(), &**lean_bin);
    let imports = compute_imported_olean_interface_hashes(prefix, project_dir, Some(lean_path));
    let (chain, discharge) = cut_discharge_item(toolchain, &imports, prefix, name, shards, probe);

    // The original statement as the source of record has it, with no shard in scope.
    let source = format!("{}\n{} := by sorry\n", prefix.trim_end(), signature.trim());
    let split = split_lean_source(&source, &[]);
    let attested = splitter::find_decl_shard_index(&split.shards, name)
        .and_then(|found| found.with_context(|| format!("`{name}` is not declared")))
        .and_then(|i| {
            let shard = &split.shards[i];
            confirm_decl_identity_with_budget(&source, shard, project_dir, &file, true, None)
        })
        .with_context(|| cuts_rejected("identity"))?;

    let sandbox = crate::zygote::UntrustedSandboxSpec {
        project_dir: project_dir.to_path_buf(),
    };
    // Degraded import hashes poison every cut key built below (the belt entry is unique
    // to this call): `untrusted_cut_store_key` re-prepends the marker onto such keys, so
    // the replays still run fail-closed and the replay's own key check skips their
    // receipts — no flag to thread.
    let replay = |store: &mut TurboStore,
                  env: &str,
                  items: &[(String, String, String)],
                  pin: Option<&(String, String)>| {
        replay_untrusted_cuts_audited(
            store, toolchain, lean_path, env_vars, lean_bin, &sandbox, env, items, pin,
        )
    };
    let item = |(label, source): &(String, String)| {
        let key = untrusted_cut_store_key(toolchain, &imports, prefix, label, source);
        (label.clone(), key, source.clone())
    };
    let keyed: Vec<_> = shards.iter().map(item).collect();
    let (hits, _) =
        replay(store, prefix, &keyed, None).with_context(|| cuts_rejected("shard replay"))?;

    let stub = format!("{} := sorry", signature.trim_end());
    let reply = crate::zygote::probe_stub_decl_types_via_zygote(
        store,
        toolchain,
        lean_path,
        env_vars,
        lean_bin,
        &chain,
        &stub,
        &[],
        Some(&sandbox),
    )
    .with_context(|| cuts_rejected("identity pin"))?;
    anyhow::ensure!(
        reply.import_ok && reply.ok,
        "{}: the original statement does not elaborate beside the shards: {}",
        cuts_rejected("identity pin"),
        reply.errors.join("; ")
    );
    let expected = [(attested.decl_name, attested.kernel_type_hash.clone())];
    crate::zygote::verify_attested_decl_types(&reply.decl_types, &expected)
        .with_context(|| cuts_rejected("identity pin"))?;

    replay(store, &chain, &[discharge], expected.first())
        .with_context(|| cuts_rejected("discharge"))?;
    Ok(UntrustedCutsVerdict {
        shards_verified: shards.len(),
        hits,
        original_kernel_type_hash: attested.kernel_type_hash,
    })
}
