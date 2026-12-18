use crate::db::TurboStore;
use crate::pack::next_tmp_id;
use anyhow::{Context, Result};
use serde::Deserialize;
use std::fs;
use std::io::{BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use super::*;

#[allow(clippy::type_complexity)]
pub(super) static ZYGOTE_VERIFIED_SHARD_CACHE: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(String, String, String, String), ZygoteEvalReply>>,
> = std::sync::OnceLock::new();

#[cfg(test)]
pub(crate) fn verified_shard_cache_contains_source_needle(needle: &str) -> bool {
    ZYGOTE_VERIFIED_SHARD_CACHE
        .get()
        .and_then(|m| m.lock().ok())
        .map(|g| g.keys().any(|(_, _, _, src)| src.contains(needle)))
        .unwrap_or(false)
}

/// Marker prefix appended to non-eval error replies when push `near_miss_lemmas` were discovered.
pub const NEAR_MISS_LEMMAS_MARKER: &str = "[turbo-lean near_miss_lemmas] ";

/// Format `near_miss_lemmas` as a structured single-line marker for error propagation.
pub fn format_near_miss_marker(lemmas: &[NearMissLemma]) -> Option<String> {
    if lemmas.is_empty() {
        return None;
    }
    serde_json::to_string(lemmas)
        .ok()
        .map(|json| format!("{NEAR_MISS_LEMMAS_MARKER}{json}"))
}

/// Requests carrying this spec require a fresh bubblewrap worker and bypass all pools.
pub struct UntrustedSandboxSpec {
    pub project_dir: PathBuf,
}

/// Check `shard_source` with its prefix `sorry` stubs admitted, but never the `sorryAx` of `stub_targets`.
#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_for_targets(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    stub_targets: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_for_targets_modulo_sorry(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        stub_targets,
        timeout_ms,
        lean_args,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_for_targets_and_stubs(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    stub_targets: &[String],
    extra_stubs: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_with_context_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        true,
        false,
        None,
        timeout_ms,
        None,
        lean_args,
        stub_targets,
        extra_stubs,
        false,
        false,
        false,
        None,
        None,
    )
    .map(|(rep, _, _)| rep)
}

/// Independently kernel-verify and audit real transitive axioms (`Lean.collectAxioms`) of
/// `target_decls` in an UNSTUBBED prefix + target shard (`allow_stub = false`, `allow_sorry = true`).
/// Unrelated earlier `sorry` theorems elaborate without aborting, while `reply.target_axioms`
/// reports the complete transitive axiom closure of `target_decls` (including any `sorryAx`
/// reachable through earlier `sorry`-stubbed lemmas). Never writes to `ZYGOTE_VERIFIED_SHARD_CACHE`.
/// With a `sandbox` the replay runs in a worker under `bwrap` instead of the shared pool's.
#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_for_target_axiom_audit(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    unstubbed_shard_source: &str,
    target_decls: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        unstubbed_shard_source,
        false,
        false,
        None,
        timeout_ms,
        None,
        lean_args,
        target_decls,
        false,
        true,
        false,
        sandbox,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_for_targets_modulo_sorry(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    stub_targets: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
    allow_sorry: bool,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        true,
        false,
        None,
        timeout_ms,
        None,
        lean_args,
        stub_targets,
        false,
        allow_sorry,
        false,
        None,
    )
}

/// Check `shard_source` with no `sorry` stub exempt anywhere, prefix checkpoints included (`strict_all`):
/// the kernel-gate audit of a whole file.
#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_audit_all(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_audit_all_modulo_sorry(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        file_name,
        timeout_ms,
        lean_args,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn eval_with_zygote_pool_audit_all_modulo_sorry(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    lean_args: &[String],
    allow_sorry: bool,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        false,
        false,
        file_name,
        timeout_ms,
        None,
        lean_args,
        &[],
        true,
        allow_sorry,
        false,
        None,
    )
}

pub fn reply_indicates_timeout_or_heartbeat(rep: &ZygoteEvalReply) -> bool {
    if rep.ok {
        return false;
    }
    if rep.timed_out {
        return true;
    }
    let matches_text = |s: &str| {
        let lower = s.to_ascii_lowercase();
        lower.contains("deterministic timeout")
            || lower.contains("maximum number of heartbeats")
            || lower.contains("heartbeats")
            || lower.contains("maximum recursion depth")
    };
    rep.errors.iter().any(|e| matches_text(e))
        || rep.messages.iter().any(|m| matches_text(m))
        || matches_text(&rep.stderr_tail)
}

pub fn text_indicates_timeout_or_heartbeat(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    lower.contains("timed out")
        || lower.contains("deterministic timeout")
        || lower.contains("maximum number of heartbeats")
        || lower.contains("heartbeats")
        || lower.contains("maximum recursion depth")
}

pub fn format_hotspot_diagnostics(
    timeout_hotspots: &[TimeoutHotspot],
    simp_hotspots: &[SimpHotspot],
) -> String {
    if timeout_hotspots.is_empty() && simp_hotspots.is_empty() {
        return String::new();
    }
    let mut lines = Vec::new();
    lines.push("[hotspot] timeout/heartbeat hotspot attribution:".to_string());
    for h in timeout_hotspots.iter().take(5) {
        if h.line > 0 {
            lines.push(format!(
                "  - line {} [{}]: {} ({} ms, {} heartbeats)",
                h.line, h.kind, h.label, h.elapsed_ms, h.heartbeats
            ));
        } else {
            lines.push(format!(
                "  - [{}]: {} ({} ms, {} heartbeats)",
                h.kind, h.label, h.elapsed_ms, h.heartbeats
            ));
        }
    }
    if !simp_hotspots.is_empty() {
        lines.push("[hotspot] top `simp` lemma attempts:".to_string());
        for s in simp_hotspots.iter().take(5) {
            lines.push(format!(
                "  - {}: {} attempts ({} succeeded)",
                s.lemma, s.attempts, s.succeeded
            ));
        }
    }
    lines.join("\n")
}

#[allow(clippy::too_many_arguments)]
pub fn diagnose_hotspots_with_zygote_pool(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Option<(Vec<TimeoutHotspot>, Vec<SimpHotspot>)> {
    let bounded_ms = timeout_ms.unwrap_or(2_500).clamp(250, 4_000);
    let rep = eval_with_zygote_pool_inner_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        true,
        false,
        file_name,
        Some(bounded_ms),
        None,
        lean_args,
        &[],
        false,
        false,
        true,
        None,
    )
    .ok()?;
    if rep.timeout_hotspots.is_empty() && rep.simp_hotspots.is_empty() {
        None
    } else {
        Some((rep.timeout_hotspots, rep.simp_hotspots))
    }
}

pub(super) fn attach_host_closure_digest(req_line: &str, host_closure_digest: &str) -> String {
    if host_closure_digest.is_empty() {
        return req_line.to_string();
    }
    let trimmed = req_line.trim_end_matches('\n');
    let cols = trimmed.split('\t').count();
    let mut out = String::with_capacity(trimmed.len() + host_closure_digest.len() + 8);
    out.push_str(trimmed);
    for _ in cols..6 {
        out.push('\t');
    }
    out.push('\t');
    out.push_str(host_closure_digest);
    out.push('\n');
    out
}

pub(super) fn toolchain_lib_dir(lean_bin: &Path) -> Option<PathBuf> {
    lean_bin
        .parent()
        .and_then(|b| b.parent())
        .map(|tc| tc.join("lib").join("lean"))
        .filter(|p| p.exists())
}

/// Too little disk to snapshot the closure: like any unmaterialized closure it runs unbound
/// (nothing cached under a snapshot label), but say why rather than fill the disk silently.
fn warn_unmaterialized(closure: &ClosureSnapshot) {
    if let Some(msg) = &closure.materialize_error {
        eprintln!("turbo-lean: warning: {msg}; checking without a closure snapshot");
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn try_resolve_zygote_context(
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    raw_imports_csv: &str,
) -> Result<ResolvedZygoteContext> {
    let env_lp = env_vars.get("LEAN_PATH").cloned().unwrap_or_default();
    anyhow::ensure!(
        !req_lean_path.contains('\0') && !env_lp.contains('\0'),
        "non-UTF8 LEAN_PATH is unsupported"
    );
    let caller_cwd_opt = match env_vars.get("TURBO_LEAN_CALLER_CWD").filter(|s| !s.is_empty()) {
        Some(c) => {
            let pb = PathBuf::from(c);
            anyhow::ensure!(pb.is_absolute(), "TURBO_LEAN_CALLER_CWD must be absolute");
            crate::module_builder::path_to_utf8_lean_path_entry(&pb)?;
            Some(pb)
        }
        None => crate::module_builder::default_lean_path_anchor_cwd()?,
    };
    let cwd_key = caller_cwd_opt
        .as_ref()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    let lp_cache_key = (
        format!("{cwd_key}|{req_lean_path}"),
        env_lp.clone(),
        lean_bin.to_path_buf(),
    );
    let lp_cache_mutex = ZYGOTE_LEAN_PATH_CACHE
        .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
    let cached_lp = lp_cache_mutex.lock().ok().and_then(|g| g.get(&lp_cache_key).cloned());
    let tc_lib = toolchain_lib_dir(lean_bin);
    let mut path_parts: Vec<String> = Vec::new();
    let mut add_part = |p: &str| -> Result<()> {
        for dir in split_lean_path(p) {
            let anchored = crate::module_builder::anchor_lean_path_entry_with_base(
                dir,
                caller_cwd_opt.as_deref(),
            )?;
            let norm_pb = fs::canonicalize(&anchored).unwrap_or(anchored);
            let norm = crate::module_builder::path_to_utf8_lean_path_entry(&norm_pb)?;
            if !is_toolchain_dir_match(Path::new(&norm), tc_lib.as_deref()) && !path_parts.contains(&norm) {
                path_parts.push(norm);
            }
        }
        Ok(())
    };
    if !req_lean_path.is_empty() {
        add_part(req_lean_path)?;
    }
    if !env_lp.is_empty() {
        add_part(&env_lp)?;
    }
    if req_lean_path.is_empty() && env_lp.is_empty() {
        if std::env::var_os("TURBO_LEAN_DAEMON").is_none() && !env_vars.contains_key("LEAN_PATH") {
            crate::module_builder::ensure_caller_lean_path_utf8()?;
        }
        if let Some(repo_lean_dir) = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .map(|r| r.join("lean"))
            .filter(|p| p.join(".lake/build/lib/lean").exists())
        {
            for d in crate::lake_build::collect_project_lean_lib_dirs(&repo_lean_dir) {
                if d.exists() {
                    add_part(&crate::module_builder::path_to_utf8_lean_path_entry(&d)?)?;
                }
            }
        }
    }
    if let Some(ref tc_lib_lean) = tc_lib {
        let norm_pb = fs::canonicalize(tc_lib_lean).unwrap_or_else(|_| tc_lib_lean.clone());
        let norm = crate::module_builder::path_to_utf8_lean_path_entry(&norm_pb)?;
        if !path_parts.contains(&norm) {
            path_parts.push(norm);
        }
    }
    let effective_lean_path = if let Some(eff) = cached_lp {
        eff
    } else {
        let eff = path_parts.join(":");
        if let Ok(mut g) = lp_cache_mutex.lock() {
            if g.len() >= 512 {
                g.clear();
            }
            g.insert(lp_cache_key, eff.clone());
        }
        eff
    };

    let imports_csv = coalesce_proofkit_imports(raw_imports_csv, &effective_lean_path);
    let search_path_digest =
        compute_search_path_oleans_digest_with_toolchain(&effective_lean_path, tc_lib.as_deref());
    // Every cache below (worker env, warm pool, verdicts) is labelled with this snapshot's
    // digest, and is only populated once `rebind` proves the worker read these bytes.
    let mut closure = ClosureSnapshot::take(&imports_csv, &effective_lean_path, tc_lib.as_deref());
    // The worker imports a verified private copy of the closure, so later changes to the
    // search path cannot reach it; the copy's manifest digest labels its env and verdicts.
    closure.materialize(tc_lib.as_deref());
    warn_unmaterialized(&closure);
    run_digest_test_hook("after_closure_snapshot");
    let imported_digest = match closure.label() {
        Some(label) => format!("snap:{label}"),
        None => format!("unbound:{}", closure.digest),
    };
    let host_closure_digest = closure.label().unwrap_or("");
    // Declared Lake file inputs move no `.olean` byte, so they have to be named separately in both
    // the pool key (never hand back a worker warmed against older input bytes) and `olean_digest`
    // (which keys the verified-shard memo and the `warm_imports` / `warm_prefixes` match).
    let (lake_inputs_digest, lake_inputs_uncacheable) =
        compute_lean_path_lake_inputs_digest(&effective_lean_path, env_vars);
    // Workers enforce the axiom policy they were spawned with: key them (and their replies) by it.
    let policy = request_policy(env_vars);
    let strict_standard = is_strict_standard_axioms_env(env_vars);
    let extra_axioms: Vec<String> = policy[crate::splitter::ALLOWED_AXIOMS_ENV]
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    let policy_digest = blake3::hash(
        &serde_json::to_vec(&(&policy, strict_standard)).expect("policy serializes"),
    )
    .to_hex()
    .to_string();
    let toolchain_policy = format!(
        "{}#{}#{}",
        toolchain,
        crate::splitter::allowed_axioms_with_extra(&extra_axioms).join(","),
        policy_digest
    );
    let olean_digest = if lake_inputs_digest.is_empty() {
        format!("{}:{}", search_path_digest, imported_digest)
    } else {
        format!(
            "{}:{}#inputs:{}",
            search_path_digest, imported_digest, lake_inputs_digest
        )
    };
    let closure_pool_digest = if closure.label().is_some() {
        if lake_inputs_digest.is_empty() {
            imported_digest.clone()
        } else {
            format!("{}#inputs:{}", imported_digest, lake_inputs_digest)
        }
    } else {
        olean_digest.clone()
    };
    let closure_pool_digest = format!("{closure_pool_digest}#policy:{policy_digest}");
    let compiler_path = fs::canonicalize(lean_bin).unwrap_or_else(|_| lean_bin.to_path_buf());
    let compiler_digest = memoized_compiler_digest(&compiler_path);
    let compiler_identity = blake3::hash(
        &serde_json::to_vec(&(&toolchain_policy, &compiler_path, compiler_digest))
            .expect("compiler identity serializes"),
    )
    .to_hex()
    .to_string();
    let identity = blake3::hash(
        &serde_json::to_vec(&(
            &compiler_identity,
            &effective_lean_path,
            &imports_csv,
            &olean_digest,
        ))
        .expect("execution identity serializes"),
    )
    .to_hex()
    .to_string();
    let toolchain_policy = format!("{}#{}", toolchain_policy, compiler_identity);
    Ok(ResolvedZygoteContext {
        worker_lean_path: closure.worker_lean_path(),
        lean_path: effective_lean_path,
        imports_csv,
        olean_digest,
        closure_pool_digest,
        host_closure_digest: host_closure_digest.to_string(),
        toolchain_policy,
        lake_inputs_uncacheable,
        identity,
        closure,
    })
}

#[allow(clippy::too_many_arguments, dead_code)]
pub(crate) fn resolve_zygote_context(
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    raw_imports_csv: &str,
) -> ResolvedZygoteContext {
    try_resolve_zygote_context(toolchain, req_lean_path, env_vars, lean_bin, raw_imports_csv).unwrap_or_else(|_| {
        let bad = crate::module_builder::INVALID_LEAN_PATH_SENTINEL.to_string();
        ResolvedZygoteContext {
            worker_lean_path: bad.clone(), lean_path: bad.clone(), imports_csv: raw_imports_csv.to_string(),
            olean_digest: bad.clone(), closure_pool_digest: bad.clone(), host_closure_digest: String::new(),
            toolchain_policy: toolchain.to_string(), lake_inputs_uncacheable: true, identity: bad.clone(),
            closure: ClosureSnapshot::take("", &bad, None),
        }
    })
}

pub(super) const CLOSURE_CHANGED_ERR: &str = "[turbo-lean] imported .olean closure changed while it was \
     being evaluated (twice); refusing to report a verdict for bytes that were not hashed";

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_with_resolved_context_opts_with_args(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    lean_args: &[String],
    initial_context: Option<&ResolvedZygoteContext>,
) -> Result<(ZygoteEvalReply, ClosureBinding, String)> {
    eval_with_zygote_pool_inner_with_context_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        eval_mode,
        file_name,
        timeout_ms,
        None,
        lean_args,
        &[],
        &[],
        false,
        false,
        false,
        initial_context,
        None,
    )
}

/// Runs a request against a snapshot of its imported `.olean` closure; if the closure changed
/// while the worker imported it, the reply is discarded (nothing cached, worker killed) and
/// the request retried once on a fresh snapshot, then fails closed.
#[allow(clippy::too_many_arguments)]
pub(super) fn eval_with_zygote_pool_inner(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    batch_fission_override: Option<(String, String, String)>,
    lean_args: &[String],
    stub_targets: &[String],
    audit_all: bool,
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        eval_mode,
        file_name,
        timeout_ms,
        batch_fission_override,
        lean_args,
        stub_targets,
        audit_all,
        false,
        false,
        sandbox,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_with_zygote_pool_inner_ext(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    batch_fission_override: Option<(String, String, String)>,
    lean_args: &[String],
    stub_targets: &[String],
    audit_all: bool,
    allow_sorry: bool,
    diagnose_hotspots: bool,
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<ZygoteEvalReply> {
    eval_with_zygote_pool_inner_with_context_ext(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        shard_source,
        allow_stub,
        eval_mode,
        file_name,
        timeout_ms,
        batch_fission_override,
        lean_args,
        stub_targets,
        &[],
        audit_all,
        allow_sorry,
        diagnose_hotspots,
        None,
        sandbox,
    )
    .map(|(rep, _, _)| rep)
}

pub(super) fn encode_mode_with_file_and_cwd(
    base: &str,
    env_vars: &std::collections::HashMap<String, String>,
    file_name: Option<&str>,
) -> String {
    let caller_cwd = env_vars
        .get("TURBO_LEAN_CALLER_CWD")
        .cloned()
        .or_else(|| {
            std::env::current_dir()
                .ok()
                .map(|p| p.to_string_lossy().to_string())
        })
        .unwrap_or_default();
    let hex_fn = file_name
        .filter(|s| !s.is_empty())
        .map(|s| hex_encode_bytes(s.as_bytes()))
        .unwrap_or_default();
    let hex_cwd = if caller_cwd.is_empty() {
        String::new()
    } else {
        hex_encode_bytes(caller_cwd.as_bytes())
    };
    if hex_fn.is_empty() && hex_cwd.is_empty() {
        base.to_string()
    } else {
        format!("{base}:{hex_fn}:{hex_cwd}")
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_with_zygote_pool_inner_with_context_ext(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    batch_fission_override: Option<(String, String, String)>,
    lean_args: &[String],
    stub_targets: &[String],
    extra_stubs: &[String],
    audit_all: bool,
    allow_sorry: bool,
    diagnose_hotspots: bool,
    initial_context: Option<&ResolvedZygoteContext>,
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<(ZygoteEvalReply, ClosureBinding, String)> {
    if !eval_mode && !diagnose_hotspots {
        crate::splitter::reject_checking_weakening(shard_source)?;
    }
    // A one-time worker compile happens before the request clock starts, never inside its
    // budget; its failure is the request's error (and is not retried by this process).
    if let Ok(tools) = crate::module_builder::ToolchainExecutables::from_lean(lean_bin) {
        ensure_zygote_binary(store, &tools.lean, env_vars)?;
    }
    let request_started = std::time::Instant::now();
    crate::module_builder::validate_lean_args(lean_args)?;
    let base_stub_mode = if diagnose_hotspots {
        encode_mode_with_file_and_cwd("diagnose_hotspots", env_vars, file_name)
    } else if eval_mode {
        "eval".to_string()
    } else if audit_all {
        let shards = crate::splitter::split_lean_source(shard_source, &[]).shards;
        let fmap = crate::splitter::FastVerifyMap::parse_and_validate(shard_source, &shards)?;
        if !fmap.is_empty() {
            anyhow::bail!(
                "Fast-verify renamed declarations are forbidden in `strict_all` whole-file audits"
            );
        }
        encode_mode_with_file_and_cwd("strict_all", env_vars, file_name)
    } else {
        stub_mode_flag(allow_stub, stub_targets, extra_stubs, shard_source)?
    };
    let stub_mode = if !eval_mode && !diagnose_hotspots && allow_sorry {
        if base_stub_mode == "strict_all" {
            "allow_sorry".to_string()
        } else {
            format!("allow_sorry+{base_stub_mode}")
        }
    } else {
        base_stub_mode
    };
    let attempt = |timeout_ms: Option<u64>,
                   ctx: Option<&ResolvedZygoteContext>|
     -> Result<(ZygoteEvalReply, ClosureBinding, String)> {
        let (mut rep, binding, identity) = eval_with_zygote_pool_attempt(
            store,
            toolchain,
            req_lean_path,
            env_vars,
            lean_bin,
            shard_source,
            allow_stub,
            eval_mode,
            file_name,
            timeout_ms,
            batch_fission_override.clone(),
            lean_args,
            &stub_mode,
            stub_targets,
            request_started,
            ctx,
            sandbox,
        )?;
        // The hotspot probe re-elaborates `shard_source` in the shared pool: never for a sandboxed one.
        if sandbox.is_none()
            && !eval_mode
            && !diagnose_hotspots
            && rep.timeout_hotspots.is_empty()
            && rep.simp_hotspots.is_empty()
            && reply_indicates_timeout_or_heartbeat(&rep)
        {
            let probe_ms = timeout_ms.map(|ms| ms.clamp(250, 2_500)).or(Some(2_500));
            if let Some((th, sh)) = diagnose_hotspots_with_zygote_pool(
                store,
                toolchain,
                req_lean_path,
                env_vars,
                lean_bin,
                shard_source,
                file_name,
                probe_ms,
                lean_args,
            ) {
                rep.timeout_hotspots = th;
                rep.simp_hotspots = sh;
            }
        }
        if !eval_mode
            && !diagnose_hotspots
            && batch_fission_override.is_none()
            && !rep.ok
            && !rep.near_miss_lemmas.is_empty()
            && !rep
                .errors
                .iter()
                .any(|e| e.contains(NEAR_MISS_LEMMAS_MARKER))
        {
            if let Some(marker) = format_near_miss_marker(&rep.near_miss_lemmas) {
                rep.errors.push(marker);
            }
        }
        Ok((rep, binding, identity))
    };
    let (rep, binding, identity) = attempt(timeout_ms, initial_context)?;
    if binding != ClosureBinding::Changed {
        return Ok((rep, binding, identity));
    }
    let (rep, binding, identity) = attempt(timeout_ms, None)?;
    if binding != ClosureBinding::Changed {
        return Ok((rep, binding, identity));
    }
    Ok((
        ZygoteEvalReply {
            kernel_gate_active: !eval_mode,
            errors: vec![CLOSURE_CHANGED_ERR.to_string()],
            messages: vec![CLOSURE_CHANGED_ERR.to_string()],
            ..Default::default()
        },
        ClosureBinding::Changed,
        identity,
    ))
}

/// H2.3 (review F3): the fan-out width — the RAM plan's job count clamped by the SAME
/// resolved budget that sizes the per-worker share, so width x share never exceeds the
/// budget that produced both.
pub(super) fn fanout_width(plan_jobs: usize, budget_parallelism: usize) -> usize {
    plan_jobs.min(budget_parallelism).max(1)
}

/// H2.3: blocks per fan-out request — the even split over the width, bounded by the
/// replay closure batch cap.
pub(super) fn fanout_slice_len(blocks: usize, width: usize, max_per_slice: usize) -> usize {
    blocks.div_ceil(width.max(1)).clamp(1, max_per_slice.max(1))
}

/// H2.3 (review F4): the explicit completeness error a short fan-out carries — how many
/// slices never replied, and the worker-spawn failure that shrank the crew when one did.
pub(super) fn fanout_unchecked_error(
    collected: usize,
    requested: usize,
    spawn_shortfall: Option<&anyhow::Error>,
) -> Option<String> {
    if collected >= requested {
        return None;
    }
    let mut msg = format!(
        "cross-file replay fan-out left {} of {requested} slices unchecked (fail-closed)",
        requested - collected
    );
    if let Some(e) = spawn_shortfall {
        msg.push_str(&format!("; a worker spawn failed: {e:#}"));
    }
    Some(msg)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_with_zygote_pool_attempt(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    shard_source: &str,
    allow_stub: bool,
    eval_mode: bool,
    file_name: Option<&str>,
    timeout_ms: Option<u64>,
    batch_fission_override: Option<(String, String, String)>,
    lean_args: &[String],
    stub_mode: &str,
    stub_targets: &[String],
    request_started: std::time::Instant,
    pre_resolved_context: Option<&ResolvedZygoteContext>,
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<(ZygoteEvalReply, ClosureBinding, String)> {
    let mut effective_env = env_vars.clone();
    let strict_standard = is_strict_standard_axioms_env(env_vars);
    effective_env.extend(request_policy(env_vars));
    if strict_standard {
        effective_env.insert(STRICT_STANDARD_AXIOMS_ENV.to_string(), "1".to_string());
    } else {
        effective_env.remove(STRICT_STANDARD_AXIOMS_ENV);
    }
    let env_vars = &effective_env;
    crate::module_builder::validate_lean_args(lean_args)?;
    let default_timeout_ms = if eval_mode { 900_000 } else { 90_000 };
    let effective_timeout_ms = timeout_ms.unwrap_or_else(|| {
        std::env::var("TURBO_LEAN_TIMEOUT_MS")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|&ms| ms > 0)
            .unwrap_or(default_timeout_ms)
    });
    let deadline = request_started + std::time::Duration::from_millis(effective_timeout_ms);
    let _lifecycle = lifecycle_lock(false)?;

    // Validate the original arguments before encoding can discard unsupported flags.
    let args_digest_opt = crate::module_builder::compute_lean_args_digest(lean_args)?;
    let hex_opts = encode_lean_args_hex(lean_args);
    let (raw_imports_csv, body_code) = if let Some((ref imp, _, _)) = batch_fission_override {
        (imp.clone(), String::new())
    } else {
        split_shard_for_zygote(shard_source)
    };
    let owned_context;
    let context = match pre_resolved_context {
        Some(ctx) => {
            anyhow::ensure!(
                !ctx.lean_path.contains('\0') && !ctx.worker_lean_path.contains('\0'),
                "non-UTF8 LEAN_PATH is unsupported"
            );
            ctx
        }
        None => {
            owned_context =
                try_resolve_zygote_context(toolchain, req_lean_path, env_vars, lean_bin, &raw_imports_csv)?;
            &owned_context
        }
    };
    let closure = &context.closure;
    let effective_lean_path = context.worker_lean_path.clone();
    let imports_csv = context.imports_csv.clone();
    let closure_pool_digest = context.closure_pool_digest.clone();
    let toolchain_policy = context.toolchain_policy.clone();
    let lake_inputs_uncacheable = context.lake_inputs_uncacheable;
    let host_closure_digest = context.host_closure_digest.as_str();
    let executed_identity = context.identity.clone();
    let worker_scope_key = if closure.label().is_some() {
        format!("closure:{}", host_closure_digest)
    } else {
        effective_lean_path.clone()
    };
    let worker_env_val = |k: &str| -> String {
        env_vars
            .get(k)
            .cloned()
            .or_else(|| std::env::var(k).ok())
            .unwrap_or_default()
    };
    let fork_env_tag = format!(
        "fork={}:{}:{}",
        worker_env_val("TURBO_LEAN_ZYGOTE_FORK"),
        worker_env_val("TURBO_LEAN_ZYGOTE_FORK_SHARDS"),
        worker_env_val("TURBO_LEAN_RACE_FORK_JOBS"),
    );
    let pool_key = (
        toolchain_policy.clone(),
        worker_scope_key,
        format!("{}#{}#{}", closure_pool_digest, imports_csv, fork_env_tag),
    );
    let verified_cache_policy = match &args_digest_opt {
        Some(ad) => format!("{}#opts:{}", toolchain_policy, ad),
        None => toolchain_policy.clone(),
    };
    let warm_imports_tag = match &args_digest_opt {
        Some(ad) => format!("{}#opts:{}", imports_csv, ad),
        None => imports_csv.clone(),
    };

    let is_allow_sorry_mode = stub_mode == "allow_sorry" || stub_mode.starts_with("allow_sorry+");
    let is_diagnose_mode = stub_mode == "diagnose_hotspots"
        || stub_mode.starts_with("diagnose_hotspots:")
        || stub_mode == "diagnose_batch"
        || stub_mode.starts_with("diagnose_batch:")
        || batch_fission_override
            .as_ref()
            .is_some_and(|(_, _, rl)| rl.contains("\tdiagnose_batch"));
    let verified_cache_key = if !eval_mode
        && sandbox.is_none()
        && !is_allow_sorry_mode
        && !is_diagnose_mode
        && !lake_inputs_uncacheable
        && batch_fission_override.is_none()
        && closure.label().is_some()
    {
        Some((
            verified_cache_policy,
            closure_pool_digest.clone(),
            stub_mode.to_string(),
            shard_source.to_string(),
        ))
    } else {
        None
    };
    if let Some(ref vkey) = verified_cache_key {
        let vcache = ZYGOTE_VERIFIED_SHARD_CACHE
            .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
        if let Ok(guard) = vcache.lock() {
            if let Some(cached) = guard.get(vkey) {
                let mut hit = cached.clone();
                hit.env_cache_hit = true;
                hit.import_us = 0;
                hit.prefix_us = 0;
                hit.elab_us = 1;
                return Ok((hit, ClosureBinding::Bound, executed_identity));
            }
        }
    }

    #[cfg(target_os = "linux")]
    let expected_pinned_dir = closure.materialized.as_ref().map(|m| m.dir_dev_ino);

    // Per-worker RSS ceiling: recycles pooled workers and caps every parallel replay worker (H2.3).
    let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
    let worker_rss_limit_mb = std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
        .unwrap_or_else(|| governor.worker_rss_limit_mb());
    let effective_rss_limit_mb = if std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB").is_ok()
        || std::env::var("TURBO_LEAN_MAX_MEMORY_MB").is_ok()
    {
        worker_rss_limit_mb
    } else {
        worker_rss_limit_mb.max(2048)
    };
    // H2.3: under an EXPLICIT memory budget (`TURBO_LEAN_WORKER_RSS_LIMIT_MB`, the share
    // `export_replay_worker_budget` advertises per worker, or `TURBO_LEAN_MAX_MEMORY_MB`), the
    // advertised share also binds each fresh worker as a hard `RLIMIT_DATA`: the RSS watchdog
    // below only samples between polls, while the rlimit stops an allocation burst in the child
    // itself and survives `exec`. Unbudgeted runs spawn uncapped — their governor-derived
    // ceiling is a recycling hint, not an operator-chosen cap.
    let spawn_rlimit_mb = (std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB").is_ok()
        || std::env::var("TURBO_LEAN_MAX_MEMORY_MB").is_ok())
    .then(|| rlimit_mb_for_worker_share(effective_rss_limit_mb));
    // H2.3 (review F3): a fan-out's width-derived share NARROWS the uniform cap, never
    // loosens it — an explicit `TURBO_LEAN_WORKER_RSS_LIMIT_MB` stays binding whatever
    // width a fan-out sizes its share from.
    let effective_cap = |fanout_rlimit_mb: Option<u64>| -> Option<u64> {
        match (fanout_rlimit_mb, spawn_rlimit_mb) {
            (Some(f), Some(u)) => Some(f.min(u)),
            (f, u) => f.or(u),
        }
    };
    // H2.3 (review F5): every pool entry is keyed by the worker's own effective cap, so
    // the key describes its contents — one rule for the serial and fan-out arms alike.
    let cap_keyed_pool_key = |cap: Option<u64>| -> (String, String, String) {
        match cap {
            None => pool_key.clone(),
            Some(mb) => (
                pool_key.0.clone(),
                pool_key.1.clone(),
                format!("{}#rlimit_mb={mb}", pool_key.2),
            ),
        }
    };
    let spawn_zygote_worker = |fanout_rlimit_mb: Option<u64>| -> Result<ZygoteChild> {
        let tools = crate::module_builder::ToolchainExecutables::from_lean(lean_bin)?;
        let lean_bin = tools.lean.as_path();
        let mut worker_env = env_vars.clone();
        tools.apply_env(&mut worker_env);
        let zygote_bin = ensure_zygote_binary(store, lean_bin, &worker_env)?;
        let default_stack_kb = worker_env
            .get("LEAN_STACK_SIZE_KB")
            .cloned()
            .or_else(|| std::env::var("LEAN_STACK_SIZE_KB").ok())
            .unwrap_or_else(|| "262144".to_string());
        // A sandboxed worker reads the snapshot through a read-only bind, never an inherited fd.
        #[cfg(target_os = "linux")]
        let spawn_dir_fd: Option<std::os::unix::io::OwnedFd> = match &closure.materialized {
            Some(m) if sandbox.is_none() => {
                use std::os::unix::io::{AsRawFd, FromRawFd};
                let dup_raw =
                    unsafe { libc::fcntl(m.dir_fd.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 32) };
                anyhow::ensure!(
                    dup_raw >= 0,
                    "Failed to dup closure snapshot fd: {}",
                    std::io::Error::last_os_error()
                );
                Some(unsafe { std::os::unix::io::OwnedFd::from_raw_fd(dup_raw) })
            }
            _ => None,
        };
        #[cfg(target_os = "linux")]
        let child_lean_path = match (&closure.materialized, &spawn_dir_fd) {
            (Some(m), Some(fd)) => {
                use std::os::unix::io::AsRawFd;
                m.worker_spawn_lean_path(fd.as_raw_fd())
            }
            _ => effective_lean_path.clone(),
        };
        #[cfg(not(target_os = "linux"))]
        let child_lean_path = effective_lean_path.clone();

        let mut cmd = match sandbox {
            Some(spec) => sandbox::sandboxed_zygote_command(
                spec,
                toolchain,
                &zygote_bin,
                lean_bin,
                &child_lean_path,
                closure.materialized.as_ref(),
                &worker_env,
                &default_stack_kb,
                effective_rss_limit_mb,
            )?,
            None => {
                let mut cmd = Command::new(&zygote_bin);
                if !strict_standard {
                    cmd.env_remove(STRICT_STANDARD_AXIOMS_ENV);
                }
                cmd.envs(&worker_env)
                    .env("LEAN_STACK_SIZE_KB", default_stack_kb)
                    .env("LEAN_PATH", &child_lean_path)
                    .env(
                        "TURBO_LEAN_WORKER_RSS_LIMIT_MB",
                        effective_rss_limit_mb.to_string(),
                    );
                for k in [
                    "GH_TOKEN",
                    "GITHUB_TOKEN",
                    "OPENAI_API_KEY",
                    "AWS_SECRET_ACCESS_KEY",
                    "AWS_SESSION_TOKEN",
                    "NPM_TOKEN",
                    "CARGO_REGISTRY_TOKEN",
                ] {
                    cmd.env_remove(k);
                }
                scrub_worker_api_keys(&mut cmd);
                if let Some(sysroot) = lean_bin.parent().and_then(|b| b.parent()) {
                    cmd.env("LEAN_SYSROOT", sysroot);
                }
                if !toolchain.is_empty() && toolchain != "unknown" {
                    cmd.env("ELAN_TOOLCHAIN", toolchain.trim());
                }
                cmd.env(
                    "TURBO_LEAN_STAGING_DIR",
                    crate::shm_cache::staging_shm_dir(),
                );
                cmd
            }
        };
        cmd.stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped());
        #[cfg(target_os = "linux")]
        unsafe {
            use std::os::unix::io::AsRawFd;
            use std::os::unix::process::CommandExt;
            let parent = libc::getpid();
            let inherit_fd = spawn_dir_fd.as_ref().map(|f| f.as_raw_fd());
            let sandboxed = sandbox.is_some();
            cmd.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if libc::getppid() != parent {
                    libc::_exit(1);
                }
                if let Some(fd) = inherit_fd {
                    let flags = libc::fcntl(fd, libc::F_GETFD);
                    if flags < 0 || libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) < 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
                if sandboxed {
                    sandbox::sanitize_fds()?;
                }
                Ok(())
            });
        }
        // H2.3: a budgeted spawn caps the worker's advertised share as a real `RLIMIT_DATA`;
        // unbudgeted paths spawn uncapped and keep the RSS watchdog as the only ceiling. A
        // parallel replay fan-out narrows the uniform cap with its own width-derived share
        // (#435's mechanism); the worker records the effective cap it runs under and pools
        // only under the entry that names it (r1 finding 2). A master clone inherits the
        // master's limits across fork and records them, so its pool entry stays truthful.
        let applied_rlimit_mb = effective_cap(fanout_rlimit_mb);
        if let Some(mb) = applied_rlimit_mb {
            ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
        }
        let (owner, lifetime) = std::sync::mpsc::channel();
        let (send_child, receive_child) = std::sync::mpsc::sync_channel(1);
        std::thread::spawn(move || {
            #[cfg(target_os = "linux")]
            let hold_fd = spawn_dir_fd;
            let res = cmd.spawn();
            #[cfg(target_os = "linux")]
            drop(hold_fd);
            let _ = send_child.send(res);
            let _ = lifetime.recv();
        });
        let mut child = receive_child
            .recv()?
            .with_context(|| format!("Failed to spawn Zygote worker {:?}", zygote_bin))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow::anyhow!("Missing Zygote stdin"))?;
        let stdout = BufReader::new(
            child
                .stdout
                .take()
                .ok_or_else(|| anyhow::anyhow!("Missing Zygote stdout"))?,
        );
        let stderr_tail = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_scan = std::sync::Arc::new(StderrScan::default());
        if let Some(mut child_stderr) = child.stderr.take() {
            let tail_clone = stderr_tail.clone();
            let scan_clone = stderr_scan.clone();
            std::thread::spawn(move || {
                use std::io::Read;
                let mut chunk = [0u8; 1024];
                while let Ok(n) = child_stderr.read(&mut chunk) {
                    if n == 0 {
                        break;
                    }
                    scan_clone.feed(&chunk[..n]);
                    if let Ok(mut g) = tail_clone.lock() {
                        g.extend_from_slice(&chunk[..n]);
                        if g.len() > ZYGOTE_STDERR_TAIL_CAP {
                            let excess = g.len() - ZYGOTE_STDERR_TAIL_CAP;
                            g.drain(..excess);
                        }
                    }
                }
            });
        }
        Ok(ZygoteWorkerProcess {
            child: Some(child),
            clone_pid: None,
            _owner: owner,
            stdin: worker_input(stdin),
            stdout: BufReader::new(worker_output(stdout.into_inner())),
            stderr_tail,
            stderr_scan,
            #[cfg(target_os = "linux")]
            pinned_snapshot_dir: expected_pinned_dir,
            spawn_lean_path: effective_lean_path.clone(),
            warm_prefixes: std::collections::HashSet::new(),
            warm_prefix_tree: Vec::new(),
            warm_imports: std::collections::HashMap::new(),
            request_count: 0,
            cold_import_us: None,
            sandboxed: sandbox.is_some(),
            is_master: false,
            _master: None,
            rlimit_mb: applied_rlimit_mb,
        })
    };

    // H2.3: an explicit memory budget widens idle-pool residency to the replay width the
    // budget object resolves (`TURBO_LEAN_REPLAY_JOBS` / `TURBO_LEAN_JOBS` clamped by each
    // worker's share); a job count alone must not override the governor's memory-derived
    // clamp. `TURBO_LEAN_MAX_IDLE_ZYGOTES` stays the explicit override.
    let budget_pool_width = {
        let b = replay_worker_budget_with_jobs(replay_jobs_env(), false);
        if b.per_worker_memory_mb.is_some() {
            b.parallelism
        } else {
            0
        }
    };
    let max_global_idle = std::env::var("TURBO_LEAN_MAX_IDLE_ZYGOTES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| {
            governor
                .recommended_parallel_workers(1024)
                .clamp(4, 8)
                .max(budget_pool_width)
        });
    #[cfg(test)]
    let max_global_idle = max_global_idle.max(64);
    // A fan-out batch returns all its workers under ONE pool key, so the per-key cap
    // must admit the budget width too, or the batch's warm workers are dropped at once
    // (r1 finding 6: the earlier comment claimed poolability this cap took away).
    let max_pool_per_key = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .max(4)
        .max(budget_pool_width)
        .min(max_global_idle);

    #[allow(clippy::large_enum_variant)]
    enum WorkerReqOutcome {
        Reply(ZygoteEvalReply),
        TimedOut {
            elapsed_us: u64,
            peak_rss_mb: u64,
            stderr_tail: String,
            last_request: String,
        },
        Crashed(WorkerCrashDiagnostics),
    }

    let worker_timeout = |worker: &ZygoteChild, req_id: &str| WorkerReqOutcome::TimedOut {
        elapsed_us: request_started.elapsed().as_micros() as u64,
        peak_rss_mb: measure_process_rss_mb(worker.pid()),
        stderr_tail: snapshot_worker_stderr_tail(&worker.stderr_tail),
        last_request: req_id.to_string(),
    };

    let request_identity = format!(
        "imports={} file={} mode={} bytes={}",
        if imports_csv.is_empty() {
            "Init"
        } else {
            imports_csv.as_str()
        },
        file_name.unwrap_or("<zygote-shard>"),
        if eval_mode {
            "eval"
        } else if allow_stub {
            "allow_stub"
        } else {
            "strict"
        },
        shard_source.len()
    );

    let run_worker_req =
        |worker: &mut ZygoteChild, req_line: &str, req_id: &str| -> WorkerReqOutcome {
            if std::time::Instant::now() >= deadline {
                return worker_timeout(worker, req_id);
            }
            let pid = worker.pid();
            if worker.clone_pid.is_some() { run_digest_test_hook("cloned_worker_request"); }
            let rss_before = measure_process_rss_mb(pid);
            let scan_before = worker.stderr_scan.snapshot();
            if let Err(e) = worker
                .stdin
                .write_all(req_line.as_bytes())
                .and_then(|_| worker.stdin.flush())
            {
                let rss_now = measure_process_rss_mb(pid).max(rss_before);
                return WorkerReqOutcome::Crashed(build_worker_crash_diagnostics(
                    worker,
                    &format!("Failed to write to Zygote stdin: {}", e),
                    rss_now,
                    req_id,
                ));
            }
            let mut resp_line = String::new();
            match read_line_with_timeout(&mut worker.stdout, &mut resp_line, deadline) {
                Ok(None) => {
                    let rss_now = measure_process_rss_mb(pid).max(rss_before);
                    let stderr_tail = snapshot_worker_stderr_tail(&worker.stderr_tail);
                    WorkerReqOutcome::TimedOut {
                        elapsed_us: request_started.elapsed().as_micros() as u64,
                        peak_rss_mb: rss_now,
                        stderr_tail,
                        last_request: req_id.to_string(),
                    }
                }
                Ok(Some(0)) => {
                    let rss_now = measure_process_rss_mb(pid).max(rss_before);
                    WorkerReqOutcome::Crashed(build_worker_crash_diagnostics(
                        worker,
                        "Zygote worker closed stdout unexpectedly",
                        rss_now,
                        req_id,
                    ))
                }
                Ok(Some(_)) => match serde_json::from_str::<ZygoteEvalReply>(resp_line.trim()) {
                    Ok(mut parsed) => {
                        if let Some(us) = worker.cold_import_us.take() {
                            parsed.env_cache_hit = false;
                            parsed.import_us = us;
                        }
                        let rss_after = measure_process_rss_mb(pid);
                        parsed.rss_delta_mb = (rss_after as i64) - (rss_before as i64);
                        parsed.peak_rss_mb = rss_after.max(rss_before);
                        let stderr_panic = worker
                            .stderr_scan
                            .panicked_since(scan_before, ZYGOTE_STDERR_MARK_WAIT);
                        mark_runtime_panic(&mut parsed, stderr_panic);
                        parsed.scanner_version = ZYGOTE_SCANNER_VERSION;
                        parsed.replay_version = ZYGOTE_REPLAY_VERSION;
                        WorkerReqOutcome::Reply(parsed)
                    }
                    Err(e) => {
                        let rss_now = measure_process_rss_mb(pid).max(rss_before);
                        WorkerReqOutcome::Crashed(build_worker_crash_diagnostics(
                            worker,
                            &format!(
                                "Invalid JSON from Zygote worker ({}): {}",
                                e,
                                resp_line.trim()
                            ),
                            rss_now,
                            req_id,
                        ))
                    }
                },
                Err(e) => {
                    let rss_now = measure_process_rss_mb(pid).max(rss_before);
                    WorkerReqOutcome::Crashed(build_worker_crash_diagnostics(
                        worker,
                        &format!("Zygote stdout read error: {}", e),
                        rss_now,
                        req_id,
                    ))
                }
            }
        };

    let acquire_worker = |fanout_rlimit_mb: Option<u64>| -> Result<ZygoteChild> {
        // A fork master hands its clone host socket paths, which a sandbox does not mount: a
        // sandboxed request takes the plain spawn below and is dropped after one request.
        #[cfg(target_os = "linux")]
        if sandbox.is_none()
            && !lake_inputs_uncacheable
            && closure.label().is_some()
            && !daemon_disabled()
        {
            let masters = ZYGOTE_MASTERS.get_or_init(|| {
                // Explicit CLI exits bypass OneShotGuard::drop and static destructors.
                unsafe { libc::atexit(cleanup_zygote_processes); }
                Default::default()
            });
            // A panic under the map lock poisons it without breaking the map
            // (every critical section only gets, inserts, or removes entries);
            // recover like the write sites below do instead of failing every
            // later request in the process.
            let cached = masters.lock().unwrap_or_else(|e| e.into_inner())
                .get(&pool_key).cloned();
            let mut entry = cached;
            if let Some(existing) = &entry {
                // A poisoned worker lock is evidence the master is bad (a
                // thread panicked while holding it): retire it below like a
                // dead or stale master instead of failing every later request
                // for this pool key.
                // H2.3 (review r2 F4/masters): a master spawned under an older budget
                // env hands out clones carrying a stale cap, which pool under keys
                // current requests never read; retire it when its recorded cap is not
                // the uniform cap this request resolves.
                let matches = match existing.worker.lock() {
                    Ok(worker) => owned_process_alive(worker.pid())
                        && worker.pinned_snapshot_dir == expected_pinned_dir
                        && worker.spawn_lean_path == effective_lean_path
                        && worker.rlimit_mb == effective_cap(None),
                    Err(_) => false,
                };
                if !matches {
                    let mut map = masters.lock().unwrap_or_else(|e| e.into_inner());
                    if map.get(&pool_key).is_some_and(|e| std::sync::Arc::ptr_eq(e, existing)) {
                        map.remove(&pool_key);
                    }
                    drop(map);
                    entry = None;
                }
            }
            if entry.is_none() {
                // Masters are shared across requests and cloned for everyone: never
                // capped by one fan-out's per-worker share.
                let mut master = spawn_zygote_worker(None)?;
                let warm = attach_host_closure_digest(&format!("{}\t\tstrict\n", imports_csv), host_closure_digest);
                if let WorkerReqOutcome::Reply(rep) = run_worker_req(&mut master, &warm, "warm clone master") {
                    if rep.ok && rep.import_ok && closure.binding() == ClosureBinding::Bound {
                        master.warm_imports.insert(imports_csv.clone(), closure_pool_digest.clone());
                        master.cold_import_us = Some(rep.import_us);
                        let rss = measure_process_rss_mb(master.pid());
                        if rss > effective_rss_limit_mb {
                            return Ok(master);
                        }
                        master.is_master = true;
                        let candidate = std::sync::Arc::new(ZygoteMasterEntry {
                            pid: master.pid(), worker: std::sync::Mutex::new(master),
                            last_used_seq: std::sync::atomic::AtomicU64::new(0),
                        });
                        candidate.touch();
                        let max_cached = std::env::var("TURBO_LEAN_MAX_ZYGOTE_MASTERS")
                            .ok()
                            .and_then(|v| v.parse::<usize>().ok())
                            .unwrap_or_else(|| {
                                (governor.recommended_parallel_workers(1024) / 2).clamp(1, 4)
                            })
                            .min(max_zygote_processes().saturating_sub(1));
                        let mut retired = Vec::new();
                        let mut map = masters.lock().unwrap_or_else(|e| e.into_inner());
                        if let Some(existing) = map.get(&pool_key) {
                            entry = Some(existing.clone());
                        } else {
                            while !map.is_empty()
                                && (map.len() >= max_cached
                                    || map
                                        .values()
                                        .map(|e| measure_process_rss_mb(e.pid))
                                        .sum::<u64>()
                                        .saturating_add(rss)
                                        > max_total_zygote_rss_mb())
                            {
                                let key = map
                                    .iter()
                                    .min_by_key(|(_, e)| {
                                        (
                                            std::sync::Arc::strong_count(e) != 1,
                                            e.last_used_seq
                                                .load(std::sync::atomic::Ordering::Relaxed),
                                        )
                                    })
                                    .unwrap()
                                    .0
                                    .clone();
                                retired.push(map.remove(&key).unwrap());
                            }
                            if max_cached > 0 && rss <= max_total_zygote_rss_mb() {
                                map.insert(pool_key.clone(), candidate.clone());
                            }
                            entry = Some(candidate.clone());
                        }
                        drop(map);
                        drop(retired);
                    }
                }
            }
            if let Some(entry) = entry {
                entry.touch();
                // A lock poisoned here retires the master exactly like a
                // failed fork_clone: remove the entry and fall through to a
                // fresh spawn (the guard drops before the map lock is taken).
                if let Ok(mut master) = entry.worker.lock() {
                    match master.fork_clone(deadline) {
                        Ok(mut worker) => {
                            mark_closure_snapshot_used(host_closure_digest);
                            worker.cold_import_us = master.cold_import_us.take();
                            worker._master = Some(entry.clone());
                            return Ok(worker);
                        }
                        Err(e) => eprintln!(
                            "Zygote clone failed: {e:#}; evicting the master and starting a plain worker"
                        ),
                    }
                }
                let mut map = masters.lock().unwrap_or_else(|e| e.into_inner());
                if map.get(&pool_key).is_some_and(|e| std::sync::Arc::ptr_eq(e, &entry)) {
                    map.remove(&pool_key);
                }
            }
        }
        spawn_zygote_worker(fanout_rlimit_mb)
    };

    #[allow(clippy::type_complexity)]
    let return_worker_to_pool = |pool_mutex: &std::sync::Mutex<
        std::collections::HashMap<(String, String, String), Vec<ZygoteWorkerProcess>>,
    >,
                                 mut w: ZygoteChild| {
        if sandbox.is_some() || daemon_disabled() {
            drop(w);
            return;
        }
        // H2.3 (review F5): the entry key names the worker's own effective cap, so the
        // key always describes its contents — a request never takes a worker whose
        // permanent RLIMIT_DATA it does not expect (an unexpected tighter cap would
        // fail allocations with no `memory_kill_note`), and no worker is wasted on a
        // key mismatch.
        let key = cap_keyed_pool_key(w.rlimit_mb);
        w.request_count += 1;
        if w.request_count >= 256 {
            drop(w);
            return;
        }
        let pid = w.pid();
        let worker_rss_mb = measure_process_rss_mb(pid);
        if worker_rss_mb > effective_rss_limit_mb {
            drop(w);
            return;
        }
        govern_machine_wide_zygote_rss(pid, worker_rss_mb);
        if let Ok(mut pool) = pool_mutex.lock() {
            let mut total_idle: usize = pool.values().map(|v| v.len()).sum();
            if total_idle >= max_global_idle {
                let other_keys: Vec<(String, String, String)> =
                    pool.keys().filter(|k| **k != key).cloned().collect();
                for ok in other_keys {
                    if total_idle < max_global_idle {
                        break;
                    }
                    if let Some(ovec) = pool.get_mut(&ok) {
                        if let Some(evicted) = ovec.pop() {
                            drop(evicted);
                            total_idle = total_idle.saturating_sub(1);
                        }
                    }
                }
                pool.retain(|_, v| !v.is_empty());
            }
            let vec = pool.entry(key).or_default();
            while vec.len() >= max_pool_per_key || total_idle >= max_global_idle {
                if vec.is_empty() {
                    break;
                }
                let evict_idx = vec
                    .iter()
                    .position(|cand| cand.warm_prefixes.is_empty())
                    .unwrap_or(0);
                let _ = vec.remove(evict_idx);
                total_idle = total_idle.saturating_sub(1);
            }
            if vec.len() < max_pool_per_key && total_idle < max_global_idle {
                vec.push(w);
            } else {
                drop(w);
            }
        }
    };

    let pool_mutex =
        ZYGOTE_POOL.get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));

    // H2.3 (review r2 F3): why a sharded body fell back to the serial arm, surfaced in
    // the serial reply's messages so the shortage never reads as the proof's own
    // behavior with no note.
    let mut fanout_miss: Option<String> = None;
    if sandbox.is_none()
        && !eval_mode
        && !is_diagnose_mode
        && body_code.contains("-- namespace _TurboCrossFileShard_1")
    {
        let blocks: Vec<String> = body_code
            .split("-- namespace _TurboCrossFileShard_")
            .filter_map(|part| {
                let t = part.trim();
                if t.is_empty() {
                    return None;
                }
                if t.as_bytes()
                    .first()
                    .map(|b| b.is_ascii_digit())
                    .unwrap_or(false)
                {
                    Some(format!("-- namespace _TurboCrossFileShard_{}\n", t))
                } else {
                    Some(format!("{}\n", t))
                }
            })
            .collect();
        // H2.3 (review F2): the fan-out runs only when the RAM plan succeeds, the
        // budget-resolved width admits at least two workers, and the replay permits
        // grant in time; otherwise fall through to the serial arm below, which runs the
        // whole body on one (possibly pooled) worker and keeps the structured timeout
        // and crash replies instead of an opaque error. The reason for the fall-through
        // is kept in `fanout_miss` and surfaced in the serial reply (review r2 F3), so
        // a plan that does not fit the operator's total, or a permit shortage, never
        // reads as the proof's own failure with no note.
        let fanout_grant = if blocks.len() >= 2 {
            match parallel_replay_plan(blocks.len(), 0) {
                Ok((plan_jobs, slots)) => {
                    // H2.3 (review F3): width and per-worker share come from ONE
                    // resolved budget, so a call never commits more worker caps than
                    // the budget that sized them.
                    let fanout_budget = replay_worker_budget_with_jobs(replay_jobs_env(), false);
                    let width = fanout_width(plan_jobs, fanout_budget.parallelism);
                    if width >= 2 {
                        // H2.3 (review r2 F3): wait at most half the remaining request
                        // time for permits, so a permit shortage leaves the serial arm
                        // time to actually run the body instead of inheriting an
                        // already-spent deadline and reporting the proof as timed out.
                        let now = std::time::Instant::now();
                        let permit_deadline =
                            now + deadline.saturating_duration_since(now) / 2;
                        match REPLAY_PERMITS.acquire(width, slots, permit_deadline) {
                            Ok(permits) => Some((width, fanout_budget, permits)),
                            Err(e) => {
                                fanout_miss = Some(format!("{e:#}"));
                                None
                            }
                        }
                    } else {
                        None
                    }
                }
                Err(e) => {
                    fanout_miss = Some(format!("{e:#}"));
                    None
                }
            }
        } else {
            None
        };
        if let Some((width, fanout_budget, mut permits)) = fanout_grant {
            // H2.3: fan the coalesced cross-file replay out over the worker pool under
            // the budget: at most `width` concurrent workers, each request carrying a
            // bounded group of blocks (the replay closure batch cap), results combined
            // in block order whatever the completion order. Before H2.3 this path took
            // at most 4 blocks, one dedicated worker each regardless of the budget, and
            // a wider replay fell back to one serial whole-body request. Width bounds
            // compose per CALL: the process total is bounded by `REPLAY_PERMITS`, and
            // each budgeted worker by its RLIMIT_DATA share. The plan ran before the
            // cap-keyed pool take (the key needs the width first), so it saw no
            // resident warm workers: a width at most as wide as the resident-aware
            // plan would give, never wider.
            let max_per_slice = fanout_budget
                .batch_cap
                .unwrap_or_else(replay_closure_batch_size)
                .max(1);
            // Review F6, measured 2026-12-01: under an explicit budget the batch cap
            // makes slices single-block; on the 6-block budgeted test that costs nothing
            // against even block/width slices (0.42-0.69 s vs 0.42-0.57 s per eval,
            // within noise), because the queue imports the closure once per WORKER and a
            // slice only adds request framing. Named limit: a corpus where framing
            // dominates would want a block-count x width slice knob instead.
            let per_slice = fanout_slice_len(blocks.len(), width, max_per_slice);
            let slices: Vec<String> = blocks.chunks(per_slice).map(|c| c.concat()).collect();
            let needed = width.min(slices.len());
            // H2.3 (review r2 F2): rounding the slice size up can leave fewer slices
            // than the width (5 blocks at width 4 = 3 slices); release the permits the
            // crew will never use, or an idle `Unused` worker is spawned per excess
            // permit, holds it for the whole run, and then pads the pool.
            permits.truncate(needed);
            // H2.3 (review F3): the per-call share for `needed` workers from the same
            // budget; `effective_cap` keeps the uniform cap binding where it is
            // tighter.
            let pool_rlimit_mb = replay_worker_budget_with_jobs(Some(needed), false)
                .per_worker_memory_mb
                .map(rlimit_mb_for_worker_share);
            let fanout_cap = effective_cap(pool_rlimit_mb);
            // H2.3 (review F5): take warm workers from the entries whose recorded cap a
            // budgeted fan-out can run under — its own effective cap, and the uniform
            // cap that master clones carry.
            let mut take_keys: Vec<(String, String, String)> =
                vec![cap_keyed_pool_key(fanout_cap)];
            let uniform_key = cap_keyed_pool_key(effective_cap(None));
            if !take_keys.contains(&uniform_key) {
                take_keys.push(uniform_key);
            }
            let mut workers: Vec<ZygoteChild> = Vec::with_capacity(needed);
            {
                let mut pool = pool_mutex
                    .lock()
                    .map_err(|_| anyhow::anyhow!("ZygotePool mutex poisoned"))?;
                let matching_keys: Vec<(String, String, String)> = take_keys.clone();
                for k in &matching_keys {
                    if let Some(vec) = pool.get_mut(k) {
                        vec.retain(|w| {
                            if !owned_process_alive(w.pid()) {
                                return false;
                            }
                            #[cfg(target_os = "linux")]
                            {
                                if w.pinned_snapshot_dir != expected_pinned_dir {
                                    return false;
                                }
                                if expected_pinned_dir.is_none()
                                    && w.spawn_lean_path != effective_lean_path
                                {
                                    return false;
                                }
                            }
                            #[cfg(not(target_os = "linux"))]
                            if w.spawn_lean_path != effective_lean_path {
                                return false;
                            }
                            (w.warm_imports.is_empty()
                                || (w.warm_imports.len() == 1
                                    && w.warm_imports.contains_key(&imports_csv)))
                                && w.warm_imports
                                    .get(&imports_csv)
                                    .map(|d| d == &closure_pool_digest)
                                    .unwrap_or(true)
                        });
                    }
                }
                for k in &matching_keys {
                    if workers.len() >= needed {
                        break;
                    }
                    if let Some(vec) = pool.get_mut(k) {
                        while workers.len() < needed {
                            if let Some(pos) = vec
                                .iter()
                                .rposition(|w| w.warm_imports.contains_key(&imports_csv))
                            {
                                workers.push(vec.swap_remove(pos));
                            } else {
                                break;
                            }
                        }
                    }
                }
                for k in &take_keys {
                    if workers.len() >= needed {
                        break;
                    }
                    if let Some(vec) = pool.get_mut(k) {
                        while workers.len() < needed {
                            if let Some(pos) = vec.iter().rposition(|w| w.warm_imports.is_empty())
                            {
                                workers.push(vec.swap_remove(pos));
                            } else {
                                break;
                            }
                        }
                    }
                }
            }
            // H2.3: fan out to at most `min(width, granted permits)` live workers.
            for w in workers.split_off(permits.len().min(workers.len())) {
                return_worker_to_pool(pool_mutex, w);
            }
            if !workers.is_empty() {
                mark_closure_snapshot_used(host_closure_digest);
            }
            let mut spawn_shortfall: Option<anyhow::Error> = None;
            while workers.len() < permits.len() {
                match acquire_worker(pool_rlimit_mb) {
                    Ok(w) => workers.push(w),
                    // H2.3: one failed spawn (a process or memory limit)
                    // does not abort the batch once a worker is held; the queue runs at
                    // the reduced width, and the error surfaces with the
                    // unchecked-slices report when the shortfall costs replies. The
                    // per-worker share was sized for the full width, so the smaller
                    // crew is capped tighter than its entitlement, never looser.
                    Err(e) if !workers.is_empty() => {
                        spawn_shortfall = Some(e);
                        break;
                    }
                    Err(e) => return Err(e),
                }
            }
            // H2.3 (review F7): release the permits a partial spawn failure left
            // unused, or concurrent fan-outs wait on slots nobody holds.
            permits.truncate(workers.len());

            let req_lines: Vec<String> = slices
                .iter()
                .map(|blk| -> Result<String> {
                    let hb = hex_encode_bytes(blk.as_bytes());
                    let mode_flag = block_stub_mode(stub_mode, stub_targets, blk)?;
                    let base = if hex_opts.is_empty() {
                        if mode_flag != "strict" {
                            format!("{}\t{}\t{}\n", imports_csv, hb, mode_flag)
                        } else {
                            format!("{}\t{}\n", imports_csv, hb)
                        }
                    } else {
                        format!("{}\t{}\t{}\t\t\t{}\n", imports_csv, hb, mode_flag, hex_opts)
                    };
                    Ok(attach_host_closure_digest(&base, host_closure_digest))
                })
                .collect::<Result<Vec<_>>>()?;

            let req_id_ref = request_identity.as_str();
            let ceiling_mb = effective_rss_limit_mb;
            let run_capped = |w: &mut ZygoteChild, rl: &str| -> (WorkerReqOutcome, bool) {
                let (stop, watch_rx) = std::sync::mpsc::channel::<()>();
                let pid = w.pid();
                let (res, tripped) = std::thread::scope(|s| {
                    let watch = s.spawn(move || rss_watchdog(pid, ceiling_mb, &watch_rx));
                    let res = run_worker_req(w, rl, req_id_ref);
                    drop(stop);
                    (res, watch.join().unwrap_or(true))
                });
                if !tripped {
                    return (res, false);
                }
                let msg = format!("Zygote replay worker exceeded its {ceiling_mb} MiB RSS ceiling (`TURBO_LEAN_WORKER_RSS_LIMIT_MB`) and was killed: fail-closed");
                let diag = build_worker_crash_diagnostics(w, &msg, ceiling_mb, req_id_ref);
                (WorkerReqOutcome::Crashed(diag), true)
            };
            // H2.3 (review F9): the one pool-eligibility predicate, shared with the
            // serial arm; the reply itself still reaches the combine.
            let worker_fate = |res: &WorkerReqOutcome| match res {
                WorkerReqOutcome::Reply(r) if !reply_disqualifies_worker(r) => {
                    QueueWorkerFate::Healthy
                }
                _ => QueueWorkerFate::Dead,
            };
            let (finished_workers, mut outcomes) = {
                let req_lines_ref = &req_lines;
                let run_capped = &run_capped;
                run_request_queue_over_workers(
                    workers,
                    req_lines_ref.len(),
                    // H2.3 (review F4): only a CLOSURE-WIDE failure stops the queue — a
                    // timeout, a failed import, or an importsCsv renegotiation, which
                    // every remaining slice would reproduce. A runtime panic is specific
                    // to its slice: the worker retires (`Dead`), the reply is collected,
                    // and the other slices keep checking. A crash carries no verdict, so
                    // it is not fatal either: the worker retires, the rest drain the
                    // queue, and the slice is retried below.
                    |res: &(WorkerReqOutcome, bool)| {
                        matches!(res.0, WorkerReqOutcome::TimedOut { .. })
                            || matches!(&res.0, WorkerReqOutcome::Reply(r) if reply_stops_the_fanout(r))
                    },
                    |w: &mut ZygoteChild, idx: usize| {
                        let (res, tripped) = run_capped(w, &req_lines_ref[idx]);
                        let fate = worker_fate(&res);
                        ((res, tripped), fate)
                    },
                )
            };
            let timed_out_any = outcomes
                .iter()
                .flatten()
                .any(|(r, _)| matches!(r, WorkerReqOutcome::TimedOut { .. }));
            let fatal_stop_any = outcomes.iter().flatten().any(
                |(r, _)| matches!(r, WorkerReqOutcome::Reply(rep) if reply_stops_the_fanout(rep)),
            );
            let tripped_any = outcomes.iter().flatten().any(|(_, tripped)| *tripped);

            let binding_first = closure.binding();
            // A worker whose env is not proven to hold the hashed bytes is killed: its
            // in-process env cache is labelled with this digest, and uncacheable Lake
            // inputs pool nothing warmed (r1 finding 1, the serial arm's predicate). An
            // `Unused` worker goes back exactly as it was acquired. First-round workers
            // return before the retry round runs, so the live count stays bounded by
            // the granted permits (review F1); each crew pools under the binding read
            // taken AFTER its own imports (review r2 F1).
            let pool_worker = |mut w: ZygoteChild, fate: QueueWorkerFate, b: ClosureBinding| {
                match fate {
                    QueueWorkerFate::Healthy
                        if b == ClosureBinding::Bound && !lake_inputs_uncacheable =>
                    {
                        w.warm_imports
                            .insert(imports_csv.clone(), closure_pool_digest.clone());
                        return_worker_to_pool(pool_mutex, w);
                    }
                    QueueWorkerFate::Unused => return_worker_to_pool(pool_mutex, w),
                    _ => drop(w),
                }
            };
            for (w, fate) in finished_workers {
                pool_worker(w, fate, binding_first);
            }

            // H2.3 (review F1): the crash retry runs on this thread
            // (`spawn_zygote_worker` holds the non-Sync store handle) over the slices
            // the first round left crashed or never scheduled, on a fresh crew of at
            // most `permits.len()` workers sharing one queue — never one cold spawn per
            // slice. A timeout or a closure-wide fatal reply skips it (the failure
            // already proves the run), and so does an RSS-watchdog trip anywhere — the
            // serial arm's `!tripped` rule: a respawn would exceed the same ceiling.
            // A first binding read of `Changed` skips it too (review r2 F1): the
            // closure is already known rewritten, so retried slices would check bytes
            // the verdict cannot be labelled with. The round stops at the first
            // re-crash or disqualifying reply.
            let mut retry_crew: Vec<(ZygoteChild, QueueWorkerFate)> = Vec::new();
            if binding_first != ClosureBinding::Changed
                && !timed_out_any
                && !fatal_stop_any
                && !tripped_any
            {
                let missing: Vec<usize> = (0..req_lines.len())
                    .filter(|&idx| {
                        matches!(
                            outcomes.get(idx),
                            Some(Some((WorkerReqOutcome::Crashed(_), false))) | Some(None)
                        )
                    })
                    .collect();
                if !missing.is_empty() && std::time::Instant::now() < deadline {
                    let mut retry_workers: Vec<ZygoteChild> = Vec::new();
                    while retry_workers.len() < permits.len().min(missing.len()) {
                        match spawn_zygote_worker(pool_rlimit_mb) {
                            Ok(w) => retry_workers.push(w),
                            Err(e) => {
                                if spawn_shortfall.is_none() {
                                    spawn_shortfall = Some(e);
                                }
                                break;
                            }
                        }
                    }
                    if !retry_workers.is_empty() {
                        let (retry_finished, retry_outcomes) = {
                            let req_lines_ref = &req_lines;
                            let run_capped = &run_capped;
                            let missing_ref = &missing;
                            run_request_queue_over_workers(
                                retry_workers,
                                missing_ref.len(),
                                |res: &(WorkerReqOutcome, bool)| {
                                    !matches!(res.0, WorkerReqOutcome::Reply(_))
                                        || matches!(&res.0, WorkerReqOutcome::Reply(r) if reply_stops_the_fanout(r))
                                },
                                |w: &mut ZygoteChild, qidx: usize| {
                                    let (res, tripped) =
                                        run_capped(w, &req_lines_ref[missing_ref[qidx]]);
                                    let fate = worker_fate(&res);
                                    ((res, tripped), fate)
                                },
                            )
                        };
                        for (qidx, retry_res) in retry_outcomes.into_iter().enumerate() {
                            if let Some((res, tripped)) = retry_res {
                                let idx = missing[qidx];
                                // The crash was recovered: withdraw its recorded exit
                                // status, as the serial arm does.
                                if !matches!(res, WorkerReqOutcome::Crashed(_)) {
                                    if let Some(Some((WorkerReqOutcome::Crashed(diag), _))) =
                                        outcomes.get(idx)
                                    {
                                        diag.forgive();
                                    }
                                }
                                outcomes[idx] = Some((res, tripped));
                            }
                        }
                        retry_crew = retry_finished;
                    }
                }
            }

            run_digest_test_hook("after_worker_reply");
            // H2.3 (review r2 F1): the retry round imported the closure again, so the
            // binding that pools the retry crew, gates the verified cache, and is
            // returned with the verdict is re-read AFTER those imports; the stricter of
            // the two reads wins, so a snapshot rewritten between the rounds can never
            // label a cache with a digest its bytes no longer match.
            let binding = {
                let second = closure.binding();
                match (binding_first, second) {
                    (ClosureBinding::Changed, _) | (_, ClosureBinding::Changed) => {
                        ClosureBinding::Changed
                    }
                    (ClosureBinding::Unproven, _) | (_, ClosureBinding::Unproven) => {
                        ClosureBinding::Unproven
                    }
                    _ => ClosureBinding::Bound,
                }
            };
            for (w, fate) in retry_crew {
                pool_worker(w, fate, binding);
            }
            drop(permits);
            let mut replies = Vec::with_capacity(req_lines.len());
            let mut first_crash: Option<WorkerCrashDiagnostics> = None;
            for res in outcomes {
                match res {
                    Some((WorkerReqOutcome::Reply(r), _)) => replies.push(r),
                    Some((
                        WorkerReqOutcome::TimedOut {
                            elapsed_us,
                            peak_rss_mb,
                            stderr_tail,
                            last_request,
                        },
                        _,
                    )) => {
                        return Ok((
                            ZygoteEvalReply::timed_out_reply(
                                eval_mode,
                                elapsed_us,
                                effective_timeout_ms,
                                peak_rss_mb,
                                stderr_tail,
                                Some(last_request),
                            ),
                            ClosureBinding::Unproven,
                            executed_identity,
                        ));
                    }
                    Some((WorkerReqOutcome::Crashed(diag), _)) => {
                        if first_crash.is_none() {
                            first_crash = Some(diag);
                        }
                    }
                    // A slot never scheduled after a fatal stop: the fatal outcome above
                    // already fails the run.
                    None => {}
                }
            }
            // H2.3: a crash reads exactly as the serial arm reports it —
            // the structured reply keeps `crashed`, `peak_rss_mb` and `stderr_tail`, and
            // a crash discovered past the deadline reads as the timeout it is.
            if let Some(diag) = first_crash {
                if std::time::Instant::now() >= deadline {
                    return Ok((
                        ZygoteEvalReply::timed_out_reply(
                            eval_mode,
                            request_started.elapsed().as_micros() as u64,
                            effective_timeout_ms,
                            diag.peak_rss_mb,
                            diag.stderr_tail,
                            diag.last_request,
                        ),
                        ClosureBinding::Unproven,
                        executed_identity,
                    ));
                }
                return Ok((
                    ZygoteEvalReply::crashed_reply_with_diag(eval_mode, diag),
                    ClosureBinding::Unproven,
                    executed_identity,
                ));
            }
            // H2.3 (review F4): completeness is part of the verdict — a fatal stop
            // leaves unscheduled slices, and the combined reply says so: `ok` holds only
            // when every slice replied, and the shortfall is named as an error beside
            // whatever failure stopped the run (the collected replies still carry the
            // real diagnostics). A field-less reply that deserializes with defaults can
            // therefore never pass blocks that were never checked.
            let unchecked_err =
                fanout_unchecked_error(replies.len(), req_lines.len(), spawn_shortfall.as_ref());
            let import_ok = replies.iter().all(|r| r.import_ok);
            let ok = unchecked_err.is_none() && replies.iter().all(|r| r.ok);
            let kernel_gate_active = replies.iter().all(|r| r.kernel_gate_active);
            let env_cache_hit = replies.iter().all(|r| r.env_cache_hit);
            let prefix_cache_hit = replies.iter().all(|r| r.prefix_cache_hit);
            let import_us = replies.iter().map(|r| r.import_us).max().unwrap_or(0);
            let prefix_us = replies.iter().map(|r| r.prefix_us).max().unwrap_or(0);
            let elab_us = replies.iter().map(|r| r.elab_us).max().unwrap_or(0);
            let heartbeats: u64 = replies.iter().map(|r| r.heartbeats).sum();
            let proof_term_nodes: u64 = replies.iter().map(|r| r.proof_term_nodes).sum();
            let rss_delta_mb: i64 = replies.iter().map(|r| r.rss_delta_mb).max().unwrap_or(0);
            let peak_rss_mb: u64 = replies.iter().map(|r| r.peak_rss_mb).max().unwrap_or(0);
            let subshards_verified: usize = replies.iter().map(|r| r.subshards_verified).sum();
            let scanner_version = replies.iter().map(|r| r.scanner_version).min().unwrap_or(0);
            let replay_version = replies.iter().map(|r| r.replay_version).min().unwrap_or(0);
            let mut stdout = String::new();
            let mut messages = Vec::new();
            let mut errors = Vec::new();
            let mut used_constants = Vec::new();
            let mut decl_types = std::collections::BTreeMap::new();
            let mut used_sorry = false;
            let mut sorry_decls = Vec::new();
            let mut timeout_hotspots = Vec::new();
            let mut simp_hotspots = Vec::new();
            let mut near_miss_lemmas: Vec<NearMissLemma> = Vec::new();
            for r in replies {
                stdout.push_str(&r.stdout);
                messages.extend(r.messages);
                errors.extend(r.errors);
                decl_types.extend(r.decl_types);
                if r.used_sorry {
                    used_sorry = true;
                }
                for sd in r.sorry_decls {
                    if !sorry_decls.contains(&sd) {
                        sorry_decls.push(sd);
                    }
                }
                timeout_hotspots.extend(r.timeout_hotspots);
                simp_hotspots.extend(r.simp_hotspots);
                for nm in r.near_miss_lemmas {
                    if near_miss_lemmas.len() < 5
                        && !near_miss_lemmas.iter().any(|x| x.name == nm.name)
                    {
                        near_miss_lemmas.push(nm);
                    }
                }
                for c in r.used_constants {
                    if used_constants.len() < 32 && !used_constants.contains(&c) {
                        used_constants.push(c);
                    }
                }
            }
            if let Some(e) = unchecked_err {
                errors.push(e);
            }
            if !sorry_decls.is_empty() {
                used_sorry = true;
            }
            let combined_rep = ZygoteEvalReply {
                ok,
                winning_candidate_idx: None,
                kernel_gate_active,
                import_ok,
                env_cache_hit,
                prefix_cache_hit,
                import_us,
                prefix_us,
                elab_us,
                heartbeats,
                proof_term_nodes,
                rss_delta_mb,
                peak_rss_mb,
                subshards_verified,
                stdout,
                messages,
                errors,
                used_constants,
                decl_types,
                used_sorry,
                sorry_decls,
                timeout_hotspots,
                simp_hotspots,
                near_miss_lemmas,
                scanner_version,
                replay_version,
                timed_out: false,
                crashed: false,
                ..Default::default()
            };
            if combined_rep.import_ok
                && combined_rep.ok
                && !combined_rep.used_sorry
                && combined_rep.sorry_decls.is_empty()
                && binding == ClosureBinding::Bound
            {
                if let Some(vkey) = verified_cache_key {
                    let vcache = ZYGOTE_VERIFIED_SHARD_CACHE
                        .get_or_init(|| std::sync::Mutex::new(std::collections::HashMap::new()));
                    if let Ok(mut guard) = vcache.lock() {
                        if guard.len() >= 2048 {
                            guard.clear();
                        }
                        guard.insert(vkey, combined_rep.clone());
                    }
                }
            }
            return Ok((combined_rep, binding, executed_identity));
        }
    }

    let (req_line, active_prefix_key, active_prefix_code) =
        if let Some((_, pk, rl)) = batch_fission_override {
            let warm_pk = if pk.is_empty() {
                None
            } else {
                Some(match &args_digest_opt {
                    Some(ad) => format!("{}:opts:{}", pk, ad),
                    None => pk,
                })
            };
            (rl, warm_pk, None)
        } else if !eval_mode && !is_diagnose_mode {
            if let Some((prefix_code, decl_code, prefix_key)) =
                split_body_into_prefix_and_decl(&body_code)
            {
                let hex_decl = hex_encode_bytes(decl_code.as_bytes());
                let hex_prefix = hex_encode_bytes(prefix_code.as_bytes());
                let mode_flag = stub_mode;
                let rl = if hex_opts.is_empty() {
                    format!(
                        "{}\t{}\t{}\t{}\t{}\n",
                        imports_csv, hex_decl, mode_flag, prefix_key, hex_prefix
                    )
                } else {
                    format!(
                        "{}\t{}\t{}\t{}\t{}\t{}\n",
                        imports_csv, hex_decl, mode_flag, prefix_key, hex_prefix, hex_opts
                    )
                };
                let warm_pk = match &args_digest_opt {
                    Some(ad) => format!("{}:opts:{}", prefix_key, ad),
                    None => prefix_key,
                };
                (rl, Some(warm_pk), Some(prefix_code))
            } else {
                let hex_body = hex_encode_bytes(body_code.as_bytes());
                let rl = if hex_opts.is_empty() {
                    if stub_mode != "strict" {
                        format!("{}\t{}\t{}\n", imports_csv, hex_body, stub_mode)
                    } else {
                        format!("{}\t{}\n", imports_csv, hex_body)
                    }
                } else {
                    let mode_flag = stub_mode;
                    format!(
                        "{}\t{}\t{}\t\t\t{}\n",
                        imports_csv, hex_body, mode_flag, hex_opts
                    )
                };
                (rl, None, None)
            }
        } else if is_diagnose_mode {
            let hex_body = hex_encode_bytes(body_code.as_bytes());
            let rl = if hex_opts.is_empty() {
                format!("{}\t{}\t{}\n", imports_csv, hex_body, stub_mode)
            } else {
                format!(
                    "{}\t{}\t{}\t\t\t{}\n",
                    imports_csv, hex_body, stub_mode, hex_opts
                )
            };
            (rl, None, None)
        } else {
            let mode_flag = encode_mode_with_file_and_cwd("eval", env_vars, file_name);
            if let Some((prefix_key, prefix_code, decl_code)) =
                split_eval_body_into_prefix_and_cmds(&body_code)
            {
                let hex_decl = hex_encode_bytes(decl_code.as_bytes());
                let hex_prefix = hex_encode_bytes(prefix_code.as_bytes());
                let rl = if hex_opts.is_empty() {
                    format!(
                        "{}\t{}\t{}\t{}\t{}\n",
                        imports_csv, hex_decl, mode_flag, prefix_key, hex_prefix
                    )
                } else {
                    format!(
                        "{}\t{}\t{}\t{}\t{}\t{}\n",
                        imports_csv, hex_decl, mode_flag, prefix_key, hex_prefix, hex_opts
                    )
                };
                let warm_pk = match &args_digest_opt {
                    Some(ad) => format!("{}:opts:{}", prefix_key, ad),
                    None => prefix_key,
                };
                (rl, Some(warm_pk), Some(prefix_code))
            } else {
                let hex_body = hex_encode_bytes(body_code.as_bytes());
                let rl = if hex_opts.is_empty() {
                    format!("{}\t{}\t{}\n", imports_csv, hex_body, mode_flag)
                } else {
                    format!(
                        "{}\t{}\t{}\t\t\t{}\n",
                        imports_csv, hex_body, mode_flag, hex_opts
                    )
                };
                (rl, None, None)
            }
        };
    let req_line = attach_host_closure_digest(&req_line, host_closure_digest);

    let mut worker = if sandbox.is_some() {
        None
    } else {
        let mut pool = pool_mutex
            .lock()
            .map_err(|_| anyhow::anyhow!("ZygotePool mutex poisoned"))?;
        let mut selected: Option<ZygoteChild> = None;
        // H2.3 (review F5): a serial budgeted request runs under the uniform cap, so it
        // takes warm workers from the entry that names it.
        let serial_pool_key = cap_keyed_pool_key(effective_cap(None));
        let matching_keys: Vec<(String, String, String)> = vec![serial_pool_key.clone()];
        for k in &matching_keys {
            if let Some(vec) = pool.get_mut(k) {
                vec.retain(|w| {
                    if !owned_process_alive(w.pid()) {
                        return false;
                    }
                    #[cfg(target_os = "linux")]
                    {
                        if w.pinned_snapshot_dir != expected_pinned_dir {
                            return false;
                        }
                        if expected_pinned_dir.is_none() && w.spawn_lean_path != effective_lean_path
                        {
                            return false;
                        }
                    }
                    #[cfg(not(target_os = "linux"))]
                    if w.spawn_lean_path != effective_lean_path {
                        return false;
                    }
                    (w.warm_imports.is_empty()
                        || (w.warm_imports.len() == 1 && w.warm_imports.contains_key(&imports_csv)))
                        && w.warm_imports
                            .get(&imports_csv)
                            .map(|d| d == &closure_pool_digest)
                            .unwrap_or(true)
                });
            }
        }
        if let Some(ref pk) = active_prefix_key {
            for k in &matching_keys {
                if let Some(vec) = pool.get_mut(k) {
                    if let Some(pos) = vec.iter().rposition(|w| {
                        w.warm_imports.contains_key(&imports_csv) && w.warm_prefixes.contains(pk)
                    }) {
                        selected = Some(vec.swap_remove(pos));
                        break;
                    }
                }
            }
        }
        if selected.is_none() {
            if let Some(ref p_code) = active_prefix_code {
                let mut best_lca: Option<((String, String, String), usize, usize)> = None;
                for k in &matching_keys {
                    if let Some(vec) = pool.get(k) {
                        for (idx, w) in vec.iter().enumerate() {
                            if !w.warm_imports.contains_key(&imports_csv) {
                                continue;
                            }
                            for (imp, anc_code) in &w.warm_prefix_tree {
                                if imp == &warm_imports_tag
                                    && p_code.starts_with(anc_code.as_str())
                                    && unsafe {
                                        turbo_spec_zygote_lca_reuse_safe(
                                            anc_code.len() as u64,
                                            p_code.len() as u64,
                                        ) != 0
                                    }
                                {
                                    let len = anc_code.len();
                                    if best_lca.as_ref().map(|(_, _, b)| len >= *b).unwrap_or(true)
                                    {
                                        best_lca = Some((k.clone(), idx, len));
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some((best_k, best_idx, _)) = best_lca {
                    if let Some(vec) = pool.get_mut(&best_k) {
                        selected = Some(vec.swap_remove(best_idx));
                    }
                }
            }
        }
        if selected.is_none() {
            for k in &matching_keys {
                if let Some(vec) = pool.get_mut(k) {
                    if let Some(pos) = vec
                        .iter()
                        .rposition(|w| w.warm_imports.contains_key(&imports_csv))
                    {
                        selected = Some(vec.swap_remove(pos));
                        break;
                    }
                }
            }
        }
        if selected.is_none() {
            if let Some(vec) = pool.get_mut(&serial_pool_key) {
                if let Some(pos) = vec.iter().rposition(|w| w.warm_imports.is_empty()) {
                    selected = Some(vec.swap_remove(pos));
                }
            }
        }
        selected
    };
    if worker.is_some() {
        mark_closure_snapshot_used(host_closure_digest);
    }
    if std::time::Instant::now() >= deadline {
        let mut rep = ZygoteEvalReply::timed_out_reply(
            eval_mode,
            request_started.elapsed().as_micros() as u64,
            effective_timeout_ms,
            0,
            String::new(),
            Some(request_identity.clone()),
        );
        // H2.3 (review r2 F3): a permit or plan shortage that pushed the body here is
        // named beside the timeout, never silently folded into it.
        if let Some(reason) = fanout_miss.take() {
            rep.messages.push(format!(
                "cross-file fan-out fell back to the serial arm: {reason}"
            ));
        }
        return Ok((rep, ClosureBinding::Unproven, executed_identity));
    }
    if worker.is_none() {
        worker = Some(acquire_worker(None)?);
    }

    let mut w = worker.unwrap();
    let mut outcome = run_worker_req(&mut w, &req_line, &request_identity);
    if let WorkerReqOutcome::Crashed(first_diag) = outcome {
        drop(w);
        // Respawn and replay share the original request deadline, including on a cold worker.
        if std::time::Instant::now() >= deadline {
            return Ok((
                ZygoteEvalReply::timed_out_reply(
                    eval_mode,
                    request_started.elapsed().as_micros() as u64,
                    effective_timeout_ms,
                    first_diag.peak_rss_mb,
                    first_diag.stderr_tail,
                    first_diag.last_request,
                ),
                ClosureBinding::Unproven,
                executed_identity,
            ));
        }
        match spawn_zygote_worker(None) {
            Ok(retry_w) => w = retry_w,
            Err(_) => {
                let mut diag = first_diag;
                diag.message = format!("{} (respawn failed)", diag.message);
                return Ok((
                    ZygoteEvalReply::crashed_reply_with_diag(eval_mode, diag),
                    ClosureBinding::Unproven,
                    executed_identity,
                ));
            }
        }
        outcome = run_worker_req(&mut w, &req_line, &request_identity);
        if !matches!(outcome, WorkerReqOutcome::Crashed(_)) {
            first_diag.forgive();
        }
    }

    if std::time::Instant::now() >= deadline {
        outcome = worker_timeout(&w, &request_identity);
    }

    match outcome {
        WorkerReqOutcome::Reply(mut rep) => {
            run_digest_test_hook("after_worker_reply");
            // H2.3 (review r2 F3): say why a sharded body ran serially.
            if let Some(reason) = fanout_miss.take() {
                rep.messages.push(format!(
                    "cross-file fan-out fell back to the serial arm: {reason}"
                ));
            }
            let binding = closure.binding();
            // Only a worker proven to have imported the hashed bytes stays warm: its env cache
            // and every verdict are labelled with `imported_digest` (H2.3 review F9: the
            // shared `reply_disqualifies_worker` predicate is the fan-out's too).
            if sandbox.is_none()
                && binding == ClosureBinding::Bound
                && !reply_disqualifies_worker(&rep)
                && !lake_inputs_uncacheable
            {
                w.warm_imports
                    .insert(imports_csv.clone(), closure_pool_digest.clone());
                if let Some(pk) = active_prefix_key {
                    w.warm_prefixes.insert(pk);
                }
                if let Some(p_code) = active_prefix_code {
                    w.warm_prefix_tree
                        .retain(|(imp, c)| !(imp == &warm_imports_tag && c == &p_code));
                    if w.warm_prefix_tree.len() >= 32 {
                        w.warm_prefix_tree.remove(0);
                    }
                    w.warm_prefix_tree.push((warm_imports_tag.clone(), p_code));
                }
                if rep.ok
                    && !rep.timed_out
                    && !rep.crashed
                    && !rep.used_sorry
                    && rep.sorry_decls.is_empty()
                {
                    if let Some(vkey) = verified_cache_key {
                        let vcache = ZYGOTE_VERIFIED_SHARD_CACHE.get_or_init(|| {
                            std::sync::Mutex::new(std::collections::HashMap::new())
                        });
                        if let Ok(mut guard) = vcache.lock() {
                            if guard.len() >= 2048 {
                                guard.clear();
                            }
                            guard.insert(vkey, rep.clone());
                        }
                    }
                }
                return_worker_to_pool(pool_mutex, w);
            } else {
                drop(w);
            }
            Ok((rep, binding, executed_identity))
        }
        WorkerReqOutcome::TimedOut {
            elapsed_us,
            peak_rss_mb,
            stderr_tail,
            last_request,
        } => {
            drop(w);
            let mut rep = ZygoteEvalReply::timed_out_reply(
                eval_mode,
                elapsed_us,
                effective_timeout_ms,
                peak_rss_mb,
                stderr_tail,
                Some(last_request),
            );
            // H2.3 (review r2 F3): a permit or plan shortage that pushed the body onto
            // the serial arm is named beside the timeout, never silently folded in.
            if let Some(reason) = fanout_miss.take() {
                rep.messages.push(format!(
                    "cross-file fan-out fell back to the serial arm: {reason}"
                ));
            }
            Ok((rep, ClosureBinding::Unproven, executed_identity))
        }
        WorkerReqOutcome::Crashed(diag) => {
            drop(w);
            Ok((
                ZygoteEvalReply::crashed_reply_with_diag(eval_mode, diag),
                ClosureBinding::Unproven,
                executed_identity,
            ))
        }
    }
}

/// Evaluate a single stubbed declaration signature (`allow_stub = true`) on top of `prefix_source`
/// so cut-fission can verify `decl_types` matches `expected_kernel_type_hash` in the prefix context.
#[allow(clippy::too_many_arguments)]
pub(crate) fn probe_stub_decl_types_via_zygote(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    stub_decl_source: &str,
    lean_args: &[String],
    sandbox: Option<&UntrustedSandboxSpec>,
) -> Result<ZygoteEvalReply> {
    let (imports_csv, prefix_body) = split_shard_for_zygote(prefix_source);
    let mut decl = stub_decl_source.trim_end().to_string();
    decl.push('\n');
    let hex_decl = hex_encode_bytes(decl.as_bytes());
    let hex_opts = encode_lean_args_hex(lean_args);
    let (prefix_key, req_line) = if prefix_body.trim().is_empty() {
        let rl = if hex_opts.is_empty() {
            format!("{}\t{}\tprobe_stub\n", imports_csv, hex_decl)
        } else {
            format!(
                "{}\t{}\tprobe_stub\t\t\t{}\n",
                imports_csv, hex_decl, hex_opts
            )
        };
        (String::new(), rl)
    } else {
        let pk = blake3::hash(prefix_body.as_bytes()).to_hex().to_string();
        let hex_prefix = hex_encode_bytes(prefix_body.as_bytes());
        let rl = if hex_opts.is_empty() {
            format!(
                "{}\t{}\tprobe_stub\t{}\t{}\n",
                imports_csv, hex_decl, pk, hex_prefix
            )
        } else {
            format!(
                "{}\t{}\tprobe_stub\t{}\t{}\t{}\n",
                imports_csv, hex_decl, pk, hex_prefix, hex_opts
            )
        };
        (pk, rl)
    };
    eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        "",
        true,
        false,
        None,
        None,
        Some((imports_csv, prefix_key, req_line)),
        lean_args,
        &[],
        false,
        sandbox,
    )
}
#[allow(clippy::too_many_arguments)]
pub fn eval_shard_via_zygote(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    sub_decl_source: &str,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    let combined_source = if prefix_source.trim().is_empty() {
        format!("{}\n", sub_decl_source.trim_end())
    } else {
        format!(
            "{}\n\n{}\n",
            prefix_source.trim_end(),
            sub_decl_source.trim_start()
        )
    };
    let ns_prefix = crate::splitter::open_namespace_prefix(prefix_source);
    let scoped_sub = if ns_prefix.is_empty() {
        std::borrow::Cow::Borrowed(sub_decl_source)
    } else {
        std::borrow::Cow::Owned(format!("{}{}", ns_prefix, sub_decl_source))
    };
    let sub_targets: Vec<String> = crate::splitter::split_lean_source(&scoped_sub, &[])
        .shards
        .into_iter()
        .map(|s| s.rooted_name())
        .collect();
    if sub_targets.is_empty() {
        return eval_with_zygote_pool_with_args(
            store,
            toolchain,
            req_lean_path,
            env_vars,
            lean_bin,
            &combined_source,
            false,
            lean_args,
        );
    }
    eval_with_zygote_pool_for_targets(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        &combined_source,
        &sub_targets,
        None,
        lean_args,
    )
}

/// Evaluate a batch of cut-fission sub-shards (`prefix_source` + each `sub_decl` in `sub_decl_sources`)
/// Evaluate a batch of sub-proof cuts (`sub_decl_sources`) against a shared `prefix_source`
/// in a single IPC roundtrip over the warm `ZygotePool` (`batch_fission` mode).
/// Each sub-shard is elaborated from the clean functional `ckptState` checkpoint (bounding peak heap
/// by a single `have` block) and individually audited by `auditNewKernelDecls` (`0 sorryAx`).
#[allow(dead_code)]
pub(super) fn encode_multi_decl_zygote_req(
    prefix_source: &str,
    mode: &str,
    decl_sources: &[String],
    lean_args: &[String],
    race_fork_jobs_cap: Option<usize>,
) -> Result<(String, String, String)> {
    let (imports_csv, prefix_body) = split_shard_for_zygote(prefix_source);
    let prefix_key = if prefix_body.trim().is_empty() {
        String::new()
    } else {
        blake3::hash(prefix_body.as_bytes()).to_hex().to_string()
    };
    let hex_prefix = if prefix_body.trim().is_empty() {
        String::new()
    } else {
        hex_encode_bytes(prefix_body.as_bytes())
    };
    let ns_prefix = crate::splitter::open_namespace_prefix(prefix_source);
    let mut targets: Vec<String> = Vec::new();
    for s in decl_sources {
        let scoped = if ns_prefix.is_empty() {
            std::borrow::Cow::Borrowed(s.as_str())
        } else {
            std::borrow::Cow::Owned(format!("{}{}", ns_prefix, s))
        };
        let sub_shards = crate::splitter::split_lean_source(&scoped, &[]).shards;
        let sub_map = crate::splitter::FastVerifyMap::parse_and_validate(&scoped, &sub_shards)?;
        if !sub_map.is_empty() {
            anyhow::bail!(
                "Fast-verify renamed declarations are forbidden in `{}` sub-shards",
                mode
            );
        }
        for sh in sub_shards {
            let rooted = sh.rooted_name();
            if !targets.contains(&rooted) {
                targets.push(rooted);
            }
        }
    }
    let target_set: std::collections::HashSet<String> = targets.iter().cloned().collect();
    let prefix_shards = crate::splitter::split_lean_source(prefix_source, &[]).shards;
    let prefix_map =
        crate::splitter::FastVerifyMap::parse_and_validate(prefix_source, &prefix_shards)?;
    if !prefix_map.is_empty() {
        anyhow::bail!(
            "Fast-verify renamed declarations are forbidden in `{}` prefix",
            mode
        );
    }
    let stubs: Vec<String> = prefix_shards
        .into_iter()
        .filter(|sh| {
            crate::splitter::strip_lean_comments(&sh.proof_text).trim() == "sorry"
                && !prefix_map.shard_matches_targets(sh, &target_set)
        })
        .map(|sh| sh.rooted_name())
        .collect();
    let mode_with_stubs = if let Some(cap) = race_fork_jobs_cap.filter(|_| mode == "race_candidates")
    {
        let bounded = cap.clamp(1, MAX_RACE_FORK_CONCURRENCY);
        format!(
            "{}:{}:{}:{}",
            mode,
            hex_encode_bytes(targets.join("\n").as_bytes()),
            hex_encode_bytes(stubs.join("\n").as_bytes()),
            hex_encode_bytes(bounded.to_string().as_bytes())
        )
    } else if stubs.is_empty() && targets.is_empty() {
        mode.to_string()
    } else {
        format!(
            "{}:{}:{}",
            mode,
            hex_encode_bytes(targets.join("\n").as_bytes()),
            hex_encode_bytes(stubs.join("\n").as_bytes())
        )
    };
    let hex_decls_csv = decl_sources
        .iter()
        .map(|s| {
            let mut decl = s.trim_end().to_string();
            decl.push('\n');
            hex_encode_bytes(decl.as_bytes())
        })
        .collect::<Vec<_>>()
        .join(",");
    let hex_opts = encode_lean_args_hex(lean_args);
    let req_line = if hex_opts.is_empty() {
        format!(
            "{}\t{}\t{}\t{}\t{}\n",
            imports_csv, mode_with_stubs, prefix_key, hex_prefix, hex_decls_csv
        )
    } else {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\n",
            imports_csv, mode_with_stubs, prefix_key, hex_prefix, hex_decls_csv, hex_opts
        )
    };
    Ok((imports_csv, prefix_key, req_line))
}

#[allow(clippy::too_many_arguments)]
pub fn eval_subshards_batch_via_zygote(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    sub_decl_sources: &[String],
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    crate::splitter::reject_checking_weakening(prefix_source)?;
    for source in sub_decl_sources {
        crate::splitter::reject_checking_weakening(source)?;
    }
    crate::module_builder::validate_lean_args(lean_args)?;
    if sub_decl_sources.is_empty() {
        return Ok(ZygoteEvalReply {
            ok: true,
            kernel_gate_active: true,
            import_ok: true,
            env_cache_hit: true,
            prefix_cache_hit: true,
            ..Default::default()
        });
    }
    let req_tuple = encode_multi_decl_zygote_req(
        prefix_source,
        "batch_fission",
        sub_decl_sources,
        lean_args,
        None,
    )?;
    eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        "",
        false,
        false,
        None,
        None,
        Some(req_tuple),
        lean_args,
        &[],
        false,
        None,
    )
}

/// Encode a `diagnose_batch` multi-subshard IPC request for `turbo_diagnose_file`.
/// Each entry in `sub_decl_sources` corresponds 1:1 with `target_decl_names`; every explicit
/// `sorry` stub found in `prefix_source` or any subshard's stubbed prefix is passed in `stubs`
/// so each subshard only audits its own target declaration.
pub(super) fn encode_diagnose_batch_zygote_req(
    prefix_source: &str,
    target_decl_names: &[String],
    sub_decl_sources: &[String],
    lean_args: &[String],
) -> Result<(String, String, String)> {
    let (imports_csv, prefix_body) = split_shard_for_zygote(prefix_source);
    let prefix_key = if prefix_body.trim().is_empty() {
        String::new()
    } else {
        blake3::hash(prefix_body.as_bytes()).to_hex().to_string()
    };
    let hex_prefix = if prefix_body.trim().is_empty() {
        String::new()
    } else {
        hex_encode_bytes(prefix_body.as_bytes())
    };
    let ns_prefix = crate::splitter::open_namespace_prefix(prefix_source);
    let mut stubs: Vec<String> = Vec::new();
    let mut push_stubs = |src: &str| {
        let shards = crate::splitter::split_lean_source_fast_no_cone(src, &[]).shards;
        for sh in shards {
            if crate::splitter::strip_lean_comments(&sh.proof_text).trim() == "sorry" {
                let rooted = sh.rooted_name();
                if !stubs.contains(&rooted) {
                    stubs.push(rooted);
                }
            }
        }
    };
    push_stubs(prefix_source);
    for s in sub_decl_sources {
        let scoped = if ns_prefix.is_empty() {
            std::borrow::Cow::Borrowed(s.as_str())
        } else {
            std::borrow::Cow::Owned(format!("{}{}", ns_prefix, s))
        };
        push_stubs(&scoped);
    }
    let mode_with_stubs = format!(
        "diagnose_batch:{}:{}",
        hex_encode_bytes(target_decl_names.join("\n").as_bytes()),
        hex_encode_bytes(stubs.join("\n").as_bytes()),
    );
    let hex_decls_csv = sub_decl_sources
        .iter()
        .map(|s| {
            let mut decl = s.trim_end().to_string();
            decl.push('\n');
            hex_encode_bytes(decl.as_bytes())
        })
        .collect::<Vec<_>>()
        .join(",");
    let hex_opts = encode_lean_args_hex(lean_args);
    let req_line = if hex_opts.is_empty() {
        format!(
            "{}\t{}\t{}\t{}\t{}\n",
            imports_csv, mode_with_stubs, prefix_key, hex_prefix, hex_decls_csv
        )
    } else {
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\n",
            imports_csv, mode_with_stubs, prefix_key, hex_prefix, hex_decls_csv, hex_opts
        )
    };
    Ok((imports_csv, prefix_key, req_line))
}

/// Diagnose multiple declarations (`sub_decl_sources` paired 1:1 with `target_decl_names`) in one
/// parallel CoW-forked Zygote batch call (`diagnose_batch` mode).
///
/// **Strict soundness invariant**: ALWAYS returns `ok = false` and NEVER reads or writes
/// `ZYGOTE_VERIFIED_SHARD_CACHE` or the attested CAS cache.
#[allow(clippy::too_many_arguments)]
pub fn eval_subshards_batch_diagnose_via_zygote(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    target_decl_names: &[String],
    sub_decl_sources: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    crate::module_builder::validate_lean_args(lean_args)?;
    if sub_decl_sources.is_empty() {
        return Ok(ZygoteEvalReply {
            ok: false,
            kernel_gate_active: true,
            import_ok: true,
            env_cache_hit: true,
            prefix_cache_hit: true,
            ..Default::default()
        });
    }
    let req_tuple = encode_diagnose_batch_zygote_req(
        prefix_source,
        target_decl_names,
        sub_decl_sources,
        lean_args,
    )?;
    let mut rep = eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        "",
        true,
        false,
        None,
        timeout_ms,
        Some(req_tuple),
        lean_args,
        &[],
        false,
        None,
    )?;
    // Defense-in-depth soundness guard: diagnostic batches are never verified verdicts.
    rep.ok = false;
    Ok(rep)
}

/// Evaluate an ordered list of candidate declarations (`candidate_decl_sources`) against a shared
/// `prefix_source` in a single IPC roundtrip (`race_candidates` mode).
/// The Zygote worker checkpoints `prefix_source` once and tests each candidate in order, stopping
/// immediately at the first candidate that elaborates cleanly and passes `auditNewKernelDecls` (`0 sorryAx`),
/// returning its index in `reply.winning_candidate_idx`.
#[allow(clippy::too_many_arguments)]
pub fn eval_candidates_race_via_zygote(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    candidate_decl_sources: &[String],
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    eval_candidates_race_via_zygote_with_timeout(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        prefix_source,
        candidate_decl_sources,
        None,
        lean_args,
    )
}

/// Like [`eval_candidates_race_via_zygote`], with an explicit optional `timeout_ms` budget.
#[allow(clippy::too_many_arguments)]
pub fn eval_candidates_race_via_zygote_with_timeout(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    prefix_source: &str,
    candidate_decl_sources: &[String],
    timeout_ms: Option<u64>,
    lean_args: &[String],
) -> Result<ZygoteEvalReply> {
    crate::splitter::reject_checking_weakening(prefix_source)?;
    for source in candidate_decl_sources {
        crate::splitter::reject_checking_weakening(source)?;
    }
    crate::module_builder::validate_lean_args(lean_args)?;
    if candidate_decl_sources.is_empty() {
        return Ok(ZygoteEvalReply {
            kernel_gate_active: true,
            import_ok: true,
            env_cache_hit: true,
            prefix_cache_hit: true,
            errors: vec!["no candidate declarations provided".to_string()],
            ..Default::default()
        });
    }
    let fork_jobs = race_fork_concurrency_budget_for_env(candidate_decl_sources.len(), Some(env_vars))?;
    let req_tuple = encode_multi_decl_zygote_req(
        prefix_source,
        "race_candidates",
        candidate_decl_sources,
        lean_args,
        Some(fork_jobs),
    )?;
    eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        "",
        false,
        false,
        None,
        timeout_ms,
        Some(req_tuple),
        lean_args,
        &[],
        false,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn ensure_prefix_outline_olean(
    store: &TurboStore,
    toolchain: &str,
    req_lean_path: &str,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    outline_source: &str,
    file_name: &str,
    lean_args: &[String],
) -> Result<(PathBuf, String)> {
    crate::splitter::reject_checking_weakening(outline_source)?;
    crate::module_builder::validate_lean_args(lean_args)?;
    let (raw_imports_csv, body_code) = split_shard_for_zygote(outline_source);
    if raw_imports_csv == "__HEADER_ERR__" {
        anyhow::bail!("Unsupported header in prefix outline source");
    }
    let context = try_resolve_zygote_context(
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        &raw_imports_csv,
    )?;
    let args_digest = crate::module_builder::compute_lean_args_digest(lean_args)?;
    let mut key_hasher = blake3::Hasher::new();
    key_hasher.update(b"turbo-prefix-outline:v2\0");
    key_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    key_hasher.update(b"\0");
    key_hasher.update(context.toolchain_policy.as_bytes());
    key_hasher.update(b"\0");
    key_hasher.update(context.closure_pool_digest.as_bytes());
    key_hasher.update(b"\0");
    key_hasher.update(context.imports_csv.as_bytes());
    key_hasher.update(b"\0");
    if let Some(ref ad) = args_digest {
        key_hasher.update(ad.as_bytes());
    }
    key_hasher.update(b"\0");
    key_hasher.update(outline_source.as_bytes());
    let key_hex = key_hasher.finalize().to_hex().to_string();
    let outline_mod = format!("_TurboOutline_{}", &key_hex[..24]);

    let outline_dir = store.fast_staging_dir().join("prefix_outlines");
    fs::create_dir_all(&outline_dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        if let Ok(m) = fs::symlink_metadata(&outline_dir) {
            if m.is_dir() && m.uid() == unsafe { libc::geteuid() } && m.mode() & 0o077 != 0 {
                let mut p = m.permissions();
                p.set_mode(0o700);
                let _ = fs::set_permissions(&outline_dir, p);
            }
        }
    }
    let final_olean = outline_dir.join(format!("{}.olean", outline_mod));
    if final_olean.is_file() && final_olean.metadata().map(|m| m.len() > 0).unwrap_or(false) {
        return Ok((outline_dir, outline_mod));
    }

    let lock_path = outline_dir.join(format!("{}.lock", outline_mod));
    let _flock = crate::shm_cache::acquire_flock(&lock_path, true, false).ok();
    if final_olean.is_file() && final_olean.metadata().map(|m| m.len() > 0).unwrap_or(false) {
        return Ok((outline_dir, outline_mod));
    }

    let tmp_olean = outline_dir.join(format!(
        ".{}.tmp.{}.{}.olean",
        outline_mod,
        std::process::id(),
        next_tmp_id()
    ));
    let outline_shards = crate::splitter::split_lean_source(outline_source, &[]).shards;
    let stubs: Vec<String> = outline_shards
        .into_iter()
        .filter(|sh| crate::splitter::strip_lean_comments(&sh.proof_text).trim() == "sorry")
        .map(|sh| sh.rooted_name())
        .collect();
    let mode = format!(
        "emit_outline_olean:{}:{}:{}:{}",
        hex_encode_bytes(outline_mod.as_bytes()),
        hex_encode_bytes(tmp_olean.to_string_lossy().as_bytes()),
        hex_encode_bytes(file_name.as_bytes()),
        hex_encode_bytes(stubs.join("\n").as_bytes()),
    );
    let hex_body = hex_encode_bytes(body_code.as_bytes());
    let hex_opts = encode_lean_args_hex(lean_args);
    let req_line = if hex_opts.is_empty() {
        format!("{}\t{}\t{}\n", context.imports_csv, hex_body, mode)
    } else {
        format!(
            "{}\t{}\t{}\t\t\t{}\n",
            context.imports_csv, hex_body, mode, hex_opts
        )
    };
    let res = eval_with_zygote_pool_inner(
        store,
        toolchain,
        req_lean_path,
        env_vars,
        lean_bin,
        "",
        false,
        false,
        Some(file_name),
        None,
        Some((context.imports_csv.clone(), String::new(), req_line)),
        lean_args,
        &[],
        false,
        None,
    );
    match res {
        Ok(rep)
            if rep.import_ok
                && rep.ok
                && !rep.timed_out
                && !rep.crashed
                && tmp_olean.metadata().map(|m| m.len() > 0).unwrap_or(false) =>
        {
            fs::rename(&tmp_olean, &final_olean)?;
            Ok((outline_dir, outline_mod))
        }
        Ok(rep) => {
            let _ = fs::remove_file(&tmp_olean);
            anyhow::bail!(
                "Prefix outline `.olean` emission failed for `{}`: {}",
                outline_mod,
                rep.errors.join("\n")
            );
        }
        Err(e) => {
            let _ = fs::remove_file(&tmp_olean);
            Err(e)
        }
    }
}

pub(super) fn is_pure_eval_source(source: &str) -> bool {
    !source.contains("IO.FS")
        && !source.contains("IO.mono")
        && !source.contains("IO.rand")
        && !source.contains("IO.getEnv")
        && !source.contains("IO.Process")
        && !source.contains("System.FilePath")
}

/// One `Lean.importModules` for both `Midnight.Spec` and `ProofKit`.
/// `ProofKit` only pulls `Compiler.CompilationModel`, which `Midnight.Spec`
/// already imports, so loading them together is ~one import, not two.
pub(crate) fn coalesce_proofkit_imports(imports_csv: &str, lean_path: &str) -> String {
    if imports_csv == "__HEADER_ERR__" {
        return imports_csv.to_string();
    }
    let is_mod = imports_csv.split(',').any(|m| m.trim() == "__MODULE__");
    let has_midnight = imports_csv
        .split(',')
        .filter_map(parse_zygote_import_entry)
        .any(|(m, _, _, _)| m == "Midnight.Spec");
    let has_proofkit = imports_csv
        .split(',')
        .filter_map(parse_zygote_import_entry)
        .any(|(m, _, _, _)| m == "ProofKit");
    if !is_mod
        && has_midnight
        && !has_proofkit
        && split_lean_path(lean_path)
            .into_iter()
            .any(|d| d.join("ProofKit.olean").exists())
    {
        format!("{},ProofKit", imports_csv)
    } else {
        imports_csv.to_string()
    }
}

/// The cache file name, keyed by `context.identity` (which covers the imported-closure snapshot).
/// A reply may only be stored under it once `context.closure` `rebind`s as `Bound` after the
/// eval (`write_eval_shm_cache`).
pub(super) fn compute_eval_shm_cache_filename(
    context: &ResolvedZygoteContext,
    file_name: &str,
    caller_cwd: Option<&str>,
    source: &str,
    lean_args: &[String],
) -> Result<String> {
    let args_digest = crate::module_builder::compute_lean_args_digest(lean_args)?;
    // Bind both verifier versions so stricter diagnostics or replay invalidate cached replies.
    let bytes = serde_json::to_vec(&(
        "eval-shm:v9",
        crate::TURBO_LEAN_BUILD_EPOCH,
        ZYGOTE_SCANNER_VERSION,
        ZYGOTE_REPLAY_VERSION,
        &context.identity,
        file_name,
        caller_cwd,
        source,
        args_digest,
    ))?;
    let key_hex = blake3::hash(&bytes).to_hex().to_string();
    Ok(format!("ev_{}.json", &key_hex[..24]))
}

/// Only successful, import-clean replies may be cached: failures (missing toolchain, import
/// errors, ...) are environmental and must be re-evaluated rather than replayed forever.
/// Only replies vetted by the current host scanner are cacheable.
pub(super) fn eval_reply_cacheable(rep: &ZygoteEvalReply) -> bool {
    rep.ok
        && rep.import_ok
        && !rep.crashed
        && !rep.timed_out
        && !rep.used_sorry
        && rep.sorry_decls.is_empty()
        && verifier_provenance_ok(rep.scanner_version, rep.replay_version)
}

/// Write an eval reply into `eval_shm_cache/` and periodically enforce the `/dev/shm` quota.
/// Nothing is written unless `closure` (the snapshot keying `path`) provably still describes
/// the bytes the eval imported.
pub(super) fn write_eval_shm_cache(path: &Path, closure: &ClosureSnapshot, bytes: &[u8]) {
    run_digest_test_hook("before_eval_shm_write");
    if closure.label().is_none() || closure.binding() != ClosureBinding::Bound {
        return;
    }
    static WRITES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    // A failed write (e.g. ENOSPC) also counts: evict so a full cache can recover.
    let wrote = crate::shm_cache::atomic_write_shm(path, bytes).is_ok();
    let Some(dir) = path.parent() else { return };
    if !wrote {
        // Pressure-driven: the quota may not be exceeded yet (small or shared /dev/shm), so
        // halve what the cache holds and retry once.
        let held: u64 = fs::read_dir(dir)
            .into_iter()
            .flatten()
            .flatten()
            .filter_map(|e| e.metadata().ok())
            .map(|m| m.len())
            .sum();
        let _ = crate::shm_cache::enforce_shm_quota_lru(dir, (held / 2).max(1));
        let _ = crate::shm_cache::atomic_write_shm(path, bytes);
    } else if WRITES
        .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        .is_multiple_of(32)
    {
        let _ = crate::shm_cache::enforce_shm_quota_lru(dir, 0);
    }
}

pub(super) fn read_cached_eval_shm_reply(path: &Path) -> Option<ZygoteEvalReply> {
    let bytes = crate::shm_cache::read_verified_private_file_at(path)?;
    let mut cached_rep: ZygoteEvalReply = serde_json::from_slice(&bytes).ok()?;
    // Fail closed on entries without current provenance (older hosts, foreign writers).
    if !eval_reply_cacheable(&cached_rep) {
        let _ = crate::shm_cache::unlink_staging_nofollow(path);
        return None;
    }
    cached_rep.env_cache_hit = true;
    cached_rep.prefix_cache_hit = true;
    cached_rep.import_us = 0;
    cached_rep.prefix_us = 0;
    Some(cached_rep)
}

pub fn try_stateless_eval_shm_cache(
    cache_root: &Path,
    file: &Path,
    project_dir: Option<&Path>,
    lean_path: Option<&str>,
) -> Option<(String, ZygoteEvalReply)> {
    let source = fs::read_to_string(file).ok()?;
    if !is_pure_eval_source(&source) {
        return None;
    }
    let proj_dir = project_dir
        .map(crate::lake_build::find_project_root)
        .unwrap_or_else(|| crate::lake_build::find_project_root(file));
    if crate::lake_build::has_lake_config(&proj_dir) {
        crate::module_builder::try_project_lake_inputs_tag(&proj_dir).ok()?;
    }
    let may_declare_inputs = crate::module_builder::workspace_may_declare_lake_inputs(&proj_dir);
    let req_lp = match lean_path {
        Some(lp) => lp.to_string(),
        None if !crate::lake_build::has_lake_config(&proj_dir) => {
            crate::module_builder::caller_lean_path_utf8().ok()?.unwrap_or_default()
        }
        None if !may_declare_inputs
            && !proj_dir.join(".lake/packages").is_dir()
            && proj_dir.join(".lake/build/lib/lean").exists() =>
        {
            let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
            crate::lake_build::try_resolve_remote_lean_path(&canon_proj, None).ok()?
        }
        None => return None,
    };
    let toolchain = crate::lake_build::detect_toolchain(&proj_dir);
    let resolved_lean_args =
        crate::module_builder::try_resolve_lean_args_for_path(&proj_dir, Some(file)).ok()?;
    let caller_cwd = std::env::current_dir()
        .ok()
        .map(|p| crate::module_builder::path_to_utf8_lean_path_entry(&p))
        .transpose()
        .ok()?;
    let file_display = file.to_string_lossy();
    let (lean_bin, _, _, _) =
        crate::module_builder::resolve_toolchain_compiler(&proj_dir, &toolchain).ok()?;
    let mut env_vars: std::collections::HashMap<String, String> = std::env::vars().collect();
    env_vars.insert("LEAN_PATH".to_string(), req_lp.clone());
    if let Some(ref c) = caller_cwd {
        env_vars.insert("TURBO_LEAN_CALLER_CWD".to_string(), c.clone());
    }
    if crate::lake_build::has_lake_config(&proj_dir) {
        let canon_proj = proj_dir.canonicalize().unwrap_or_else(|_| proj_dir.clone());
        env_vars.insert(
            "TURBO_LEAN_PROJECT_DIR".to_string(),
            canon_proj.to_string_lossy().to_string(),
        );
    }
    let (imports_csv, _) = split_shard_for_zygote(&source);
    let context =
        try_resolve_zygote_context(&toolchain, &req_lp, &env_vars, &lean_bin, &imports_csv).ok()?;
    if context.lake_inputs_uncacheable {
        return None;
    }
    let filename = compute_eval_shm_cache_filename(
        &context,
        &file_display,
        caller_cwd.as_deref(),
        &source,
        &resolved_lean_args,
    )
    .ok()?;
    crate::shm_cache::register_store_root(cache_root);
    let base_staging =
        if Path::new("/dev/shm").is_dir() || std::env::var("TURBO_LEAN_STAGING_DIR").is_ok() {
            crate::shm_cache::ensure_verified_private_staging_dir(None)
                .unwrap_or_else(|| cache_root.join("staging"))
        } else {
            cache_root.join("staging")
        };
    if base_staging.starts_with(cache_root)
        && crate::db::open_store_dir_fd(cache_root, &base_staging.join("eval_shm_cache"), false).is_err()
    {
        return None;
    }
    let path = base_staging.join("eval_shm_cache").join(filename);
    let cached_rep = read_cached_eval_shm_reply(&path)?;
    Some((source, cached_rep))
}

#[allow(clippy::too_many_arguments)]
pub fn try_local_zygote_eval(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    toolchain: &str,
    lean_path: &str,
    source: &str,
    file_name: Option<&str>,
    timeout_ms: u64,
) -> Option<ZygoteEvalReply> {
    try_local_zygote_eval_with_args(
        store,
        env_vars,
        lean_bin,
        toolchain,
        lean_path,
        source,
        file_name,
        timeout_ms,
        &[],
    )
    .ok()
    .flatten()
}

#[derive(Debug, Deserialize)]
pub(super) struct DaemonEvalEnvelope {
    #[serde(flatten)]
    pub(super) reply: ZygoteEvalReply,
    #[serde(default)]
    pub(super) executed_execution_identity: Option<String>,
    #[serde(default)]
    pub(super) binding_ok: bool,
}

impl std::ops::Deref for DaemonEvalEnvelope {
    type Target = ZygoteEvalReply;
    fn deref(&self) -> &Self::Target {
        &self.reply
    }
}

pub(super) fn finish_eval_http_request(response: Result<Vec<u8>>) -> Result<Option<DaemonEvalEnvelope>> {
    match response {
        Ok(bytes) => serde_json::from_slice::<DaemonEvalEnvelope>(&bytes)
            .map(Some)
            .map_err(|err| anyhow::anyhow!("unparseable zygote /eval reply: {err}")),
        Err(err)
            if is_expired_daemon_transport_error(&err)
                || is_daemon_store_unavailable_error(&err) =>
        {
            Ok(None)
        }
        Err(err) => Err(extract_http_error_detail(err)),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn try_local_zygote_eval_with_args(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
    lean_bin: &Path,
    toolchain: &str,
    lean_path: &str,
    source: &str,
    file_name: Option<&str>,
    timeout_ms: u64,
    lean_args: &[String],
) -> Result<Option<ZygoteEvalReply>> {
    let filtered_args = match crate::module_builder::validate_effective_lean_args(lean_args) {
        Ok(args) => args,
        Err(error) => {
            return Ok(Some(ZygoteEvalReply {
                errors: vec![format!("{error:#}")],
                ..Default::default()
            }))
        }
    };
    let effective_tc = if toolchain.is_empty() || toolchain == "unknown" {
        "leanprover/lean4:v4.36.0"
    } else {
        toolchain
    };
    let resolved_lean_bin;
    let lean_bin = if !lean_bin.exists() && lean_bin.components().count() == 1 {
        match crate::server::resolve_server_lean_env_and_bin(store, effective_tc, "") {
            Ok((_, bin)) => {
                resolved_lean_bin = bin;
                resolved_lean_bin.as_path()
            }
            Err(_) => lean_bin,
        }
    } else {
        lean_bin
    };
    let (imports_csv, _) = split_shard_for_zygote(source);
    let context =
        try_resolve_zygote_context(effective_tc, lean_path, env_vars, lean_bin, &imports_csv)?;
    let timeout_ms = if timeout_ms > 0 {
        timeout_ms
    } else {
        invocation_timeout_ms().unwrap_or(0)
    };
    let t0 = std::time::Instant::now();
    let caller_cwd = env_vars.get("TURBO_LEAN_CALLER_CWD").cloned().or_else(|| {
        std::env::current_dir()
            .ok()
            .map(|p| p.to_string_lossy().to_string())
    });
    let eval_shm_file = if !context.lake_inputs_uncacheable && is_pure_eval_source(source) {
        let filename = compute_eval_shm_cache_filename(
            &context,
            file_name.unwrap_or(""),
            caller_cwd.as_deref(),
            source,
            &filtered_args,
        )?;
        let dir = store.fast_staging_dir().join("eval_shm_cache");
        if crate::shm_cache::ensure_private_dir_all(&dir).is_ok() {
            let path = dir.join(filename);
            if let Some(cached_rep) = read_cached_eval_shm_reply(&path) {
                return Ok(Some(cached_rep));
            }
            Some(path)
        } else {
            None
        }
    } else {
        None
    };

    let existing_daemon = if daemon_disabled() {
        None
    } else {
        current_exe_daemon_paths(store)
            .and_then(|(_, exe_mtime_sec, exe_mtime_nsec, _, state_file)| {
                check_store_daemon_json_ok(&store.root).ok()?;
                #[cfg(test)]
                if let Some(injected) = check_existing_daemon_state_anchored(Some(&store.root), &store.root.join("zygote_daemon.json"), exe_mtime_sec, exe_mtime_nsec) {
                    return Some(injected);
                }
                check_existing_daemon_state_anchored(Some(&store.root), &state_file, exe_mtime_sec, exe_mtime_nsec)
                    .or_else(|| check_existing_daemon_state_anchored(Some(&store.root), &store.root.join("zygote_daemon.json"), exe_mtime_sec, exe_mtime_nsec))
            })
            .or_else(|| ensure_local_zygote_daemon_with_token(store, env_vars))
    };

    let Some((base_url, auth_token)) = existing_daemon else {
        anyhow::ensure!(cfg!(test) || daemon_disabled(), "Shared daemon startup failed; set TURBO_LEAN_NO_DAEMON=1 for in-process execution");
        let (rep, executed_binding, executed_identity) = eval_with_resolved_context_opts_with_args(
            store,
            effective_tc,
            lean_path,
            env_vars,
            lean_bin,
            source,
            false,
            true,
            file_name,
            if timeout_ms > 0 {
                Some(timeout_ms)
            } else {
                None
            },
            &filtered_args,
            Some(&context),
        )?;
        if eval_reply_cacheable(&rep) {
            if executed_binding == ClosureBinding::Bound && executed_identity == context.identity {
                if let Some(ref path) = eval_shm_file {
                    if let Ok(bytes) = serde_json::to_vec(&rep) {
                        write_eval_shm_cache(path, &context.closure, &bytes);
                    }
                }
            }
            warm_local_zygote_daemon_nonblocking(store, env_vars);
        }
        return Ok(Some(rep));
    };
    let endpoint = format!("{}/eval", base_url.trim_end_matches('/'));
    let mut forwarded_env: std::collections::HashMap<String, String> = std::env::vars()
        .filter(|(k, v)| crate::server::is_safe_lean_env_key(k) && !v.contains('\0'))
        .collect();
    for (k, v) in env_vars {
        if crate::server::is_safe_lean_env_key(k) && !v.contains('\0') {
            forwarded_env.insert(k.clone(), v.clone());
        }
    }
    let effective_timeout_opt = if timeout_ms > 0 {
        Some(timeout_ms)
    } else {
        None
    };
    let policy = request_policy(env_vars);
    let allowed_axioms: Vec<String> = policy
        .get(crate::splitter::ALLOWED_AXIOMS_ENV)
        .map(|s| {
            s.split(',')
                .map(str::trim)
                .filter(|p| !p.is_empty())
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let body = serde_json::to_vec(&serde_json::json!({
        "toolchain": effective_tc,
        "lean_path": context.lean_path,
        "execution_identity": context.identity,
        "source": source,
        "file_name": file_name,
        "cwd": caller_cwd,
        "env_vars": forwarded_env,
        "allowed_axioms": allowed_axioms,
        "policy_tags": request_policy(env_vars),
        "timeout_ms": effective_timeout_opt,
        "verify_determinism": false,
        "lean_args": filtered_args
    }))?;
    let http_timeout = effective_timeout_opt.map(|ms| ms.saturating_add(250));
    let outcome = match http_request_with_timeout_and_token(
        "POST",
        &endpoint,
        "application/json",
        &body,
        http_timeout,
        Some(&auth_token),
        || {},
    ) {
        Ok(b) => finish_eval_http_request(Ok(b))?,
        Err(e) => {
            if let Some(limit_ms) = effective_timeout_opt {
                if t0.elapsed().as_millis() as u64 >= limit_ms
                    || e.to_string().contains("Resource temporarily unavailable")
                    || e.to_string().contains("timed out")
                    || e.to_string().contains("TimedOut")
                {
                    return Ok(Some(ZygoteEvalReply::timed_out_reply(
                        true,
                        t0.elapsed().as_micros() as u64,
                        limit_ms,
                        0,
                        String::new(),
                        None,
                    )));
                }
            }
            if is_daemon_store_unavailable_error(&e) {
                return Ok(None);
            }
            if !is_expired_daemon_transport_error(&e) {
                return Err(extract_http_error_detail(e));
            }
            if let Some((_, _, _, _, state_file)) = current_exe_daemon_paths(store) {
                retire_dead_daemon_record(&store.root, &state_file, &auth_token);
            }
            let Some((retry_url, retry_token)) =
                ensure_local_zygote_daemon_with_token(store, env_vars)
            else {
                return Ok(None);
            };
            let retry_endpoint = format!("{}/eval", retry_url.trim_end_matches('/'));
            finish_eval_http_request(http_request_with_timeout_and_token(
                "POST",
                &retry_endpoint,
                "application/json",
                &body,
                http_timeout,
                Some(&retry_token),
                || {},
            ))?
        }
    };
    if let Some(ref env) = outcome {
        if eval_reply_cacheable(&env.reply)
            && env.binding_ok
            && env.executed_execution_identity.as_deref() == Some(context.identity.as_str())
        {
            if let Some(ref path) = eval_shm_file {
                if let Ok(bytes) = serde_json::to_vec(&env.reply) {
                    write_eval_shm_cache(path, &context.closure, &bytes);
                }
            }
        }
    }
    Ok(outcome.map(|env| env.reply))
}

/// Fast `(path, dev, ino, size, mtime_ns, ctime_ns)` memo for the Lean compiler binary digest.
pub(super) fn memoized_compiler_digest(compiler_path: &Path) -> String {
    if let Some(stat_key) = fast_file_stat_key(compiler_path) {
        let memo = COMPILER_DIGEST_MEMO.get_or_init(Default::default);
        if let Ok(guard) = memo.lock() {
            if let Some(hit) = guard.get(&stat_key) {
                return hit.clone();
            }
        }
        let digest = fs::read(compiler_path)
            .map(|bytes| blake3::hash(&bytes).to_hex().to_string())
            .unwrap_or_default();
        if let Ok(mut guard) = memo.lock() {
            if guard.len() >= 64 {
                guard.clear();
            }
            guard.insert(stat_key, digest.clone());
        }
        return digest;
    }
    fs::read(compiler_path)
        .map(|bytes| blake3::hash(&bytes).to_hex().to_string())
        .unwrap_or_default()
}

/// Thread-local RAII guard that temporarily sets `INBOUND_POLICY` to a worktree's merged
/// effective policy while running `.olean` audits, kernel replays, and fallback checks.
struct ScopedCowInboundPolicyGuard(Option<std::collections::BTreeMap<String, String>>);

impl ScopedCowInboundPolicyGuard {
    fn enter(policy: std::collections::BTreeMap<String, String>) -> Self {
        let prev = INBOUND_POLICY.with(|cell| cell.borrow_mut().replace(policy));
        Self(prev)
    }
}

impl Drop for ScopedCowInboundPolicyGuard {
    fn drop(&mut self) {
        let prev = self.0.take();
        INBOUND_POLICY.with(|cell| *cell.borrow_mut() = prev);
    }
}

struct CowEffectivePolicy {
    policy_map: std::collections::BTreeMap<String, String>,
    effective_env: std::collections::HashMap<String, String>,
    allowed_axioms: Vec<String>,
    policy_digest: String,
    toolchain_policy: String,
}

fn normalize_cow_policy_csv(items: impl IntoIterator<Item = String>) -> String {
    let mut tags: Vec<String> = items
        .into_iter()
        .flat_map(|s| {
            s.split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect::<Vec<_>>()
        })
        .collect();
    tags.sort_unstable();
    tags.dedup();
    tags.join(",")
}

/// Resolve the effective policy for ONE request against `canon_wt`:
/// - Reads and validates `<canon_wt>/turbo-lean.toml` (fail-closed on malformed TOML).
/// - Starts from the caller's per-request `request_policy(env_vars)` (NEVER reusing attach-time
///   caller policy!).
/// - When not in strict-standard mode, fills any unset/empty caller policy key from
///   `<canon_wt>/turbo-lean.toml` (`[axioms]`, `[csimp]`, `[unsafe]`, `[implemented_by]`, `[ffi]`).
fn resolve_cow_pool_effective_policy(
    canon_wt: &Path,
    toolchain: &str,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<CowEffectivePolicy> {
    let config_text = match crate::splitter::read_project_config(canon_wt, None)? {
        Some(raw) => {
            toml::from_str::<toml::Value>(&raw).with_context(|| {
                format!("Malformed turbo-lean.toml in {}", canon_wt.display())
            })?;
            raw
        }
        None => String::new(),
    };
    let strict_standard = is_strict_standard_axioms_env(env_vars);
    let mut policy = request_policy(env_vars);
    if !strict_standard && !config_text.is_empty() {
        for (section, env_key) in [
            ("axioms", crate::splitter::ALLOWED_AXIOMS_ENV),
            ("csimp", "TURBO_LEAN_ALLOWED_CSIMP"),
            ("unsafe", "TURBO_LEAN_ALLOWED_UNSAFE"),
            ("implemented_by", "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY"),
            ("ffi", "TURBO_LEAN_ALLOWED_FFI"),
        ] {
            let caller_val = policy.get(env_key).map(String::as_str).unwrap_or("");
            if caller_val.is_empty() {
                if let Some(cfg_items) =
                    crate::shm_cache::toml_string_array(&config_text, section, "allow")
                {
                    let merged = normalize_cow_policy_csv(cfg_items);
                    if !merged.is_empty() {
                        policy.insert(env_key.to_string(), merged);
                    }
                }
            }
        }
    }
    let mut allow_macro_cmd_active = false;
    if !strict_standard {
        let caller_macro = env_vars
            .get(crate::splitter::ALLOW_MACRO_CMD_ENV)
            .cloned()
            .or_else(|| {
                if crate::zygote::has_inbound_mcp_policy()
                    || std::env::var(crate::splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV).as_deref()
                        != Ok("1")
                {
                    crate::zygote::inbound_setting(crate::splitter::ALLOW_MACRO_CMD_ENV)
                } else {
                    None
                }
            });
        allow_macro_cmd_active = match caller_macro {
            Some(v) if !v.trim().is_empty() => {
                matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true")
            }
            _ => {
                !config_text.is_empty()
                    && crate::shm_cache::toml_value(&config_text, "hygiene", "allow_macro_cmd")
                        .map(|v| crate::shm_cache::unquote_toml_scalar(&v))
                        .is_some_and(|v| {
                            matches!(v.trim().to_ascii_lowercase().as_str(), "true" | "1")
                        })
            }
        };
        if allow_macro_cmd_active {
            policy.insert(
                crate::splitter::ALLOW_MACRO_CMD_ENV.to_string(),
                "1".to_string(),
            );
        }
    }
    let mut effective_env = env_vars.clone();
    if !allow_macro_cmd_active {
        effective_env.remove(crate::splitter::ALLOW_MACRO_CMD_ENV);
    }
    for (k, v) in &policy {
        effective_env.insert(k.clone(), v.clone());
    }
    if strict_standard {
        effective_env.insert(STRICT_STANDARD_AXIOMS_ENV.to_string(), "1".to_string());
    } else {
        effective_env.remove(STRICT_STANDARD_AXIOMS_ENV);
    }

    let extra_axioms: Vec<String> = policy
        .get(crate::splitter::ALLOWED_AXIOMS_ENV)
        .map(String::as_str)
        .unwrap_or("")
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
        .collect();
    let allowed_axioms = crate::splitter::allowed_axioms_with_extra(&extra_axioms);
    let policy_digest = blake3::hash(
        &serde_json::to_vec(&(&policy, strict_standard)).expect("policy serializes"),
    )
    .to_hex()
    .to_string();
    let base_policy = format!(
        "{}#{}#{}",
        toolchain,
        allowed_axioms.join(","),
        policy_digest
    );
    let compiler_path = fs::canonicalize(lean_bin).unwrap_or_else(|_| lean_bin.to_path_buf());
    let compiler_digest = memoized_compiler_digest(&compiler_path);
    let compiler_identity = blake3::hash(
        &serde_json::to_vec(&(&base_policy, &compiler_path, compiler_digest))
            .expect("compiler identity serializes"),
    )
    .to_hex()
    .to_string();
    let toolchain_policy = format!("{}#{}", base_policy, compiler_identity);
    Ok(CowEffectivePolicy {
        policy_map: policy,
        effective_env,
        allowed_axioms,
        policy_digest,
        toolchain_policy,
    })
}

fn cow_pool_effective_lean_path(
    worktree: &Path,
    lean_path_override: Option<&str>,
    lean_bin: &Path,
) -> Result<String> {
    crate::module_builder::ensure_caller_lean_path_utf8()?;
    let tc_lib = toolchain_lib_dir(lean_bin);
    let mut parts: Vec<String> = Vec::new();
    let mut add_raw = |raw: &str, strict: bool| -> Result<()> {
        anyhow::ensure!(!raw.contains('\0'), "non-UTF8 LEAN_PATH is unsupported");
        for p in split_lean_path(raw) {
            if strict {
                anyhow::ensure!(
                    !p.components()
                        .any(|c| c == std::path::Component::ParentDir),
                    "Invalid `lean_path` entry containing `..`: `{}`",
                    p.display()
                );
                let resolved = if p.is_relative() {
                    worktree.join(&p)
                } else {
                    p.clone()
                };
                crate::module_builder::path_to_utf8_lean_path_entry(&resolved)?;
                let canon = fs::canonicalize(&resolved)
                    .with_context(|| format!("Invalid `lean_path` directory: `{}`", p.display()))?;
                anyhow::ensure!(
                    canon.is_dir(),
                    "`lean_path` entry must be a directory: `{}`",
                    canon.display()
                );
                let norm = crate::module_builder::path_to_utf8_lean_path_entry(&canon)?;
                if !is_toolchain_dir_match(Path::new(&norm), tc_lib.as_deref())
                    && !parts.iter().any(|x| x == &norm)
                {
                    parts.push(norm);
                }
            } else {
                let anchored = crate::module_builder::anchor_lean_path_entry(p)?;
                let norm_pb = fs::canonicalize(&anchored).unwrap_or(anchored);
                let norm = crate::module_builder::path_to_utf8_lean_path_entry(&norm_pb)?;
                if !is_toolchain_dir_match(Path::new(&norm), tc_lib.as_deref())
                    && !parts.iter().any(|x| x == &norm)
                {
                    parts.push(norm);
                }
            }
        }
        Ok(())
    };
    if let Some(lp) = lean_path_override.filter(|s| !s.is_empty()) {
        add_raw(lp, true)?;
    } else {
        let resolved = crate::lake_build::try_resolve_remote_lean_path(worktree, None)?;
        if !resolved.is_empty() {
            add_raw(&resolved, false)?;
        }
        let local_lib = worktree.join(".lake/build/lib/lean");
        if local_lib.is_dir() {
            add_raw(&crate::module_builder::path_to_utf8_lean_path_entry(&local_lib)?, false)?;
        }
        let pkgs_dir = worktree.join(".lake/packages");
        if let Ok(entries) = fs::read_dir(&pkgs_dir) {
            let mut pkg_dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            pkg_dirs.sort();
            for pkg in pkg_dirs {
                let lib = pkg.join(".lake/build/lib/lean");
                if lib.is_dir() {
                    add_raw(&crate::module_builder::path_to_utf8_lean_path_entry(&lib)?, false)?;
                }
            }
        }
    }
    if let Some(ref tc) = tc_lib {
        let norm_pb = fs::canonicalize(tc).unwrap_or_else(|_| tc.clone());
        let norm = crate::module_builder::path_to_utf8_lean_path_entry(&norm_pb)?;
        if !parts.iter().any(|x| x == &norm) {
            parts.push(norm);
        }
    }
    Ok(parts.join(":"))
}

/// Resolve Lean source roots for `canon_wt` honoring Lake `srcDir` (package and library-level)
/// when a lakefile is present, falling back to `[canon_wt, canon_wt/lean, canon_wt/src]`.
///
/// The worktree is the workspace root package, so it resolves as one: a root `lean_lib` whose
/// `srcDir` the static gate refuses (e.g. `".."`, relative to the package `srcDir`) is resolved
/// here against the package `srcDir` and must canonicalize inside the worktree, else attach fails
/// closed. Every declared root must canonicalize inside the worktree (no symlink escape).
fn resolve_worktree_src_roots(canon_wt: &Path) -> Result<Vec<PathBuf>> {
    let mut roots: Vec<PathBuf> = Vec::new();
    let has_lakefile = canon_wt.join("lakefile.toml").try_exists()?
        || canon_wt.join("lakefile.lean").try_exists()?;
    if has_lakefile {
        let pkg = crate::module_builder::resolve_package_config(canon_wt, true)
            .with_context(|| format!("Failed to resolve Lean options in {}", canon_wt.display()))?;
        let pkg_src = if pkg.src_dir.is_absolute() {
            pkg.src_dir.clone()
        } else {
            pkg.pkg_root.join(&pkg.src_dir)
        };
        let mut push_contained = |p: PathBuf, what: &str| -> Result<()> {
            let Ok(canon) = fs::canonicalize(&p) else {
                return Ok(());
            };
            anyhow::ensure!(
                canon.starts_with(canon_wt),
                "{what} `{}` resolves to `{}` outside the worktree `{}`: fail-closed",
                p.display(),
                canon.display(),
                canon_wt.display()
            );
            if canon.is_dir() && !roots.contains(&canon) {
                roots.push(canon);
            }
            Ok(())
        };
        for lib in &pkg.libs {
            let lib_src = match (&lib.src_dir, &lib.refused_src_dir) {
                (Some(sd), _) => Some(sd.clone()),
                (None, Some(raw)) => {
                    anyhow::ensure!(
                        raw.is_relative(),
                        "`lean_lib` `{}` has an absolute `srcDir` `{}`: fail-closed",
                        lib.name,
                        raw.display()
                    );
                    Some(raw.clone())
                }
                (None, None) => None,
            };
            if let Some(sd) = lib_src {
                // Resolved like the OS (and Lake) would: `canonicalize` follows `..` physically.
                push_contained(pkg_src.join(sd), &format!("`lean_lib` `{}` srcDir", lib.name))?;
            }
        }
        push_contained(pkg_src, "package srcDir")?;
    } else {
        for cand in [
            canon_wt.join("lean"),
            canon_wt.join("src"),
            canon_wt.to_path_buf(),
        ] {
            if let Ok(canon) = fs::canonicalize(&cand) {
                if canon.is_dir() && canon.starts_with(canon_wt) && !roots.contains(&canon) {
                    roots.push(canon);
                }
            }
        }
    }
    if roots.is_empty() {
        roots.push(canon_wt.to_path_buf());
    }
    // Sort longest paths first so nested `srcDir` roots always win over parent roots.
    roots.sort_by(|a, b| {
        b.as_os_str()
            .len()
            .cmp(&a.as_os_str().len())
            .then_with(|| a.cmp(b))
    });
    Ok(roots)
}

fn lean_path_to_module_name(lean_path: &Path, src_roots: &[PathBuf]) -> Option<String> {
    let canon = fs::canonicalize(lean_path).unwrap_or_else(|_| lean_path.to_path_buf());
    for root in src_roots {
        if let Ok(rel) = canon.strip_prefix(root) {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if let Some(stem) = rel_str.strip_suffix(".lean") {
                let trimmed = stem.trim_start_matches('/');
                if !trimmed.is_empty() {
                    return Some(crate::module_builder::rel_slash_to_module_name(trimmed));
                }
            }
        }
    }
    None
}

/// Every source file under `src_roots` that names `mod_name`, canonicalized and contained in the
/// root it was found under (a symlink escaping its root is skipped). Several matches mean an
/// ambiguous mapping: callers that gate on sources must check all of them.
fn module_name_to_lean_paths(mod_name: &str, src_roots: &[PathBuf]) -> Vec<PathBuf> {
    let rel = PathBuf::from(format!(
        "{}.lean",
        crate::module_builder::module_name_to_rel_slash(mod_name)
    ));
    let mut out: Vec<PathBuf> = Vec::new();
    for root in src_roots {
        let cand = root.join(&rel);
        if !cand.is_file() {
            continue;
        }
        if let Ok(canon) = fs::canonicalize(&cand) {
            if canon.starts_with(root) && !out.contains(&canon) {
                out.push(canon);
            }
        }
    }
    out
}

fn module_name_to_lean_path(mod_name: &str, src_roots: &[PathBuf]) -> Option<PathBuf> {
    module_name_to_lean_paths(mod_name, src_roots).into_iter().next()
}

/// Detect dirty/modified `.lean` files under `canon_wt` via git (supporting subdirectory
/// worktrees via `--show-toplevel`, uncommitted/untracked files, and branch diffs against
/// `origin/main`, `main`, `origin/master`, `master`). Returns canonical paths under `canon_wt`.
fn detect_worktree_dirty_lean_paths(canon_wt: &Path) -> std::collections::BTreeSet<PathBuf> {
    let mut dirty = std::collections::BTreeSet::new();
    let run_git = |args: &[&str]| -> Option<Vec<u8>> {
        let out = Command::new("git")
            .arg("-C")
            .arg(canon_wt)
            .args([
                "-c",
                "core.fsmonitor=false",
                "-c",
                "core.hooksPath=/dev/null",
            ])
            .args(args)
            .stdin(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .output()
            .ok()?;
        out.status.success().then_some(out.stdout)
    };
    let Some(top_bytes) = run_git(&["rev-parse", "--show-toplevel"]) else {
        return dirty;
    };
    let top_str = String::from_utf8_lossy(&top_bytes).trim().to_string();
    if top_str.is_empty() {
        return dirty;
    }
    let git_top = fs::canonicalize(&top_str).unwrap_or_else(|_| PathBuf::from(top_str));
    let mut record = |rel: &str| {
        if !rel.ends_with(".lean") {
            return;
        }
        let full = git_top.join(rel);
        let canon = fs::canonicalize(&full).unwrap_or(full);
        if canon.starts_with(canon_wt) {
            dirty.insert(canon);
        }
    };
    if let Some(bytes) = run_git(&["status", "--porcelain", "-z", "--untracked-files=all"]) {
        let mut iter = bytes.split(|&b| b == 0).filter(|s| !s.is_empty());
        while let Some(rec) = iter.next() {
            if rec.len() < 4 {
                continue;
            }
            let status_x = rec[0];
            let path = String::from_utf8_lossy(&rec[3..]).to_string();
            record(&path);
            if status_x == b'R' || status_x == b'C' {
                if let Some(orig) = iter.next() {
                    record(&String::from_utf8_lossy(orig));
                }
            }
        }
    }
    for base_ref in ["origin/main", "main", "origin/master", "master"] {
        if let Some(mb_out) = run_git(&["merge-base", "HEAD", base_ref]) {
            let mb = String::from_utf8_lossy(&mb_out).trim().to_string();
            if !mb.is_empty() {
                if let Some(diff_out) =
                    run_git(&["diff", "--name-only", "-z", &format!("{mb}..HEAD")])
                {
                    for rec in diff_out.split(|&b| b == 0).filter(|s| !s.is_empty()) {
                        record(&String::from_utf8_lossy(rec));
                    }
                }
                break;
            }
        }
    }
    dirty
}

pub(super) struct ScannedOleanModule {
    pub(super) olean_path: PathBuf,
    pub(super) olean_hash: String,
    pub(super) olean_mtime_ns: i128,
    pub(super) deps: Vec<String>,
    pub(super) import_specs: Vec<crate::module_builder::ParsedImport>,
    pub(super) is_module: bool,
    pub(super) lean_source_path: Option<PathBuf>,
}

pub(super) fn scan_worktree_modules_and_sources(
    canon_wt: &Path,
    effective_lean_path: &str,
    tc_lib: Option<&Path>,
    src_roots: &[PathBuf],
) -> Result<(
    std::collections::BTreeMap<String, ScannedOleanModule>,
    std::collections::BTreeMap<String, (PathBuf, FastFileStatKey)>,
    Vec<FastFileStatKey>,
)> {
    let mut modules = std::collections::BTreeMap::new();
    let mut watched_stats = Vec::new();
    let mut seen_watched = std::collections::HashSet::new();
    // H-C4b: stable observations persist across daemon restarts (one load, one write).
    let _digest_index = DigestIndexSession::begin(&split_lean_path(effective_lean_path));

    for dir in split_lean_path(effective_lean_path) {
        if is_toolchain_dir_match(&dir, tc_lib) || !dir.is_dir() {
            continue;
        }
        if let Some(sk) = fast_file_stat_key(&dir) {
            if seen_watched.insert(sk.path.clone()) {
                watched_stats.push(sk);
            }
        }
        for entry in walkdir::WalkDir::new(&dir).into_iter().flatten() {
            if !entry.file_type().is_file() {
                continue;
            }
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("olean") {
                continue;
            }
            let Ok(rel) = path.strip_prefix(&dir) else {
                continue;
            };
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            let Some(stem) = rel_str.strip_suffix(".olean") else {
                continue;
            };
            let mod_name = crate::module_builder::rel_slash_to_module_name(stem);
            if modules.contains_key(&mod_name) {
                continue;
            }
            // D7: ONE stable observation per artifact (#D7-01): the hash, the imports and the
            // watched stat all come from the same `digest_olean_path_entry` read (which goes
            // through the stat-trusted process digest memo). An unstable or unparseable artifact
            // (e.g. a concurrent rebuild) is retried, then fails the attach closed (#D7-02).
            let mut observed = None;
            for _ in 0..3 {
                let e = digest_olean_path_entry(path);
                if let (Some(h), Some(sig), true) = (e.hashes[0].clone(), e.stats[0], e.deps.is_some()) {
                    observed = Some((e, h, sig));
                    break;
                }
            }
            let Some((olean_entry, olean_hash, sig)) = observed else {
                anyhow::bail!(
                    "`.olean` `{}` of `{mod_name}` could not be read as one stable, parseable observation (concurrent rebuild?): pool.attach fails closed; retry once the build settles",
                    path.display()
                );
            };
            let olean_mtime_ns = (sig.mtime_sec as i128) * 1_000_000_000 + (sig.mtime_nsec as i128);
            let sk = FastFileStatKey {
                path: path.to_path_buf(),
                dev: sig.dev,
                ino: sig.ino,
                size: sig.size,
                mtime_ns: olean_mtime_ns,
                ctime_ns: sig.ctime_ns(),
            };
            if seen_watched.insert(sk.path.clone()) {
                watched_stats.push(sk);
            }
            let lean_source_path = module_name_to_lean_path(&mod_name, src_roots);
            let (import_specs, is_module) = olean_entry
                .parsed_imports
                .unwrap_or_else(|| (Vec::new(), false));
            modules.insert(
                mod_name,
                ScannedOleanModule {
                    olean_path: path.to_path_buf(),
                    olean_hash,
                    olean_mtime_ns,
                    deps: olean_entry.deps.unwrap_or_default(), // `Some` checked above
                    import_specs,
                    is_module,
                    lean_source_path,
                },
            );
        }
    }

    // Walk all project `.lean` sources under `src_roots` so post-attach edits to ANY imported
    // `.lean` file invalidate `watched_stats` and reclassify that module out of `base`.
    let mut lean_sources = std::collections::BTreeMap::new();
    for root in src_roots {
        if !root.is_dir() {
            continue;
        }
        for entry in walkdir::WalkDir::new(root)
            .into_iter()
            .filter_entry(|e| {
                if e.depth() == 0 {
                    return true;
                }
                let name = e.file_name().to_string_lossy();
                !matches!(name.as_ref(), ".lake" | ".git" | "target" | ".elan")
            })
            .flatten()
        {
            if !entry.file_type().is_file() {
                continue;
            }
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("lean") {
                continue;
            }
            let canon = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
            if let Some(sk) = fast_file_stat_key(&canon) {
                if seen_watched.insert(sk.path.clone()) {
                    watched_stats.push(sk.clone());
                }
                if let Some(mod_name) = lean_path_to_module_name(&canon, src_roots) {
                    lean_sources.entry(mod_name).or_insert((canon, sk));
                }
            }
        }
    }

    // Watch project config files (`lean-toolchain`, `lakefile.*`, `lake-manifest.json`, `turbo-lean.toml`).
    for cfg_name in [
        "lean-toolchain",
        "lakefile.toml",
        "lakefile.lean",
        "lake-manifest.json",
        "turbo-lean.toml",
    ] {
        if let Some(sk) = fast_file_stat_key(&canon_wt.join(cfg_name)) {
            if seen_watched.insert(sk.path.clone()) {
                watched_stats.push(sk);
            }
        }
    }

    Ok((modules, lean_sources, watched_stats))
}

/// Project modules whose `.olean` is missing or out of date with their `.lean` source: attach
/// defers them (delta), so they are compiled from source and gated before any import.
///
/// An `.olean` strictly newer than its source is current. An older one, or one with the same
/// mtime, is current only when its Lake `.trace` binds it to the source as it is now. Equal
/// timestamps prove nothing: Linux file times come from a coarse clock, so an edit right after a
/// build can carry the `.olean`'s exact mtime. (D04-05: a fresh checkout restored by
/// `lake exe cache get` keeps cache-time `.olean` mtimes below checkout-time source mtimes, and
/// classing those modules as delta kept every root module out of the base gate's policy audit.
/// The check is `module_builder`'s Lake freshness check (`verify_module_lake_sidecars_*`): full
/// recorded inputs whose source hash is the source's Lake hash, a `depHash` that hashes them, and
/// `.olean`/`.ilean` outputs equal to the bytes on disk. A synthetic (artifact-cache) trace
/// records no source hash, so it proves nothing here. Imports need no check: a module importing
/// a delta module is delta itself. Base modules are kernel-replayed and policy-audited either way.
fn attach_stale_source_modules(
    lean_sources: &std::collections::BTreeMap<String, (PathBuf, FastFileStatKey)>,
    all_modules: &std::collections::BTreeMap<String, ScannedOleanModule>,
) -> Vec<String> {
    let current = |mod_name: &str, src: &Path, scanned: &ScannedOleanModule| -> bool {
        let Ok(src_raw) = fs::read_to_string(src) else {
            return false;
        };
        let records_outputs = || {
            fs::read(scanned.olean_path.with_extension("trace"))
                .ok()
                .and_then(|b| serde_json::from_slice::<serde_json::Value>(&b).ok())
                .is_some_and(|tv| tv.pointer("/outputs/o/0").is_some_and(|o| o.is_string()))
        };
        crate::module_builder::verify_module_lake_sidecars_inner_opts_ext(
            &scanned.olean_path,
            None,
            &crate::module_builder::module_name_to_rel_slash(mod_name),
            &src_raw,
            scanned.is_module,
            false,
            true,
            true,
            true,
        )
        .is_ok()
            && records_outputs()
    };
    lean_sources
        .iter()
        .filter(|(mod_name, (src, lean_stat))| match all_modules.get(*mod_name) {
            None => true,
            Some(scanned) => {
                lean_stat.mtime_ns >= scanned.olean_mtime_ns && !current(mod_name, src, scanned)
            }
        })
        .map(|(mod_name, _)| mod_name.clone())
        .collect()
}

/// Executable-only scope of a workspace: `lean_exe` roots that no `lean_lib` of the same package
/// selects (Lake builds them only as executables: Mathlib `runLinter`, a root `scripts.Cache`),
/// plus every module a `lean_lib` selects by root or glob (always importable).
#[derive(Default)]
struct ExeScope {
    exe_roots: std::collections::BTreeSet<String>,
    lib_globs: Vec<crate::module_builder::GlobSpec>,
}

impl ExeScope {
    fn of(cfg: &crate::module_builder::ProjectConfig) -> Self {
        use crate::module_builder::GlobSpec;
        let pkgs = || std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter());
        let lib_globs: Vec<GlobSpec> = pkgs()
            .flat_map(|pkg| pkg.libs.iter())
            .flat_map(|l| {
                l.roots
                    .iter()
                    .map(|r| GlobSpec::One(r.clone()))
                    .chain(l.globs.iter().cloned())
            })
            .collect();
        let mut scope = ExeScope {
            exe_roots: Default::default(),
            lib_globs,
        };
        scope.exe_roots = pkgs()
            .flat_map(|pkg| pkg.exes.iter().map(|e| e.root.clone()))
            .filter(|r| !scope.is_lib_module(r))
            .collect();
        scope
    }

    fn is_lib_module(&self, m: &str) -> bool {
        use crate::module_builder::GlobSpec;
        let under =
            |p: &str| m.len() > p.len() && m.starts_with(p) && m.as_bytes()[p.len()] == b'.';
        self.lib_globs.iter().any(|g| match g {
            GlobSpec::One(n) => n == m,
            GlobSpec::Submodules(p) => under(p),
            GlobSpec::AndSubmodules(p) => p == m || under(p),
        })
    }
}

/// Scanned modules reachable only from executable roots: the complement of the import closure of
/// all modules that nothing imports or that a `lean_lib` selects (executable roots excluded). A
/// module imported by any retained module (an executable root included) is retained, so no
/// retained module loses a dependency. Callers defer these modules (classify them as delta), they
/// never drop them: a later import of one is compiled and gated before use.
fn exe_only_modules(
    all_modules: &std::collections::BTreeMap<String, ScannedOleanModule>,
    scope: &ExeScope,
) -> Vec<String> {
    if scope.exe_roots.is_empty() {
        return Vec::new();
    }
    let imported: std::collections::HashSet<&str> = all_modules
        .values()
        .flat_map(|info| info.deps.iter().map(String::as_str))
        .collect();
    let mut keep: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut work: Vec<&str> = all_modules
        .keys()
        .map(String::as_str)
        .filter(|m| {
            !scope.exe_roots.contains(*m) && (!imported.contains(m) || scope.is_lib_module(m))
        })
        .collect();
    while let Some(m) = work.pop() {
        if !keep.insert(m.to_string()) {
            continue;
        }
        if let Some(info) = all_modules.get(m) {
            work.extend(
                info.deps
                    .iter()
                    .map(String::as_str)
                    .filter(|d| all_modules.contains_key(*d) && !keep.contains(*d)),
            );
        }
    }
    all_modules
        .keys()
        .filter(|m| !keep.contains(*m))
        .cloned()
        .collect()
}

fn minimal_root_imports_csv(
    base_modules: &std::collections::BTreeSet<String>,
    all_modules: &std::collections::BTreeMap<String, ScannedOleanModule>,
    effective_lean_path: &str,
) -> String {
    if base_modules.is_empty() {
        // Explicit `"Init"` avoids sending an empty column 0 (which `ZygoteWorker.lean`'s
        // `line.trimAscii` would strip along with the leading `\t`).
        return "Init".to_string();
    }
    let all_base_are_export_modules = base_modules.iter().all(|m| {
        all_modules.get(m).is_some_and(|info| {
            info.is_module && info.import_specs.iter().all(|s| !s.import_all)
        })
    });
    let mut imported_by_base = std::collections::HashSet::new();
    for m in base_modules {
        if let Some(info) = all_modules.get(m) {
            if all_base_are_export_modules {
                for spec in &info.import_specs {
                    if spec.is_exported && !spec.is_meta && base_modules.contains(&spec.module) {
                        imported_by_base.insert(spec.module.as_str());
                    }
                }
            } else {
                for dep in &info.deps {
                    if base_modules.contains(dep) {
                        imported_by_base.insert(dep.as_str());
                    }
                }
            }
        }
    }
    let mut roots: Vec<String> = base_modules
        .iter()
        .filter(|m| !imported_by_base.contains(m.as_str()))
        .cloned()
        .collect();
    if roots.is_empty() {
        roots = base_modules.iter().cloned().collect();
    }
    roots.sort();
    if all_base_are_export_modules {
        let mut entries = vec![
            "__MODULE__".to_string(),
            "p@Init".to_string(),
            "pm@Init".to_string(),
        ];
        entries.extend(roots.into_iter().map(|r| format!("p@{r}")));
        entries.join(",")
    } else {
        coalesce_proofkit_imports(&roots.join(","), effective_lean_path)
    }
}

fn compute_delta_hashes(
    canon_wt: &Path,
    delta_modules: &std::collections::BTreeMap<String, DeltaModuleInfo>,
    dirty_lean_paths: &std::collections::BTreeSet<PathBuf>,
) -> (String, String) {
    let mut mod_hasher = blake3::Hasher::new();
    mod_hasher.update(b"cow-pool-delta-mods:v2:");
    for (name, info) in delta_modules {
        mod_hasher.update(name.as_bytes());
        mod_hasher.update(b"=");
        mod_hasher.update(info.olean_hash.as_bytes());
        if let Some(ref lp) = info.lean_source_path {
            if let Ok(bytes) = fs::read(lp) {
                mod_hasher.update(b":src=");
                mod_hasher.update(blake3::hash(&bytes).to_hex().as_bytes());
            }
        }
        mod_hasher.update(b";");
    }
    let delta_modules_digest = mod_hasher.finalize().to_hex()[..32].to_string();

    let mut full_hasher = blake3::Hasher::new();
    full_hasher.update(b"cow-pool-delta-full:v2:");
    full_hasher.update(delta_modules_digest.as_bytes());
    full_hasher.update(b"|");
    for path in dirty_lean_paths {
        let rel = path
            .strip_prefix(canon_wt)
            .unwrap_or(path)
            .to_string_lossy()
            .replace('\\', "/");
        full_hasher.update(rel.as_bytes());
        full_hasher.update(b"=");
        if let Ok(bytes) = fs::read(path) {
            full_hasher.update(blake3::hash(&bytes).to_hex().as_bytes());
        } else {
            full_hasher.update(b"deleted");
        }
        full_hasher.update(b";");
    }
    let delta_label = full_hasher.finalize().to_hex()[..32].to_string();
    (delta_modules_digest, delta_label)
}

fn is_toolchain_module_name(m: &str) -> bool {
    m == "Init"
        || m.starts_with("Init.")
        || m == "Std"
        || m.starts_with("Std.")
        || m == "Lean"
        || m.starts_with("Lean.")
        || m == "Lake"
        || m.starts_with("Lake.")
}

pub(super) fn build_synthetic_project_config(
    canon_wt: &Path,
    toolchain: &str,
    lean_bin: &Path,
    src_roots: &[PathBuf],
) -> crate::module_builder::ProjectConfig {
    let tc_lib_lean = toolchain_lib_dir(lean_bin).unwrap_or_default();
    let tc_lib = tc_lib_lean.parent().map(Path::to_path_buf).unwrap_or_default();
    let lean_githash = memoized_compiler_digest(
        &fs::canonicalize(lean_bin).unwrap_or_else(|_| lean_bin.to_path_buf()),
    );
    let src_dir = src_roots
        .first()
        .cloned()
        .unwrap_or_else(|| canon_wt.to_path_buf());
    let name = canon_wt
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("worktree")
        .to_string();
    let root_pkg = crate::module_builder::PackageConfig { recipes_deferred: None,
        name: name.clone(),
        base_name: name,
        pkg_root: canon_wt.to_path_buf(),
        config_file_kind: "synthetic".to_string(),
        src_dir,
        build_dir: canon_wt.join(".lake/build"),
        bin_dir: canon_wt.join(".lake/build/bin"),
        lean_lib_dir: canon_wt.join(".lake/build/lib/lean"),
        native_lib_dir: canon_wt.join(".lake/build/lib"),
        ir_dir: canon_wt.join(".lake/build/ir"),
        packages_dir: canon_wt.join(".lake/packages"),
        more_lean_args: Vec::new(),
        weak_lean_args: Vec::new(),
        lean_options: std::collections::BTreeMap::new(),
        precompile_modules: false,
        platform_independent: None,
        default_targets: Vec::new(),
        libs: Vec::new(),
        exes: Vec::new(),
        extern_libs: Vec::new(),
        custom_targets: Vec::new(),
        inputs: Vec::new(),
        config_digest: String::new(),
        pre_recipe_config_digest: String::new(),
        output_ownership_known: false,
        output_dirs_known: false,
        unsupported: None,
        native_unsupported: None,
        link_unsupported: None,
    };
    crate::module_builder::ProjectConfig {
        toolchain: toolchain.to_string(),
        lean_bin: lean_bin.to_path_buf(),
        lean_githash,
        toolchain_lib_lean: tc_lib_lean,
        toolchain_lib: tc_lib,
        root_pkg,
        manifest_packages: Vec::new(),
        dep_pkgs: Vec::new(),
        canonical_config_digest: String::new(),
        is_untrusted: false,
    }
}

/// Process-wide memo of `.olean` import cones already gated: `(cone digest, audit policy digest,
/// policy-audited)`. A module's cone digest binds its own artifact digest and, recursively, the
/// cone digests of every module it imports, so a hit means byte-identical bytes for the module
/// and its whole import cone already passed kernel replay (and, when the flag is set, the policy
/// audit) under the same fully resolved audit policy ([`CowAuditPolicy`]).
static COW_AUDITED_CONES: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashSet<(String, String, bool)>>,
> = std::sync::OnceLock::new();

/// Source-hygiene verdicts by `(canonical source path, BLAKE3 of its bytes, allowed axioms)`:
/// a source verdict is a function of exactly these, independent of any `.olean` (#F3).
static COW_SOURCE_VERDICTS: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashSet<(PathBuf, String, String)>>,
> = std::sync::OnceLock::new();

/// Per-module cone digests over `snap`'s own (bound) entries. A module with any artifact lacking
/// a content hash, or importing such a module, gets no digest and is therefore never skipped.
pub(super) fn snapshot_cone_digests(snap: &ClosureSnapshot) -> std::collections::HashMap<String, String> {
    let mut out: std::collections::HashMap<String, Option<String>> =
        std::collections::HashMap::with_capacity(snap.entries.len());
    for start in snap.entries.keys() {
        // Iterative post-order DFS: Mathlib-scale import chains are hundreds deep.
        let mut stack: Vec<(String, bool)> = vec![(start.clone(), false)];
        let mut on_path: std::collections::HashSet<String> = std::collections::HashSet::new();
        while let Some((m, expanded)) = stack.pop() {
            if out.contains_key(&m) {
                continue;
            }
            let entry = match snap.entries.get(&m) {
                Some(Some((_, entry))) => entry,
                // Toolchain builtin (bound by the toolchain policy in the memo key).
                Some(None) => {
                    out.insert(m.clone(), Some(format!("tc:{m}")));
                    continue;
                }
                None => {
                    out.insert(m, None);
                    continue;
                }
            };
            let deps = entry.deps.clone().unwrap_or_default();
            if !expanded {
                if !on_path.insert(m.clone()) {
                    out.insert(m, None);
                    continue;
                }
                stack.push((m.clone(), true));
                for d in deps.iter().filter(|d| !out.contains_key(*d)) {
                    stack.push((d.clone(), false));
                }
                continue;
            }
            on_path.remove(&m);
            let own = entry.deps.as_ref().and(snapshot_module_artifact_set_digest(snap, &m));
            let digest = own.and_then(|own| {
                let mut dep_digests: Vec<(&String, &String)> = Vec::with_capacity(deps.len());
                for d in &deps {
                    dep_digests.push((d, out.get(d)?.as_ref()?));
                }
                dep_digests.sort();
                let mut h = blake3::Hasher::new();
                h.update(b"cow-audited-cone-v1\n");
                h.update(m.as_bytes());
                h.update(b"\n");
                h.update(own.as_bytes());
                for (d, dd) in dep_digests {
                    h.update(b"\n");
                    h.update(d.as_bytes());
                    h.update(b"=");
                    h.update(dd.as_bytes());
                }
                Some(h.finalize().to_hex().to_string())
            });
            out.insert(m, digest);
        }
    }
    out.into_iter()
        .filter_map(|(m, d)| Some((m, d.filter(|d| !d.starts_with("tc:"))?)))
        .collect()
}

fn normalized_policy_csv(v: Option<&str>) -> Vec<String> {
    let mut out: Vec<String> = v
        .unwrap_or_default()
        .split(',')
        .map(|p| p.trim().to_string())
        .filter(|p| !p.is_empty())
        .collect();
    out.sort();
    out.dedup();
    out
}

/// The complete `--audit-modules` policy of one CoW gate run, resolved ONCE (#F2): the request's
/// policy map and strictness, plus the project-derived pinned FFI allowances (which read live
/// manifest and source state). The same object builds every audit command (bisected retries
/// included) and every memo key, so a key can never describe a different policy than the one
/// the audit applied.
struct CowAuditPolicy {
    policy_map: std::collections::BTreeMap<String, String>,
    strict_standard: bool,
    allow_sorry: bool,
    pinned_ffi: Vec<String>,
    digest: String,
    /// The request policy equals this process's ambient policy env, so audit authority the store
    /// records (keyed by the ambient kernel policy digest) describes what was actually audited.
    matches_ambient: bool,
}

impl CowAuditPolicy {
    fn resolve(cfg: &crate::module_builder::ProjectConfig, eff_policy: &CowEffectivePolicy) -> Self {
        let strict_standard = is_strict_standard_axioms_env(&eff_policy.effective_env);
        let allow_sorry = eff_policy.allowed_axioms.iter().any(|a| a == "sorryAx");
        let pin_modules: Vec<String> =
            PINNED_FFI_PACKAGES.iter().map(|p| p.module.to_string()).collect();
        let pinned_ffi = hardcoded_pinned_ffi_allow_args(cfg, &pin_modules);
        let mut h = blake3::Hasher::new();
        h.update(b"cow-audit-policy-v2\n");
        h.update(eff_policy.policy_digest.as_bytes());
        h.update(b"\n");
        h.update(eff_policy.toolchain_policy.as_bytes());
        h.update(if strict_standard { b"\nstrict" } else { b"\nlax.." });
        // Built-in audited clean-pinned modules (H-B11a' Mechanism B) admit Lake `.olean`s like the
        // trust list does, so verdicts reached under the table are keyed by it (like pinned FFI below).
        h.update(b"\naudits:");
        h.update(crate::splitter::audited_pinned_modules_policy().as_bytes());
        for (k, v) in &eff_policy.policy_map {
            h.update(format!("\n{k}={}", normalized_policy_csv(Some(v)).join(",")).as_bytes());
        }
        for a in &pinned_ffi {
            h.update(b"\n");
            h.update(a.as_bytes());
        }
        let ambient_strict = std::env::var(STRICT_STANDARD_AXIOMS_ENV).is_ok_and(|v| v.trim() == "1");
        let matches_ambient = ambient_strict == strict_standard
            && REQUEST_POLICY_KEYS.iter().all(|k| {
                std::env::var(format!("{k}_FROM_CONFIG"))
                    .ok()
                    .is_none_or(|v| v.trim().is_empty())
                    && normalized_policy_csv(eff_policy.policy_map.get(*k).map(String::as_str))
                        == normalized_policy_csv(std::env::var(k).ok().as_deref())
            });
        Self {
            policy_map: eff_policy.policy_map.clone(),
            strict_standard,
            allow_sorry,
            pinned_ffi,
            digest: h.finalize().to_hex().to_string(),
            matches_ambient,
        }
    }

    fn apply(&self, cmd: &mut Command, chunk: &[String]) {
        for key in REQUEST_POLICY_KEYS {
            cmd.env_remove(key);
            cmd.env_remove(format!("{key}_FROM_CONFIG"));
        }
        if self.strict_standard {
            cmd.env(STRICT_STANDARD_AXIOMS_ENV, "1");
        } else {
            cmd.env_remove(STRICT_STANDARD_AXIOMS_ENV);
            for (k, v) in &self.policy_map {
                if !v.is_empty() {
                    cmd.env(k, v);
                }
            }
        }
        if self.allow_sorry && !self.strict_standard {
            cmd.arg("--allow-sorry");
        }
        for a in &self.pinned_ffi {
            let module = a.trim_start_matches("--ffi-allow=").split('=').next().unwrap_or("");
            if chunk.iter().any(|m| m == module) {
                cmd.arg(a);
            }
        }
        if !self.strict_standard {
            if let Some(ffi_raw) = self.policy_map.get("TURBO_LEAN_ALLOWED_FFI") {
                for a in parse_project_ffi_allow(ffi_raw, chunk) {
                    cmd.arg(a);
                }
            }
        }
    }
}

/// Worktree source hygiene for every snapshot module with a source under `src_roots`, checked on
/// every attach (never skipped by an `.olean` verdict, #F3) and memoized only by source identity.
/// An ambiguous module (several sources) must pass on all of them (#F6).
fn gate_cow_pool_worktree_sources(
    mods: &[(String, PathBuf)],
    src_roots: &[PathBuf],
    eff_policy: &CowEffectivePolicy,
) -> Result<()> {
    let axioms_key = {
        let mut a = eff_policy.allowed_axioms.clone();
        a.sort();
        a.join(",")
    };
    let memo = COW_SOURCE_VERDICTS.get_or_init(Default::default);
    for (m, _) in mods {
        for src_path in module_name_to_lean_paths(m, src_roots) {
            let src_text = fs::read_to_string(&src_path).with_context(|| {
                format!("Failed to read source `{}` of `{m}`: fail-closed", src_path.display())
            })?;
            let key = (
                src_path.clone(),
                blake3::hash(src_text.as_bytes()).to_hex().to_string(),
                axioms_key.clone(),
            );
            if memo.lock().unwrap_or_else(|e| e.into_inner()).contains(&key) {
                continue;
            }
            crate::splitter::reject_checking_weakening_for_module(m, &src_text).with_context(|| {
                format!("Imported module `{m}` ({}) failed checking-weakening gate", src_path.display())
            })?;
            let split = crate::splitter::split_lean_source_fast_no_cone(&src_text, &[]);
            anyhow::ensure!(
                !split.hygiene.has_trust_compiler,
                "Soundness hygiene violation (trustCompiler) in imported module `{m}` ({})",
                src_path.display()
            );
            anyhow::ensure!(
                !split.hygiene.native_violation_under(&eff_policy.allowed_axioms),
                "[TurboLean.KernelGate] native_decide/bv_decide in imported module `{m}` ({}) is not admitted by policy",
                src_path.display()
            );
            let allow_sorry = eff_policy.allowed_axioms.iter().any(|a| a == "sorryAx");
            anyhow::ensure!(
                allow_sorry || !split.hygiene.has_sorry,
                "[TurboLean.KernelGate] sorry in imported module `{m}` ({}) is not admitted by policy",
                src_path.display()
            );
            let mut g = memo.lock().unwrap_or_else(|e| e.into_inner());
            if g.len() >= 1 << 18 {
                g.clear();
            }
            g.insert(key);
        }
    }
    Ok(())
}

/// Bound a singleflight lock map by evicting only idle keys (#F8): a key still held by a running
/// or waiting caller keeps its lock, so a later request for it still waits instead of running
/// concurrently.
fn evict_idle_singleflight_locks<K>(
    g: &mut std::collections::HashMap<K, std::sync::Arc<std::sync::Mutex<()>>>,
    cap: usize,
) {
    if g.len() >= cap {
        g.retain(|_, l| std::sync::Arc::strong_count(l) > 1);
    }
}

/// What the CoW pool gate still has to verify for the modules of one bound closure.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct PoolGatePlan {
    /// Reused from this process's per-cone verdict memo.
    pub(crate) memo_hits: usize,
    /// Reused from a store row that settles the module (audit row, or replay row when no
    /// policy audit is needed).
    pub(crate) store_hits: usize,
    /// Policy-audited modules whose store replay row is reused: audited, not replayed again.
    pub(crate) replay_rows_for_audit: usize,
    /// Modules to kernel-replay.
    pub(crate) pending: Vec<String>,
    /// Modules to policy-audit (`--skip-child-replay`): each is in `pending` or holds a replay row.
    pub(crate) pending_audit: Vec<String>,
}

/// Plans the CoW pool gate over the modules of the bound snapshot `snap` (in closure order) from
/// the memo (`memo_hit(module, needs_audit)`) and the store's replay/audit authority.
///
/// Authority is looked up only under the snapshot's own identity (C04-01): each module's artifact
/// and transitive environment digests are of the snapshot bytes the subsequent replay and
/// `--audit-modules --skip-child-replay` read, exactly as `snapshot_authority_recorder` records
/// them; `live_lean_path` only classifies a module as root package or dependency. A live file
/// changed after the bind can therefore never lend its authority to other snapshot bytes.
///
/// A module needing a policy audit is settled only by an audit row (and only when
/// `audit_rows_usable`: the store's ambient policy is the gate's). Without one, its replay row
/// still stands for the replay half: the audit then runs with `--skip-child-replay` on bytes the
/// row attests, exactly as after this gate's own replay phase. Replay rows of a run interrupted
/// before its audit phase (audit rows are recorded only once every module replayed) are thereby
/// reused instead of replayed again; they were the 729 rows a same-binary resume did not reuse
/// in EXP-C03.
pub(crate) fn plan_pool_gate_authority(
    store: &TurboStore,
    cfg: &crate::module_builder::ProjectConfig,
    snap: &ClosureSnapshot,
    live_lean_path: &str,
    needs_audit: &std::collections::BTreeSet<String>,
    audit_rows_usable: bool,
    mut memo_hit: impl FnMut(&str, bool) -> bool,
) -> Result<PoolGatePlan> {
    let (snap_lp, _) = ensure_bound_audit_closure(snap, "cow_pool_authority_plan")?;
    let parent_snap_lp = snapshot_parent_search_path(snap).unwrap_or(snap_lp);
    let live = crate::module_builder::ReplayLookupBatchCache::new(store, cfg, live_lean_path);
    let mut lookup = crate::module_builder::ReplayLookupBatchCache::new(store, cfg, &parent_snap_lp);
    lookup.set_batch_read_only(true);
    let mut plan = PoolGatePlan::default();
    for m in snap.entries.iter().filter_map(|(m, e)| e.as_ref().map(|_| m)) {
        let audit = needs_audit.contains(m);
        if memo_hit(m, audit) {
            plan.memo_hits += 1;
            continue;
        }
        let (olean, binds) = snapshot_module_authority_identity(snap, &mut lookup, &live, m)?;
        if audit && audit_rows_usable && lookup.is_audited_in_store_with_binds_policy(store, cfg, m, &olean, binds) {
            plan.store_hits += 1;
        } else if lookup.is_replayed_in_store_with_binds_policy(store, cfg, m, &olean, binds) {
            if audit {
                plan.replay_rows_for_audit += 1;
                plan.pending_audit.push(m.clone());
            } else {
                plan.store_hits += 1;
            }
        } else {
            plan.pending.push(m.clone());
            if audit {
                plan.pending_audit.push(m.clone());
            }
        }
    }
    Ok(plan)
}

/// Fail-closed kernel-replay + source-hygiene gate for every non-toolchain `.olean` of a bound
/// closure snapshot before any worker imports it.
///
/// - The module set is the snapshot's own non-toolchain entries (#F4, #F5): never a namespace
///   guess or a live-path re-resolution.
/// - Source hygiene runs on every call (#F3); the `.olean` verdict may be memoized.
/// - Every module is kernel-replayed; the `--audit-modules` policy gate runs on root-package and
///   FFI-admitted modules (as `check` / `pr-verify`) and on every dependency module outside a
///   clean git-pinned manifest package (D5).
/// - Already-established verdicts are reused: per import cone in process ([`COW_AUDITED_CONES`])
///   and, across restarts, from `TurboStore` HMAC-bound replay/audit authority (D2), which this
///   gate records as slices pass.
/// - `bound_closure`: the bound snapshot the caller's worker imports (the CoW base). It must be a
///   full, bound closure; otherwise the gate fails closed (#F1). Without one (delta overlays,
///   fallback imports) the gate binds its own snapshot of `root_modules`.
#[allow(clippy::too_many_arguments)]
/// The audit rows a CoW pool gate may record for the modules it `audited` (C05 selection
/// extraction, hashed): all of them only when the request policy equals this process's ambient
/// policy (`CowAuditPolicy::matches_ambient`), since the store keys audit rows by the ambient
/// kernel policy digest; otherwise none. Replay rows never depend on the policy.
fn pool_gate_recorded_audits<'a>(policy: &CowAuditPolicy, audited: &'a [String]) -> &'a [String] {
    if policy.matches_ambient {
        audited
    } else {
        &[]
    }
}

fn audit_cow_pool_closure_oleans(
    store: &TurboStore,
    canon_wt: &Path,
    toolchain: &str,
    lean_bin: &Path,
    effective_lean_path: &str,
    root_modules: &[String],
    closure_label: &str,
    eff_policy: &CowEffectivePolicy,
    src_roots: &[PathBuf],
    bound_closure: Option<&ClosureSnapshot>,
) -> Result<()> {
    let roots: Vec<String> = root_modules
        .iter()
        .filter(|m| !m.trim().is_empty() && m.as_str() != "__MODULE__")
        .cloned()
        .collect();
    if roots.is_empty() && bound_closure.is_none() {
        return Ok(());
    }
    let _policy_guard = ScopedCowInboundPolicyGuard::enter(eff_policy.policy_map.clone());
    let resolved_cfg = crate::module_builder::resolve_project_config(canon_wt).ok();
    let cfg = match &resolved_cfg {
        Some(c) => c.clone(),
        None => build_synthetic_project_config(canon_wt, toolchain, lean_bin, src_roots),
    };
    let policy = CowAuditPolicy::resolve(&cfg, eff_policy);
    let gate_t0 = std::time::Instant::now();

    let owned_snap;
    let snap: &ClosureSnapshot = match bound_closure {
        Some(s) => {
            anyhow::ensure!(
                s.materialized.is_some()
                    && s.binding() == ClosureBinding::Bound
                    && s.entries.values().flatten().all(|(_, e)| !e.export_only),
                "CoW base `.olean` closure is not one bound full snapshot: fail-closed"
            );
            s
        }
        None => {
            owned_snap = materialize_bound_audit_closure(&cfg, &roots, effective_lean_path)
                .context("CoW pool `.olean` closure failed to bind an immutable audit snapshot")?;
            &owned_snap
        }
    };
    let _ = ensure_bound_audit_closure(snap, "cow_pool_audit_before")?;
    let mods: Vec<(String, PathBuf)> = snap
        .entries
        .iter()
        .filter_map(|(m, e)| e.as_ref().map(|(p, _)| (m.clone(), p.clone())))
        .collect();
    if mods.is_empty() {
        return Ok(());
    }

    gate_cow_pool_worktree_sources(&mods, src_roots, eff_policy)?;
    let mut needs_audit: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let package_gate = resolved_cfg.as_ref().map(|c| -> Result<bool> {
        let (pkg_lp, _) = crate::module_builder::try_build_lean_search_path(c, false)?;
        let tc_lib = toolchain_lib_dir(lean_bin);
        let pkg_dirs: std::collections::HashSet<PathBuf> = split_lean_path(&pkg_lp)
            .into_iter()
            .map(|p| fs::canonicalize(&p).unwrap_or(p))
            .collect();
        Ok(!split_lean_path(effective_lean_path).iter().any(|d| {
            !is_toolchain_dir_match(d, tc_lib.as_deref())
                && !pkg_dirs.contains(&fs::canonicalize(d).unwrap_or_else(|_| d.to_path_buf()))
        }))
    });
    match (&resolved_cfg, package_gate.transpose()?) {
        (Some(c), Some(true)) => {
            for (m, path) in &mods {
                let audit = crate::module_builder::imported_module_needs_policy_audit(
                    c,
                    m,
                    path,
                    &eff_policy.allowed_axioms,
                )
                .with_context(|| format!("Imported package module `{m}` failed source-hygiene gate"))?;
                if audit {
                    needs_audit.insert(m.clone());
                }
            }
        }
        // No resolvable project, or `.olean`s from outside its packages: audit everything.
        _ => needs_audit.extend(mods.iter().map(|(m, _)| m.clone())),
    }

    eprintln!(
        "[turbo-lean] pool gate `{closure_label}`: source/package hygiene over {} module(s) {:.1}s",
        mods.len(),
        gate_t0.elapsed().as_secs_f64()
    );
    let memo = COW_POOL_AUDITED_CLOSURES.get_or_init(Default::default);
    let memo_key = {
        let mut h = blake3::Hasher::new();
        h.update(policy.digest.as_bytes());
        for m in &needs_audit {
            h.update(b"\n");
            h.update(m.as_bytes());
        }
        (closure_label.to_string(), h.finalize().to_hex().to_string())
    };
    if memo.lock().unwrap_or_else(|e| e.into_inner()).contains(&memo_key) {
        return Ok(());
    }
    let audit_inflight = COW_AUDIT_INFLIGHT.get_or_init(Default::default);
    let audit_lock = {
        let mut g = audit_inflight.lock().unwrap_or_else(|e| e.into_inner());
        evict_idle_singleflight_locks(&mut g, 256);
        g.entry(memo_key.clone())
            .or_insert_with(|| std::sync::Arc::new(std::sync::Mutex::new(())))
            .clone()
    };
    let _audit_guard = audit_lock.lock().unwrap_or_else(|e| e.into_inner());
    if memo.lock().unwrap_or_else(|e| e.into_inner()).contains(&memo_key) {
        return Ok(());
    }

    // Authority is looked up on the snapshot's own bytes; the live closure must still match it,
    // as at every other phase.
    ensure_live_closure_matches_snapshot(snap, "cow_pool_authority_lookup")?;
    let cones = snapshot_cone_digests(snap);
    let cone_memo = COW_AUDITED_CONES.get_or_init(Default::default);
    let plan = plan_pool_gate_authority(
        store,
        &cfg,
        snap,
        effective_lean_path,
        &needs_audit,
        policy.matches_ambient,
        |m, audit| {
            cones.get(m).is_some_and(|d| {
                let g = cone_memo.lock().unwrap_or_else(|e| e.into_inner());
                g.contains(&(d.clone(), policy.digest.clone(), true))
                    || (!audit && g.contains(&(d.clone(), policy.digest.clone(), false)))
            })
        },
    )?;
    let PoolGatePlan { memo_hits, store_hits, replay_rows_for_audit, pending, pending_audit } = plan;
    eprintln!(
        "[turbo-lean] pool gate `{}`: {} module(s), {} policy-audited; reused {} (memo) + {} (store authority) + {} replay row(s) of policy-audited modules; replaying {}, auditing {}",
        closure_label,
        mods.len(),
        needs_audit.len(),
        memo_hits,
        store_hits,
        replay_rows_for_audit,
        pending.len(),
        pending_audit.len()
    );
    if !pending.is_empty() || !pending_audit.is_empty() {
        let mut record =
            snapshot_authority_recorder(store, &cfg, snap, effective_lean_path, None)?;
        replay_and_audit_on_bound_snapshot(
            &store.root,
            &cfg,
            snap,
            &pending,
            &pending_audit,
            audit_batch_size().max(32),
            Some(&|cmd: &mut Command, chunk: &[String]| policy.apply(cmd, chunk)),
            &mut |replayed, audited| record(replayed, pool_gate_recorded_audits(&policy, audited)),
        )
        .context("CoW pool `.olean` closure failed independent kernel replay & policy axiom audit")?;
    }
    ensure_live_closure_matches_snapshot(snap, "cow_pool_audit_after")?;

    {
        let mut g = cone_memo.lock().unwrap_or_else(|e| e.into_inner());
        if g.len() >= 1 << 20 {
            g.clear();
        }
        for (m, _) in &mods {
            if let Some(d) = cones.get(m) {
                g.insert((d.clone(), policy.digest.clone(), needs_audit.contains(m)));
            }
        }
    }
    let mut g = memo.lock().unwrap_or_else(|e| e.into_inner());
    if g.len() >= 1024 {
        g.clear();
    }
    g.insert(memo_key);
    Ok(())
}

fn spawn_cow_zygote_worker(
    store: &TurboStore,
    toolchain: &str,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    closure: &ClosureSnapshot,
    effective_lean_path: &str,
) -> Result<ZygoteWorkerProcess> {
    let tools = crate::module_builder::ToolchainExecutables::from_lean(lean_bin)?;
    let lean_bin = tools.lean.as_path();
    let mut worker_env = env_vars.clone();
    tools.apply_env(&mut worker_env);
    let zygote_bin = ensure_zygote_binary(store, lean_bin, &worker_env)?;
    let strict_standard = is_strict_standard_axioms_env(env_vars);
    let governor = crate::shm_cache::MemoryBudgetGovernor::detect();
    let worker_rss_limit_mb = std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb > 0)
        .unwrap_or_else(|| governor.worker_rss_limit_mb().max(2048));
    let mut cmd = Command::new(&zygote_bin);
    let default_stack_kb = worker_env
        .get("LEAN_STACK_SIZE_KB")
        .cloned()
        .or_else(|| std::env::var("LEAN_STACK_SIZE_KB").ok())
        .unwrap_or_else(|| "262144".to_string());
    #[cfg(target_os = "linux")]
    let spawn_dir_fd: Option<std::os::unix::io::OwnedFd> = match &closure.materialized {
        Some(m) => {
            use std::os::unix::io::{AsRawFd, FromRawFd};
            let dup_raw =
                unsafe { libc::fcntl(m.dir_fd.as_raw_fd(), libc::F_DUPFD_CLOEXEC, 32) };
            anyhow::ensure!(
                dup_raw >= 0,
                "Failed to dup CoW base snapshot fd: {}",
                std::io::Error::last_os_error()
            );
            Some(unsafe { std::os::unix::io::OwnedFd::from_raw_fd(dup_raw) })
        }
        None => None,
    };
    #[cfg(target_os = "linux")]
    let child_lean_path = match (&closure.materialized, &spawn_dir_fd) {
        (Some(m), Some(fd)) => {
            use std::os::unix::io::AsRawFd;
            m.worker_spawn_lean_path(fd.as_raw_fd())
        }
        _ => effective_lean_path.to_string(),
    };
    #[cfg(not(target_os = "linux"))]
    let child_lean_path = effective_lean_path.to_string();

    if !strict_standard {
        cmd.env_remove(STRICT_STANDARD_AXIOMS_ENV);
    }
    cmd.envs(&worker_env)
        .env("LEAN_STACK_SIZE_KB", default_stack_kb)
        .env("LEAN_PATH", &child_lean_path)
        .env(
            "TURBO_LEAN_WORKER_RSS_LIMIT_MB",
            worker_rss_limit_mb.to_string(),
        )
        .env(
            "TURBO_LEAN_STAGING_DIR",
            crate::shm_cache::staging_shm_dir(),
        )
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    for k in [
        "GH_TOKEN",
        "GITHUB_TOKEN",
        "OPENAI_API_KEY",
        "AWS_SECRET_ACCESS_KEY",
        "AWS_SESSION_TOKEN",
        "NPM_TOKEN",
        "CARGO_REGISTRY_TOKEN",
    ] {
        cmd.env_remove(k);
    }
    scrub_worker_api_keys(&mut cmd);
    if let Some(sysroot) = lean_bin.parent().and_then(|b| b.parent()) {
        cmd.env("LEAN_SYSROOT", sysroot);
    }
    if !toolchain.is_empty() && toolchain != "unknown" {
        cmd.env("ELAN_TOOLCHAIN", toolchain.trim());
    }
    #[cfg(target_os = "linux")]
    unsafe {
        use std::os::unix::io::AsRawFd;
        use std::os::unix::process::CommandExt;
        let parent = libc::getpid();
        let inherit_fd = spawn_dir_fd.as_ref().map(|f| f.as_raw_fd());
        cmd.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::getppid() != parent {
                libc::_exit(1);
            }
            if let Some(fd) = inherit_fd {
                let flags = libc::fcntl(fd, libc::F_GETFD);
                if flags < 0 || libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            Ok(())
        });
    }
    let (owner, lifetime) = std::sync::mpsc::channel();
    let (send_child, receive_child) = std::sync::mpsc::sync_channel(1);
    std::thread::spawn(move || {
        #[cfg(target_os = "linux")]
        let hold_fd = spawn_dir_fd;
        let res = cmd.spawn();
        #[cfg(target_os = "linux")]
        drop(hold_fd);
        let _ = send_child.send(res);
        let _ = lifetime.recv();
    });
    let mut child = receive_child
        .recv()?
        .with_context(|| format!("Failed to spawn CoW base Zygote worker {:?}", zygote_bin))?;
    let stdin = child
        .stdin
        .take()
        .ok_or_else(|| anyhow::anyhow!("Missing Zygote stdin"))?;
    let stdout = BufReader::new(
        child
            .stdout
            .take()
            .ok_or_else(|| anyhow::anyhow!("Missing Zygote stdout"))?,
    );
    let stderr_tail = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let stderr_scan = std::sync::Arc::new(StderrScan::default());
    if let Some(mut child_stderr) = child.stderr.take() {
        let tail_clone = stderr_tail.clone();
        let scan_clone = stderr_scan.clone();
        std::thread::spawn(move || {
            use std::io::Read;
            let mut chunk = [0u8; 1024];
            while let Ok(n) = child_stderr.read(&mut chunk) {
                if n == 0 {
                    break;
                }
                scan_clone.feed(&chunk[..n]);
                if let Ok(mut g) = tail_clone.lock() {
                    g.extend_from_slice(&chunk[..n]);
                    if g.len() > ZYGOTE_STDERR_TAIL_CAP {
                        let excess = g.len() - ZYGOTE_STDERR_TAIL_CAP;
                        g.drain(..excess);
                    }
                }
            }
        });
    }
    #[cfg(target_os = "linux")]
    let expected_pinned_dir = closure.materialized.as_ref().map(|m| m.dir_dev_ino);
    Ok(ZygoteWorkerProcess {
        child: Some(child),
        clone_pid: None,
        _owner: owner,
        stdin: worker_input(stdin),
        stdout: BufReader::new(worker_output(stdout.into_inner())),
        stderr_tail,
        stderr_scan,
        #[cfg(target_os = "linux")]
        pinned_snapshot_dir: expected_pinned_dir,
        spawn_lean_path: closure.worker_lean_path(),
        warm_prefixes: std::collections::HashSet::new(),
        warm_prefix_tree: Vec::new(),
        warm_imports: std::collections::HashMap::new(),
        request_count: 0,
        cold_import_us: None,
        sandboxed: false,
        is_master: false,
        _master: None,
        rlimit_mb: None,
    })
}

fn send_cow_worker_request(
    worker: &mut ZygoteWorkerProcess,
    req_line: &str,
    deadline: std::time::Instant,
) -> Result<ZygoteEvalReply> {
    let pid = worker.pid();
    let rss_before = measure_process_rss_mb(pid);
    let scan_before = worker.stderr_scan.snapshot();
    worker
        .stdin
        .write_all(req_line.as_bytes())
        .and_then(|_| worker.stdin.flush())
        .context("Failed to write request to CoW Zygote worker")?;
    let mut resp_line = String::new();
    match read_line_with_timeout(&mut worker.stdout, &mut resp_line, deadline)? {
        None => Ok(ZygoteEvalReply::timed_out_reply(
            false,
            0,
            0,
            measure_process_rss_mb(pid).max(rss_before),
            snapshot_worker_stderr_tail(&worker.stderr_tail),
            None,
        )),
        Some(0) => anyhow::bail!("CoW Zygote worker closed stdout unexpectedly"),
        Some(_) => {
            let mut parsed: ZygoteEvalReply = serde_json::from_str(resp_line.trim())
                .with_context(|| {
                    format!("Invalid JSON from CoW Zygote worker: {}", resp_line.trim())
                })?;
            let rss_after = measure_process_rss_mb(pid);
            parsed.rss_delta_mb = (rss_after as i64) - (rss_before as i64);
            parsed.peak_rss_mb = rss_after.max(rss_before);
            let stderr_panic = worker
                .stderr_scan
                .panicked_since(scan_before, ZYGOTE_STDERR_MARK_WAIT);
            mark_runtime_panic(&mut parsed, stderr_panic);
            parsed.scanner_version = ZYGOTE_SCANNER_VERSION;
            parsed.replay_version = ZYGOTE_REPLAY_VERSION;
            Ok(parsed)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn ensure_cow_base_master(
    store: &TurboStore,
    toolchain: &str,
    toolchain_policy: &str,
    lean_bin: &Path,
    env_vars: &std::collections::HashMap<String, String>,
    base_label: &str,
    base_imports_csv: &str,
    base_module_hashes: &std::collections::BTreeMap<String, String>,
    mut base_closure: ClosureSnapshot,
    effective_lean_path: &str,
    deadline: std::time::Instant,
) -> Result<std::sync::Arc<CowBaseEntry>> {
    let bases = COW_POOL_BASES.get_or_init(|| {
        #[cfg(unix)]
        unsafe {
            libc::atexit(cleanup_zygote_processes);
        }
        Default::default()
    });
    let key = (toolchain_policy.to_string(), base_label.to_string());
    if let Some(existing) = bases
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&key)
        .cloned()
    {
        if owned_process_alive(existing.master.pid) {
            existing.master.touch();
            return Ok(existing);
        }
    }

    // Singleflight per `(toolchain_policy, base_label)` so N concurrent attaches warm ONE base.
    let inflight_map = COW_BASE_INFLIGHT.get_or_init(Default::default);
    let init_lock = {
        let mut g = inflight_map.lock().unwrap_or_else(|e| e.into_inner());
        g.entry(key.clone())
            .or_insert_with(|| std::sync::Arc::new(std::sync::Mutex::new(())))
            .clone()
    };
    let _init_guard = init_lock.lock().unwrap_or_else(|e| e.into_inner());

    if let Some(existing) = bases
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&key)
        .cloned()
    {
        if owned_process_alive(existing.master.pid) {
            existing.master.touch();
            return Ok(existing);
        }
    }

    let mut master = spawn_cow_zygote_worker(
        store,
        toolchain,
        lean_bin,
        env_vars,
        &base_closure,
        effective_lean_path,
    )?;
    let warm_imports = if base_imports_csv.trim().is_empty() {
        "Init"
    } else {
        base_imports_csv
    };
    let warm_req =
        attach_host_closure_digest(&format!("{}\t\tstrict\n", warm_imports), base_label);
    let rep = send_cow_worker_request(&mut master, &warm_req, deadline)?;
    anyhow::ensure!(
        rep.ok && rep.import_ok,
        "Failed to warm CoW base Zygote master for `{}`: {:?}",
        warm_imports,
        rep.errors
    );
    // The audited snapshot must still be the bytes the master just imported (#F1).
    anyhow::ensure!(
        base_closure.materialized.is_none() || base_closure.binding() == ClosureBinding::Bound,
        "CoW base snapshot `{base_label}` lost its binding across the master's warm import: fail-closed"
    );
    master
        .warm_imports
        .insert(warm_imports.to_string(), base_label.to_string());
    master.is_master = true;
    let pid = master.pid();
    let master_entry = std::sync::Arc::new(ZygoteMasterEntry {
        pid,
        worker: std::sync::Mutex::new(master),
        last_used_seq: std::sync::atomic::AtomicU64::new(0),
    });
    master_entry.touch();
    let snapshot_dir = base_closure
        .materialized
        .as_ref()
        .map(|m| m.dir.clone())
        .unwrap_or_default();
    #[cfg(target_os = "linux")]
    let snapshot_dir_dev_ino = base_closure
        .materialized
        .as_ref()
        .map(|m| m.dir_dev_ino)
        .unwrap_or((0, 0));
    // The entry pins the snapshot for the master's lifetime but never reads its binding
    // again: it must not keep later snapshots from linking blobs.
    base_closure.release_links_lease();
    let entry = std::sync::Arc::new(CowBaseEntry {
        base_label: base_label.to_string(),
        toolchain_policy: toolchain_policy.to_string(),
        base_imports_csv: warm_imports.to_string(),
        base_module_hashes: base_module_hashes.clone(),
        snapshot_dir,
        #[cfg(target_os = "linux")]
        snapshot_dir_dev_ino,
        _closure_lease: base_closure,
        standby_fork: std::sync::Mutex::new(None),
        master: master_entry,
        fork_count: std::sync::atomic::AtomicU64::new(0),
    });
    bases
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(key, entry.clone());
    Ok(entry)
}

fn fork_worktree_child_from_base(
    base_entry: &std::sync::Arc<CowBaseEntry>,
    deadline: std::time::Instant,
    reap_before_fork: bool,
) -> Result<WorktreeForkSlot> {
    base_entry.master.touch();
    #[cfg(target_os = "linux")]
    {
        // Reuse a live untouched standby CoW clone when no exited child needs reaping first;
        // when `reap_before_fork` is set (replacing a dead/crashed fork), drop any old standby
        // and call `master.fork_clone` directly so `reapClones` reaps exited children immediately.
        if let Ok(mut standby) = base_entry.standby_fork.lock() {
            if reap_before_fork {
                *standby = None;
            } else if let Some(worker) = standby.take() {
                let pid = worker.pid();
                if owned_process_alive(pid) {
                    return Ok(WorktreeForkSlot {
                        worker,
                        base_label: base_entry.base_label.clone(),
                        toolchain_policy: base_entry.toolchain_policy.clone(),
                        pid,
                    });
                }
            }
        }
        let mut master = base_entry
            .master
            .worker
            .lock()
            .map_err(|_| anyhow::anyhow!("CoW base master mutex poisoned"))?;
        let mut worker = master.fork_clone(deadline)?;
        worker._master = Some(base_entry.master.clone());
        let pid = worker.pid();
        base_entry
            .fork_count
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        COW_POOL_METRICS
            .get_or_init(Default::default)
            .total_forks
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        Ok(WorktreeForkSlot {
            worker,
            base_label: base_entry.base_label.clone(),
            toolchain_policy: base_entry.toolchain_policy.clone(),
            pid,
        })
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (base_entry, deadline, reap_before_fork);
        anyhow::bail!("POSIX CoW fork_clone requires Linux")
    }
}

/// Wake `base_entry.master` via `fork_clone:` after an evicted worktree fork has exited so
/// `ZygoteWorker`'s `reapClones` immediately calls `waitpid(..., WNOHANG)` and leaves zero `'Z'`
/// zombies while `remaining_bases > 0`, stashing the fresh untouched CoW clone in `standby_fork`.
#[cfg(target_os = "linux")]
fn reap_cow_base_master_clones(base_entry: &std::sync::Arc<CowBaseEntry>) {
    if !owned_process_alive(base_entry.master.pid) {
        return;
    }
    if let Ok(mut standby) = base_entry.standby_fork.lock() {
        // Drop any previous standby first so the single `fork_clone:` below reaps BOTH the
        // evicted worktree child and any prior standby in one pass.
        *standby = None;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        if let Ok(mut master) = base_entry.master.worker.lock() {
            if let Ok(mut worker) = master.fork_clone(deadline) {
                worker._master = Some(base_entry.master.clone());
                *standby = Some(worker);
            }
        }
    }
}

fn attach_worktree_internal(
    store: &TurboStore,
    worktree: &Path,
    lean_path_override: Option<&str>,
    env_vars: &std::collections::HashMap<String, String>,
    exclude_modules: &[String],
) -> Result<std::sync::Arc<std::sync::Mutex<AttachedWorktree>>> {
    let attach_t0 = std::time::Instant::now();
    let canon_wt = fs::canonicalize(worktree)
        .with_context(|| format!("Worktree path does not exist: {}", worktree.display()))?;
    anyhow::ensure!(
        canon_wt.is_dir(),
        "Worktree path must be a directory: {}",
        canon_wt.display()
    );
    let toolchain = crate::lake_build::detect_toolchain(&canon_wt);
    let tools = crate::module_builder::ToolchainExecutables::resolve(&canon_wt, &toolchain)?;
    let lean_bin = tools.lean.clone();
    let tc_lib = toolchain_lib_dir(&lean_bin);
    let effective_lean_path =
        cow_pool_effective_lean_path(&canon_wt, lean_path_override, &lean_bin)?;
    let src_roots = resolve_worktree_src_roots(&canon_wt)?;
    let eff_policy =
        resolve_cow_pool_effective_policy(&canon_wt, &toolchain, &lean_bin, env_vars)?;

    let (all_modules, lean_sources, watched_stats) = scan_worktree_modules_and_sources(
        &canon_wt,
        &effective_lean_path,
        tc_lib.as_deref(),
        &src_roots,
    )?;
    let scan_s = attach_t0.elapsed().as_secs_f64();
    let dirty_lean_paths = detect_worktree_dirty_lean_paths(&canon_wt);
    let mut dirty_module_names: std::collections::HashSet<String> = dirty_lean_paths
        .iter()
        .filter_map(|p| lean_path_to_module_name(p, &src_roots))
        .collect();
    // Attach-timing-independent classification: a module whose `.olean` is missing or out of date
    // with its `.lean` source is classified as delta even outside git (D04-05: by Lake trace).
    dirty_module_names.extend(attach_stale_source_modules(&lean_sources, &all_modules));
    for ex in exclude_modules {
        dirty_module_names.insert(ex.clone());
    }
    // Executable-only `.olean`s (`lean_exe` roots no `lean_lib` selects, and what only they
    // import) stay out of the base closure and its audit: they are deferred as delta modules, so
    // a later import of one is compiled and gated like any other delta.
    if let Ok(project_cfg) = crate::module_builder::resolve_project_config(&canon_wt) {
        let deferred = exe_only_modules(&all_modules, &ExeScope::of(&project_cfg));
        if !deferred.is_empty() {
            eprintln!(
                "[turbo-lean] pool.attach: deferred {} executable-only module(s) out of the CoW base: {}",
                deferred.len(),
                deferred.iter().take(8).cloned().collect::<Vec<_>>().join(", ")
            );
        }
        dirty_module_names.extend(deferred);
    }

    // Compute full transitive `delta_set` so no module in `base_module_set` ever imports a dirty,
    // missing, or delta module. Always warm/use this worktree's full clean prebuilt closure so an
    // earlier empty/subset `CowBaseEntry` on the shared daemon can never hijack a prebuilt project;
    // two worktrees with byte-identical clean `.olean` closures naturally share one `CowBaseEntry`
    // via their content-addressed `base_label`.
    let mut delta_set = dirty_module_names.clone();
    loop {
        let before = delta_set.len();
        for (m, info) in &all_modules {
            if !delta_set.contains(m)
                && info.deps.iter().any(|d| {
                    delta_set.contains(d)
                        || (!is_toolchain_module_name(d) && !all_modules.contains_key(d))
                })
            {
                delta_set.insert(m.clone());
            }
        }
        if delta_set.len() == before {
            break;
        }
    }

    let base_module_set: std::collections::BTreeSet<String> = all_modules
        .keys()
        .filter(|m| !delta_set.contains(*m))
        .cloned()
        .collect();

    let mut base_module_hashes = std::collections::BTreeMap::new();
    let mut delta_modules = std::collections::BTreeMap::new();
    for (m, info) in &all_modules {
        if base_module_set.contains(m) {
            base_module_hashes.insert(m.clone(), info.olean_hash.clone());
        } else {
            delta_modules.insert(
                m.clone(),
                DeltaModuleInfo {
                    module: m.clone(),
                    olean_path: info.olean_path.clone(),
                    olean_hash: info.olean_hash.clone(),
                    lean_source_path: info.lean_source_path.clone(),
                    deps: info.deps.clone(),
                },
            );
        }
    }

    let base_imports_csv =
        minimal_root_imports_csv(&base_module_set, &all_modules, &effective_lean_path);
    let base_root_list: Vec<String> = base_imports_csv
        .split(',')
        .filter_map(|s| parse_zygote_import_entry(s).map(|e| e.0))
        .filter(|m| m != "__MODULE__" && !m.is_empty())
        .collect();
    // ONE immutable snapshot serves both the master's import and the kernel replay/audit gate
    // (#F1): it is taken over the plain root names, so every entry is full (`.olean` plus its
    // `.olean.server`/`.olean.private` companions) even when the master imports the export-only
    // view (`__MODULE__`), which reads a subset of exactly these bytes. A non-empty base that
    // does not bind fails the attach closed: the master never falls back to the live path.
    let snapshot_csv = base_root_list.join(",");
    let base_closure = if base_module_set.is_empty() {
        let mut c = ClosureSnapshot::take(&base_imports_csv, &effective_lean_path, tc_lib.as_deref());
        c.materialize(tc_lib.as_deref());
        warn_unmaterialized(&c);
        c
    } else {
        bind_audit_closure(|| {
            let mut c = ClosureSnapshot::take(&snapshot_csv, &effective_lean_path, tc_lib.as_deref());
            c.materialize(tc_lib.as_deref());
            c
        })
        .context("CoW base `.olean` closure failed to bind one immutable snapshot")?
    };
    let fallback_base_label = || {
        let mut h = blake3::Hasher::new();
        h.update(b"cow-base-fallback:v2:");
        h.update(eff_policy.toolchain_policy.as_bytes());
        h.update(b"|");
        h.update(base_imports_csv.as_bytes());
        h.update(b"|");
        for (m, dig) in &base_module_hashes {
            h.update(m.as_bytes());
            h.update(b"=");
            h.update(dig.as_bytes());
            h.update(b";");
        }
        h.finalize().to_hex().to_string()
    };
    let full_base_label = base_closure
        .label()
        .map(String::from)
        .unwrap_or_else(&fallback_base_label);
    let base_label = base_closure
        .export_view_label(&base_imports_csv, tc_lib.as_deref())
        .unwrap_or_else(|| full_base_label.clone());

    let snapshot_s = attach_t0.elapsed().as_secs_f64();
    // Fail-closed kernel replay & source-hygiene audit on ALL non-toolchain `.olean`s admitted
    // into `base_closure_prefix` BEFORE spawning or warming any Zygote master. Keyed by
    // `full_base_label` so private proof edits in `.olean.private` are always kernel-replayed.
    audit_cow_pool_closure_oleans(
        store,
        &canon_wt,
        &toolchain,
        &lean_bin,
        &effective_lean_path,
        &base_root_list,
        &full_base_label,
        &eff_policy,
        &src_roots,
        Some(&base_closure),
    )?;

    eprintln!(
        "[turbo-lean] pool.attach timing `{}`: scan {scan_s:.1}s, snapshot {snapshot_s:.1}s, gate {:.1}s",
        canon_wt.display(),
        attach_t0.elapsed().as_secs_f64()
    );
    let (delta_modules_digest, attach_delta_label) =
        compute_delta_hashes(&canon_wt, &delta_modules, &dirty_lean_paths);

    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(90);

    let worktrees = COW_POOL_WORKTREES.get_or_init(Default::default);
    let wt_key = (canon_wt.clone(), eff_policy.toolchain_policy.clone());
    let existing_arc = worktrees
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&wt_key)
        .cloned();
    let (fork_worker, active_fork_pid, prev_checked_deltas) = existing_arc
        .as_ref()
        .and_then(|a| {
            a.lock().ok().map(|g| {
                (
                    g.fork_worker.clone(),
                    g.active_fork_pid.clone(),
                    g.checked_delta_labels.clone(),
                )
            })
        })
        .unwrap_or_else(|| {
            (
                std::sync::Arc::new(std::sync::Mutex::new(None)),
                std::sync::Arc::new(std::sync::atomic::AtomicU32::new(0)),
                std::collections::HashSet::new(),
            )
        });

    let mut warm = false;
    #[cfg(target_os = "linux")]
    {
        let base_entry = ensure_cow_base_master(
            store,
            &toolchain,
            &eff_policy.toolchain_policy,
            &lean_bin,
            &eff_policy.effective_env,
            &base_label,
            &base_imports_csv,
            &base_module_hashes,
            base_closure,
            &effective_lean_path,
            deadline,
        )?;
        let mut slot = fork_worker.lock().unwrap_or_else(|e| e.into_inner());
        let reusable = slot.as_ref().is_some_and(|s| {
            s.base_label == base_label
                && s.toolchain_policy == eff_policy.toolchain_policy
                && owned_process_alive(s.pid)
        });
        if reusable {
            if let Some(s) = slot.as_ref() {
                active_fork_pid.store(s.pid, std::sync::atomic::Ordering::Relaxed);
            }
            warm = true;
        } else {
            let had_prev = slot.is_some();
            active_fork_pid.store(0, std::sync::atomic::Ordering::Relaxed);
            *slot = None;
            if let Ok(forked) = fork_worktree_child_from_base(&base_entry, deadline, had_prev) {
                active_fork_pid.store(forked.pid, std::sync::atomic::Ordering::Relaxed);
                *slot = Some(forked);
                warm = true;
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (base_closure, deadline);
        active_fork_pid.store(0, std::sync::atomic::Ordering::Relaxed);
    }

    let mut checked_delta_labels = prev_checked_deltas;
    checked_delta_labels.insert(attach_delta_label.clone());

    let attached = AttachedWorktree {
        worktree: canon_wt.clone(),
        lean_path: effective_lean_path,
        lean_path_override: lean_path_override.map(String::from),
        src_roots,
        toolchain,
        toolchain_policy: eff_policy.toolchain_policy,
        base_label,
        full_base_label,
        attach_delta_label: attach_delta_label.clone(),
        delta_label: attach_delta_label,
        checked_delta_labels,
        delta_modules_digest,
        base_imports_csv,
        base_module_hashes,
        delta_modules,
        watched_stats,
        warm,
        active_fork_pid,
        fork_worker,
    };
    if let Some(arc) = existing_arc {
        *arc.lock().unwrap_or_else(|e| e.into_inner()) = attached;
        Ok(arc)
    } else {
        let arc = std::sync::Arc::new(std::sync::Mutex::new(attached));
        worktrees
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(wt_key, arc.clone());
        Ok(arc)
    }
}

/// MCP `pool.attach`: attach a worktree to the shared-base CoW Zygote pool, kernel-replaying
/// base `.olean`s, warming ONE base master per `(toolchain_policy, base_label)`, and pre-forking
/// a CoW child on Linux (falling back cleanly on non-Linux hosts).
pub fn cow_pool_attach(
    store: &TurboStore,
    worktree: &Path,
    lean_path_override: Option<&str>,
    env_vars: &std::collections::HashMap<String, String>,
) -> Result<serde_json::Value> {
    let arc = attach_worktree_internal(store, worktree, lean_path_override, env_vars, &[])?;
    let (worktree_str, base_label, delta_label, base_modules, delta_modules, warm) = {
        let att = arc.lock().unwrap_or_else(|e| e.into_inner());
        (
            att.worktree.display().to_string(),
            att.base_label.clone(),
            att.attach_delta_label.clone(),
            att.base_module_hashes.keys().cloned().collect::<Vec<_>>(),
            att.delta_modules.keys().cloned().collect::<Vec<_>>(),
            att.warm,
        )
    };
    let bases_count = COW_POOL_BASES
        .get()
        .and_then(|m| m.lock().ok())
        .map(|g| g.values().filter(|b| owned_process_alive(b.master.pid)).count())
        .unwrap_or(0);
    let forks_count = count_active_cow_forks();
    Ok(serde_json::json!({
        "ok": true,
        "worktree": worktree_str,
        "base_label": base_label,
        "delta_label": delta_label,
        "base_modules": base_modules,
        "delta_modules": delta_modules,
        "warm": warm,
        "bases": bases_count,
        "forks": forks_count,
        "daemon_pid": std::process::id(),
    }))
}

/// Compile dirty/delta dependency modules into an isolated content-addressed `.olean` overlay
/// (after running `reject_checking_weakening`, source hygiene, and kernel replay + axiom audit),
/// guaranteeing real Lean module boundaries with ZERO `open`/`set_option`/`local`/`namespace`
/// scope leakage into the target file.
#[allow(clippy::too_many_arguments)]
fn compile_and_audit_delta_overlay(
    store: &TurboStore,
    canon_wt: &Path,
    toolchain: &str,
    lean_bin: &Path,
    delta_imports: &[String],
    base_module_hashes: &std::collections::BTreeMap<String, String>,
    base_search_path: &str,
    base_label: &str,
    eff_policy: &CowEffectivePolicy,
    lean_args: &[String],
    lean_args_digest: &str,
    src_roots: &[PathBuf],
) -> Result<Option<(PathBuf, Vec<(String, String)>)>> {
    if delta_imports.is_empty() {
        return Ok(None);
    }
    let mut visited = std::collections::HashSet::new();
    let mut order: Vec<(String, PathBuf, String, String)> = Vec::new();
    fn visit(
        mod_name: &str,
        base_module_hashes: &std::collections::BTreeMap<String, String>,
        src_roots: &[PathBuf],
        visited: &mut std::collections::HashSet<String>,
        order: &mut Vec<(String, PathBuf, String, String)>,
    ) -> Result<bool> {
        if base_module_hashes.contains_key(mod_name)
            || is_toolchain_module_name(mod_name)
            || visited.contains(mod_name)
        {
            return Ok(true);
        }
        visited.insert(mod_name.to_string());
        let Some(src_path) = module_name_to_lean_path(mod_name, src_roots) else {
            return Ok(false);
        };
        let src_text = fs::read_to_string(&src_path)
            .with_context(|| format!("Failed to read delta module {}", src_path.display()))?;
        let src_hash = blake3::hash(src_text.as_bytes()).to_hex().to_string();
        let (imp_csv, _) = split_shard_for_zygote(&src_text);
        let deps: Vec<String> = imp_csv
            .split(',')
            .filter_map(|s| parse_zygote_import_entry(s).map(|e| e.0))
            .collect();
        for dep in deps {
            if !visit(&dep, base_module_hashes, src_roots, visited, order)? {
                return Ok(false);
            }
        }
        order.push((mod_name.to_string(), src_path, src_text, src_hash));
        Ok(true)
    }

    for m in delta_imports {
        if !visit(m, base_module_hashes, src_roots, &mut visited, &mut order)? {
            // An imported delta module has no `.lean` source on disk (`.olean`-only): caller will
            // run full kernel-replay audit + fallback against `attached.lean_path`.
            return Ok(None);
        }
    }
    if order.is_empty() {
        return Ok(None);
    }

    let allow_sorry = eff_policy.allowed_axioms.iter().any(|a| a == "sorryAx");
    let mut overlay_hasher = blake3::Hasher::new();
    overlay_hasher.update(b"cow-delta-overlay:v1:");
    overlay_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    overlay_hasher.update(b"|");
    overlay_hasher.update(base_label.as_bytes());
    overlay_hasher.update(b"|");
    overlay_hasher.update(eff_policy.toolchain_policy.as_bytes());
    overlay_hasher.update(b"|");
    overlay_hasher.update(lean_args_digest.as_bytes());
    overlay_hasher.update(b"|");

    let mut dep_hashes = Vec::with_capacity(order.len());
    for (mod_name, src_path, src_text, src_hash) in &order {
        crate::splitter::reject_checking_weakening_for_module(mod_name, src_text).with_context(|| {
            format!(
                "Delta dependency `{mod_name}` ({}) failed checking-weakening gate",
                src_path.display()
            )
        })?;
        let split = crate::splitter::split_lean_source_fast_no_cone(src_text, &[]);
        anyhow::ensure!(
            !split.hygiene.has_trust_compiler,
            "Soundness hygiene violation (trustCompiler) in delta dependency `{mod_name}` ({})",
            src_path.display()
        );
        anyhow::ensure!(
            !split.hygiene.native_violation_under(&eff_policy.allowed_axioms),
            "[TurboLean.KernelGate] native_decide/bv_decide in delta dependency `{mod_name}` ({}) is not admitted by policy",
            src_path.display()
        );
        anyhow::ensure!(
            allow_sorry || !split.hygiene.has_sorry,
            "[TurboLean.KernelGate] sorry in delta dependency `{mod_name}` ({}) is not admitted by policy",
            src_path.display()
        );
        overlay_hasher.update(mod_name.as_bytes());
        overlay_hasher.update(b"=");
        overlay_hasher.update(src_hash.as_bytes());
        overlay_hasher.update(b";");
        dep_hashes.push((mod_name.clone(), src_hash.clone()));
    }
    let overlay_key = overlay_hasher.finalize().to_hex()[..32].to_string();
    let overlays_root = private_staging_child("cow-delta-overlays")?;
    let overlay_dir = overlays_root.join(&overlay_key);
    let verified_marker = overlay_dir.join(".verified");
    let lock_path = overlays_root.join(format!("{overlay_key}.lock"));

    if !verified_marker.is_file() {
        let _lock = crate::shm_cache::acquire_flock(&lock_path, true, false)?
            .context("Failed to acquire delta overlay lock")?;
        if !verified_marker.is_file() {
            let tmp_dir = overlays_root.join(format!(
                "tmp-{}-{}-{}",
                overlay_key,
                std::process::id(),
                next_tmp_id()
            ));
            crate::shm_cache::ensure_private_dir_all(&tmp_dir)?;
            let combined_lp = format!("{}:{}", tmp_dir.display(), base_search_path);
            let tools = crate::module_builder::ToolchainExecutables::from_lean(lean_bin)?;
            let mut compile_env = eff_policy.effective_env.clone();
            tools.apply_env(&mut compile_env);
            let mut compiled_mods = Vec::with_capacity(order.len());
            for (mod_name, src_path, _, _) in &order {
                let rel_olean = format!(
                    "{}.olean",
                    crate::module_builder::module_name_to_rel_slash(mod_name)
                );
                let out_olean = tmp_dir.join(&rel_olean);
                if let Some(parent) = out_olean.parent() {
                    fs::create_dir_all(parent)?;
                }
                let mut cmd = Command::new(&tools.lean);
                cmd.current_dir(canon_wt)
                    .envs(&compile_env)
                    .env("LEAN_PATH", &combined_lp)
                    .env("LEAN_NUM_THREADS", "2")
                    .args(lean_args)
                    .args([
                        "-j",
                        "2",
                        "-o",
                        &out_olean.to_string_lossy(),
                        &src_path.to_string_lossy(),
                    ])
                    .stdin(std::process::Stdio::null());
                scrub_worker_api_keys(&mut cmd);
                let out = cmd.output().with_context(|| {
                    format!("Failed to invoke lean for delta module `{mod_name}`")
                })?;
                if !out.status.success() {
                    let _ = fs::remove_dir_all(&tmp_dir);
                    let stdout = String::from_utf8_lossy(&out.stdout);
                    let stderr = String::from_utf8_lossy(&out.stderr);
                    anyhow::bail!(
                        "Delta module `{mod_name}` failed to compile:\n{}\n{}",
                        stdout.trim(),
                        stderr.trim()
                    );
                }
                compiled_mods.push(mod_name.clone());
            }
            // Kernel-replay & axiom-audit every compiled delta `.olean` under effective policy!
            let audit_res = audit_cow_pool_closure_oleans(
                store,
                canon_wt,
                toolchain,
                lean_bin,
                &combined_lp,
                &compiled_mods,
                &format!("delta-overlay:{overlay_key}"),
                eff_policy,
                src_roots,
                None,
            );
            if let Err(e) = audit_res {
                let _ = fs::remove_dir_all(&tmp_dir);
                return Err(e);
            }
            fs::write(&tmp_dir.join(".verified"), overlay_key.as_bytes())?;
            if overlay_dir.exists() {
                let _ = fs::remove_dir_all(&tmp_dir);
            } else {
                fs::rename(&tmp_dir, &overlay_dir)?;
            }
        }
    }

    Ok(Some((overlay_dir, dep_hashes)))
}

/// Strip `-- ...` line comments and track nested `/- ... -/` block comments on one source line,
/// returning the non-comment code slice of that line for lightweight `mutual ... end` balancing.
fn strip_lean_comments_on_line(line: &str, block_comment_depth: &mut usize) -> String {
    let bytes = line.as_bytes();
    let mut out = String::with_capacity(line.len());
    let mut i = 0usize;
    let mut in_string = false;
    while i < bytes.len() {
        if *block_comment_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                *block_comment_depth += 1;
                i += 2;
                continue;
            }
            if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                *block_comment_depth -= 1;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i] as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_string = false;
            }
            out.push(bytes[i] as char);
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            break;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            *block_comment_depth += 1;
            i += 2;
            continue;
        }
        let ch = line[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn is_lean_mutual_start(trimmed_code: &str) -> bool {
    trimmed_code == "mutual"
        || trimmed_code
            .strip_prefix("mutual")
            .is_some_and(|rest| rest.starts_with(char::is_whitespace))
}

fn is_lean_end_line(trimmed_code: &str) -> bool {
    trimmed_code == "end"
        || trimmed_code
            .strip_prefix("end")
            .is_some_and(|rest| rest.starts_with(char::is_whitespace))
}

fn extract_unstubbed_source_up_to_line(src: &str, end_line_1based: usize) -> String {
    let mut out = String::new();
    let mut block_comment_depth = 0usize;
    let mut mutual_depth = 0usize;
    for (idx, line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let code = strip_lean_comments_on_line(line, &mut block_comment_depth);
        let trimmed = code.trim();
        if is_lean_mutual_start(trimmed) {
            mutual_depth += 1;
        } else if mutual_depth > 0 && is_lean_end_line(trimmed) {
            mutual_depth -= 1;
        }
        out.push_str(line);
        out.push('\n');
        // Never truncate inside an open `mutual ... end` block (or open block comment): extend
        // through all sibling mutual declarations and the matching `end` so Lean parses cleanly.
        if line_no >= end_line_1based && mutual_depth == 0 && block_comment_depth == 0 {
            break;
        }
    }
    out
}

fn validate_target_axioms_against_policy(
    target_decl: &str,
    target_axioms: Option<&[String]>,
    allowed_axioms: &[String],
) -> Result<()> {
    let axioms = target_axioms.ok_or_else(|| {
        anyhow::anyhow!(
            "[TurboLean.KernelGate] worker did not report transitive `target_axioms` for `{target_decl}` (fail-closed)"
        )
    })?;
    for ax in axioms {
        if !allowed_axioms.iter().any(|allowed| allowed == ax) {
            anyhow::bail!(
                "[TurboLean.KernelGate] target declaration `{target_decl}` transitively depends on disallowed axiom `{ax}`"
            );
        }
    }
    Ok(())
}

/// MCP `pool.check`: verify a Lean file or declaration inside an attached worktree via its
/// CoW-forked child over the shared base Zygote master (or an isolated delta `.olean` overlay),
/// enforcing worktree confinement, per-request policy + `turbo-lean.toml`, Lake `lean_args`,
/// kernel-replayed imports, transitive `target_axioms`, and declaration identity attestation.
pub fn cow_pool_check_lazy(
    cache_dir: Option<&Path>,
    worktree: &Path,
    file: &Path,
    decl: Option<&str>,
    env_vars: &std::collections::HashMap<String, String>,
    timeout_ms: Option<u64>,
) -> Result<serde_json::Value> {
    cow_pool_check_impl(None, cache_dir, worktree, file, decl, env_vars, timeout_ms)
}

#[allow(dead_code)]
pub fn cow_pool_check(
    store: &TurboStore,
    worktree: &Path,
    file: &Path,
    decl: Option<&str>,
    env_vars: &std::collections::HashMap<String, String>,
    timeout_ms: Option<u64>,
) -> Result<serde_json::Value> {
    cow_pool_check_impl(
        Some(store),
        None,
        worktree,
        file,
        decl,
        env_vars,
        timeout_ms,
    )
}

fn cow_pool_check_impl(
    store_opt: Option<&TurboStore>,
    cache_dir: Option<&Path>,
    worktree: &Path,
    file: &Path,
    decl: Option<&str>,
    env_vars: &std::collections::HashMap<String, String>,
    timeout_ms: Option<u64>,
) -> Result<serde_json::Value> {
    let t0 = std::time::Instant::now();
    let canon_wt = fs::canonicalize(worktree)
        .with_context(|| format!("Worktree path does not exist: {}", worktree.display()))?;
    anyhow::ensure!(
        canon_wt.is_dir(),
        "Worktree path must be a directory: {}",
        canon_wt.display()
    );
    let candidate_file = if file.is_absolute() {
        file.to_path_buf()
    } else {
        canon_wt.join(file)
    };
    let resolved_file = fs::canonicalize(&candidate_file)
        .with_context(|| format!("Target file does not exist: {}", candidate_file.display()))?;
    anyhow::ensure!(
        resolved_file.is_file(),
        "Target path is not a file: {}",
        resolved_file.display()
    );
    anyhow::ensure!(
        resolved_file.starts_with(&canon_wt),
        "Target file `{}` escapes attached worktree `{}`",
        resolved_file.display(),
        canon_wt.display()
    );

    let file_source = fs::read_to_string(&resolved_file)
        .with_context(|| format!("Failed to read {}", resolved_file.display()))?;
    let file_hash = blake3::hash(file_source.as_bytes()).to_hex().to_string();
    let rel_file_str = resolved_file
        .strip_prefix(&canon_wt)
        .unwrap_or(&resolved_file)
        .to_string_lossy()
        .replace('\\', "/");

    // Resolve per-request toolchain, Lake `lean_args`, and merged `<worktree>/turbo-lean.toml` +
    // caller policy on EVERY check (never inheriting attach-time caller policy!).
    let toolchain = crate::lake_build::detect_toolchain(&canon_wt);
    let tools = crate::module_builder::ToolchainExecutables::resolve(&canon_wt, &toolchain)?;
    let lean_bin = tools.lean.clone();
    let eff_policy =
        resolve_cow_pool_effective_policy(&canon_wt, &toolchain, &lean_bin, env_vars)?;
    let lean_args =
        crate::module_builder::try_resolve_lean_args_for_path(&canon_wt, Some(&resolved_file))?;
    crate::module_builder::validate_lean_args(&lean_args)?;
    let lean_args_digest =
        crate::module_builder::compute_lean_args_digest(&lean_args)?.unwrap_or_default();
    let hex_opts = encode_lean_args_hex(&lean_args);

    // Look up attached worktree for `(canon_wt, toolchain_policy)` and validate its fast
    // `(path, dev, ino, size, mtime_ns, ctime_ns)` memo across `.olean`s, ALL project `.lean`
    // files, `lakefile.*`, `lean-toolchain`, and `turbo-lean.toml`.
    let wt_key = (canon_wt.clone(), eff_policy.toolchain_policy.clone());
    let existing_arc = COW_POOL_WORKTREES
        .get()
        .and_then(|m| m.lock().ok())
        .and_then(|g| g.get(&wt_key).cloned());

    let mut closure_memo_hit = false;
    let existing_lp_override: Option<String>;
    let mut file_mod_candidates: Vec<String> = Vec::new();
    let needs_reattach = match &existing_arc {
        Some(arc) => {
            let att = arc.lock().unwrap_or_else(|e| e.into_inner());
            existing_lp_override = att.lean_path_override.clone();
            if let Some(m) = lean_path_to_module_name(&resolved_file, &att.src_roots) {
                file_mod_candidates.push(m);
            }
            let base_collides = file_mod_candidates
                .iter()
                .any(|m| att.base_module_hashes.contains_key(m));
            // Ignore ONLY the target file itself in `watched_stats` when checking if closure inputs
            // changed (so editing `Leaf.lean` still hits the closure memo while editing ANY other
            // `.lean` file like `Helper.lean`, any `.olean`, or `turbo-lean.toml` forces re-attach!).
            // Also record any changed `.lean` module into `file_mod_candidates` so even on coarse-
            // mtime filesystems outside git, an edited `.lean` file is immediately moved to delta.
            let mut closure_inputs_unchanged = true;
            for expected in &att.watched_stats {
                if expected.path == resolved_file {
                    continue;
                }
                if fast_file_stat_key(&expected.path).as_ref() != Some(expected) {
                    closure_inputs_unchanged = false;
                    if let Some(m) = lean_path_to_module_name(&expected.path, &att.src_roots) {
                        if !file_mod_candidates.contains(&m) {
                            file_mod_candidates.push(m);
                        }
                    }
                }
            }
            let expected_lp =
                cow_pool_effective_lean_path(&canon_wt, existing_lp_override.as_deref(), &lean_bin)?;
            let same_policy_and_tc = att.toolchain == toolchain
                && att.toolchain_policy == eff_policy.toolchain_policy
                && att.lean_path == expected_lp;
            if !base_collides && closure_inputs_unchanged && same_policy_and_tc {
                closure_memo_hit = true;
                false
            } else {
                true
            }
        }
        None => {
            // Inherit `lean_path_override` if another policy attached the same worktree path.
            existing_lp_override = COW_POOL_WORKTREES
                .get()
                .and_then(|m| m.lock().ok())
                .and_then(|g| {
                    g.iter()
                        .find(|((p, _), _)| p == &canon_wt)
                        .and_then(|(_, a)| a.lock().ok().and_then(|att| att.lean_path_override.clone()))
                });
            let src_roots = resolve_worktree_src_roots(&canon_wt)?;
            if let Some(m) = lean_path_to_module_name(&resolved_file, &src_roots) {
                file_mod_candidates.push(m);
            }
            true
        }
    };

    let mut lazy_store: Option<TurboStore> = None;
    macro_rules! get_store {
        () => {{
            if let Some(s) = store_opt {
                s
            } else {
                if lazy_store.is_none() {
                    lazy_store = Some(open_store_with_retry(cache_dir)?);
                }
                lazy_store.as_ref().unwrap()
            }
        }};
    }

    let wt_arc = if needs_reattach {
        attach_worktree_internal(
            get_store!(),
            &canon_wt,
            existing_lp_override.as_deref(),
            &eff_policy.effective_env,
            &file_mod_candidates,
        )?
    } else {
        existing_arc.unwrap()
    };

    let (
        lean_path,
        src_roots,
        base_label,
        full_base_label,
        delta_modules_digest,
        base_imports_csv,
        base_module_hashes,
        active_fork_pid,
        fork_worker,
    ) = {
        let att = wt_arc.lock().unwrap_or_else(|e| e.into_inner());
        (
            att.lean_path.clone(),
            att.src_roots.clone(),
            att.base_label.clone(),
            att.full_base_label.clone(),
            att.delta_modules_digest.clone(),
            att.base_imports_csv.clone(),
            att.base_module_hashes.clone(),
            att.active_fork_pid.clone(),
            att.fork_worker.clone(),
        )
    };

    // Inspect target file imports and factor out any worktree delta dependencies.
    let (raw_imports_csv, _) = split_shard_for_zygote(&file_source);
    let req_imports: Vec<String> = raw_imports_csv
        .split(',')
        .filter_map(|s| parse_zygote_import_entry(s).map(|e| e.0))
        .collect();
    let delta_imports: Vec<String> = req_imports
        .iter()
        .filter(|m| !base_module_hashes.contains_key(*m) && !is_toolchain_module_name(m))
        .cloned()
        .collect();
    let uses_prelude = file_source.lines().any(|l| l.trim() == "prelude");

    // Compile any dirty delta dependencies into an isolated `.olean` overlay (zero scope leakage!)
    // and collect their transitive source digests for `effective_delta_label`.
    let base_entry_opt = COW_POOL_BASES
        .get()
        .and_then(|m| m.lock().ok())
        .and_then(|g| {
            g.get(&(eff_policy.toolchain_policy.clone(), base_label.clone()))
                .cloned()
        })
        .filter(|b| owned_process_alive(b.master.pid));
    let base_search_for_overlay = base_entry_opt
        .as_ref()
        .filter(|b| b._closure_lease.label() == Some(full_base_label.as_str()))
        .map(|b| b._closure_lease.worker_lean_path())
        .unwrap_or_else(|| lean_path.clone());

    let delta_overlay_res = if !delta_imports.is_empty() {
        compile_and_audit_delta_overlay(
            get_store!(),
            &canon_wt,
            &toolchain,
            &lean_bin,
            &delta_imports,
            &base_module_hashes,
            &base_search_for_overlay,
            &full_base_label,
            &eff_policy,
            &lean_args,
            &lean_args_digest,
            &src_roots,
        )
    } else {
        Ok(None)
    };

    let (delta_overlay_dir, transitive_delta_hashes) = match delta_overlay_res {
        Ok(Some((dir, hashes))) => (Some(dir), hashes),
        Ok(None) => (None, Vec::new()),
        Err(err) => {
            let elapsed_us = t0.elapsed().as_micros() as u64;
            COW_POOL_METRICS
                .get_or_init(Default::default)
                .record_check_latency_us(elapsed_us);
            return Ok(serde_json::json!({
                "ok": false,
                "verified": false,
                "worktree": canon_wt.display().to_string(),
                "file": resolved_file.display().to_string(),
                "decl": decl.map(str::trim).filter(|s| !s.is_empty()),
                "base_label": base_label,
                "delta_label": delta_modules_digest,
                "cache_hit": false,
                "closure_memo_hit": closure_memo_hit,
                "used_cow_fork": false,
                "elapsed_ms": ((elapsed_us as f64) / 1000.0 * 1000.0).round() / 1000.0,
                "errors": [format!("{err:#}")],
                "messages": [format!("{err:#}")],
                "daemon_pid": std::process::id(),
            }));
        }
    };

    // Bind `effective_delta_label` to delta `.olean`s, ALL transitive dirty `.lean` dependency
    // hashes, AND the target file's content hash.
    let mut dh = blake3::Hasher::new();
    dh.update(b"cow-pool-delta-check:v2:");
    dh.update(delta_modules_digest.as_bytes());
    dh.update(b"|");
    for (dep_mod, dep_hash) in &transitive_delta_hashes {
        dh.update(dep_mod.as_bytes());
        dh.update(b"=");
        dh.update(dep_hash.as_bytes());
        dh.update(b";");
    }
    dh.update(b"|");
    dh.update(rel_file_str.as_bytes());
    dh.update(b"|");
    dh.update(file_hash.as_bytes());
    let effective_delta_label = dh.finalize().to_hex()[..32].to_string();
    if let Ok(mut att) = wt_arc.lock() {
        att.delta_label = effective_delta_label.clone();
        att.checked_delta_labels
            .insert(effective_delta_label.clone());
    }

    // Enforce source-level soundness hygiene on the target file before any elaboration or cache hit.
    crate::splitter::reject_checking_weakening(&file_source)?;
    let decl_clean = decl.map(str::trim).filter(|s| !s.is_empty());
    let split = crate::splitter::split_lean_source_fast_no_cone(&file_source, &[]);
    if split.hygiene.has_trust_compiler {
        return Ok(serde_json::json!({
            "ok": false,
            "verified": false,
            "worktree": canon_wt.display().to_string(),
            "file": resolved_file.display().to_string(),
            "decl": decl_clean,
            "base_label": base_label,
            "delta_label": effective_delta_label,
            "errors": ["Soundness hygiene violation: `trustCompiler` is forbidden"],
            "daemon_pid": std::process::id(),
        }));
    }
    if split.hygiene.native_violation_under(&eff_policy.allowed_axioms) {
        return Ok(serde_json::json!({
            "ok": false,
            "verified": false,
            "worktree": canon_wt.display().to_string(),
            "file": resolved_file.display().to_string(),
            "decl": decl_clean,
            "base_label": base_label,
            "delta_label": effective_delta_label,
            "errors": ["[TurboLean.KernelGate] native_decide/bv_decide is not admitted by effective policy"],
            "daemon_pid": std::process::id(),
        }));
    }

    // A COW overlay cannot establish the target through a lexical prefix.
    // Refuse the scoped request before lookup or publication.
    anyhow::ensure!(!split.has_ambiguous_scope || decl_clean.is_none(),
        "Ambiguous extension scope in COW overlay. Check the original file with turbo-lean check --decl instead");
    let (target_shard_opt, eval_source, stub_targets) = if let Some(target_decl) = decl_clean {
        let idx = crate::splitter::find_decl_shard_index(&split.shards, target_decl)?;
        let Some(shard) = idx.map(|i| split.shards[i].clone()) else {
            return Ok(serde_json::json!({
                "ok": false,
                "verified": false,
                "worktree": canon_wt.display().to_string(),
                "file": resolved_file.display().to_string(),
                "decl": target_decl,
                "base_label": base_label,
                "delta_label": effective_delta_label,
                "error": format!("Declaration `{target_decl}` not found in {}", resolved_file.display()),
                "errors": [format!("Declaration `{target_decl}` not found in {}", resolved_file.display())],
                "daemon_pid": std::process::id(),
            }));
        };
        // Elaborate the verbatim unstubbed prefix + target declaration (`1..=shard.end_line`),
        // with ZERO Rust stubbing of earlier theorems so sibling `sorry` or broken helpers can
        // NEVER hide behind `allow_stub`!
        let unstubbed = extract_unstubbed_source_up_to_line(&file_source, shard.end_line);
        let target_name = shard.decl_name().to_string();
        (Some(shard), unstubbed, vec![target_name])
    } else {
        (None, file_source.clone(), Vec::new())
    };

    let base_is_export_module = base_imports_csv
        .split(',')
        .any(|s| s.trim() == "__MODULE__");
    let target_is_export_only_module = raw_imports_csv
        .split(',')
        .any(|s| s.trim() == "__MODULE__")
        && raw_imports_csv
            .split(',')
            .filter_map(parse_zygote_import_entry)
            .all(|(m, is_pub, _, imp_all)| {
                !imp_all && (is_pub || !base_module_hashes.contains_key(&m))
            });
    let cow_visibility_compatible = !base_is_export_module || target_is_export_only_module;
    let cache_base_label = if cow_visibility_compatible && !uses_prelude {
        &base_label
    } else {
        &full_base_label
    };

    let decl_key = decl_clean.unwrap_or("*").to_string();
    let shard_blake3 = blake3::hash(eval_source.as_bytes()).to_hex().to_string();
    let verdict_key = CowPoolVerdictKey {
        worktree: canon_wt.clone(),
        toolchain: toolchain.clone(),
        base_label: cache_base_label.clone(),
        delta_label: effective_delta_label.clone(),
        policy_digest: eff_policy.policy_digest.clone(),
        lean_args_digest: lean_args_digest.clone(),
        decl_key,
        shard_blake3,
    };

    // Check verdict cache bound to FULL `(worktree, toolchain, base, delta, policy, lean_args, decl, shard)`.
    let vcache = COW_POOL_VERDICT_CACHE.get_or_init(Default::default);
    if let Some(cached) = vcache
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&verdict_key)
        .cloned()
    {
        let elapsed_us = t0.elapsed().as_micros() as u64;
        COW_POOL_METRICS
            .get_or_init(Default::default)
            .record_check_latency_us(elapsed_us);
        let mut hit = cached;
        if let Some(obj) = hit.as_object_mut() {
            obj.insert("cache_hit".into(), serde_json::json!(true));
            obj.insert("closure_memo_hit".into(), serde_json::json!(closure_memo_hit));
            obj.insert(
                "elapsed_ms".into(),
                serde_json::json!(((elapsed_us as f64) / 1000.0 * 1000.0).round() / 1000.0),
            );
        }
        return Ok(hit);
    }

    let effective_timeout_ms = timeout_ms.unwrap_or(90_000);
    let deadline = t0 + std::time::Duration::from_millis(effective_timeout_ms);
    let mut effective_env = eff_policy.effective_env.clone();
    effective_env.insert(
        "TURBO_LEAN_CALLER_CWD".into(),
        canon_wt.display().to_string(),
    );

    let can_use_cow_fork = cfg!(target_os = "linux")
        && delta_imports.is_empty()
        && !uses_prelude
        && cow_visibility_compatible
        && base_entry_opt.is_some();

    let (mut reply, used_cow_fork) = if can_use_cow_fork {
        let base_entry = base_entry_opt.unwrap();
        let (_, body_code) = split_shard_for_zygote(&eval_source);
        let file_name_str = resolved_file.to_string_lossy().to_string();
        let mode_flag = if let Some(ref shard) = target_shard_opt {
            // `strict:<hex_target>` (or `allow_sorry+strict:<hex_target>` when unrelated sibling
            // `sorry` exists in file): elaborates unstubbed prefix + target and returns real
            // transitive `reply.target_axioms` for `shard.decl_name()`.
            // When prefix checkpointing is active inside a CoW fork, pass `requiredTargets` with
            // length 2 (`[target, target]`) so `ZygoteWorker`'s `stateCache` reuses `ckptState`
            // directly on the CoW-shared `baseEnv` without running `compactPrefix?` (which would
            // re-import `baseEnv` into private dirty pages inside every fork child).
            let target_name = shard.decl_name();
            let target_hex = hex_encode_bytes(target_name.as_bytes());
            if split.hygiene.has_sorry {
                format!("allow_sorry+strict:{target_hex}")
            } else {
                let req2_hex =
                    hex_encode_bytes(format!("{target_name}\n{target_name}").as_bytes());
                format!("strict:{target_hex}::{req2_hex}")
            }
        } else {
            encode_mode_with_file_and_cwd("strict_all", &effective_env, Some(&file_name_str))
        };

        // For single-decl checks without `sorry`, split prefix vs target decl so the worker's
        // `stateCache`/`compactCache` caches earlier `def`s (avoiding re-running Lean's LCNF/IR
        // compiler on unchanged prefix declarations across iterative proof-body edits).
        const COW_WHOLE_FILE_PREFIX_SPLIT_MIN_BYTES: usize = 1500;
        let allow_prefix_split = target_shard_opt.is_some() && !split.hygiene.has_sorry;
        let req_line = if let Some((prefix_code, decl_code, prefix_key)) =
            split_body_into_prefix_and_decl(&body_code).filter(|(p, _, _)| {
                allow_prefix_split || p.len() >= COW_WHOLE_FILE_PREFIX_SPLIT_MIN_BYTES
            })
        {
            if hex_opts.is_empty() {
                format!(
                    "{}\t{}\t{}\t{}\t{}\n",
                    base_imports_csv,
                    hex_encode_bytes(decl_code.as_bytes()),
                    mode_flag,
                    prefix_key,
                    hex_encode_bytes(prefix_code.as_bytes()),
                )
            } else {
                format!(
                    "{}\t{}\t{}\t{}\t{}\t{}\n",
                    base_imports_csv,
                    hex_encode_bytes(decl_code.as_bytes()),
                    mode_flag,
                    prefix_key,
                    hex_encode_bytes(prefix_code.as_bytes()),
                    hex_opts,
                )
            }
        } else if hex_opts.is_empty() {
            format!(
                "{}\t{}\t{}\n",
                base_imports_csv,
                hex_encode_bytes(body_code.as_bytes()),
                mode_flag,
            )
        } else {
            format!(
                "{}\t{}\t{}\t\t\t{}\n",
                base_imports_csv,
                hex_encode_bytes(body_code.as_bytes()),
                mode_flag,
                hex_opts,
            )
        };
        let req_line = attach_host_closure_digest(&req_line, &base_label);

        let mut slot = fork_worker.lock().unwrap_or_else(|e| e.into_inner());
        let needs_fork = !slot.as_ref().is_some_and(|s| {
            s.base_label == base_label
                && s.toolchain_policy == eff_policy.toolchain_policy
                && owned_process_alive(s.pid)
        });
        if needs_fork {
            let had_prev = slot.is_some();
            active_fork_pid.store(0, std::sync::atomic::Ordering::Relaxed);
            *slot = None;
            let forked = fork_worktree_child_from_base(&base_entry, deadline, had_prev)?;
            active_fork_pid.store(forked.pid, std::sync::atomic::Ordering::Relaxed);
            *slot = Some(forked);
        }
        let first_try = {
            let fork = slot.as_mut().expect("worktree fork slot populated");
            send_cow_worker_request(&mut fork.worker, &req_line, deadline)
        };
        let rep = match first_try {
            Ok(r) if !r.crashed => r,
            _ => {
                active_fork_pid.store(0, std::sync::atomic::Ordering::Relaxed);
                *slot = None;
                let forked = fork_worktree_child_from_base(&base_entry, deadline, true)?;
                active_fork_pid.store(forked.pid, std::sync::atomic::Ordering::Relaxed);
                *slot = Some(forked);
                let fork = slot.as_mut().expect("re-forked worktree slot");
                send_cow_worker_request(&mut fork.worker, &req_line, deadline)?
            }
        };
        if rep.crashed || rep.timed_out || reply_disqualifies_worker(&rep) {
            active_fork_pid.store(0, std::sync::atomic::Ordering::Relaxed);
            *slot = None;
            #[cfg(target_os = "linux")]
            reap_cow_base_master_clones(&base_entry);
        }
        (rep, true)
    } else {
        // Delta `.olean` overlay (compiled & kernel-replayed with zero scope leakage), `prelude`,
        // or non-Linux fallback: audit any uncompiled fallback `.olean`s first, then run under the
        // scoped effective policy and resolved Lake `lean_args`.
        // An uncompiled (`.olean`-only) delta import is audited on one bound snapshot of the
        // request's closure, and the worker imports that snapshot, never the live search path:
        // bytes swapped in after the gate are never imported unaudited (D04-05 (a)).
        let mut _fallback_snapshot = None;
        let fallback_lp = match &delta_overlay_dir {
            Some(ov) => format!("{}:{}", ov.display(), base_search_for_overlay),
            None if !delta_imports.is_empty() => {
                let fb_label = format!("fallback:{base_label}:{effective_delta_label}");
                let tc_lib = toolchain_lib_dir(&lean_bin);
                let roots: Vec<String> = req_imports
                    .iter()
                    .filter(|m| !is_toolchain_module_name(m))
                    .cloned()
                    .collect();
                let snap = bind_audit_closure(|| {
                    let mut c = ClosureSnapshot::take(&roots.join(","), &lean_path, tc_lib.as_deref());
                    c.materialize(tc_lib.as_deref());
                    c
                })
                .context("Uncompiled delta imports failed to bind one immutable audit snapshot")?;
                audit_cow_pool_closure_oleans(
                    get_store!(),
                    &canon_wt,
                    &toolchain,
                    &lean_bin,
                    &lean_path,
                    &roots,
                    &fb_label,
                    &eff_policy,
                    &src_roots,
                    Some(&snap),
                )?;
                let lp = snap.worker_lean_path();
                _fallback_snapshot = Some(snap);
                lp
            }
            None => lean_path.clone(),
        };
        let _policy_guard = ScopedCowInboundPolicyGuard::enter(eff_policy.policy_map.clone());
        let rep = if target_shard_opt.is_some() {
            if split.hygiene.has_sorry {
                eval_with_zygote_pool_for_target_axiom_audit(
                    get_store!(),
                    &toolchain,
                    &fallback_lp,
                    &effective_env,
                    &lean_bin,
                    &eval_source,
                    &stub_targets,
                    Some(effective_timeout_ms),
                    &lean_args,
                    None,
                )?
            } else {
                eval_with_zygote_pool_inner_ext(
                    get_store!(),
                    &toolchain,
                    &fallback_lp,
                    &effective_env,
                    &lean_bin,
                    &eval_source,
                    false,
                    false,
                    Some(&resolved_file.to_string_lossy()),
                    Some(effective_timeout_ms),
                    None,
                    &lean_args,
                    &stub_targets,
                    false,
                    false,
                    false,
                    None,
                )?
            }
        } else {
            eval_with_zygote_pool_audit_all(
                get_store!(),
                &toolchain,
                &fallback_lp,
                &effective_env,
                &lean_bin,
                &eval_source,
                Some(&resolved_file.to_string_lossy()),
                Some(effective_timeout_ms),
                &lean_args,
            )?
        };
        (rep, false)
    };

    // Enforce full single-decl soundness gates:
    // 1. Real transitive `target_axioms` must be reported and every axiom must be in `allowed_axioms`
    //    (rejecting `sorryAx` reachable through sibling theorems and any disallowed custom axiom).
    // 2. Declaration identity & canonical `statement-v1` kernel type hash attestation via
    //    `confirm_decl_identity_with_budget` + `verify_attested_decl_types`.
    let mut gate_error: Option<String> = None;
    let mut verified = reply.ok && !reply.timed_out && !reply.crashed;
    if target_shard_opt.is_none() {
        verified = verified && !reply.used_sorry && reply.sorry_decls.is_empty();
    }
    if verified {
        if let Some(ref shard) = target_shard_opt {
            if let Err(e) = validate_target_axioms_against_policy(
                shard.decl_name(),
                reply.target_axioms.as_deref(),
                &eff_policy.allowed_axioms,
            ) {
                verified = false;
                gate_error = Some(format!("{e:#}"));
            } else {
                let is_overlay_or_custom_lp =
                    delta_overlay_dir.is_some() || existing_lp_override.is_some();
                let coarse_prefix = crate::splitter::declaration_identity_prefix(&file_source, shard);
                let (stmt_sig, _) = crate::splitter::extract_shard_stmt_and_proof(&file_source, shard);
                let can_memo_identity = !stmt_sig.is_empty()
                    && !crate::splitter::source_may_read_host_state(&coarse_prefix)
                    && !crate::module_builder::source_uses_include_str(&coarse_prefix);
                let id_delta_ctx = if is_overlay_or_custom_lp {
                    let mut dh = blake3::Hasher::new();
                    dh.update(delta_modules_digest.as_bytes());
                    dh.update(b"|");
                    for (dm, h) in &transitive_delta_hashes {
                        dh.update(dm.as_bytes());
                        dh.update(b"=");
                        dh.update(h.as_bytes());
                        dh.update(b";");
                    }
                    dh.update(b"|");
                    dh.update(existing_lp_override.as_deref().unwrap_or("").as_bytes());
                    dh.finalize().to_hex()[..32].to_string()
                } else {
                    delta_modules_digest.clone()
                };
                let id_memo_key = can_memo_identity.then(|| {
                    let mut h = blake3::Hasher::new();
                    h.update(b"cow-decl-id:v1:");
                    h.update(coarse_prefix.as_bytes());
                    h.update(b"\0");
                    h.update(stmt_sig.as_bytes());
                    (
                        canon_wt.clone(),
                        toolchain.clone(),
                        cache_base_label.clone(),
                        id_delta_ctx,
                        lean_args_digest.clone(),
                        eff_policy.policy_digest.clone(),
                        shard.decl_name().to_string(),
                        h.finalize().to_hex().to_string(),
                    )
                });
                let cached_id = id_memo_key.as_ref().and_then(|k| {
                    COW_DECL_IDENTITY_MEMO
                        .get_or_init(Default::default)
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .get(k)
                        .cloned()
                });
                let attested_pair = match cached_id {
                    Some(pair) => Ok(pair),
                    None => {
                        let _policy_guard =
                            ScopedCowInboundPolicyGuard::enter(eff_policy.policy_map.clone());
                        let res = if is_overlay_or_custom_lp {
                            let tc_lib = toolchain_lib_dir(&lean_bin);
                            let mut extra_dirs: Vec<PathBuf> = Vec::new();
                            if let Some(ref ov) = delta_overlay_dir {
                                extra_dirs.push(ov.clone());
                            }
                            if existing_lp_override.is_some() {
                                for d in split_lean_path(&lean_path) {
                                    let pb = d.to_path_buf();
                                    if !is_toolchain_dir_match(&pb, tc_lib.as_deref())
                                        && pb.is_dir()
                                        && !extra_dirs.contains(&pb)
                                    {
                                        extra_dirs.push(pb);
                                    }
                                }
                            }
                            crate::check::confirm_file_decl_identities_with_extra_dirs(
                                &file_source,
                                &[shard],
                                &canon_wt,
                                &resolved_file,
                                false,
                                &extra_dirs,
                                Some(t0),
                            )
                            .and_then(|mut v| {
                                v.pop()
                                    .map(|att| (att.decl_name, att.kernel_type_hash))
                                    .ok_or_else(|| {
                                        anyhow::anyhow!(
                                            "Missing declaration identity for `{}`",
                                            shard.decl_name()
                                        )
                                    })
                            })
                        } else {
                            crate::check::confirm_decl_identity_with_budget(
                                &file_source,
                                shard,
                                &canon_wt,
                                &resolved_file,
                                false,
                                Some(t0),
                            )
                            .map(|att| (att.decl_name, att.kernel_type_hash))
                        };
                        res.map(|pair| {
                            if let Some(k) = id_memo_key {
                                let memo = COW_DECL_IDENTITY_MEMO.get_or_init(Default::default);
                                let mut g = memo.lock().unwrap_or_else(|e| e.into_inner());
                                if g.len() >= 2048 {
                                    g.clear();
                                }
                                g.insert(k, pair.clone());
                            }
                            pair
                        })
                    }
                };
                match attested_pair {
                    Ok((decl_name, kernel_type_hash)) => {
                        let expected_pair = [(decl_name, kernel_type_hash)];
                        if let Err(e) = verify_attested_decl_types(&reply.decl_types, &expected_pair) {
                            verified = false;
                            gate_error = Some(format!("{e:#}"));
                        }
                    }
                    Err(e) => {
                        verified = false;
                        gate_error = Some(format!("Declaration identity attestation failed: {e:#}"));
                    }
                }
            }
        }
    }
    if let Some(ge) = gate_error {
        reply.errors.push(ge);
    }

    let elapsed_us = t0.elapsed().as_micros() as u64;
    COW_POOL_METRICS
        .get_or_init(Default::default)
        .record_check_latency_us(elapsed_us);

    let result = serde_json::json!({
        "ok": verified,
        "verified": verified,
        "worktree": canon_wt.display().to_string(),
        "file": resolved_file.display().to_string(),
        "decl": decl_clean,
        "base_label": base_label,
        "delta_label": effective_delta_label,
        "cache_hit": false,
        "env_cache_hit": reply.env_cache_hit,
        "prefix_cache_hit": reply.prefix_cache_hit,
        "closure_memo_hit": closure_memo_hit,
        "used_cow_fork": used_cow_fork,
        "elapsed_ms": ((elapsed_us as f64) / 1000.0 * 1000.0).round() / 1000.0,
        "import_us": reply.import_us,
        "prefix_us": reply.prefix_us,
        "elab_us": reply.elab_us,
        "heartbeats": reply.heartbeats,
        "used_sorry": reply.used_sorry || !verified && reply.target_axioms.as_deref().is_some_and(|a| a.iter().any(|x| x == "sorryAx")),
        "target_axioms": reply.target_axioms,
        "errors": reply.errors,
        "messages": reply.messages,
        "daemon_pid": std::process::id(),
    });

    if !reply.timed_out && !reply.crashed && !reply_disqualifies_worker(&reply) {
        let mut g = vcache.lock().unwrap_or_else(|e| e.into_inner());
        if g.len() >= 4096 {
            g.clear();
        }
        g.insert(verdict_key, result.clone());
    }
    Ok(result)
}

/// Lock-free active fork counter reading mirrored `AtomicU32` PIDs (never blocks on `fork_worker`).
fn count_active_cow_forks() -> usize {
    let Some(wts) = COW_POOL_WORKTREES.get() else {
        return 0;
    };
    let arcs: Vec<_> = wts
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .values()
        .cloned()
        .collect();
    let mut count = 0usize;
    for arc in arcs {
        let pid_atom = arc.lock().ok().map(|att| att.active_fork_pid.clone());
        if let Some(atom) = pid_atom {
            let pid = atom.load(std::sync::atomic::Ordering::Relaxed);
            if pid > 0 && owned_process_alive(pid) {
                count += 1;
            } else if pid > 0 {
                let _ = atom.compare_exchange(
                    pid,
                    0,
                    std::sync::atomic::Ordering::Relaxed,
                    std::sync::atomic::Ordering::Relaxed,
                );
            }
        }
    }
    count
}

/// MCP `pool.stats`: report live CoW pool base count, fork count, `/proc/<pid>/smaps_rollup`
/// shared/private RSS breakdown, and warm `pool.check` latency percentiles (`p50_ms`, `p95_ms`).
/// Reads atomic fork PIDs so `pool.stats` never blocks behind in-flight `pool.check` requests.
pub fn cow_pool_stats() -> serde_json::Value {
    let mut base_pids = Vec::new();
    let mut base_labels = Vec::new();
    if let Some(bases) = COW_POOL_BASES.get() {
        let mut g = bases.lock().unwrap_or_else(|e| e.into_inner());
        g.retain(|_, b| owned_process_alive(b.master.pid));
        for b in g.values() {
            base_pids.push(b.master.pid);
            base_labels.push(b.base_label.clone());
        }
    }
    base_pids.sort_unstable();
    base_pids.dedup();
    base_labels.sort();

    let mut fork_pids = Vec::new();
    let mut worktree_count = 0usize;
    if let Some(wts) = COW_POOL_WORKTREES.get() {
        let arcs: Vec<_> = wts
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .cloned()
            .collect();
        worktree_count = arcs.len();
        for arc in arcs {
            let pid_atom = arc.lock().ok().map(|att| att.active_fork_pid.clone());
            if let Some(atom) = pid_atom {
                let pid = atom.load(std::sync::atomic::Ordering::Relaxed);
                if pid > 0 && owned_process_alive(pid) {
                    fork_pids.push(pid);
                } else if pid > 0 {
                    let _ = atom.compare_exchange(
                        pid,
                        0,
                        std::sync::atomic::Ordering::Relaxed,
                        std::sync::atomic::Ordering::Relaxed,
                    );
                }
            }
        }
    }
    fork_pids.sort_unstable();
    fork_pids.dedup();

    let mut all_pids = std::collections::BTreeSet::new();
    for &p in &base_pids {
        all_pids.insert(p);
    }
    for &p in &fork_pids {
        all_pids.insert(p);
    }

    let mut total_pss_bytes = 0u64;
    let mut total_rss_sum_bytes = 0u64;
    let mut total_shared_clean_bytes = 0u64;
    let mut total_private_clean_bytes = 0u64;
    let mut total_private_dirty_bytes = 0u64;
    for pid in all_pids {
        if let Some(r) = read_proc_smaps_rollup(pid) {
            total_pss_bytes = total_pss_bytes.saturating_add(r.pss_bytes);
            total_rss_sum_bytes = total_rss_sum_bytes.saturating_add(r.rss_bytes);
            total_shared_clean_bytes =
                total_shared_clean_bytes.saturating_add(r.shared_clean_bytes);
            total_private_clean_bytes =
                total_private_clean_bytes.saturating_add(r.private_clean_bytes);
            total_private_dirty_bytes =
                total_private_dirty_bytes.saturating_add(r.private_dirty_bytes);
        }
    }
    let private_rss_bytes = total_private_clean_bytes.saturating_add(total_private_dirty_bytes);
    let shared_rss_bytes = total_pss_bytes.saturating_sub(private_rss_bytes);

    let metrics = COW_POOL_METRICS.get_or_init(Default::default);
    let (p50_ms, p95_ms) = metrics.latency_percentiles_ms();
    let total_forks = metrics
        .total_forks
        .load(std::sync::atomic::Ordering::Relaxed);

    serde_json::json!({
        "ok": true,
        "bases": base_pids.len(),
        "forks": fork_pids.len(),
        "total_forks": total_forks,
        "worktrees": worktree_count,
        "shared_rss_bytes": shared_rss_bytes,
        "private_rss_bytes": private_rss_bytes,
        "pss_bytes": total_pss_bytes,
        "rss_sum_bytes": total_rss_sum_bytes,
        "shared_clean_bytes": total_shared_clean_bytes,
        "private_dirty_bytes": total_private_dirty_bytes,
        "p50_ms": p50_ms,
        "p95_ms": p95_ms,
        "base_pids": base_pids,
        "fork_pids": fork_pids,
        "base_labels": base_labels,
        "daemon_pid": std::process::id(),
    })
}

/// MCP `pool.evict`: evict a warmed base or attached worktree (and 100% of its associated forks
/// and cached verdicts) by `base_label`, `attach_delta_label`, any checked `delta_label`,
/// canonicalized worktree path, or `"*"` / `"all"`.
pub fn cow_pool_evict(label: &str) -> serde_json::Value {
    let target = label.trim();
    let evict_all = target == "*" || target.eq_ignore_ascii_case("all");
    let canon_target = (!evict_all && !target.is_empty())
        .then(|| fs::canonicalize(target).ok())
        .flatten();
    let mut evicted_bases = 0usize;
    let mut evicted_base_labels = std::collections::HashSet::new();
    let mut evicted_worktrees_paths = std::collections::HashSet::new();
    let mut evicted_delta_labels = std::collections::HashSet::new();
    let mut evicted_worktrees = 0usize;
    let mut bases_to_reap: std::collections::HashSet<(String, String)> =
        std::collections::HashSet::new();

    if let Some(wts) = COW_POOL_WORKTREES.get() {
        let snapshot: Vec<_> = {
            let g = wts.lock().unwrap_or_else(|e| e.into_inner());
            g.iter().map(|(k, a)| (k.clone(), a.clone())).collect()
        };
        let mut to_remove = Vec::new();
        for (key, arc) in snapshot {
            let path = &key.0;
            if let Ok(att) = arc.lock() {
                let matches = evict_all
                    || att.base_label == target
                    || att.full_base_label == target
                    || att.attach_delta_label == target
                    || att.delta_label == target
                    || att.checked_delta_labels.contains(target)
                    || path.to_string_lossy() == target
                    || canon_target.as_ref() == Some(path);
                if matches {
                    evicted_worktrees_paths.insert(path.clone());
                    evicted_base_labels.insert(att.base_label.clone());
                    evicted_base_labels.insert(att.full_base_label.clone());
                    bases_to_reap.insert((att.toolchain_policy.clone(), att.base_label.clone()));
                    to_remove.push(key);
                    evicted_delta_labels.insert(att.attach_delta_label.clone());
                    evicted_delta_labels.insert(att.delta_label.clone());
                    for dl in &att.checked_delta_labels {
                        evicted_delta_labels.insert(dl.clone());
                    }
                }
            }
        }
        let mut removed_arcs = Vec::new();
        {
            let mut g = wts.lock().unwrap_or_else(|e| e.into_inner());
            for key in to_remove {
                if let Some(arc) = g.remove(&key) {
                    removed_arcs.push(arc);
                }
            }
        }
        evicted_worktrees = removed_arcs.len();
        for arc in removed_arcs {
            let parts = arc
                .lock()
                .ok()
                .map(|att| (att.active_fork_pid.clone(), att.fork_worker.clone()));
            if let Some((pid_atom, fw)) = parts {
                pid_atom.store(0, std::sync::atomic::Ordering::Relaxed);
                if let Ok(mut slot) = fw.lock() {
                    *slot = None;
                }
            }
        }
    }

    if let Some(bases) = COW_POOL_BASES.get() {
        let mut g = bases.lock().unwrap_or_else(|e| e.into_inner());
        let before = g.len();
        g.retain(|(_, bl), _| {
            let drop_it = evict_all || bl == target;
            if drop_it {
                evicted_base_labels.insert(bl.clone());
            }
            !drop_it
        });
        evicted_bases = before.saturating_sub(g.len());
    }

    // For any base master that remains alive after a worktree eviction, immediately wake its
    // `reapClones` loop so exited CoW fork children never linger as `'Z'` zombies.
    #[cfg(target_os = "linux")]
    if !bases_to_reap.is_empty() {
        let surviving: Vec<_> = COW_POOL_BASES
            .get()
            .and_then(|m| m.lock().ok())
            .map(|g| {
                bases_to_reap
                    .iter()
                    .filter_map(|k| g.get(k).cloned())
                    .collect()
            })
            .unwrap_or_default();
        for base_entry in surviving {
            reap_cow_base_master_clones(&base_entry);
        }
    }

    if let Some(audited) = COW_POOL_AUDITED_CLOSURES.get() {
        let mut g = audited.lock().unwrap_or_else(|e| e.into_inner());
        if evict_all {
            g.clear();
        } else {
            g.retain(|(lbl, _)| lbl != target && !evicted_base_labels.contains(lbl));
        }
    }

    if let Some(id_memo) = COW_DECL_IDENTITY_MEMO.get() {
        let mut g = id_memo.lock().unwrap_or_else(|e| e.into_inner());
        if evict_all {
            g.clear();
        } else {
            g.retain(|k, _| {
                !(k.2 == target
                    || evicted_base_labels.contains(&k.2)
                    || evicted_worktrees_paths.contains(&k.0)
                    || canon_target.as_ref() == Some(&k.0))
            });
        }
    }

    let mut evicted_verdicts = 0usize;
    if let Some(vcache) = COW_POOL_VERDICT_CACHE.get() {
        let mut g = vcache.lock().unwrap_or_else(|e| e.into_inner());
        let before = g.len();
        g.retain(|k, _| {
            !(evict_all
                || k.base_label == target
                || k.delta_label == target
                || evicted_base_labels.contains(&k.base_label)
                || evicted_delta_labels.contains(&k.delta_label)
                || evicted_worktrees_paths.contains(&k.worktree)
                || canon_target.as_ref() == Some(&k.worktree))
        });
        evicted_verdicts = before.saturating_sub(g.len());
    }

    let remaining_bases = COW_POOL_BASES
        .get()
        .and_then(|m| m.lock().ok())
        .map(|g| g.values().filter(|b| owned_process_alive(b.master.pid)).count())
        .unwrap_or(0);
    let remaining_forks = count_active_cow_forks();

    if evict_all || (remaining_bases == 0 && remaining_forks == 0) {
        if let Some(metrics) = COW_POOL_METRICS.get() {
            if let Ok(mut lat) = metrics.check_latencies_us.lock() {
                lat.clear();
            }
        }
    }

    serde_json::json!({
        "ok": true,
        "label": target,
        "evicted_bases": evicted_bases,
        "evicted_worktrees": evicted_worktrees,
        "evicted_verdicts": evicted_verdicts,
        "remaining_bases": remaining_bases,
        "remaining_forks": remaining_forks,
    })
}

/// H2.3 (review F8): the production fan-out width and slice sizing, pinned without Lean.
#[cfg(test)]
mod cow_attach_scope_tests {
    use super::*;

    fn scanned(deps: &[&str]) -> ScannedOleanModule {
        ScannedOleanModule {
            olean_path: PathBuf::new(),
            olean_hash: String::new(),
            olean_mtime_ns: 0,
            deps: deps.iter().map(|d| d.to_string()).collect(),
            import_specs: Vec::new(),
            is_module: false,
            lean_source_path: None,
        }
    }

    fn graph(edges: &[(&str, &[&str])]) -> std::collections::BTreeMap<String, ScannedOleanModule> {
        edges
            .iter()
            .map(|(m, deps)| (m.to_string(), scanned(deps)))
            .collect()
    }

    fn set(xs: &[&str]) -> std::collections::BTreeSet<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    fn scope(exe_roots: &[&str], lib_roots: &[&str]) -> ExeScope {
        ExeScope {
            exe_roots: set(exe_roots),
            lib_globs: lib_roots
                .iter()
                .map(|r| crate::module_builder::GlobSpec::One(r.to_string()))
                .collect(),
        }
    }

    fn eff_policy(
        map: &[(&str, &str)],
        toolchain_policy: &str,
        axioms: &[&str],
    ) -> CowEffectivePolicy {
        CowEffectivePolicy {
            policy_map: map.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect(),
            effective_env: Default::default(),
            allowed_axioms: axioms.iter().map(|a| a.to_string()).collect(),
            policy_digest: format!("{map:?}"),
            toolchain_policy: toolchain_policy.to_string(),
        }
    }

    fn synth_cfg() -> crate::module_builder::ProjectConfig {
        build_synthetic_project_config(
            Path::new("/nonexistent-wt"),
            "leanprover/lean4:v4.0.0",
            Path::new("/nonexistent/bin/lean"),
            &[],
        )
    }

    /// C05: the ambient conditional of the pool gate's audit rows, on resolved policies. The
    /// ambient policy passes the audited modules through; a request policy that differs from the
    /// ambient one (an extra allowed axiom, a strict-standard mismatch) records no audit row.
    #[test]
    fn pool_gate_records_audit_rows_only_under_the_ambient_policy() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let keys: Vec<String> = REQUEST_POLICY_KEYS
            .iter()
            .flat_map(|k| [k.to_string(), format!("{k}_FROM_CONFIG")])
            .chain([STRICT_STANDARD_AXIOMS_ENV.to_string()])
            .collect();
        let saved: Vec<_> = keys.iter().map(|k| (k.clone(), std::env::var_os(k))).collect();
        for k in &keys {
            std::env::remove_var(k);
        }
        let cfg = synth_cfg();
        let audited = ["M.A".to_string(), "M.B".to_string()];
        let ambient = CowAuditPolicy::resolve(&cfg, &eff_policy(&[], "tc-a", &[]));
        assert!(ambient.matches_ambient);
        assert_eq!(pool_gate_recorded_audits(&ambient, &audited), &audited[..]);
        let lax = CowAuditPolicy::resolve(&cfg, &eff_policy(&[("TURBO_LEAN_ALLOWED_AXIOMS", "sorryAx")], "tc-a", &["sorryAx"]));
        assert!(!lax.matches_ambient);
        assert!(pool_gate_recorded_audits(&lax, &audited).is_empty(), "a non-ambient policy records no audit row");
        // A strict-standard request while this process is not strict.
        let mut strict = eff_policy(&[], "tc-a", &[]);
        strict.effective_env.insert(STRICT_STANDARD_AXIOMS_ENV.to_string(), "1".to_string());
        let strict_mismatch = CowAuditPolicy::resolve(&cfg, &strict);
        assert!(strict_mismatch.strict_standard && !strict_mismatch.matches_ambient);
        assert!(pool_gate_recorded_audits(&strict_mismatch, &audited).is_empty());
        for (k, v) in saved {
            match v {
                Some(v) => std::env::set_var(&k, v),
                None => std::env::remove_var(&k),
            }
        }
    }

    #[test]
    fn audit_policy_digest_binds_toolchain_policy_map_and_pinned_ffi() {
        let cfg = synth_cfg();
        let base = CowAuditPolicy::resolve(&cfg, &eff_policy(&[], "tc-a", &[]));
        let other_tc = CowAuditPolicy::resolve(&cfg, &eff_policy(&[], "tc-b", &[]));
        let other_map = CowAuditPolicy::resolve(
            &cfg,
            &eff_policy(&[("TURBO_LEAN_ALLOWED_AXIOMS", "sorryAx")], "tc-a", &["sorryAx"]),
        );
        assert_ne!(base.digest, other_tc.digest, "toolchain policy must bind the key");
        assert_ne!(base.digest, other_map.digest, "request policy must bind the key");
        let mut with_ffi = CowAuditPolicy::resolve(&cfg, &eff_policy(&[], "tc-a", &[]));
        with_ffi.pinned_ffi = vec!["--ffi-allow=Ffi.Mod=Ffi.Mod.f=f_sym".into()];
        // Only the resolved object drives commands: the FFI arg reaches exactly its module's chunk.
        let args = |p: &CowAuditPolicy, chunk: &[&str]| {
            let mut cmd = Command::new("true");
            let chunk: Vec<String> = chunk.iter().map(|c| c.to_string()).collect();
            p.apply(&mut cmd, &chunk);
            cmd.get_args().map(|a| a.to_string_lossy().into_owned()).collect::<Vec<_>>()
        };
        assert!(args(&with_ffi, &["Ffi.Mod"]).iter().any(|a| a.starts_with("--ffi-allow=Ffi.Mod=")));
        assert!(args(&with_ffi, &["Other"]).iter().all(|a| !a.starts_with("--ffi-allow")));
        assert!(args(&other_map, &["X"]).iter().any(|a| a == "--allow-sorry"));
        assert!(args(&base, &["X"]).iter().all(|a| a != "--allow-sorry"));
    }

    #[test]
    fn singleflight_eviction_keeps_held_locks() {
        let mut g: std::collections::HashMap<u32, std::sync::Arc<std::sync::Mutex<()>>> =
            (0..4).map(|k| (k, std::sync::Arc::new(std::sync::Mutex::new(())))).collect();
        let held = g[&2].clone();
        evict_idle_singleflight_locks(&mut g, 8);
        assert_eq!(g.len(), 4, "below the cap nothing is evicted");
        evict_idle_singleflight_locks(&mut g, 4);
        assert_eq!(g.keys().copied().collect::<Vec<_>>(), vec![2]);
        assert!(std::sync::Arc::ptr_eq(&g[&2], &held));
    }

    fn tmp_wt(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("tl_cow_{tag}_{}", crate::pack::next_tmp_id()));
        fs::create_dir_all(&d).unwrap();
        fs::canonicalize(&d).unwrap()
    }

    const DZ_A_CLEAN: &str = "def dzVal : Nat := 1\ntheorem dzA : dzVal = 1 := rfl\n";
    const DZ_A_AXIOM: &str = "def dzVal : Nat := 1\naxiom dzAx : dzVal = 1\ntheorem dzA : dzVal = 1 := dzAx\n";
    const DZ_B_CLEAN: &str = "import Dz.A\ntheorem dzB : dzVal = 1 := dzA\n";
    const DZ_B_AXIOM: &str = "import Dz.A\naxiom dzBx : True\ntheorem dzB : dzVal = 1 := dzA\n";

    /// D04-05 fixture: Lake project `Dz` (`Dz.A`, and `Dz.B` importing it) built by `lake` with
    /// `toolchain`, then every `.olean` set an hour older than its source, as a fresh
    /// `git clone` + `lake exe cache get` leaves them. `None` when `lake` is unavailable.
    fn cache_restored_checkout(tag: &str, toolchain: &str, a_src: &str, b_src: &str) -> Option<PathBuf> {
        let wt = tmp_wt(tag);
        fs::create_dir_all(wt.join("Dz")).unwrap();
        fs::write(wt.join("lean-toolchain"), format!("leanprover/lean4:{toolchain}\n")).unwrap();
        fs::write(
            wt.join("lakefile.toml"),
            "name = \"dz\"\ndefaultTargets = [\"Dz\"]\n[[lean_lib]]\nname = \"Dz\"\nroots = [\"Dz.A\", \"Dz.B\"]\n",
        )
        .unwrap();
        fs::write(wt.join("Dz/A.lean"), a_src).unwrap();
        fs::write(wt.join("Dz/B.lean"), b_src).unwrap();
        let lake = |args: &[&str]| {
            Command::new("lake").args(args).env("LEAN_NUM_THREADS", "2").current_dir(&wt).output()
        };
        if !lake(&["--version"]).is_ok_and(|o| o.status.success()) {
            eprintln!("skipped: `lake` ({toolchain}) unavailable for the D04-05 fixture");
            let _ = fs::remove_dir_all(&wt);
            return None;
        }
        let out = lake(&["build"]).unwrap();
        assert!(out.status.success(), "lake build failed: {}", String::from_utf8_lossy(&out.stdout));
        for m in ["A", "B"] {
            let src_mtime = fs::metadata(wt.join(format!("Dz/{m}.lean"))).unwrap().modified().unwrap();
            fs::File::open(wt.join(format!(".lake/build/lib/lean/Dz/{m}.olean")))
                .unwrap()
                .set_modified(src_mtime - std::time::Duration::from_secs(3600))
                .unwrap();
        }
        Some(wt)
    }

    /// The modules attach classifies as stale against their sources, as `attach_worktree_internal`
    /// scans them.
    fn stale_by_source(wt: &Path) -> Vec<String> {
        let toolchain = crate::lake_build::detect_toolchain(wt);
        let tools = crate::module_builder::ToolchainExecutables::resolve(wt, &toolchain).unwrap();
        let lp = cow_pool_effective_lean_path(wt, None, &tools.lean).unwrap();
        let roots = resolve_worktree_src_roots(wt).unwrap();
        let tc_lib = toolchain_lib_dir(&tools.lean);
        let (all, srcs, _) = scan_worktree_modules_and_sources(wt, &lp, tc_lib.as_deref(), &roots).unwrap();
        assert!(all.contains_key("Dz.A") && all.contains_key("Dz.B"));
        attach_stale_source_modules(&srcs, &all)
    }

    /// D04-05 (1): sources newer than their `.olean`s by mtime but matching the Lake trace are
    /// current; only the bytes decide: an edited source, an `.olean` other than the traced one,
    /// or no trace at all make the module stale again (on the v4.36 and v4.37 trace formats).
    #[test]
    fn cow_attach_scope_trace_matching_source_is_current_despite_older_olean_mtime() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        for toolchain in ["v4.36.0", "v4.37.0"] {
            let Some(wt) = cache_restored_checkout(&format!("d0405_cls_{toolchain}"), toolchain, DZ_A_CLEAN, DZ_B_CLEAN) else {
                continue;
            };
            let (src, olean) = (wt.join("Dz/A.lean"), wt.join(".lake/build/lib/lean/Dz/A.olean"));
            assert!(fs::metadata(&src).unwrap().modified().unwrap() > fs::metadata(&olean).unwrap().modified().unwrap());
            assert_eq!(stale_by_source(&wt), Vec::<String>::new(), "{toolchain}: cache-restored checkout");
            fs::write(&src, format!("{DZ_A_CLEAN}theorem dzA2 : True := trivial\n")).unwrap();
            assert_eq!(stale_by_source(&wt), vec!["Dz.A"], "{toolchain}: edited source");
            fs::write(&src, DZ_A_CLEAN).unwrap();
            assert_eq!(stale_by_source(&wt), Vec::<String>::new(), "{toolchain}: same bytes, newer mtime");
            let orig = fs::read(&olean).unwrap();
            let mut other = orig.clone();
            other.push(0);
            fs::write(&olean, &other).unwrap();
            let past = fs::metadata(&src).unwrap().modified().unwrap() - std::time::Duration::from_secs(3600);
            fs::File::open(&olean).unwrap().set_modified(past).unwrap();
            assert_eq!(stale_by_source(&wt), vec!["Dz.A"], "{toolchain}: `.olean` not the traced output");
            fs::write(&olean, &orig).unwrap();
            fs::File::open(&olean).unwrap().set_modified(past).unwrap();
            fs::remove_file(olean.with_extension("trace")).unwrap();
            assert_eq!(stale_by_source(&wt), vec!["Dz.A"], "{toolchain}: no trace, older `.olean`");
            let _ = fs::remove_dir_all(&wt);
        }
    }

    /// D04-05: equal source and `.olean` mtimes (a coarse-clock tick, or `cp -p`/`tar` restores)
    /// never prove freshness on their own. With a stale trace (the source was edited after the
    /// build) the module is stale. With the trace matching the source it is current. With no
    /// trace it is stale.
    #[test]
    fn cow_attach_scope_equal_mtimes_with_stale_trace_are_stale() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let Some(wt) = cache_restored_checkout("d0405_eq", "v4.36.0", DZ_A_CLEAN, DZ_B_CLEAN) else { return };
        let (src, olean) = (wt.join("Dz/A.lean"), wt.join(".lake/build/lib/lean/Dz/A.olean"));
        let pin_olean_to_source = || {
            let t = fs::metadata(&src).unwrap().modified().unwrap();
            fs::File::open(&olean).unwrap().set_modified(t).unwrap();
            let mtime_ns = |p: &Path| {
                use std::os::unix::fs::MetadataExt;
                let m = fs::metadata(p).unwrap();
                (m.mtime(), m.mtime_nsec())
            };
            assert_eq!(mtime_ns(&src), mtime_ns(&olean), "equal mtimes to the nanosecond");
        };
        fs::write(&src, format!("{DZ_A_CLEAN}theorem dzA2 : True := trivial
")).unwrap();
        pin_olean_to_source();
        assert_eq!(stale_by_source(&wt), vec!["Dz.A"], "edited source, stale trace, equal mtimes");
        fs::write(&src, DZ_A_CLEAN).unwrap();
        pin_olean_to_source();
        assert_eq!(stale_by_source(&wt), Vec::<String>::new(), "traced source, equal mtimes");
        fs::remove_file(olean.with_extension("trace")).unwrap();
        assert_eq!(stale_by_source(&wt), vec!["Dz.A"], "no trace, equal mtimes");
        let _ = fs::remove_dir_all(&wt);
    }

    /// D04-05 (1): on a cache-restored checkout the root modules are in the CoW base and pass the
    /// base gate's policy audit (an audit row each); a root module with a disallowed axiom fails
    /// the attach (before the fix both were deferred as delta: 0 policy-audited, attach ok).
    #[cfg(target_os = "linux")]
    #[test]
    fn cow_attach_scope_cache_restored_root_modules_are_base_and_policy_audited() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let Some(wt) = cache_restored_checkout("d0405_base", "v4.36.0", DZ_A_CLEAN, DZ_B_CLEAN) else { return };
        let store_dir = tmp_wt("d0405_base_store");
        let store = TurboStore::open(Some(&store_dir)).unwrap();
        let env = std::collections::HashMap::new();
        let att = cow_pool_attach(&store, &wt, None, &env).unwrap();
        let listed = |k: &str| -> Vec<String> {
            att[k].as_array().unwrap().iter().map(|v| v.as_str().unwrap().to_string()).collect()
        };
        assert!(["Dz.A", "Dz.B"].iter().all(|m| listed("base_modules").iter().any(|b| b == m)), "{att}");
        assert!(listed("delta_modules").iter().all(|m| !m.starts_with("Dz.")), "{att}");
        let audit_rows: i64 = store
            .conn
            .query_row(
                "SELECT COUNT(*) FROM kernel_audited_oleans_auth WHERE module_name IN ('Dz.A', 'Dz.B')",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(audit_rows, 2, "both root modules are policy-audited by the base gate");
        let _ = cow_pool_evict(&base_label_of(&att));

        let Some(bad) = cache_restored_checkout("d0405_base_ax", "v4.36.0", DZ_A_AXIOM, DZ_B_CLEAN) else { return };
        let err = cow_pool_attach(&store, &bad, None, &env).expect_err("a disallowed axiom in a root module");
        assert!(format!("{err:#}").contains("policy axiom audit"), "{err:#}");
        for d in [wt, bad, store_dir] {
            let _ = fs::remove_dir_all(d);
        }
    }

    fn base_label_of(att: &serde_json::Value) -> String {
        att["base_label"].as_str().unwrap().to_string()
    }

    /// D04-05 (2), (3): an actually edited root module (and its importer) is delta; a check that
    /// imports it compiles and audits the overlay before use; once the edit adds a disallowed
    /// axiom, the overlay's policy audit rejects the check before any worker imports it.
    #[cfg(target_os = "linux")]
    #[test]
    fn cow_attach_scope_edited_root_module_is_delta_and_audited_before_import() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let Some(wt) = cache_restored_checkout("d0405_delta", "v4.36.0", DZ_A_CLEAN, DZ_B_CLEAN) else { return };
        let src = wt.join("Dz/A.lean");
        fs::write(&src, format!("{DZ_A_CLEAN}theorem dzA2 : True := trivial\n")).unwrap();
        let target = wt.join("Use.lean");
        fs::write(&target, "import Dz.B\ntheorem dzUse : dzVal = 1 := dzB\n").unwrap();
        let store_dir = tmp_wt("d0405_delta_store");
        let store = TurboStore::open(Some(&store_dir)).unwrap();
        let env = std::collections::HashMap::new();
        let att = cow_pool_attach(&store, &wt, None, &env).unwrap();
        let delta: Vec<&str> = att["delta_modules"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
        assert!(delta.contains(&"Dz.A") && delta.contains(&"Dz.B"), "{att}");
        let check = || cow_pool_check(&store, &wt, &target, Some("dzUse"), &env, Some(180_000)).unwrap();
        let ok = check();
        assert_eq!((ok["ok"].as_bool(), ok["verified"].as_bool()), (Some(true), Some(true)), "{ok}");
        assert_eq!(ok["used_cow_fork"], false, "{ok}");

        fs::write(&src, DZ_A_AXIOM).unwrap();
        for _ in 0..2 {
            let rejected = check();
            let errors = rejected["errors"].to_string();
            assert_eq!(rejected["verified"], false, "{rejected}");
            assert_eq!(rejected["used_cow_fork"], false, "{rejected}");
            assert!(errors.contains("policy axiom audit") && errors.contains("dzAx"), "the overlay audit rejects it: {rejected}");
            assert!(!errors.contains("dzUse"), "no worker reached the target: {rejected}");
        }
        let _ = cow_pool_evict(&base_label_of(&att));
        for d in [wt, store_dir] {
            let _ = fs::remove_dir_all(d);
        }
    }

    /// D04-05 (a): an uncompiled delta import (an `.olean` whose source is gone, delta because
    /// it imports an edited module; outside a Lake project, which refuses such an `.olean`
    /// outright) is audited on one bound snapshot, which the worker then imports instead of the
    /// live search path: a clean one verifies, one declaring a disallowed axiom is rejected by
    /// that audit before any worker reaches the target.
    #[cfg(target_os = "linux")]
    #[test]
    fn cow_attach_scope_olean_only_delta_import_is_audited_on_the_imported_snapshot() {
        let _env = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        for (tag, b_src, clean) in [("d0405_olo", DZ_B_CLEAN, true), ("d0405_olo_ax", DZ_B_AXIOM, false)] {
            let wt = tmp_wt(tag);
            let lib = wt.join(".lake/build/lib/lean");
            fs::create_dir_all(lib.join("Dz")).unwrap();
            fs::write(wt.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
            let toolchain = crate::lake_build::detect_toolchain(&wt);
            let Ok(tools) = crate::module_builder::ToolchainExecutables::resolve(&wt, &toolchain) else {
                eprintln!("skipped: Lean v4.36.0 unavailable for the D04-05 (a) fixture");
                return;
            };
            fs::create_dir_all(wt.join("Dz")).unwrap();
            for (m, src) in [("A", DZ_A_CLEAN), ("B", b_src)] {
                let lean_src = wt.join(format!("Dz/{m}.lean"));
                fs::write(&lean_src, src).unwrap();
                let out = Command::new(&tools.lean)
                    .current_dir(&wt)
                    .env("LEAN_PATH", &lib)
                    .arg("-o")
                    .arg(lib.join(format!("Dz/{m}.olean")))
                    .arg(&lean_src)
                    .output()
                    .unwrap();
                assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
            }
            fs::remove_file(wt.join("Dz/B.lean")).unwrap();
            std::thread::sleep(std::time::Duration::from_millis(20));
            fs::write(wt.join("Dz/A.lean"), format!("{DZ_A_CLEAN}theorem dzA2 : True := trivial\n")).unwrap();
            let target = wt.join("Use.lean");
            fs::write(&target, "import Dz.B\ntheorem dzUse : dzVal = 1 := dzB\n").unwrap();
            let store_dir = tmp_wt(&format!("{tag}_store"));
            let store = TurboStore::open(Some(&store_dir)).unwrap();
            let env = std::collections::HashMap::new();
            let att = cow_pool_attach(&store, &wt, None, &env).unwrap();
            assert!(att["delta_modules"].as_array().unwrap().iter().any(|m| m == "Dz.B"), "{att}");
            let res = cow_pool_check(&store, &wt, &target, Some("dzUse"), &env, Some(180_000));
            if clean {
                let res = res.unwrap();
                assert_eq!((res["ok"].as_bool(), res["verified"].as_bool()), (Some(true), Some(true)), "{res}");
                assert_eq!(res["used_cow_fork"], false, "{res}");
            } else {
                let err = format!("{:#}", res.expect_err("the fallback audit must reject `dzBx`"));
                assert!(err.contains("policy axiom audit") && err.contains("dzBx"), "{err}");
                assert!(!err.contains("dzUse"), "no worker reached the target: {err}");
            }
            let _ = cow_pool_evict(&base_label_of(&att));
            for d in [wt, store_dir] {
                let _ = fs::remove_dir_all(d);
            }
        }
    }

    #[test]
    fn source_gate_checks_every_attach_and_every_ambiguous_source() {
        let wt = tmp_wt("srcgate");
        fs::create_dir_all(wt.join("src")).unwrap();
        fs::write(wt.join("src/Foo.lean"), "theorem foo : True := trivial\n").unwrap();
        let roots = vec![wt.join("src"), wt.clone()];
        let mods = vec![("Foo".to_string(), PathBuf::from("/unused.olean"))];
        let pol = eff_policy(&[], "tc", &[]);
        gate_cow_pool_worktree_sources(&mods, &roots, &pol).unwrap();
        // Same module name, second (ambiguous) source with `sorry`: must fail although the
        // first source's verdict is memoized.
        fs::write(wt.join("Foo.lean"), "theorem foo : True := sorry\n").unwrap();
        assert!(gate_cow_pool_worktree_sources(&mods, &roots, &pol).is_err());
        fs::remove_file(wt.join("Foo.lean")).unwrap();
        // Editing the memoized source is re-checked (verdicts key on the bytes).
        fs::write(wt.join("src/Foo.lean"), "theorem foo : True := sorry\n").unwrap();
        assert!(gate_cow_pool_worktree_sources(&mods, &roots, &pol).is_err());
        let _ = fs::remove_dir_all(&wt);
    }

    #[test]
    fn refused_lib_src_dir_resolves_inside_the_worktree_or_fails_closed() {
        let wt = tmp_wt("srcdir");
        fs::create_dir_all(wt.join("src/Lib")).unwrap();
        fs::write(wt.join("src/Lib/A.lean"), "def a := 1\n").unwrap();
        fs::write(wt.join("Challenge.lean"), "def c := 1\n").unwrap();
        let lakefile = |lib_src: &str| {
            format!(
                "name = \"rh\"\nsrcDir = \"src\"\ndefaultTargets = [\"Lib\"]\n\n[[lean_lib]]\nname = \"Lib\"\n\n[[lean_lib]]\nname = \"Challenge\"\nsrcDir = \"{lib_src}\"\n"
            )
        };
        fs::write(wt.join("lakefile.toml"), lakefile("..")).unwrap();
        let roots = resolve_worktree_src_roots(&wt).expect("`..` inside the package resolves");
        assert_eq!(roots, vec![wt.join("src"), wt.clone()]);
        assert_eq!(module_name_to_lean_path("Challenge", &roots), Some(wt.join("Challenge.lean")));
        assert_eq!(module_name_to_lean_path("Lib.A", &roots), Some(wt.join("src/Lib/A.lean")));
        // Escaping the worktree fails closed instead of guessing a root.
        fs::write(wt.join("lakefile.toml"), lakefile("../..")).unwrap();
        assert!(resolve_worktree_src_roots(&wt).is_err());
        #[cfg(unix)]
        {
            let outside = tmp_wt("srcdir_outside");
            std::os::unix::fs::symlink(&outside, wt.join("src/ext")).unwrap();
            fs::write(wt.join("lakefile.toml"), lakefile("ext")).unwrap();
            assert!(resolve_worktree_src_roots(&wt).is_err(), "symlinked srcDir escape");
            let _ = fs::remove_dir_all(&outside);
        }
        let _ = fs::remove_dir_all(&wt);
    }

    #[test]
    fn exe_only_cone_is_deferred_but_shared_library_deps_stay() {
        // `runLinter` (exe root) imports `Lint.Driver` (exe-only) and `Lib.Core` (library).
        let g = graph(&[
            ("Lib", &["Lib.Core"]),
            ("Lib.Core", &["Init"]),
            ("runLinter", &["Lint.Driver", "Lib.Core"]),
            ("Lint.Driver", &["Lib.Core"]),
            ("scripts.Cache", &["Lib"]),
        ]);
        // `scripts.Cache` imports the library root `Lib`, which must survive as a library module.
        let mut removed = exe_only_modules(&g, &scope(&["runLinter", "scripts.Cache"], &["Lib"]));
        removed.sort();
        assert_eq!(removed, vec!["Lint.Driver", "runLinter", "scripts.Cache"]);
        // No retained module depends on a deferred one.
        for (m, info) in &g {
            if !removed.contains(m) {
                assert!(info.deps.iter().all(|d| !removed.contains(d)), "{m}");
            }
        }
    }

    #[test]
    fn exe_root_imported_by_a_library_module_is_importable_and_kept() {
        let g = graph(&[
            ("Lib", &["Tool.Main"]),
            ("Tool.Main", &["Tool.Util"]),
            ("Tool.Util", &[]),
        ]);
        let removed = exe_only_modules(&g, &scope(&["Tool.Main"], &[]));
        assert!(removed.is_empty(), "{removed:?}");
    }

    #[test]
    fn no_exe_roots_is_a_no_op() {
        let g = graph(&[("A", &["B"]), ("B", &[]), ("Leaf", &[])]);
        assert!(exe_only_modules(&g, &scope(&[], &[])).is_empty());
        // An exe root absent from the scan changes nothing either.
        assert!(exe_only_modules(&g, &scope(&["Missing"], &[])).is_empty());
    }

    #[test]
    fn exe_roots_named_as_library_roots_are_importable() {
        let mut cfg = build_synthetic_project_config(
            Path::new("/nonexistent-wt"),
            "leanprover/lean4:v4.0.0",
            Path::new("/nonexistent/bin/lean"),
            &[],
        );
        let lib = |name: &str, roots: &[&str]| crate::module_builder::LeanLibConfig {
            src_dir_refused: false,
            name: name.to_string(),
            src_dir: None,
            roots: roots.iter().map(|r| r.to_string()).collect(),
            globs: Vec::new(),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            precompile_modules: None,
            platform_independent: None,
            default_facets: Vec::new(),
            is_default_target: false,
            needs: Vec::new(),
            custom_target_needs: Vec::new(),
            unsupported: None,
            native_unsupported: None,
            lib_name: None,
            link_unsupported: None,
            refused_src_dir: None,
        };
        let exe = |root: &str| crate::module_builder::LeanExeConfig {
            src_dir_refused: false,
            name: root.to_string(),
            exe_name: None,
            src_dir: None,
            root: root.to_string(),
            support_interpreter: false,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: Default::default(),
            platform_independent: None,
            is_default_target: false,
            needs: Vec::new(),
            custom_target_needs: Vec::new(),
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        };
        cfg.root_pkg.libs = vec![lib("Shared", &["Shared.Main"])];
        cfg.root_pkg.exes = vec![exe("Shared.Main"), exe("scripts.Cache")];
        let mut dep = cfg.root_pkg.clone();
        dep.libs = vec![lib("Mathlib", &["Mathlib"])];
        dep.exes = vec![exe("runLinter")];
        cfg.dep_pkgs = vec![dep];
        cfg.dep_pkgs[0].libs[0].globs =
            vec![crate::module_builder::GlobSpec::Submodules("Tactic".into())];
        let sc = ExeScope::of(&cfg);
        assert_eq!(sc.exe_roots, set(&["runLinter", "scripts.Cache"]));
        assert!(sc.is_lib_module("Shared.Main") && sc.is_lib_module("Mathlib"));
        assert!(!sc.is_lib_module("Mathlib.Data") && !sc.is_lib_module("runLinter"));
        assert!(sc.is_lib_module("Tactic.Ring") && !sc.is_lib_module("Tactic"));
        assert!(!sc.is_lib_module("TacticX.Ring"));
    }
}

#[cfg(test)]
mod fanout_plan_tests {
    use super::*;

    #[test]
    fn fanout_width_is_the_plan_clamped_by_the_one_budget() {
        // The budget object that sizes the per-worker share also clamps the width, so a
        // 6-block plan under a 2-worker budget runs 2 wide (review F3's over-commit
        // example: 6 workers each capped from a 2-worker share).
        assert_eq!(fanout_width(6, 2), 2);
        assert_eq!(fanout_width(2, 6), 2);
        assert_eq!(fanout_width(4, 4), 4);
        // Degenerate inputs stay at least one wide; the caller falls through to the
        // serial arm below a width of two.
        assert_eq!(fanout_width(0, 2), 1);
        assert_eq!(fanout_width(2, 0), 1);
        // The real resolution: an explicit memory budget clamps requested jobs by the
        // per-worker estimate before the width ever sees them.
        let budget = replay_worker_budget_from(Some(6), Some(8192), 64, 4096, false);
        assert_eq!(budget.parallelism, 2);
        assert_eq!(fanout_width(6, budget.parallelism), 2);
    }

    #[test]
    fn fanout_slice_len_splits_evenly_and_honors_the_batch_cap() {
        assert_eq!(fanout_slice_len(6, 2, 32), 3);
        assert_eq!(fanout_slice_len(6, 2, 1), 1);
        assert_eq!(fanout_slice_len(5, 4, 32), 2);
        assert_eq!(fanout_slice_len(2, 2, 32), 1);
        // Zero-guards: a degenerate width or cap never panics and never returns zero.
        assert_eq!(fanout_slice_len(4, 0, 0), 1);
    }

    #[test]
    fn fanout_unchecked_error_names_the_shortfall_and_the_spawn_failure() {
        assert_eq!(fanout_unchecked_error(6, 6, None), None);
        let msg = fanout_unchecked_error(2, 6, None).unwrap();
        assert!(msg.contains("4 of 6 slices unchecked"), "{msg}");
        let spawn_err = anyhow::anyhow!("spawn blew up");
        let msg = fanout_unchecked_error(0, 3, Some(&spawn_err)).unwrap();
        assert!(msg.contains("3 of 3 slices unchecked"), "{msg}");
        assert!(msg.contains("spawn blew up"), "{msg}");
    }
}
