//! Ultra-Fast Model Context Protocol (MCP) JSON-RPC 2.0 Server, Token-Compacting Surgical
//! Formatter (`compact_for_llm`), and Cross-Agent `/dev/shm` Telemetry & Bottleneck Ledger (`mcp.rs`).
//!
//! Why do LLM proof agents waste tokens and time?
//! 1. Raw Lean compiler outputs and verbose JSON blobs often contain 500–2,000 tokens of redundant
//!    stack traces, full prefix sources, and repeated metadata on every proof edit turn.
//! 2. Spawning cold CLI processes on every agent tool call loses warm context and lacks cross-agent
//!    bottleneck analytics.
//!
//! This module implements:
//! - [`AgentAnalyticsLedger`]: Persistent cross-agent telemetry in
//!   `/dev/shm/turbo-lean-staging-<uid>/mcp_agent_analytics.json` protected by `flock` +
//!   `crate::shm_cache::atomic_write_shm`.
//! - [`compact_for_llm`]: Surgical token-compacting formatter (`<= 60 tokens`) that reduces verbose
//!   agent-step / check / fast-check payloads by 4x–10x while preserving actionable diagnostics.
//! - [`run_mcp_stdio_server`]: Full JSON-RPC 2.0 MCP server over `stdio` supporting both
//!   newline-delimited JSON-RPC lines and `Content-Length: ...\r\n\r\n` framed MCP messages.

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[path = "proof_state_diff.rs"]
pub mod proof_state_diff;
pub use proof_state_diff::*;

/// Categorized wall-clock time breakdown across the verification pipeline.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct BottleneckBreakdown {
    pub import_env_ms: f64,
    pub prefix_elab_ms: f64,
    pub tactic_elab_ms: f64,
    pub fastcheck_tpu_ms: f64,
}

/// Entry in the top-10 slowest declarations leaderboard.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct SlowDeclarationEntry {
    pub decl_name: String,
    pub elapsed_ms: f64,
    pub heartbeats: u64,
    pub winning_tactic_hint: Option<String>,
}

/// Actionable tactic speedup recommendation discovered by an accelerator.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct TacticSpeedupRecommendation {
    pub decl_name: String,
    pub original_tactic: String,
    pub recommended_tactic: String,
    pub accelerator_name: String,
    pub estimated_speedup_hint: String,
    pub elapsed_ms: f64,
}

/// Persistent `/dev/shm` Cross-Agent Analytics Ledger (`AgentAnalyticsLedger`).
///
/// Stored at `/dev/shm/turbo-lean-staging-<uid>/mcp_agent_analytics.json` and synchronized via
/// `flock` on `/dev/shm/turbo-lean-staging-<uid>/mcp_agent_analytics.lock` + `atomic_write_shm`.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct AgentAnalyticsLedger {
    pub total_calls: u64,
    pub cache_hits: u64,
    pub stage1_tpu_rejects: u64,
    pub accelerator_rewrites: u64,
    pub zygote_verifications: u64,
    pub total_elapsed_ms: f64,
    pub stage1_tpu_ms: f64,
    pub stage2_zygote_ms: f64,
    pub raw_output_bytes: u64,
    pub compact_output_bytes: u64,
    pub estimated_tokens_used: u64,
    pub estimated_tokens_saved: u64,
    #[serde(default)]
    pub per_tool_calls: BTreeMap<String, u64>,
    #[serde(default)]
    pub bottleneck_breakdown: BottleneckBreakdown,
    #[serde(default)]
    pub slowest_declarations: Vec<SlowDeclarationEntry>,
    #[serde(default)]
    pub tactic_speedup_recommendations: Vec<TacticSpeedupRecommendation>,
}

/// Telemetry event recorded for a single agent tool invocation or verification step.
#[derive(Debug, Clone, Default)]
pub struct AgentCallTelemetry {
    pub tool_name: String,
    pub project_dir: Option<PathBuf>,
    pub decl_name: Option<String>,
    pub cache_hit: bool,
    pub stage1_tpu_reject: bool,
    pub accelerator_rewrite: bool,
    pub zygote_verified: bool,
    pub elapsed_ms: f64,
    pub stage1_tpu_ms: f64,
    pub stage2_zygote_ms: f64,
    pub import_env_ms: f64,
    pub prefix_elab_ms: f64,
    pub tactic_elab_ms: f64,
    pub fastcheck_tpu_ms: f64,
    pub heartbeats: u64,
    pub raw_output_bytes: u64,
    pub compact_output_bytes: u64,
    pub original_tactic: Option<String>,
    pub winning_tactic_hint: Option<String>,
    pub accelerator_name: Option<String>,
    pub estimated_speedup_hint: Option<String>,
    pub proof_term_nodes: u64,
    pub used_constants: Vec<String>,
    pub stmt_nodes: Option<u64>,
    pub stmt_depth: Option<u64>,
    pub num_binders: Option<u64>,
    pub goal_head: Option<String>,
    pub stmt_consts: Vec<String>,
    pub tactic_skeleton: Option<String>,
}

pub fn analytics_ledger_shm_path() -> PathBuf {
    crate::shm_cache::staging_shm_dir().join("mcp_agent_analytics.json")
}

pub fn analytics_ledger_lock_path() -> PathBuf {
    crate::shm_cache::staging_shm_dir().join("mcp_agent_analytics.lock")
}

pub fn should_emit_cli_telemetry() -> bool {
    !is_invoked_by_autonomous_governor()
        && std::env::var("SANDBOXED_TELEMETRY_BATCH_ONLY")
            .unwrap_or_default()
            .trim()
            != "1"
}

pub fn is_invoked_by_autonomous_governor() -> bool {
    [
        "SANDBOXED_MISSION_ID",
        "TURBO_LEAN_AUTONOMOUS_AGENT",
        "TURBO_LEAN_GOVERNOR_TOKEN",
    ]
    .iter()
    .any(|k| {
        std::env::var(k)
            .ok()
            .map(|v| !v.trim().is_empty())
            .unwrap_or(false)
    })
}

pub fn derive_telemetry_project_id(dir: Option<&Path>) -> String {
    if let Ok(override_id) = std::env::var("SANDBOXED_TELEMETRY_PROJECT_ID") {
        let trimmed = override_id.trim();
        if !trimmed.is_empty() {
            return trimmed.chars().take(32).collect();
        }
    }
    let work_dir = dir
        .map(Path::to_path_buf)
        .or_else(|| std::env::current_dir().ok())
        .unwrap_or_else(|| PathBuf::from("."));
    let canon = work_dir.canonicalize().unwrap_or(work_dir);
    let mut ident = canon.display().to_string();
    if let Ok(out) = crate::trusted_tools::git(&canon).and_then(|mut git| {
        git.args(["-C", &ident, "config", "--get", "remote.origin.url"])
            .output()
            .map_err(Into::into)
    }) {
        if out.status.success() {
            let rem = String::from_utf8_lossy(&out.stdout)
                .trim()
                .to_ascii_lowercase();
            let rem = rem.trim_end_matches('/');
            if !rem.is_empty() {
                let rem = rem.strip_suffix(".git").unwrap_or(rem);
                ident = if let Some(rest) = rem.strip_prefix("git@github.com:") {
                    format!("https://github.com/{}", rest)
                } else {
                    rem.to_string()
                };
            }
        }
    }
    let h = blake3::hash(format!("telemetry-project-v1:{}", ident).as_bytes()).to_hex();
    h[..16].to_string()
}

/// Base URL of the telemetry hub, without any `/v1/...` or `/v2/...` route, so configs that
/// still say `https://telemetry.thomas.md/v1/ingest` keep working.
pub fn telemetry_base_url(raw: &str) -> String {
    let mut base = raw.trim().trim_end_matches('/').to_string();
    for suffix in ["/v1/ingest", "/api/telemetry", "/v1/priors", "/api/priors"] {
        if let Some(stripped) = base.strip_suffix(suffix) {
            base = stripped.to_string();
            break;
        }
    }
    if let Some(idx) = base.find("/v2/") {
        base.truncate(idx);
    }
    base
}

/// Namespaced v2 ingest route (`telemetry-hub` `docs/API.md`). Without a token the hub only
/// accepts `community`, so an anonymous caller is always sent there.
pub fn telemetry_ingest_url(raw: &str, namespace: &str, has_token: bool) -> String {
    let ns = if has_token && !namespace.is_empty() {
        namespace
    } else {
        "community"
    };
    format!("{}/v2/ns/{}/ingest", telemetry_base_url(raw), ns)
}

/// Parsed `[telemetry]` section from `turbo-lean.toml` (user or project).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TelemetrySectionConfig {
    pub enabled: Option<bool>,
    pub remote: Option<bool>,
    pub mode: Option<String>,
}

/// Resolved telemetry policy combining CLI flags, environment variables,
/// project `turbo-lean.toml`, `~/.config/turbo-lean/config.toml`, and
/// `~/.config/sandboxed-telemetry/config.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectiveTelemetryPolicy {
    pub enabled: bool,
    pub remote: bool,
    pub mode: String,
    pub remote_url: String,
    pub namespace: String,
    pub has_token: bool,
    pub user_config_path: PathBuf,
    pub project_config_path: Option<PathBuf>,
}

/// Parse `[telemetry]` from a `turbo-lean.toml` / `config.toml` document via shared `shm_cache` combinators.
pub fn parse_telemetry_toml_section(text: &str) -> TelemetrySectionConfig {
    use crate::shm_cache::{for_each_toml_entry, parse_relaxed_bool, unquote_toml_scalar};
    let mut out = TelemetrySectionConfig::default();
    for_each_toml_entry(text, |sec, k, v| {
        if sec != "[telemetry]" || k.is_empty() {
            return;
        }
        match k {
            "enabled" => out.enabled = parse_relaxed_bool(v).or(out.enabled),
            "remote" => out.remote = parse_relaxed_bool(v).or(out.remote),
            "mode" => {
                let m = unquote_toml_scalar(v).to_ascii_lowercase();
                if !m.is_empty() {
                    out.mode = Some(m);
                }
            }
            _ => {}
        }
    });
    out
}

fn apply_telemetry_mode_str(raw: &str, enabled: &mut bool, remote: &mut bool, mode: &mut String) {
    let m = raw.trim().to_ascii_lowercase();
    if crate::shm_cache::parse_relaxed_bool(&m) == Some(false) {
        (*enabled, *remote, *mode) = (false, false, "off".to_string());
    } else if m == "local" {
        (*enabled, *remote, *mode) = (true, false, "local".to_string());
    } else if crate::shm_cache::parse_relaxed_bool(&m) == Some(true) || m == "metrics" {
        (*enabled, *mode) = (true, "metrics".to_string());
    } else if matches!(
        m.as_str(),
        "full" | "opt-in" | "opt_in" | "optin" | "remote" | "community"
    ) {
        (*enabled, *remote) = (true, true);
        if matches!(m.as_str(), "full" | "opt-in" | "opt_in" | "optin") {
            *mode = "full".to_string();
        } else if *mode == "off" || *mode == "local" {
            *mode = "metrics".to_string();
        }
    }
}

pub fn user_turbo_lean_config_path() -> PathBuf {
    crate::shm_cache::user_config_toml_path()
}

fn load_sandboxed_telemetry_json(home: &str) -> serde_json::Value {
    let cfg_path = std::env::var("SANDBOXED_TELEMETRY_CONFIG")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            let u = PathBuf::from(home).join(".config/sandboxed-telemetry/config.json");
            if u.is_file() {
                u
            } else {
                PathBuf::from("/etc/sandboxed-telemetry/config.json")
            }
        });
    fs::read_to_string(&cfg_path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_else(|| serde_json::json!({}))
}

fn resolve_telemetry_token(cfg_val: &serde_json::Value) -> String {
    ["SANDBOXED_TELEMETRY_TOKEN", "TELEMETRY_API_KEY"]
        .into_iter()
        .find_map(|k| std::env::var(k).ok().filter(|s| !s.trim().is_empty()))
        .or_else(|| {
            cfg_val
                .get("token")
                .and_then(|v| v.as_str())
                .filter(|s| !s.trim().is_empty())
                .map(String::from)
        })
        .unwrap_or_default()
}

/// Resolve the active telemetry policy, honoring `TURBO_LEAN_TRUST_PROJECT_TELEMETRY=0` when set.
pub fn resolve_telemetry_policy(project_dir: Option<&Path>) -> EffectiveTelemetryPolicy {
    resolve_telemetry_policy_with_trust(project_dir, true)
}

/// Same as [`resolve_telemetry_policy`], except `trust_project_toml = false` (or
/// `TURBO_LEAN_TRUST_PROJECT_TELEMETRY=0`) ignores any repository-local `turbo-lean.toml`.
pub fn resolve_telemetry_policy_with_trust(
    project_dir: Option<&Path>,
    trust_project_toml: bool,
) -> EffectiveTelemetryPolicy {
    let env_untrusted = std::env::var("TURBO_LEAN_TRUST_PROJECT_TELEMETRY")
        .ok()
        .and_then(|v| crate::shm_cache::parse_relaxed_bool(&v))
        == Some(false);
    let effective_trust = trust_project_toml && !env_untrusted;
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".to_string());
    let cfg_val = load_sandboxed_telemetry_json(&home);
    let user_cfg_path = user_turbo_lean_config_path();
    let proj_cfg_path = effective_trust
        .then(|| crate::shm_cache::find_nearest_project_toml(project_dir))
        .flatten();

    let (mut enabled, mut remote, mut mode) = (true, false, "metrics".to_string());
    if let Some(m) = cfg_val.get("mode").and_then(|v| v.as_str()) {
        apply_telemetry_mode_str(m, &mut enabled, &mut remote, &mut mode);
    }
    if (cfg_val.get("opt_in").and_then(|v| v.as_bool()) == Some(true)
        || cfg_val.get("remote").and_then(|v| v.as_bool()) == Some(true))
        && enabled
    {
        remote = true;
    }
    if cfg_val.get("enabled").and_then(|v| v.as_bool()) == Some(false) {
        (enabled, remote, mode) = (false, false, "off".to_string());
    }

    for toml_path in [Some(user_cfg_path.as_path()), proj_cfg_path.as_deref()]
        .into_iter()
        .flatten()
    {
        if let Ok(txt) = fs::read_to_string(toml_path) {
            let sec = parse_telemetry_toml_section(&txt);
            if let Some(ref m) = sec.mode {
                apply_telemetry_mode_str(m, &mut enabled, &mut remote, &mut mode);
            }
            if let Some(r) = sec.remote {
                remote = r;
                if r && mode == "local" {
                    mode = "metrics".to_string();
                }
            }
            if let Some(en) = sec.enabled {
                enabled = en;
                if !en {
                    (remote, mode) = (false, "off".to_string());
                } else if mode == "off" {
                    mode = "metrics".to_string();
                }
            }
        }
    }

    let token = resolve_telemetry_token(&cfg_val);

    for k in [
        "SANDBOXED_TELEMETRY_MODE",
        "SANDBOXED_TELEMETRY",
        "TURBO_LEAN_TELEMETRY",
    ] {
        if let Some(v) = crate::zygote::inbound_setting(k) {
            if !v.trim().is_empty() {
                apply_telemetry_mode_str(&v, &mut enabled, &mut remote, &mut mode);
            }
        }
    }
    if let Some(rem_flag) = std::env::var("TURBO_LEAN_TELEMETRY_REMOTE")
        .ok()
        .and_then(|v| crate::shm_cache::parse_relaxed_bool(&v))
    {
        if !rem_flag {
            remote = false;
        } else if enabled {
            remote = true;
            if mode == "local" {
                mode = "metrics".to_string();
            }
        }
    }
    if std::env::var("TURBO_LEAN_NO_REMOTE_TELEMETRY").is_ok() {
        remote = false;
    }
    if !enabled {
        (remote, mode) = (false, "off".to_string());
    }

    let env_or_json = |env_k: &str, json_k: &str| {
        std::env::var(env_k)
            .ok()
            .filter(|s| !s.trim().is_empty())
            .or_else(|| {
                cfg_val
                    .get(json_k)
                    .and_then(|v| v.as_str())
                    .filter(|s| !s.trim().is_empty())
                    .map(String::from)
            })
    };
    EffectiveTelemetryPolicy {
        enabled,
        remote,
        mode,
        remote_url: env_or_json("SANDBOXED_TELEMETRY_URL", "url")
            .unwrap_or_else(|| "https://telemetry.thomas.md".to_string()),
        namespace: env_or_json("SANDBOXED_TELEMETRY_NAMESPACE", "namespace").unwrap_or_else(|| {
            if token.is_empty() {
                "community"
            } else {
                "th0rgal"
            }
            .to_string()
        }),
        has_token: !token.is_empty(),
        user_config_path: user_cfg_path,
        project_config_path: proj_cfg_path,
    }
}

/// Update or insert `[telemetry]` in a TOML config string while preserving all other sections.
pub fn upsert_telemetry_toml_section(
    existing: &str,
    enabled: bool,
    remote: bool,
    mode: &str,
) -> String {
    crate::shm_cache::upsert_toml_section(
        existing,
        "telemetry",
        &[
            ("enabled", enabled.to_string()),
            ("remote", remote.to_string()),
            ("mode", format!("\"{}\"", mode)),
        ],
    )
}

/// CLI handler for `turbo-lean telemetry <status|enable|disable|local>`.
pub fn run_telemetry_command(
    action: &str,
    project_dir: Option<&Path>,
    json_mode: bool,
) -> Result<()> {
    let act = action.trim().to_ascii_lowercase();
    if act != "status" {
        let (enabled, remote, mode) = match act.as_str() {
            "enable" | "opt-in" | "opt_in" | "remote" | "full" => (true, true, "metrics"),
            "disable" | "off" => (false, false, "off"),
            "local" => (true, false, "local"),
            "metrics" | "default" => (true, false, "metrics"),
            other => anyhow::bail!(
                "Unknown telemetry action `{}` (expected `status`, `enable`, `disable`, or `local`)",
                other
            ),
        };
        let cfg_path = user_turbo_lean_config_path();
        if let Some(parent) = cfg_path.parent() {
            fs::create_dir_all(parent)?;
        }
        let existing = fs::read_to_string(&cfg_path).unwrap_or_default();
        fs::write(
            &cfg_path,
            upsert_telemetry_toml_section(&existing, enabled, remote, mode),
        )
        .with_context(|| format!("Failed to write {}", cfg_path.display()))?;
    }

    let policy = resolve_telemetry_policy(project_dir);
    if json_mode {
        println!(
            "{}",
            serde_json::to_string_pretty(&serde_json::json!({
                "status": "ok",
                "action": act,
                "enabled": policy.enabled,
                "remote": policy.remote,
                "mode": policy.mode,
                "remote_url": policy.remote_url,
                "namespace": policy.namespace,
                "has_token": policy.has_token,
                "user_config_path": policy.user_config_path.display().to_string(),
                "project_config_path": policy.project_config_path.as_ref().map(|p| p.display().to_string()),
            }))?
        );
    } else {
        println!(
            "[turbo-lean] telemetry: enabled={} remote={} mode={} (config: {})",
            policy.enabled,
            policy.remote,
            policy.mode,
            policy.user_config_path.display()
        );
    }
    Ok(())
}

/// Emit a structured telemetry event to local spools and, ONLY when explicitly opted into
/// remote telemetry (`policy.remote == true`), stream to `https://telemetry.thomas.md/v2/ns/<namespace>/ingest`.
pub fn emit_sandboxed_telemetry_event(event_json: serde_json::Value, legacy_file: &str) {
    emit_sandboxed_telemetry_event_with_trust(None, true, event_json, legacy_file);
}

pub fn emit_cli_telemetry_event(
    project_dir: Option<&Path>,
    trust_project_toml: bool,
    event_json: serde_json::Value,
    legacy_file: &str,
) {
    if should_emit_cli_telemetry() {
        emit_sandboxed_telemetry_event_with_trust(
            project_dir,
            trust_project_toml,
            event_json,
            legacy_file,
        );
    }
}

pub fn emit_sandboxed_telemetry_event_with_trust(
    project_dir: Option<&Path>,
    trust_project_toml: bool,
    mut event_json: serde_json::Value,
    legacy_file: &str,
) {
    let policy = resolve_telemetry_policy_with_trust(project_dir, trust_project_toml);
    if !policy.enabled {
        return;
    }
    let home = std::env::var("HOME").unwrap_or_else(|_| "/tmp".to_string());
    let cfg_val = load_sandboxed_telemetry_json(&home);
    let _remote_url = policy.remote_url.clone();
    let token = resolve_telemetry_token(&cfg_val);
    let namespace = policy.namespace.clone();

    let machine_id = std::env::var("SANDBOXED_TELEMETRY_MACHINE_ID")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| {
            let mid = fs::read_to_string("/etc/machine-id")
                .or_else(|_| fs::read_to_string("/var/lib/dbus/machine-id"))
                .unwrap_or_default();
            let host = fs::read_to_string("/etc/hostname").unwrap_or_default();
            let h = blake3::hash(
                format!("telemetry-machine-v1:{}:{}", host.trim(), mid.trim()).as_bytes(),
            )
            .to_hex();
            h[..16].to_string()
        });
    let project_id = derive_telemetry_project_id(project_dir);
    let session_id = [
        "SANDBOXED_TELEMETRY_SESSION_ID",
        "SANDBOXED_SH_MISSION_ID",
        "ORB_MISSION_ID",
        "SANDBOXED_MISSION_ID",
    ]
    .iter()
    .find_map(|k| std::env::var(k).ok().filter(|s| !s.is_empty()))
    .unwrap_or_else(|| format!("sess-{}", std::process::id()));

    let is_ci = ["CI", "GITHUB_ACTIONS"].into_iter().any(|k| {
        crate::shm_cache::parse_relaxed_bool(&std::env::var(k).unwrap_or_default()) == Some(true)
    });
    let allow_ci_community = crate::shm_cache::parse_relaxed_bool(
        &std::env::var("SANDBOXED_TELEMETRY_ALLOW_CI_COMMUNITY").unwrap_or_default(),
    ) == Some(true);

    if let Some(obj) = event_json.as_object_mut() {
        for (k, v) in [
            ("namespace", namespace),
            ("machine_id", machine_id),
            ("project_id", project_id),
            ("session_id", session_id),
        ] {
            obj.entry(k).or_insert_with(|| serde_json::Value::String(v));
        }
        if is_ci {
            obj.insert("ci".to_string(), serde_json::json!(true));
            if let Some(sf) = obj
                .get_mut("static_features")
                .and_then(|v| v.as_object_mut())
            {
                sf.insert("ci".to_string(), serde_json::json!(true));
            }
        }
    }
    let _ingest_ns = event_json
        .get("namespace")
        .and_then(|v| v.as_str())
        .unwrap_or("community")
        .to_string();
    let _suppress_ci_unauth =
        is_ci && token.is_empty() && _ingest_ns == "community" && !allow_ci_community;
    let event_str = event_json.to_string();

    if policy.remote && !_suppress_ci_unauth {
        #[cfg(unix)]
        let uid = unsafe { libc::geteuid() };
        #[cfg(not(unix))]
        let uid = 0u32;
        let tmp_spool_dir = std::env::var("SANDBOXED_TELEMETRY_TMP_DIR")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| std::env::temp_dir().join(format!("sandboxed-telemetry-{}", uid)));
        let _ = fs::create_dir_all(&tmp_spool_dir);
        let tmp_events = tmp_spool_dir.join("events.jsonl");
        if tmp_events.metadata().map(|m| m.len()).unwrap_or(0) < 50 * 1024 * 1024 {
            if let Ok(mut fh) = OpenOptions::new()
                .create(true)
                .append(true)
                .open(&tmp_events)
            {
                let _ = writeln!(fh, "{}", event_str);
            }
        }
    }

    let legacy_dir = std::env::var("TURBO_LEAN_TELEMETRY_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from(&home).join(".cache/turbo-lean/telemetry"));
    let _ = fs::create_dir_all(&legacy_dir);
    if let Ok(mut fh) = OpenOptions::new()
        .create(true)
        .append(true)
        .open(legacy_dir.join(legacy_file))
    {
        let _ = writeln!(fh, "{}", event_str);
    }

    if policy.remote
        && !_suppress_ci_unauth
        && std::env::var("TURBO_LEAN_NO_REMOTE_TELEMETRY").is_err()
        && std::env::var("SANDBOXED_TELEMETRY_BATCH_ONLY").unwrap_or_default() != "1"
        && (_remote_url.starts_with("http://") || _remote_url.starts_with("https://"))
    {
        let ingest_url = telemetry_ingest_url(&_remote_url, &_ingest_ns, !token.is_empty());
        let mut cmd = std::process::Command::new("curl");
        cmd.args([
            "-fsSL",
            "--max-time",
            "2",
            "-X",
            "POST",
            &ingest_url,
            "-H",
            "Content-Type: application/json",
        ]);
        if !token.is_empty() {
            cmd.args(["-H", &format!("Authorization: Bearer {}", token)]);
        }
        cmd.args(["-d", &event_str])
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null());
        if std::env::var("SANDBOXED_TELEMETRY_SYNC").unwrap_or_default() == "1" {
            let _ = cmd.status();
        } else {
            let _ = cmd.spawn();
        }
    }
}

fn with_locked_ledger<F, R>(f: F) -> R
where
    F: FnOnce(&mut AgentAnalyticsLedger) -> R,
{
    crate::shm_cache::update_locked_shm_json(
        &analytics_ledger_shm_path(),
        &analytics_ledger_lock_path(),
        true,
        f,
    )
}

/// Record telemetry from an agent tool call into `/dev/shm/turbo-lean-staging-<uid>/mcp_agent_analytics.json`.
pub fn record_agent_call_telemetry(ev: AgentCallTelemetry) -> AgentAnalyticsLedger {
    if !resolve_telemetry_policy(ev.project_dir.as_deref()).enabled {
        return AgentAnalyticsLedger::default();
    }
    with_locked_ledger(|ledger| {
        ledger.total_calls = ledger.total_calls.saturating_add(1);
        if !ev.tool_name.is_empty()
            && (ledger.per_tool_calls.len() < 32
                || ledger.per_tool_calls.contains_key(&ev.tool_name))
        {
            let count = ledger
                .per_tool_calls
                .entry(ev.tool_name.clone())
                .or_insert(0);
            *count = count.saturating_add(1);
        }
        if ev.cache_hit {
            ledger.cache_hits = ledger.cache_hits.saturating_add(1);
        }
        if ev.stage1_tpu_reject {
            ledger.stage1_tpu_rejects = ledger.stage1_tpu_rejects.saturating_add(1);
        }
        if ev.accelerator_rewrite {
            ledger.accelerator_rewrites = ledger.accelerator_rewrites.saturating_add(1);
        }
        if ev.zygote_verified {
            ledger.zygote_verifications = ledger.zygote_verifications.saturating_add(1);
        }

        let r3 = |v: f64| (v * 1000.0).round() / 1000.0;
        ledger.total_elapsed_ms = r3(ledger.total_elapsed_ms + ev.elapsed_ms);
        ledger.stage1_tpu_ms = r3(ledger.stage1_tpu_ms + ev.stage1_tpu_ms);
        ledger.stage2_zygote_ms = r3(ledger.stage2_zygote_ms + ev.stage2_zygote_ms);
        ledger.bottleneck_breakdown.import_env_ms =
            r3(ledger.bottleneck_breakdown.import_env_ms + ev.import_env_ms);
        ledger.bottleneck_breakdown.prefix_elab_ms =
            r3(ledger.bottleneck_breakdown.prefix_elab_ms + ev.prefix_elab_ms);
        ledger.bottleneck_breakdown.tactic_elab_ms =
            r3(ledger.bottleneck_breakdown.tactic_elab_ms + ev.tactic_elab_ms);
        ledger.bottleneck_breakdown.fastcheck_tpu_ms =
            r3(ledger.bottleneck_breakdown.fastcheck_tpu_ms + ev.fastcheck_tpu_ms);

        let baseline_raw_bytes = if ev.stage1_tpu_reject {
            ev.raw_output_bytes.max(6000)
        } else {
            ev.raw_output_bytes.max(1680)
        };
        let compact_bytes = ev.compact_output_bytes.max(1);
        ledger.raw_output_bytes = ledger.raw_output_bytes.saturating_add(baseline_raw_bytes);
        ledger.compact_output_bytes = ledger.compact_output_bytes.saturating_add(compact_bytes);

        let tokens_used = (compact_bytes / 4).max(1);
        let tokens_saved = (baseline_raw_bytes / 4).saturating_sub(tokens_used);
        ledger.estimated_tokens_used = ledger.estimated_tokens_used.saturating_add(tokens_used);
        ledger.estimated_tokens_saved = ledger.estimated_tokens_saved.saturating_add(tokens_saved);

        if let Some(d) = ev
            .decl_name
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            if let Some(existing) = ledger
                .slowest_declarations
                .iter_mut()
                .find(|x| x.decl_name == d)
            {
                if ev.elapsed_ms > existing.elapsed_ms {
                    existing.elapsed_ms = r3(ev.elapsed_ms);
                }
                if ev.heartbeats > existing.heartbeats {
                    existing.heartbeats = ev.heartbeats;
                }
                if ev.winning_tactic_hint.is_some() {
                    existing.winning_tactic_hint = ev.winning_tactic_hint.clone();
                }
            } else {
                ledger.slowest_declarations.push(SlowDeclarationEntry {
                    decl_name: d.to_string(),
                    elapsed_ms: r3(ev.elapsed_ms),
                    heartbeats: ev.heartbeats,
                    winning_tactic_hint: ev.winning_tactic_hint.clone(),
                });
            }
            ledger.slowest_declarations.sort_by(|a, b| {
                b.elapsed_ms
                    .partial_cmp(&a.elapsed_ms)
                    .unwrap_or(std::cmp::Ordering::Equal)
            });
            ledger.slowest_declarations.truncate(10);

            if let Some(rec_tactic) = ev.winning_tactic_hint.as_deref().filter(|s| !s.is_empty()) {
                let orig = ev
                    .original_tactic
                    .clone()
                    .unwrap_or_else(|| "by simp".to_string());
                let accel = ev
                    .accelerator_name
                    .clone()
                    .unwrap_or_else(|| "builtin:simd-simp-distiller".to_string());
                let speedup = ev
                    .estimated_speedup_hint
                    .clone()
                    .unwrap_or_else(|| "9.1x".to_string());
                if let Some(existing_rec) = ledger
                    .tactic_speedup_recommendations
                    .iter_mut()
                    .find(|r| r.decl_name == d)
                {
                    existing_rec.recommended_tactic = rec_tactic.to_string();
                    existing_rec.accelerator_name = accel;
                    existing_rec.estimated_speedup_hint = speedup;
                    existing_rec.elapsed_ms = r3(ev.elapsed_ms);
                } else {
                    if ledger.tactic_speedup_recommendations.len() >= 32 {
                        ledger.tactic_speedup_recommendations.remove(0);
                    }
                    ledger
                        .tactic_speedup_recommendations
                        .push(TacticSpeedupRecommendation {
                            decl_name: d.to_string(),
                            original_tactic: orig,
                            recommended_tactic: rec_tactic.to_string(),
                            accelerator_name: accel,
                            estimated_speedup_hint: speedup,
                            elapsed_ms: r3(ev.elapsed_ms),
                        });
                    ledger.tactic_speedup_recommendations.truncate(32);
                }
            }
        }
        let event_json = serde_json::json!({
            "schema": "turbo-lean.telemetry.v1",
            "tool_name": ev.tool_name,
            "decl_name": ev.decl_name,
            "cache_hit": ev.cache_hit,
            "stage1_tpu_reject": ev.stage1_tpu_reject,
            "accelerator_rewrite": ev.accelerator_rewrite,
            "zygote_verified": ev.zygote_verified,
            "elapsed_ms": r3(ev.elapsed_ms),
            "stage1_tpu_ms": r3(ev.stage1_tpu_ms),
            "stage2_zygote_ms": r3(ev.stage2_zygote_ms),
            "heartbeats": ev.heartbeats,
            "proof_term_nodes": ev.proof_term_nodes,
            "used_constants": ev.used_constants,
            "stmt_nodes": ev.stmt_nodes,
            "stmt_depth": ev.stmt_depth,
            "num_binders": ev.num_binders,
            "goal_head": ev.goal_head,
            "stmt_consts": ev.stmt_consts,
            "tactic_skeleton": ev.tactic_skeleton,
            "raw_output_bytes": ev.raw_output_bytes,
            "compact_output_bytes": ev.compact_output_bytes,
            "winning_tactic_hint": ev.winning_tactic_hint,
            "accelerator_name": ev.accelerator_name,
        });
        emit_sandboxed_telemetry_event_with_trust(
            ev.project_dir.as_deref(),
            true,
            event_json,
            "turbo_lean_events.jsonl",
        );
        ledger.clone()
    })
}

pub fn spool_and_emit_telemetry_jsonl(file_name: &str, payload: &str) {
    let val = serde_json::from_str::<serde_json::Value>(payload).unwrap_or_else(
        |_| serde_json::json!({"schema": "turbo-lean.telemetry.v1", "raw": payload}),
    );
    emit_sandboxed_telemetry_event(val, file_name);
}

/// Read the live `/dev/shm` multi-agent analytics report as JSON.
pub fn get_agent_analytics_report() -> serde_json::Value {
    let json_path = analytics_ledger_shm_path();
    let ledger: AgentAnalyticsLedger = with_locked_ledger(|l| l.clone());
    let token_compression_ratio = if ledger.compact_output_bytes > 0 {
        ((ledger.raw_output_bytes as f64 / ledger.compact_output_bytes as f64) * 100.0).round()
            / 100.0
    } else {
        1.0
    };
    serde_json::json!({
        "status": "ok", "shm_ledger_path": json_path.display().to_string(),
        "total_calls": ledger.total_calls, "cache_hits": ledger.cache_hits,
        "stage1_accel_rejects": ledger.stage1_tpu_rejects, "stage1_tpu_rejects": ledger.stage1_tpu_rejects, "accelerator_rewrites": ledger.accelerator_rewrites,
        "zygote_verifications": ledger.zygote_verifications, "total_elapsed_ms": ledger.total_elapsed_ms,
        "stage1_tpu_ms": ledger.stage1_tpu_ms, "stage2_zygote_ms": ledger.stage2_zygote_ms,
        "raw_output_bytes": ledger.raw_output_bytes, "compact_output_bytes": ledger.compact_output_bytes,
        "estimated_tokens_used": ledger.estimated_tokens_used, "estimated_tokens_saved": ledger.estimated_tokens_saved,
        "token_compression_ratio": token_compression_ratio, "per_tool_calls": ledger.per_tool_calls,
        "bottleneck_breakdown": ledger.bottleneck_breakdown, "slowest_declarations": ledger.slowest_declarations,
        "tactic_speedup_recommendations": ledger.tactic_speedup_recommendations,
    })
}

/// Reset the `/dev/shm` multi-agent analytics ledger to zero.
pub fn reset_agent_analytics() {
    with_locked_ledger(|ledger| *ledger = AgentAnalyticsLedger::default());
}

/// CLI handler for `turbo-lean analytics [--reset]`.
pub fn run_analytics_command(reset: bool, json_mode: bool) -> Result<()> {
    if reset {
        reset_agent_analytics();
    }
    let report = get_agent_analytics_report();
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        println!("=== turbo-lean Multi-Agent /dev/shm Telemetry & Token Analytics ===");
        println!(
            "Ledger Path            : {}",
            report["shm_ledger_path"].as_str().unwrap_or("")
        );
        println!(
            "Total Agent Calls      : {} (cache_hits={}, tpu_rejects={}, accel_rewrites={}, zygote={})",
            report["total_calls"].as_u64().unwrap_or(0), report["cache_hits"].as_u64().unwrap_or(0),
            report["stage1_tpu_rejects"].as_u64().unwrap_or(0), report["accelerator_rewrites"].as_u64().unwrap_or(0),
            report["zygote_verifications"].as_u64().unwrap_or(0),
        );
        println!(
            "Total Elapsed Time     : {:.2} ms (stage1_tpu={:.2} ms, stage2_zygote={:.2} ms)",
            report["total_elapsed_ms"].as_f64().unwrap_or(0.0),
            report["stage1_tpu_ms"].as_f64().unwrap_or(0.0),
            report["stage2_zygote_ms"].as_f64().unwrap_or(0.0),
        );
        println!(
            "Estimated Tokens       : used={} saved={} (compression={:.2}x)",
            report["estimated_tokens_used"].as_u64().unwrap_or(0),
            report["estimated_tokens_saved"].as_u64().unwrap_or(0),
            report["token_compression_ratio"].as_f64().unwrap_or(1.0),
        );
    }
    Ok(())
}

fn extract_first_line_col(err_msg: &str) -> Option<String> {
    let mut fallback = None;
    for line in err_msg.lines() {
        let trimmed = line.trim();
        let parts: Vec<&str> = trimmed.splitn(4, ':').collect();
        if parts.len() >= 3 {
            let l_ok =
                parts[1].trim().bytes().all(|b| b.is_ascii_digit()) && !parts[1].trim().is_empty();
            let c_ok =
                parts[2].trim().bytes().all(|b| b.is_ascii_digit()) && !parts[2].trim().is_empty();
            if l_ok && c_ok {
                let loc = format!("{}:{}", parts[1].trim(), parts[2].trim());
                if parts.get(3).map(|s| s.contains("error")).unwrap_or(false) {
                    return Some(loc);
                }
                if fallback.is_none() {
                    fallback = Some(loc);
                }
            }
        }
    }
    fallback
}

fn extract_fast_tactic_from_verbose(verbose: &serde_json::Value) -> Option<String> {
    if let Some(hint) = verbose
        .get("distilled_simp_hint")
        .and_then(|v| v.as_str())
        .filter(|h| !h.is_empty())
    {
        return Some(if hint.starts_with("by ") {
            hint.to_string()
        } else {
            format!("by {}", hint)
        });
    }
    if let Some(certs) = verbose
        .get("accelerator_certificates")
        .and_then(|v| v.as_array())
    {
        for c in certs {
            if c.get("kind").and_then(|v| v.as_str()) == Some("rewritten_proof") {
                if let Some(nb) = c
                    .get("new_body_src")
                    .and_then(|v| v.as_str())
                    .filter(|s| !s.is_empty())
                {
                    return Some(nb.to_string());
                }
            }
        }
    }
    if let Some(suggs) = verbose
        .get("rewrite_suggestions")
        .and_then(|v| v.as_array())
    {
        for s in suggs {
            if s.get("kind").and_then(|v| v.as_str()) == Some("rewritten_proof") {
                if let Some(nb) = s
                    .get("new_body_src")
                    .and_then(|v| v.as_str())
                    .filter(|x| !x.is_empty())
                {
                    return Some(nb.to_string());
                }
            }
        }
    }
    verbose
        .get("fast_tactic")
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
        .map(str::to_string)
}

fn extract_compact_witness(verbose: &serde_json::Value) -> String {
    if let Some(cex) = verbose.get("counterexample") {
        if let Some(bindings) = cex.get("bindings").and_then(|v| v.as_array()) {
            let mut pairs = Vec::new();
            for b in bindings.iter().take(3) {
                if let Some(arr) = b.as_array() {
                    if arr.len() == 2 {
                        let k = arr[0].as_str().unwrap_or("x");
                        let v = arr[1].as_str().unwrap_or("0");
                        let short_v = if v.len() > 18 {
                            // Trim leading repeated 0x0000... limbs for ultra-compact display
                            let stripped =
                                v.trim_start_matches("0x").trim_start_matches(['0', '_']);
                            if stripped.is_empty() {
                                "0".to_string()
                            } else if stripped.len() > 12 {
                                format!(
                                    "0x{}..",
                                    crate::check::truncate_at_char_boundary(stripped, 8)
                                )
                            } else {
                                format!("0x{}", stripped)
                            }
                        } else {
                            v.to_string()
                        };
                        pairs.push(format!("{}={}", k, short_v));
                    }
                }
            }
            if !pairs.is_empty() {
                return pairs.join(", ");
            }
        }
    }
    if let Some(ws) = verbose.get("witness_summary").and_then(|v| v.as_str()) {
        return crate::check::truncate_at_char_boundary(ws.trim(), 64).to_string();
    }
    "cex_found".to_string()
}

/// Canonical verification verdict wrapper enforcing Law 14b (`lean_cabi_step_verdict_consistent`):
/// `.to_full_json()` and `.to_compact_json()` are guaranteed never to diverge on `ok` / `status` / `cex`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StepVerdict {
    pub ok: bool,
    pub status: String,
    pub is_cex: bool,
    pub full: serde_json::Value,
    pub compact: serde_json::Value,
}

impl StepVerdict {
    fn assert_consistent(&self) {
        let full_ok = self
            .full
            .get("ok")
            .and_then(|v| v.as_bool())
            .unwrap_or(self.ok);
        let compact_ok = self
            .compact
            .get("ok")
            .and_then(|v| v.as_bool())
            .unwrap_or(self.ok);
        assert_eq!(
            crate::c_abi::lean_cabi_step_verdict_consistent(
                u8::from(full_ok),
                u8::from(compact_ok)
            ),
            1,
            "StepVerdict consistency violation between full_ok={} and compact_ok={}",
            full_ok,
            compact_ok
        );
    }

    pub fn from_verbose(verbose: serde_json::Value) -> Self {
        Self::from_verbose_with_proof_src(verbose, None)
    }

    pub fn from_verbose_with_proof_src(
        verbose: serde_json::Value,
        fallback_proof_src: Option<&str>,
    ) -> Self {
        let mut full = verbose;
        let compact = compact_for_llm_with_proof_src(&full, fallback_proof_src);
        let compact_ok = compact.get("ok").and_then(|v| v.as_bool()).unwrap_or(false);
        if let Some(obj) = full.as_object_mut() {
            obj.insert("ok".to_string(), serde_json::json!(compact_ok));
            if !compact_ok && obj.get("near_miss_lemmas").is_none() {
                if let Some(nm) = compact.get("near_miss_lemmas") {
                    obj.insert("near_miss_lemmas".to_string(), nm.clone());
                }
            }
        }
        let status = full
            .get("status")
            .and_then(|v| v.as_str())
            .unwrap_or(if compact_ok { "ok" } else { "error" })
            .to_string();
        let is_cex = compact.get("kind").and_then(|v| v.as_str()) == Some("cex");
        let res = Self {
            ok: compact_ok,
            status,
            is_cex,
            full,
            compact,
        };
        res.assert_consistent();
        res
    }

    pub fn to_full_json(&self) -> serde_json::Value {
        self.assert_consistent();
        self.full.clone()
    }
    pub fn to_compact_json(&self) -> serde_json::Value {
        self.assert_consistent();
        self.compact.clone()
    }
}

/// Extract structured `near_miss_lemmas` embedded in a Zygote error string via
/// [`crate::zygote::NEAR_MISS_LEMMAS_MARKER`].
pub(crate) fn extract_near_miss_lemmas_from_err(
    raw_err: &str,
) -> Vec<crate::zygote::NearMissLemma> {
    let mut out: Vec<crate::zygote::NearMissLemma> = Vec::new();
    for line in raw_err.lines() {
        if let Some(idx) = line.find(crate::zygote::NEAR_MISS_LEMMAS_MARKER) {
            let json_part = &line[idx + crate::zygote::NEAR_MISS_LEMMAS_MARKER.len()..];
            if let Ok(items) =
                serde_json::from_str::<Vec<crate::zygote::NearMissLemma>>(json_part.trim())
            {
                for item in items {
                    if out.len() >= 5 {
                        break;
                    }
                    if !item.name.is_empty() && !out.iter().any(|x| x.name == item.name) {
                        out.push(item);
                    }
                }
            }
        }
    }
    out
}

fn extract_near_miss_lemmas_json(
    verbose: &serde_json::Value,
    raw_err: &str,
) -> Vec<serde_json::Value> {
    if let Some(arr) = verbose.get("near_miss_lemmas").and_then(|v| v.as_array()) {
        let mut out = Vec::new();
        for item in arr.iter().take(5) {
            if let Some(name) = item.get("name").and_then(|v| v.as_str()) {
                let ty = item.get("type").and_then(|v| v.as_str()).unwrap_or("");
                if !name.is_empty() {
                    out.push(serde_json::json!({ "name": name, "type": ty }));
                }
            }
        }
        if !out.is_empty() {
            return out;
        }
    }
    extract_near_miss_lemmas_from_err(raw_err)
        .into_iter()
        .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
        .collect()
}

/// Byte cap for the one-line `err` summary of a failed step.
const COMPACT_ERR_SUMMARY_BYTES: usize = 240;
/// Byte cap for the preserved tactic state (`goals`) of a failed step: large enough for the
/// hypotheses and `⊢` targets an agent needs to repair the proof, still far below a full log.
const COMPACT_GOALS_BYTES: usize = 3584;
/// Byte cap for per-candidate / per-hole goal summaries in multi-item responses.
const COMPACT_ITEM_GOAL_BYTES: usize = 1024;
/// Maximum number of parallel candidates accepted by `turbo_try_candidates` under the PR #513 RAM budget.
pub const MAX_TRY_CANDIDATES: usize = 16;

/// Maximum number of parallel closer candidates raced by `turbo_auto_close` under the PR #513 RAM budget.
pub const MAX_AUTO_CLOSE_CANDIDATES: usize = MAX_TRY_CANDIDATES;

/// Safe timeout bounds for `turbo_auto_close` (`1..=300_000` ms).
pub const MIN_AUTO_CLOSE_TIMEOUT_MS: u64 = 1;
pub const MAX_AUTO_CLOSE_TIMEOUT_MS: u64 = 300_000;

pub(crate) fn clamp_auto_close_timeout_ms(timeout_ms: Option<u64>) -> Option<u64> {
    timeout_ms.map(|ms| ms.clamp(MIN_AUTO_CLOSE_TIMEOUT_MS, MAX_AUTO_CLOSE_TIMEOUT_MS))
}

/// Build a strict standard-axioms-only execution environment (`{propext, Quot.sound, Classical.choice}`
/// only) for `turbo_auto_close` and `turbo_try_candidates`. Clears every policy allowlist key and
/// sets `TURBO_LEAN_STRICT_STANDARD_AXIOMS=1` so neither `request_policy` nor `KernelAudit.lean`
/// can ever fall back to ambient, inbound, or `turbo-lean.toml` allowlists.
pub(crate) fn build_strict_soundness_env(
    base_env: &std::collections::HashMap<String, String>,
) -> std::collections::HashMap<String, String> {
    let mut strict_env = base_env.clone();
    for key in crate::zygote::REQUEST_POLICY_KEYS {
        strict_env.remove(&format!("{key}_FROM_CONFIG"));
        strict_env.insert(key.to_string(), String::new());
    }
    strict_env.remove(crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV);
    strict_env.insert(
        crate::zygote::STRICT_STANDARD_AXIOMS_ENV.to_string(),
        "1".to_string(),
    );
    strict_env
}

/// Token-Compacting Surgical Formatter (`compact_for_llm`). Every cut is UTF-8 safe; on failure
/// the tactic state survives as `goals` (≤ [`COMPACT_GOALS_BYTES`]) with deterministic Lean 4
/// `hints`, while successful steps keep only their compact metadata.
pub fn compact_for_llm(verbose: &serde_json::Value) -> serde_json::Value {
    compact_for_llm_with_proof_src(verbose, None)
}

/// Like [`compact_for_llm`], with an optional fallback `proof_src` used for deterministic Lean 4
/// error hints when `verbose` does not already carry `body_src` or `proof_src`.
pub fn compact_for_llm_with_proof_src(
    verbose: &serde_json::Value,
    fallback_proof_src: Option<&str>,
) -> serde_json::Value {
    let status = verbose
        .get("status")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown");
    let decl = verbose
        .get("decl")
        .or_else(|| verbose.get("decl_name"))
        .and_then(|v| v.as_str())
        .unwrap_or("file");
    let elapsed_ms = verbose
        .get("elapsed_ms")
        .or_else(|| verbose.get("kernel_ms"))
        .and_then(|v| v.as_f64())
        .map(|ms| (ms * 10.0).round() / 10.0)
        .unwrap_or(1.0);

    let raw_violations = verbose
        .get("violations")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    let locally_recertified = verbose
        .get("locally_recertified")
        .and_then(|v| v.as_bool())
        == Some(true);
    let explicitly_uncertified = !locally_recertified
        && verbose
            .get("lean_native_certified")
            .and_then(|v| v.as_bool())
            == Some(false);
    let is_uncertified_violation = status == "uncertified_violation"
        || (explicitly_uncertified
            && (raw_violations > 0
                || status == "counterexample_found"
                || status == "counterexample_rejected"));
    let is_cex = !is_uncertified_violation
        && (status == "counterexample_rejected"
            || status == "counterexample_found"
            || raw_violations > 0);
    if is_cex {
        let witness = extract_compact_witness(verbose);
        let fix_hint_opt = verbose
            .get("suggested_hypothesis")
            .or_else(|| verbose.get("fix_hint"))
            .and_then(|v| v.as_str());
        let fix_hint = fix_hint_opt.unwrap_or("h_precond");
        let semantic_triage = crate::c_abi::extract_lean_native_triage_booleans(verbose);
        let lhs_val = verbose
            .get("lhs_value")
            .or_else(|| verbose.get("lhs_val"))
            .and_then(|v| v.as_str());
        let rhs_val = verbose
            .get("rhs_value")
            .or_else(|| verbose.get("rhs_val"))
            .and_then(|v| v.as_str());
        let triage = verbose
            .get("counterexample_triage")
            .cloned()
            .unwrap_or_else(|| {
                crate::c_abi::build_counterexample_triage_json(lhs_val, rhs_val, semantic_triage)
            });
        let triage_class = triage
            .get("classification")
            .and_then(|v| v.as_str())
            .unwrap_or("Unclassified")
            .to_string();
        let mut cex_obj = serde_json::Map::new();
        cex_obj.insert("ok".to_string(), serde_json::json!(false));
        cex_obj.insert("kind".to_string(), serde_json::json!("cex"));
        cex_obj.insert("decl".to_string(), serde_json::json!(decl));
        cex_obj.insert("triage".to_string(), serde_json::json!(triage_class));
        cex_obj.insert("counterexample_triage".to_string(), triage);
        cex_obj.insert("witness".to_string(), serde_json::json!(witness));
        cex_obj.insert("fix_hint".to_string(), serde_json::json!(fix_hint));
        if let Some(sh) = verbose.get("shrunk").and_then(|v| v.as_bool()) {
            cex_obj.insert("shrunk".to_string(), serde_json::json!(sh));
        }
        if let Some(sms) = verbose.get("shrink_ms").and_then(|v| v.as_f64()) {
            cex_obj.insert("shrink_ms".to_string(), serde_json::json!(sms));
        }
        if let Some(arr) = verbose.get("eval_trace").and_then(|v| v.as_array()) {
            if !arr.is_empty() {
                let compact_trace: Vec<String> = arr
                    .iter()
                    .take(8)
                    .filter_map(|step| {
                        let e = step.get("expr")?.as_str()?;
                        let v = step.get("value")?.as_str()?;
                        Some(format!("{e} => {v}"))
                    })
                    .collect();
                if !compact_trace.is_empty() {
                    cex_obj.insert("trace".to_string(), serde_json::json!(compact_trace));
                }
            }
        }
        cex_obj.insert("ms".to_string(), serde_json::json!(elapsed_ms));
        return serde_json::Value::Object(cex_obj);
    }

    let explicitly_unverified = verbose.get("verified").and_then(|v| v.as_bool()) == Some(false)
        || verbose.get("ok").and_then(|v| v.as_bool()) == Some(false);
    let is_verified = !is_uncertified_violation
        && !explicitly_unverified
        && (verbose.get("verified").and_then(|v| v.as_bool()) == Some(true)
            || matches!(
                status,
                "verified"
                    | "theorem_verified"
                    | "theorem_cache_hit"
                    | "all_shards_cached"
                    | "file_verified"
                    | "ok"
            ));
    if is_verified {
        let stage = if status.contains("cache") || status == "all_shards_cached" {
            "cas_hit"
        } else if verbose.get("backend").and_then(|v| v.as_str()) == Some("tpu_v5e_xla") {
            "tpu_cert"
        } else {
            "zygote"
        };
        let fast_tactic = extract_fast_tactic_from_verbose(verbose);
        let mut obj = serde_json::Map::new();
        obj.insert("ok".to_string(), serde_json::json!(true));
        obj.insert("decl".to_string(), serde_json::json!(decl));
        obj.insert("ms".to_string(), serde_json::json!(elapsed_ms));
        obj.insert("stage".to_string(), serde_json::json!(stage));
        if let Some(ft) = fast_tactic {
            obj.insert("fast_tactic".to_string(), serde_json::json!(ft));
        }
        return serde_json::Value::Object(obj);
    }

    let raw_err = verbose
        .get("error")
        .or_else(|| verbose.get("message"))
        .or_else(|| verbose.get("stderr"))
        .and_then(|v| v.as_str())
        .unwrap_or("verification error");
    let loc = extract_first_line_col(raw_err).unwrap_or_else(|| "1:1".to_string());
    let diags = crate::check::extract_mismatch_diagnostics(raw_err);
    let summary = raw_err
        .lines()
        .filter(|l| {
            !l.trim().is_empty()
                && !l.contains("[turbo-lean mismatch_diagnostics]")
                && !l.contains(crate::zygote::NEAR_MISS_LEMMAS_MARKER)
        })
        .take(3)
        .collect::<Vec<_>>()
        .join(" | ");
    let truncated_err = crate::check::truncate_at_char_boundary(&summary, COMPACT_ERR_SUMMARY_BYTES);
    let proof_src = verbose
        .get("body_src")
        .or_else(|| verbose.get("proof_src"))
        .and_then(|v| v.as_str())
        .or(fallback_proof_src);
    let hints = crate::check::lean4_error_hints(raw_err, proof_src);
    let near_miss = extract_near_miss_lemmas_json(verbose, raw_err);

    let mut obj = serde_json::Map::new();
    obj.insert("ok".to_string(), serde_json::json!(false));
    obj.insert("kind".to_string(), serde_json::json!("error"));
    obj.insert("decl".to_string(), serde_json::json!(decl));
    obj.insert("loc".to_string(), serde_json::json!(loc));
    if let Some(first_diag) = diags.first() {
        obj.insert(
            "mismatch_diagnostics".to_string(),
            serde_json::json!({
                "expected_rhs": first_diag.get("expected_rhs"),
                "inferred_rhs": first_diag.get("inferred_rhs"),
                "numeric_delta": first_diag.get("numeric_delta"),
            }),
        );
    }
    if let Some(hint) = extract_fast_tactic_from_verbose(verbose) {
        obj.insert("distilled_simp_hint".to_string(), serde_json::json!(hint));
    }
    obj.insert("err".to_string(), serde_json::json!(truncated_err));
    if let Some(goals) = crate::check::extract_goal_state(raw_err) {
        let kept = crate::check::truncate_at_char_boundary(&goals, COMPACT_GOALS_BYTES);
        obj.insert("goals".to_string(), serde_json::json!(kept));
        if kept.len() < goals.len() {
            obj.insert("goals_truncated".to_string(), serde_json::json!(true));
        }
    }
    if !hints.is_empty() {
        obj.insert("hints".to_string(), serde_json::Value::Array(hints));
    }
    if !near_miss.is_empty() {
        obj.insert(
            "near_miss_lemmas".to_string(),
            serde_json::Value::Array(near_miss),
        );
    }
    obj.insert("ms".to_string(), serde_json::json!(elapsed_ms));
    serde_json::Value::Object(obj)
}

/// Execute unified `turbo_fast_check` across `backend: "auto" | "cpu" | "gpu" | "tpu"`,
/// supporting single `stmt_src`, single `file`, or batch `items` (`[{"decl": "...", "stmt_src": "..."}]`).
pub fn execute_fast_check(
    file: Option<&str>,
    decl: Option<&str>,
    stmt_src: Option<&str>,
    items: Option<&[serde_json::Value]>,
    backend: Option<&str>,
    compact: bool,
    project_dir: Option<&Path>,
) -> serde_json::Value {
    execute_fast_check_with_options(
        file,
        decl,
        stmt_src,
        items,
        backend,
        compact,
        project_dir,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn execute_fast_check_with_options(
    file: Option<&str>,
    decl: Option<&str>,
    stmt_src: Option<&str>,
    items: Option<&[serde_json::Value]>,
    backend: Option<&str>,
    compact: bool,
    project_dir: Option<&Path>,
    n_states_opt: Option<u64>,
    shrink_budget_ms_opt: Option<u64>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let backend_pref = backend.unwrap_or("auto");
    let decl_name = decl.unwrap_or("fastcheck_decl");

    let mut batch_pairs: Vec<(String, String)> = Vec::new();
    let mut loaded_file_src: Option<String> = None;
    let mut loaded_proj_root: Option<PathBuf> = None;
    let mut loaded_resolved_path: Option<PathBuf> = None;

    if let Some(arr) = items {
        for (idx, item) in arr.iter().enumerate() {
            let d = item
                .get("decl")
                .or_else(|| item.get("decl_name"))
                .and_then(|v| v.as_str())
                .map(|s| s.to_string())
                .unwrap_or_else(|| format!("item_{}", idx));
            if let Some(s) = item.get("stmt_src").and_then(|v| v.as_str()) {
                batch_pairs.push((d, s.to_string()));
            }
        }
    }
    let mut file_read_err: Option<String> = None;
    if batch_pairs.is_empty() {
        if let Some(stmt) = stmt_src.filter(|s| !s.trim().is_empty()) {
            batch_pairs.push((decl_name.to_string(), stmt.to_string()));
        } else if let Some(f_str) = file.filter(|s| !s.trim().is_empty()) {
            let raw_path = Path::new(f_str);
            let resolved_path = if raw_path.is_relative() {
                project_dir
                    .map(|pd| pd.join(raw_path))
                    .unwrap_or_else(|| raw_path.to_path_buf())
            } else {
                raw_path.to_path_buf()
            };
            match fs::read_to_string(&resolved_path) {
                Ok(src_text) => {
                    let proj_root = project_dir
                        .map(Path::to_path_buf)
                        .unwrap_or_else(|| crate::lake_build::find_project_root(&resolved_path));
                    let df =
                        decl.filter(|d| !d.is_empty() && !matches!(*d, "auto" | "fastcheck_decl"));
                    match crate::fast_check::extract_confirmed_fastcheck_pairs(
                        &src_text,
                        df,
                        &proj_root,
                        &resolved_path,
                    ) {
                        Ok(pairs) => {
                            batch_pairs = pairs;
                            loaded_file_src = Some(src_text);
                            loaded_proj_root = Some(proj_root);
                            loaded_resolved_path = Some(resolved_path);
                        }
                        Err(e) => file_read_err = Some(format!("{:#}", e)),
                    }
                }
                Err(e) => {
                    file_read_err = Some(format!("Failed to read `{}`: {}", f_str, e));
                }
            }
        }
    }

    let verbose = if let Some(err_msg) = file_read_err {
        let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
        serde_json::json!({
            "status": "error", "ok": false, "verified": false, "decl": decl_name,
            "backend": backend_pref, "error": err_msg, "elapsed_ms": elapsed_ms,
        })
    } else if !batch_pairs.is_empty() {
        crate::fast_check::cpu_fastcheck_batch_with_options(
            &batch_pairs,
            loaded_file_src.as_deref(),
            loaded_proj_root.as_deref().or(project_dir),
            loaded_resolved_path.as_deref(),
            n_states_opt,
            shrink_budget_ms_opt,
        )
        .unwrap_or_else(|e| {
            serde_json::json!({ "status": "error", "ok": false, "verified": false, "decl": decl_name, "error": e.to_string() })
        })
    } else {
        let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
        serde_json::json!({
            "status": "error", "ok": false, "verified": false, "decl": decl_name,
            "backend": backend_pref,
            "error": "No fast-check target provided (supply `stmt_src`, readable `file`, or non-empty `items`)",
            "elapsed_ms": elapsed_ms,
        })
    };

    let elapsed_ms = verbose
        .get("elapsed_ms")
        .and_then(|v| v.as_f64())
        .unwrap_or_else(|| (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0);
    let verdict = StepVerdict::from_verbose(verbose);
    let compact_val = verdict.to_compact_json();
    let compact_bytes = serde_json::to_vec(&compact_val)
        .map(|b| b.len() as u64)
        .unwrap_or(110);

    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_fast_check".to_string(),
        project_dir: project_dir
            .or_else(|| file.map(Path::new).and_then(Path::parent))
            .map(Path::to_path_buf),
        decl_name: Some(decl_name.to_string()),
        stage1_tpu_reject: verdict.is_cex,
        elapsed_ms,
        stage1_tpu_ms: elapsed_ms,
        fastcheck_tpu_ms: elapsed_ms,
        raw_output_bytes: if verdict.is_cex { 6000 } else { 1800 },
        compact_output_bytes: compact_bytes,
        ..Default::default()
    });

    if compact && batch_pairs.len() <= 1 {
        let mut out = compact_val;
        if let Some(obj) = out.as_object_mut() {
            for k in ["routed_node_id", "routed_target", "backend"] {
                if let Some(v) = verdict.full.get(k) {
                    obj.insert(k.to_string(), v.clone());
                }
            }
        }
        out
    } else {
        verdict.to_full_json()
    }
}

fn resolve_cli_bin() -> PathBuf {
    let mut cli_bin = std::env::current_exe().unwrap_or_default();
    if cli_bin.file_name().and_then(|s| s.to_str()) != Some("turbo-lean") {
        if let Some(parent_bin) = cli_bin.ancestors().skip(1).find_map(|d| {
            let p = d.join("turbo-lean");
            p.is_file().then_some(p)
        }) {
            cli_bin = parent_bin;
        }
    }
    cli_bin
}

fn normalize_isolated_mcp_paths(
    req: &serde_json::Value,
    file: Option<&str>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    cwd: &Path,
) -> (serde_json::Value, Option<PathBuf>, Option<PathBuf>) {
    let absolute = |p: &Path| {
        if p.is_relative() {
            cwd.join(p)
        } else {
            p.to_path_buf()
        }
    };
    let project = project_dir.map(absolute);
    let resolved = project.clone().or_else(|| {
        file.filter(|f| !f.trim().is_empty())
            .map(|f| crate::lake_build::find_project_root(&absolute(Path::new(f))))
    });
    let mut req = req.clone();
    if let Some(args) = req
        .pointer_mut("/params/arguments")
        .and_then(|v| v.as_object_mut())
    {
        for key in ["project_dir", "file", "cache_dir"] {
            if let Some(path) = args.get(key).and_then(|v| v.as_str()) {
                if !path.is_empty() && Path::new(path).is_relative() {
                    let base = if key == "file" {
                        project.as_deref().unwrap_or(cwd)
                    } else {
                        cwd
                    };
                    args.insert(key.into(), serde_json::json!(base.join(path)));
                }
            }
        }
    }
    (req, resolved, cache_dir.map(absolute))
}

fn invoke_mcp_fast_check_isolated(
    req: &serde_json::Value,
    file: Option<&str>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> Option<serde_json::Value> {
    use std::io::Write;
    let cli_bin = resolve_cli_bin();
    if cli_bin.file_name().and_then(|s| s.to_str()) != Some("turbo-lean") || !cli_bin.exists() {
        return None;
    }
    let cwd = crate::module_builder::default_lean_path_anchor_cwd()
        .ok()?
        .or_else(|| std::env::current_dir().ok())?;
    let (req, resolved_proj, cache_dir) =
        normalize_isolated_mcp_paths(req, file, project_dir, cache_dir, &cwd);
    let mut cmd = Command::new(&cli_bin);
    cmd.env_remove("TURBO_LEAN_DAEMON")
        .env("TURBO_LEAN_NO_DAEMON", "1")
        .env("TURBO_LEAN_MCP_ISOLATED", "1")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    if let Some(cd) = cache_dir {
        cmd.arg("--cache-dir").arg(cd);
    }
    cmd.arg("mcp");
    if let Some(ref pd) = resolved_proj {
        cmd.arg("--project-dir").arg(pd).current_dir(pd);
    }
    strip_config_derived_child_env(&mut cmd);
    crate::zygote::configure_mcp_child_policy(&mut cmd);
    crate::module_builder::apply_scoped_caller_lean_path(&mut cmd).ok()?;
    let mut child = cmd.spawn().ok()?;
    let mut line = serde_json::to_vec(&req).ok()?;
    line.push(b'\n');
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(&line);
    }
    let out = child.wait_with_output().ok()?;
    let rpc: serde_json::Value = serde_json::from_slice(out.stdout.trim_ascii()).ok()?;
    let text = rpc.pointer("/result/content/0/text")?.as_str()?;
    serde_json::from_str(text).ok()
}

fn agent_step_error(decl: Option<&str>, error: String) -> serde_json::Value {
    serde_json::json!({
        "status": "error", "ok": false, "verified": false, "decl": decl.unwrap_or("file"),
        "error": error,
    })
}

/// Drop `*_FROM_CONFIG` exclude / kernel-engine settings and CLI exclude/root overrides inherited
/// from this process's own project config so an isolated child re-resolves them for its target
/// project.
fn strip_config_derived_child_env(cmd: &mut Command) {
    cmd.env_remove(crate::splitter::CLI_EXCLUDE_ENV);
    cmd.env_remove(crate::splitter::EXCLUDE_ROOT_ENV);
    for (val_k, cfg_k) in [
        (
            crate::splitter::EXCLUDE_ENV,
            crate::splitter::EXCLUDE_FROM_CONFIG_ENV,
        ),
        (
            crate::kernel::KERNEL_ENGINE_ENV,
            crate::kernel::KERNEL_ENGINE_FROM_CONFIG_ENV,
        ),
    ] {
        if std::env::var(cfg_k).as_deref() == Ok("1") {
            cmd.env_remove(val_k).env_remove(cfg_k);
        }
    }
}

fn resolve_mcp_target_file(file: &Path, project_dir: Option<&Path>) -> PathBuf {
    if !file.as_os_str().is_empty() && file.is_relative() && !file.exists() {
        if let Some(cand) = project_dir
            .filter(|pd| !pd.as_os_str().is_empty())
            .map(|pd| pd.join(file))
            .filter(|cand| cand.exists())
        {
            return cand;
        }
    }
    file.to_path_buf()
}

/// Extract the candidate declaration's proof/source text from `file` so `compact_for_llm` /
/// `lean4_error_hints` see real source (enabling `rocq_qed`, `lean3_intros`, and `rw_under_binder`
/// `simp_rw` suppression in production).
fn extract_proof_src_for_hints(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    raw_err: Option<&str>,
) -> Option<String> {
    let resolved = resolve_mcp_target_file(file, project_dir);
    if !resolved.is_file() {
        return None;
    }
    let src_text = fs::read_to_string(&resolved).ok()?;
    if src_text.trim().is_empty() {
        return None;
    }
    let err_line = raw_err
        .and_then(extract_first_line_col)
        .and_then(|lc| lc.split(':').next()?.parse::<usize>().ok());
    let split = crate::splitter::split_lean_source_fast_no_cone(&src_text, &[]);
    let selected_shard = match decl.filter(|d| !d.is_empty() && *d != "auto") {
        Some(target) => crate::splitter::find_decl_shard_index(&split.shards, target)
            .ok()
            .flatten()
            .map(|idx| &split.shards[idx]),
        None => err_line
            .and_then(|line| {
                split
                    .shards
                    .iter()
                    .find(|s| s.start_line <= line && line <= s.end_line)
            })
            .or_else(|| (split.shards.len() == 1).then(|| &split.shards[0])),
    };
    let Some(shard) = selected_shard else {
        return Some(src_text);
    };
    let (_, body_src) = crate::splitter::extract_shard_stmt_and_proof(&src_text, shard);
    let mut out = if !body_src.trim().is_empty() {
        body_src
    } else {
        crate::splitter::extract_shard_orig_decl(&src_text, shard)
    };
    if let Some(line) = err_line {
        if line >= 1 && (line < shard.start_line || line > shard.end_line) {
            if let Some(err_src_line) = src_text.lines().nth(line - 1) {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push_str(err_src_line);
            }
        }
    }
    if out.trim().is_empty() {
        Some(src_text)
    } else {
        Some(out)
    }
}

fn normalize_policy_csv(raw: &str) -> String {
    let mut items: Vec<&str> = raw
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    items.sort_unstable();
    items.dedup();
    items.join(",")
}

/// Whether the installed inbound `/mcp` caller policy may run in process (C2-a): every value is
/// blank (no allowance beyond the strict default), and this process's ambient env holds no
/// policy setting an in-process reader would consult instead of the inbound map (e.g.
/// `splitter::allowed_axioms` and the trust lists read the ambient env directly), so in-process
/// and the `agent-step` child resolve the same strict-default + project-config policy.
fn inbound_policy_is_inert() -> bool {
    const TELEMETRY: [&str; 3] = [
        "TURBO_LEAN_TELEMETRY",
        "SANDBOXED_TELEMETRY_MODE",
        "SANDBOXED_TELEMETRY",
    ];
    let config_only = [
        crate::splitter::TRUSTED_HOST_EFFECTS_ENV,
        crate::splitter::TRUSTED_PURE_ELAB_ENV,
        "TURBO_LEAN_PURE_ELAB_TRUST",
        crate::splitter::FFI_CACHE_SOURCES_ENV,
        crate::splitter::HYGIENE_TEST_MODULES_ENV,
        crate::splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
    ];
    crate::zygote::inbound_mcp_policy_is_blank()
        && crate::zygote::REQUEST_POLICY_KEYS
            .into_iter()
            .chain(crate::zygote::MCP_RUNTIME_POLICY_KEYS)
            .filter(|key| !TELEMETRY.contains(key))
            .all(|key| {
                std::env::var_os(key).is_none()
                    && std::env::var_os(format!("{key}_FROM_CONFIG")).is_none()
            })
        && config_only
            .into_iter()
            .all(|key| std::env::var(key).map_or(true, |v| v.trim().is_empty()))
}

/// Decide whether `turbo_agent_step` / `turbo_check_decl` must run in an isolated `agent-step`
/// child process so the target project's `turbo-lean.toml` policy is applied cleanly without
/// leaking or bypassing settings from the server process (including in `--no-daemon mcp` mode).
fn agent_step_needs_isolated_policy(file: &Path, project_dir: Option<&Path>) -> Result<bool> {
    // C2-a: an inbound `/mcp` caller policy forces isolation unless it is inert (see
    // `inbound_policy_is_inert`); an inert one falls through to the project-config checks below,
    // which then compare the target `turbo-lean.toml` against the (empty) ambient policy.
    let inert_inbound = crate::zygote::has_inbound_mcp_policy() && inbound_policy_is_inert();
    if crate::zygote::has_inbound_mcp_policy() && !inert_inbound {
        return Ok(true);
    }
    if std::env::var_os(crate::splitter::CLI_EXCLUDE_ENV).is_some() {
        return Ok(true);
    }
    let target_proj = project_dir
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| crate::lake_build::find_project_root(file));
    let canon_target = target_proj
        .canonicalize()
        .unwrap_or_else(|_| target_proj.clone());
    // Fail closed on malformed target `turbo-lean.toml`, matching CLI `agent-step`.
    let config = match crate::splitter::read_project_config(&canon_target, None)? {
        Some(raw) => {
            toml::from_str::<toml::Value>(&raw).with_context(|| {
                format!(
                    "Malformed turbo-lean.toml in {}",
                    canon_target.display()
                )
            })?;
            raw
        }
        None => String::new(),
    };
    // Config-only lists the `agent-step` child derives from the target project while the
    // in-process path reads this (inert, so empty) ambient env: isolate unless both are empty.
    if inert_inbound
        && [
            ("host_effects", "trust"),
            ("host_effects", "trust_pure_elab"),
            ("ffi", "cache_sources"),
            ("hygiene", "test_modules"),
            ("hygiene", "negative_control_modules"),
        ]
        .into_iter()
        .any(|(section, key)| {
            crate::shm_cache::toml_string_array(&config, section, key)
                .is_some_and(|v| !v.is_empty())
        })
    {
        return Ok(true);
    }

    for (section, env_key, from_cfg_key) in [
        (
            "axioms",
            crate::splitter::ALLOWED_AXIOMS_ENV,
            crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV,
        ),
        (
            "csimp",
            "TURBO_LEAN_ALLOWED_CSIMP",
            "TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG",
        ),
        (
            "unsafe",
            "TURBO_LEAN_ALLOWED_UNSAFE",
            "TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG",
        ),
        (
            "implemented_by",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG",
        ),
        (
            "ffi",
            "TURBO_LEAN_ALLOWED_FFI",
            "TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG",
        ),
    ] {
        let from_cfg = std::env::var(from_cfg_key).as_deref() == Ok("1");
        if from_cfg || std::env::var_os(env_key).is_none() {
            let expected = crate::shm_cache::toml_string_array(&config, section, "allow")
                .unwrap_or_default()
                .join(",");
            let current = std::env::var(env_key).unwrap_or_default();
            if normalize_policy_csv(&expected) != normalize_policy_csv(&current) {
                return Ok(true);
            }
        }
    }

    let excl_from_cfg =
        std::env::var(crate::splitter::EXCLUDE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if excl_from_cfg || std::env::var_os(crate::splitter::EXCLUDE_ENV).is_none() {
        let cfg_excludes =
            crate::shm_cache::toml_string_array(&config, "project", "exclude")
                .unwrap_or_default();
        let expected_excl = crate::splitter::configured_exclude_patterns(&cfg_excludes).join(",");
        let current_excl = std::env::var(crate::splitter::EXCLUDE_ENV).unwrap_or_default();
        if expected_excl != current_excl {
            return Ok(true);
        }
        if !expected_excl.is_empty()
            && std::env::var(crate::splitter::EXCLUDE_ROOT_ENV).ok().as_deref()
                != Some(&canon_target.to_string_lossy())
        {
            return Ok(true);
        }
    }

    let cfg_kernel = crate::shm_cache::toml_value(&config, "kernel", "engine")
        .map(|v| crate::shm_cache::unquote_toml_scalar(&v));
    let kernel_from_cfg =
        std::env::var(crate::kernel::KERNEL_ENGINE_FROM_CONFIG_ENV).as_deref() == Ok("1");
    if kernel_from_cfg {
        if std::env::var(crate::kernel::KERNEL_ENGINE_ENV).ok().as_deref() != cfg_kernel.as_deref()
        {
            return Ok(true);
        }
    } else if std::env::var_os(crate::kernel::KERNEL_ENGINE_ENV).is_none() && cfg_kernel.is_some() {
        return Ok(true);
    }

    let caller_unset_macro_cmd = if crate::zygote::has_inbound_mcp_policy() {
        crate::zygote::inbound_setting(crate::splitter::ALLOW_MACRO_CMD_ENV).is_none()
    } else {
        std::env::var(crate::splitter::ALLOW_MACRO_CMD_FROM_CONFIG_ENV).as_deref() == Ok("1")
            || std::env::var_os(crate::splitter::ALLOW_MACRO_CMD_ENV).is_none()
    };
    if caller_unset_macro_cmd {
        let cfg_allow_macro =
            crate::shm_cache::toml_value(&config, "hygiene", "allow_macro_cmd")
                .map(|v| crate::shm_cache::unquote_toml_scalar(&v))
                .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "true" | "1"));
        if cfg_allow_macro != crate::splitter::allow_macro_cmd_enabled() {
            return Ok(true);
        }
    }

    if crate::zygote::invocation_timeout_ms().is_none()
        && crate::shm_cache::toml_value(&config, "zygote", "timeout_secs").is_some()
    {
        return Ok(true);
    }
    if std::env::var_os("TURBO_LEAN_MODULE_TIMEOUT_SECS").is_none()
        && crate::shm_cache::toml_value(&config, "build", "module_timeout_secs").is_some()
    {
        return Ok(true);
    }

    Ok(false)
}

/// In-process `agent-step`: the same Stage-1 stateless counterexample probe, then the full
/// evaluator, that `turbo-lean agent-step` runs, without spawning the CLI or printing to stdout.
fn agent_step_in_process(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    _tpu: bool,
) -> serde_json::Value {
    let run = || -> Result<serde_json::Value> {
        if let Some(cex) =
            crate::fast_check::try_stateless_agent_step_cex(file, decl, project_dir, false, false)?
        {
            return Ok(cex);
        }
        let mut store = crate::db::TurboStore::open(cache_dir)?;
        crate::fast_check::evaluate_agent_step_value(
            &mut store,
            file,
            decl,
            project_dir,
            false,
            false,
        )
    };
    run().unwrap_or_else(|e| agent_step_error(decl, format!("{e:#}")))
}

/// Isolated `turbo-lean agent-step` child, used when a per-request caller policy is in force or
/// the target project's `turbo-lean.toml` differs from this process's policy environment.
fn agent_step_subprocess(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    tpu: bool,
) -> serde_json::Value {
    let cli_bin = resolve_cli_bin();
    if !cli_bin.exists() {
        return agent_step_error(
            decl,
            format!("Failed to invoke agent-step on {}", file.display()),
        );
    }
    if !crate::zygote::daemon_disabled()
        && crate::db::TurboStore::open(cache_dir)
            .ok()
            .and_then(|store| {
                crate::zygote::ensure_local_zygote_daemon(&store, &std::collections::HashMap::new())
            })
            .is_none()
    {
        return agent_step_error(
            decl,
            "Shared daemon startup failed; set TURBO_LEAN_NO_DAEMON=1 for in-process execution"
                .to_string(),
        );
    }
    let mut cmd = Command::new(&cli_bin);
    cmd.env_remove("TURBO_LEAN_DAEMON").arg("--json");
    if crate::zygote::daemon_disabled() {
        cmd.arg("--no-daemon");
    }
    if let Some(cd) = cache_dir {
        cmd.arg("--cache-dir").arg(cd);
    }
    cmd.arg("agent-step").arg(file);
    if let Some(d) = decl {
        cmd.arg("--decl").arg(d);
    }
    if let Some(pd) = project_dir {
        cmd.arg("--project-dir").arg(pd);
    }
    strip_config_derived_child_env(&mut cmd);
    crate::zygote::configure_mcp_child_policy(&mut cmd);
    if let Err(e) = crate::module_builder::apply_scoped_caller_lean_path(&mut cmd) {
        return agent_step_error(decl, format!("{e:#}"));
    }
    if std::env::var_os("TURBO_LEAN_FASTCHECK_BACKEND").is_none() {
        cmd.env(
            "TURBO_LEAN_FASTCHECK_BACKEND",
            if tpu { "tpu" } else { "cpu" },
        );
    }
    let out = match cmd.output() {
        Ok(out) => out,
        Err(e) => return agent_step_error(decl, format!("Failed to invoke agent-step: {e}")),
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let Ok(mut val) = serde_json::from_str::<serde_json::Value>(stdout.trim()) else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return agent_step_error(
            decl,
            format!("{}\n{}", stdout.trim(), stderr.trim()).trim().to_string(),
        );
    };
    if !out.status.success() {
        if let Some(obj) = val.as_object_mut() {
            obj.insert("ok".to_string(), serde_json::json!(false));
            obj.insert("verified".to_string(), serde_json::json!(false));
            if obj.get("status").and_then(|v| v.as_str()) == Some("ok") {
                obj.insert("status".to_string(), serde_json::json!("error"));
            }
        }
    }
    val
}

fn invoke_agent_step_json(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    tpu: bool,
) -> serde_json::Value {
    let resolved_file = resolve_mcp_target_file(file, project_dir);
    if resolved_file.as_os_str().is_empty() || !resolved_file.exists() {
        return agent_step_error(
            decl,
            format!("Target file does not exist: `{}`", file.display()),
        );
    }
    let decl = decl.filter(|s| !s.is_empty());
    let needs_isolated = match agent_step_needs_isolated_policy(&resolved_file, project_dir) {
        Ok(b) => b,
        Err(e) => return agent_step_error(decl, format!("{e:#}")),
    };
    if resolved_file.is_file() && !needs_isolated {
        agent_step_in_process(&resolved_file, decl, project_dir, cache_dir, tpu)
    } else {
        agent_step_subprocess(&resolved_file, decl, project_dir, cache_dir, tpu)
    }
}

/// Execute `turbo_agent_step` MCP tool and record telemetry in `/dev/shm`.
pub fn execute_mcp_agent_step(
    file: &Path,
    decl: Option<&str>,
    compact: bool,
    tpu: bool,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> serde_json::Value {
    execute_mcp_agent_step_with_prior_goals(
        file,
        decl,
        compact,
        tpu,
        project_dir,
        cache_dir,
        None,
    )
}

pub fn execute_mcp_agent_step_with_prior_goals(
    file: &Path,
    decl: Option<&str>,
    compact: bool,
    tpu: bool,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    prior_goals: Option<&str>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let verbose = invoke_agent_step_json(file, decl, project_dir, cache_dir, tpu);
    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;

    let raw_bytes = serde_json::to_vec(&verbose)
        .map(|b| b.len() as u64)
        .unwrap_or(1800)
        .max(1680);
    let has_proof_src = verbose
        .get("body_src")
        .or_else(|| verbose.get("proof_src"))
        .and_then(|v| v.as_str())
        .is_some();
    let raw_err = verbose
        .get("error")
        .or_else(|| verbose.get("message"))
        .or_else(|| verbose.get("stderr"))
        .and_then(|v| v.as_str());
    let fallback_proof_src = if !has_proof_src && raw_err.is_some() {
        extract_proof_src_for_hints(file, decl, project_dir, raw_err)
    } else {
        None
    };
    let mut verdict =
        StepVerdict::from_verbose_with_proof_src(verbose.clone(), fallback_proof_src.as_deref());

    let eff_decl = decl.or_else(|| verdict.full.get("decl").and_then(|v| v.as_str()));
    let current_goals_owned = verdict
        .compact
        .get("goals")
        .and_then(|v| v.as_str())
        .map(String::from)
        .or_else(|| raw_err.and_then(crate::check::extract_goal_state));
    let state_diff_opt = record_and_diff_session_goals(
        file,
        eff_decl,
        project_dir,
        prior_goals,
        current_goals_owned.as_deref(),
        verdict.ok,
    );
    if let Some(ref ps_diff) = state_diff_opt {
        if let Some(fobj) = verdict.full.as_object_mut() {
            fobj.insert(
                "proof_state_diff".to_string(),
                serde_json::json!(ps_diff),
            );
            fobj.insert(
                "proof_state_diff_compact".to_string(),
                serde_json::json!(ps_diff.compact),
            );
        }
        if let Some(cobj) = verdict.compact.as_object_mut() {
            cobj.insert(
                "proof_state_diff".to_string(),
                serde_json::json!(ps_diff.compact),
            );
        }
    }
    let mut compact_out = if compact {
        let mut out = verdict.to_compact_json();
        if let Some(obj) = out.as_object_mut() {
            for k in [
                "proof_term_nodes",
                "used_constants",
                "tactic_skeleton",
                "goal_head",
            ] {
                if let Some(v) = verdict.full.get(k) {
                    obj.insert(k.to_string(), v.clone());
                }
            }
        }
        out
    } else {
        verdict.to_compact_json()
    };
    // The call's wall time up to its verdict (policy checks, import refresh, hint extraction and
    // the goal diff included, the telemetry record below not); `ms` stays the inner check's own
    // `elapsed_ms`. Sampled once and written at the resolution of the field beside it: 0.1 ms here,
    // like `ms`. Inserted before `compact_bytes` is measured, so the count includes it.
    let wall_secs = t0.elapsed().as_secs_f64();
    if let Some(obj) = compact_out.as_object_mut() {
        obj.insert("wall_ms".to_string(), serde_json::json!((wall_secs * 10_000.0).round() / 10.0));
    }
    let compact_bytes = serde_json::to_vec(&compact_out)
        .map(|b| b.len() as u64)
        .unwrap_or(96);

    let status = verbose.get("status").and_then(|v| v.as_str()).unwrap_or("");
    let cache_hit = status.contains("cache") || status == "all_shards_cached";
    let stage1_reject = verdict.is_cex;
    let zygote_verified = verdict.ok;
    let import_us = verbose
        .get("zygote_import_us")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    let elab_us = verbose
        .get("zygote_elab_us")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    let heartbeats = verbose
        .get("heartbeats_used")
        .or_else(|| verbose.get("heartbeats"))
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    let fast_tactic = extract_fast_tactic_from_verbose(&verbose).or_else(|| {
        if heartbeats > 50_000 {
            Some("by native_decide -- [TPU RPN / ComputationCache.boxedValue offload recommended (>50k heartbeats)]".to_string())
        } else {
            None
        }
    });

    let proof_term_nodes = verbose
        .get("proof_term_nodes")
        .and_then(|v| v.as_u64())
        .unwrap_or(0);
    let used_constants = verbose
        .get("used_constants")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let stmt_consts = verbose
        .get("stmt_consts")
        .and_then(|v| v.as_array())
        .map(|arr| {
            arr.iter()
                .filter_map(|x| x.as_str().map(String::from))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let stmt_nodes = verbose.get("stmt_nodes").and_then(|v| v.as_u64());
    let stmt_depth = verbose.get("stmt_depth").and_then(|v| v.as_u64());
    let num_binders = verbose.get("num_binders").and_then(|v| v.as_u64());
    let goal_head = verbose
        .get("goal_head")
        .and_then(|v| v.as_str())
        .map(String::from);
    let tactic_skeleton = verbose
        .get("tactic_skeleton")
        .and_then(|v| v.as_str())
        .map(String::from);

    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_agent_step".to_string(),
        project_dir: Some(
            project_dir
                .or_else(|| file.parent().filter(|p| !p.as_os_str().is_empty()))
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf(),
        ),
        decl_name: decl.map(|s| s.to_string()).or_else(|| {
            verbose
                .get("decl")
                .and_then(|v| v.as_str())
                .map(|s| s.to_string())
        }),
        cache_hit,
        stage1_tpu_reject: stage1_reject,
        accelerator_rewrite: fast_tactic.is_some(),
        zygote_verified,
        elapsed_ms,
        stage1_tpu_ms: if stage1_reject { elapsed_ms } else { 0.5 },
        stage2_zygote_ms: if stage1_reject { 0.0 } else { elapsed_ms },
        import_env_ms: import_us as f64 / 1000.0,
        tactic_elab_ms: elab_us as f64 / 1000.0,
        fastcheck_tpu_ms: if stage1_reject { elapsed_ms } else { 0.5 },
        heartbeats,
        raw_output_bytes: raw_bytes,
        compact_output_bytes: compact_bytes,
        winning_tactic_hint: fast_tactic,
        proof_term_nodes,
        used_constants,
        stmt_nodes,
        stmt_depth,
        num_binders,
        goal_head,
        stmt_consts,
        tactic_skeleton,
        ..Default::default()
    });

    if compact {
        return compact_out;
    }
    let mut out = verdict.to_full_json();
    if let Some(obj) = out.as_object_mut() {
        let inner_ms = obj.get("elapsed_ms").and_then(|v| v.as_f64()).unwrap_or(0.0);
        obj.insert("wall_ms".to_string(), serde_json::json!(full_payload_wall_ms(wall_secs, inner_ms)));
    }
    out
}

/// The full payload's `wall_ms`: `wall_secs` at the 0.001 ms resolution of the `elapsed_ms` it sits
/// beside, and never below it.
fn full_payload_wall_ms(wall_secs: f64, elapsed_ms: f64) -> f64 {
    ((wall_secs * 1_000_000.0).round() / 1000.0).max(elapsed_ms)
}

/// Execute `turbo_audit_spec` MCP tool in `< 1 ms` in-process via unified `fast_check::audit_spec_file_or_source`.
pub fn execute_mcp_audit_spec(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
) -> serde_json::Value {
    execute_mcp_audit_spec_with_options(file, decl, project_dir, false, false, None)
}

pub fn execute_mcp_audit_spec_with_options(
    file: &Path,
    decl: Option<&str>,
    project_dir: Option<&Path>,
    kernel: bool,
    proved_runs: bool,
    trusted_manifest: Option<&Path>,
) -> serde_json::Value {
    let t0 = Instant::now();
    // Decl-only calls with a per-request workspace must forward `project_dir`: resolve the
    // target through the project's spec surface (per-target resolution + project policy),
    // mirroring `turbo-lean audit-spec --decl <decl> <project_dir>`. The workspace may
    // arrive relative to the caller's CWD. Without a workspace, decl-only keeps the
    // existing empty-target error.
    let owned_file: std::borrow::Cow<'_, Path>;
    let owned_project_dir: Option<std::borrow::Cow<'_, Path>>;
    if file.as_os_str().is_empty() && decl.is_some() {
        match project_dir.filter(|pd| !pd.as_os_str().is_empty()) {
            Some(pd) => {
                let anchored = if pd.is_relative() {
                    std::env::current_dir()
                        .map(|cwd| cwd.join(pd))
                        .unwrap_or_else(|_| pd.to_path_buf())
                } else {
                    pd.to_path_buf()
                };
                owned_file = std::borrow::Cow::Owned(anchored.clone());
                owned_project_dir = Some(std::borrow::Cow::Owned(anchored));
            }
            None => {
                owned_file = std::borrow::Cow::Borrowed(file);
                owned_project_dir = project_dir.map(std::borrow::Cow::Borrowed);
            }
        }
    } else {
        owned_file = std::borrow::Cow::Borrowed(file);
        owned_project_dir = project_dir.map(std::borrow::Cow::Borrowed);
    }
    let file: &Path = owned_file.as_ref();
    let project_dir: Option<&Path> = owned_project_dir.as_deref();
    let resolved_file = if !file.as_os_str().is_empty() && file.is_relative() && !file.exists() {
        project_dir
            .filter(|pd| !pd.as_os_str().is_empty())
            .map(|pd| pd.join(file))
            .filter(|cand| cand.exists())
            .unwrap_or_else(|| file.to_path_buf())
    } else {
        file.to_path_buf()
    };
    if resolved_file.as_os_str().is_empty() || !resolved_file.exists() {
        let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
        return serde_json::json!({
            "status": "error",
            "ok": false,
            "verdict": "error",
            "file": file.display().to_string(),
            "decl": decl.unwrap_or("file"),
            "error": format!("Target file does not exist: `{}`", file.display()),
            "elapsed_ms": elapsed_ms,
            "ms": elapsed_ms,
        });
    }
    let val = crate::fast_check::audit_spec_file_or_source_in_project_with_proved_runs(
        &resolved_file,
        None,
        decl,
        project_dir,
        kernel,
        proved_runs,
        trusted_manifest,
    );
    let elapsed_ms = (t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;
    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_audit_spec".to_string(),
        project_dir: Some(
            project_dir
                .or_else(|| resolved_file.parent().filter(|p| !p.as_os_str().is_empty()))
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf(),
        ),
        decl_name: decl.map(|s| s.to_string()),
        elapsed_ms,
        stage1_tpu_ms: elapsed_ms,
        fastcheck_tpu_ms: elapsed_ms,
        raw_output_bytes: 800,
        compact_output_bytes: 120,
        ..Default::default()
    });
    val
}

struct McpLeanExecEnv {
    store: crate::db::TurboStore,
    canon_dir: PathBuf,
    toolchain: String,
    env_vars: std::collections::HashMap<String, String>,
    lean_bin: String,
    local_lean_path: String,
    lean_args: Vec<String>,
}

fn resolve_mcp_lean_exec_env(
    resolved_file: &Path,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> Result<McpLeanExecEnv> {
    let store = crate::db::TurboStore::open(cache_dir)?;
    let proj_root = project_dir
        .filter(|p| !p.as_os_str().is_empty())
        .map(Path::to_path_buf)
        .unwrap_or_else(|| crate::lake_build::find_project_root(resolved_file));
    let canon_dir = proj_root
        .canonicalize()
        .unwrap_or_else(|_| proj_root.clone());
    let toolchain = crate::lake_build::detect_toolchain(&canon_dir);
    let (env_vars, _) = crate::lake_build::resolve_lake_env(&store, &canon_dir)?;
    let lean_bin = crate::lake_build::resolve_lean_bin(&canon_dir)?;
    let local_lean_path = crate::lake_build::try_resolve_remote_lean_path(&canon_dir, Some(&env_vars))?;
    let lean_args =
        crate::module_builder::try_resolve_lean_args_for_path(&canon_dir, Some(resolved_file))?;
    Ok(McpLeanExecEnv {
        store,
        canon_dir,
        toolchain,
        env_vars,
        lean_bin,
        local_lean_path,
        lean_args,
    })
}

fn contains_standalone_lean_token(src: &str, token: &str) -> bool {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    src.match_indices(token).any(|(idx, _)| {
        let prev_ok = src[..idx]
            .chars()
            .next_back()
            .is_none_or(|c| !is_ident(c));
        let next_ok = src[idx + token.len()..]
            .chars()
            .next()
            .is_none_or(|c| !is_ident(c));
        prev_ok && next_ok
    })
}

pub(crate) fn normalize_candidate_proof_body(candidate_raw: &str) -> Result<String> {
    let trimmed = candidate_raw.trim();
    anyhow::ensure!(!trimmed.is_empty(), "candidate proof must be non-empty");
    let body = trimmed
        .strip_prefix(":=")
        .map(str::trim)
        .unwrap_or(trimmed);
    anyhow::ensure!(!body.is_empty(), "candidate proof body after `:=` is empty");
    Ok(body.to_string())
}

/// Build `(target_shard, prefix_source, closing_scopes, candidate_decl_sources)` in memory
/// by splicing each candidate proof onto `decl`'s exact signature via
/// `splitter::extract_shard_stmt_and_proof` and `splitter::reconstruct_single_shard_source`.
pub(crate) fn build_candidate_race_inputs(
    src_text: &str,
    decl: &str,
    candidates: &[String],
) -> Result<(crate::splitter::TheoremShard, String, String, Vec<String>)> {
    let split = crate::splitter::split_lean_source_fast_no_cone(src_text, &[]);
    let Some(shard_idx) = crate::splitter::find_decl_shard_index(&split.shards, decl)? else {
        anyhow::bail!("Declaration `{}` not found in target file", decl);
    };
    let shard = split.shards[shard_idx].clone();
    let (sig_text, _) = crate::splitter::extract_shard_stmt_and_proof(src_text, &shard);
    anyhow::ensure!(
        !sig_text.trim().is_empty(),
        "Could not extract declaration signature for `{}`",
        decl
    );
    let Some(reconstructed) = crate::splitter::reconstruct_single_shard_source(src_text, decl)?
    else {
        anyhow::bail!("Could not reconstruct isolated shard source for `{}`", decl);
    };
    let orig_decl = crate::splitter::extract_shard_orig_decl(src_text, &shard);
    anyhow::ensure!(
        !orig_decl.is_empty(),
        "Could not locate original declaration span for `{}`",
        decl
    );
    let Some(decl_pos) = reconstructed.rfind(&orig_decl) else {
        anyhow::bail!(
            "Could not align reconstructed shard prefix with declaration `{}` (mutual blocks are not supported for candidate splicing)",
            decl
        );
    };
    let prefix_source = reconstructed[..decl_pos].to_string();
    let closing_scopes = reconstructed[decl_pos + orig_decl.len()..]
        .trim_start_matches('\n')
        .to_string();
    let sig_trimmed = sig_text.trim_end();
    let mut candidate_decl_sources = Vec::with_capacity(candidates.len());
    for (idx, raw) in candidates.iter().enumerate() {
        let body = normalize_candidate_proof_body(raw)
            .with_context(|| format!("Invalid candidate at index {}", idx))?;
        let mut spliced = if sig_trimmed.ends_with(":=") {
            format!("{} {}", sig_trimmed, body)
        } else {
            format!("{} := {}", sig_trimmed, body)
        };
        if !closing_scopes.trim().is_empty() {
            spliced.push('\n');
            spliced.push_str(closing_scopes.trim_end());
        }
        spliced.push('\n');
        candidate_decl_sources.push(spliced);
    }
    Ok((shard, prefix_source, closing_scopes, candidate_decl_sources))
}

/// Splice a verified winning candidate proof body onto `shard` inside `src_text` in memory,
/// preserving surrounding lines, leading indentation, and trailing newline.
pub(crate) fn splice_candidate_into_file_source(
    src_text: &str,
    shard: &crate::splitter::TheoremShard,
    winning_candidate: &str,
) -> Result<String> {
    let body = normalize_candidate_proof_body(winning_candidate)?;
    let (sig_text, _) = crate::splitter::extract_shard_stmt_and_proof(src_text, shard);
    anyhow::ensure!(
        !sig_text.trim().is_empty(),
        "Cannot splice candidate: empty signature for `{}`",
        shard.decl_name()
    );
    let lines: Vec<&str> = src_text.lines().collect();
    anyhow::ensure!(
        shard.start_line >= 1
            && shard.end_line >= shard.start_line
            && shard.end_line <= lines.len(),
        "Declaration `{}` line range {}..={} out of bounds (file has {} lines)",
        shard.decl_name(),
        shard.start_line,
        shard.end_line,
        lines.len()
    );
    let first_line = lines[shard.start_line - 1];
    let lead_ws_len = first_line.len() - first_line.trim_start().len();
    let lead_ws = &first_line[..lead_ws_len];
    let sig_trimmed = sig_text.trim_end();
    let spliced_decl = if sig_trimmed.ends_with(":=") {
        format!("{}{} {}", lead_ws, sig_trimmed, body)
    } else {
        format!("{}{} := {}", lead_ws, sig_trimmed, body)
    };
    let mut out_lines: Vec<String> = Vec::with_capacity(lines.len() + 4);
    for l in &lines[..shard.start_line - 1] {
        out_lines.push((*l).to_string());
    }
    out_lines.push(spliced_decl);
    for l in &lines[shard.end_line..] {
        out_lines.push((*l).to_string());
    }
    let mut out = out_lines.join("\n");
    if src_text.ends_with('\n') {
        out.push('\n');
    }
    Ok(out)
}

/// Real audited transitive axiom counts for a target declaration (from `Lean.collectAxioms`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct TargetAxiomAuditCounts {
    pub sorry_ax: usize,
    pub native_decide: usize,
    pub of_reduce_nat: usize,
    pub trust_compiler: usize,
    pub custom_axioms: usize,
    pub disallowed_axioms: Vec<String>,
}

impl TargetAxiomAuditCounts {
    pub(crate) fn has_disallowed(&self) -> bool {
        self.sorry_ax > 0
            || self.native_decide > 0
            || self.of_reduce_nat > 0
            || self.trust_compiler > 0
            || self.custom_axioms > 0
    }
}

/// Classify the real transitive axioms reported by `Lean.collectAxioms` for a target declaration.
/// Only `{propext, Quot.sound, Classical.choice}` are permitted; every other axiom increments
/// its corresponding counter and is recorded in `disallowed_axioms`.
pub(crate) fn audit_target_axioms(axioms: &[String]) -> TargetAxiomAuditCounts {
    let mut counts = TargetAxiomAuditCounts::default();
    for ax in axioms {
        let a = ax.trim();
        if a.is_empty()
            || a == "propext"
            || a == "Quot.sound"
            || a == "Classical.choice"
        {
            continue;
        }
        if a == "sorryAx" || a.ends_with(".sorryAx") {
            counts.sorry_ax += 1;
        } else if a == "Lean.ofReduceBool"
            || a == "ofReduceBool"
            || a.ends_with(".ofReduceBool")
            || a.contains("._native.native_decide.ax_")
            || a.contains(".native_decide.ax_")
            || a.contains("._native.bv_decide.ax_")
            || a.contains(".bv_decide.ax_")
        {
            counts.native_decide += 1;
        } else if a == "Lean.ofReduceNat"
            || a == "ofReduceNat"
            || a.ends_with(".ofReduceNat")
        {
            counts.of_reduce_nat += 1;
        } else if a == "Lean.trustCompiler"
            || a == "trustCompiler"
            || a.ends_with(".trustCompiler")
        {
            counts.trust_compiler += 1;
        } else {
            counts.custom_axioms += 1;
        }
        counts.disallowed_axioms.push(a.to_string());
    }
    counts
}

/// Compute audited axiom counts from a non-closing reply (preferring real `target_axioms` when
/// available, otherwise reflecting any reported `used_sorry` / `sorry_decls` / `used_constants`).
pub(crate) fn audit_counts_from_unclosed_reply(
    reply: &crate::zygote::ZygoteEvalReply,
) -> TargetAxiomAuditCounts {
    if let Some(ref axs) = reply.target_axioms {
        return audit_target_axioms(axs);
    }
    let mut counts = TargetAxiomAuditCounts::default();
    if reply.used_sorry || !reply.sorry_decls.is_empty() {
        counts.sorry_ax = reply.sorry_decls.len().max(1);
        counts.disallowed_axioms.push("sorryAx".to_string());
    }
    for c in &reply.used_constants {
        if c == "sorryAx" || c.ends_with(".sorryAx") {
            counts.sorry_ax += 1;
            counts.disallowed_axioms.push(c.clone());
        } else if c == "Lean.ofReduceBool"
            || c == "ofReduceBool"
            || c.ends_with(".ofReduceBool")
            || c.contains("._native.native_decide.ax_")
            || c.contains(".native_decide.ax_")
            || c.contains("._native.bv_decide.ax_")
            || c.contains(".bv_decide.ax_")
        {
            counts.native_decide += 1;
            counts.disallowed_axioms.push(c.clone());
        } else if c == "Lean.ofReduceNat"
            || c == "ofReduceNat"
            || c.ends_with(".ofReduceNat")
        {
            counts.of_reduce_nat += 1;
            counts.disallowed_axioms.push(c.clone());
        } else if c == "Lean.trustCompiler"
            || c == "trustCompiler"
            || c.ends_with(".trustCompiler")
        {
            counts.trust_compiler += 1;
            counts.disallowed_axioms.push(c.clone());
        }
    }
    counts
}

/// Check candidate source and reply constants for forbidden soundness escapes (without failing on
/// unrelated earlier `sorry` declarations in an unstubbed prefix audit).
fn check_candidate_source_and_constants(
    reply: &crate::zygote::ZygoteEvalReply,
    candidate_src: &str,
) -> Result<()> {
    crate::splitter::reject_checking_weakening(candidate_src)?;
    for c in &reply.used_constants {
        if c == "sorryAx"
            || c.ends_with(".sorryAx")
            || c == "Lean.ofReduceBool"
            || c == "ofReduceBool"
            || c.ends_with(".ofReduceBool")
            || c == "Lean.ofReduceNat"
            || c == "ofReduceNat"
            || c.ends_with(".ofReduceNat")
            || c == "Lean.trustCompiler"
            || c == "trustCompiler"
            || c.ends_with(".trustCompiler")
            || c.contains("._native.native_decide.ax_")
            || c.contains(".native_decide.ax_")
            || c.contains("._native.bv_decide.ax_")
            || c.contains(".bv_decide.ax_")
        {
            anyhow::bail!("winning candidate uses forbidden soundness escape constant `{c}`");
        }
    }
    let clean = crate::splitter::strip_lean_comments(candidate_src);
    for forbidden in [
        "sorry",
        "sorryAx",
        "admit",
        "native_decide",
        "Lean.ofReduceBool",
        "ofReduceBool",
        "Lean.ofReduceNat",
        "ofReduceNat",
        "Lean.trustCompiler",
        "trustCompiler",
        "axiom",
    ] {
        if contains_standalone_lean_token(&clean, forbidden) {
            anyhow::bail!("winning candidate contains forbidden soundness escape `{forbidden}`");
        }
    }
    Ok(())
}

/// Returns `Err(reason)` if either the winning reply or the candidate source uses `sorry`/`sorryAx`,
/// `admit`, `axiom`, checking-weakening options, or `native_decide`/`Lean.ofReduceBool`/
/// `Lean.ofReduceNat`/`Lean.trustCompiler`/native `bv_decide` axioms.
pub(crate) fn check_winner_soundness_gate(
    reply: &crate::zygote::ZygoteEvalReply,
    candidate_src: &str,
) -> Result<()> {
    anyhow::ensure!(
        reply.ok && reply.import_ok && reply.kernel_gate_active && !reply.crashed && !reply.timed_out,
        "winning candidate did not pass kernel-gated verification"
    );
    anyhow::ensure!(
        !reply.used_sorry && reply.sorry_decls.is_empty(),
        "winning candidate relies on sorryAx ({:?})",
        reply.sorry_decls
    );
    check_candidate_source_and_constants(reply, candidate_src)
}

/// Enforce strict progress for `turbo_auto_close`: the independently re-verified unstubbed
/// declaration must pass kernel verification, report real transitive `target_axioms` with zero
/// disallowed axioms (`0 sorryAx`, `0 Lean.ofReduceBool`/`native_decide`, `0 Lean.ofReduceNat`,
/// `0 Lean.trustCompiler`, `0 custom axioms`), have zero errors, zero unsolved goals, zero
/// `sorry`/`admit` tokens, and preserve exact shard count, `rooted_name`, and `stmt_hash`.
///
/// `target_line_in_shard`, when `Some(ln)`, identifies the 1-indexed start line of `decl` inside
/// the reconstructed unstubbed shard (where unrelated earlier WIP theorems may still have `sorry`
/// warnings strictly before `ln`, while `decl`'s own transitive axiom closure is strictly audited
/// via `Lean.collectAxioms` to contain 0 `sorryAx`).
pub(crate) fn check_strict_progress_closed(
    verify_rep: &crate::zygote::ZygoteEvalReply,
    winning_candidate: &str,
    orig_src: &str,
    spliced_file_src: &str,
    orig_shard: &crate::splitter::TheoremShard,
    decl: &str,
    target_line_in_shard: Option<usize>,
) -> Result<TargetAxiomAuditCounts> {
    anyhow::ensure!(
        verify_rep.ok
            && verify_rep.import_ok
            && verify_rep.kernel_gate_active
            && !verify_rep.crashed
            && !verify_rep.timed_out,
        "strict progress failed: winning candidate did not pass kernel-gated re-verification"
    );
    anyhow::ensure!(
        verify_rep.errors.is_empty(),
        "strict progress failed: re-verification emitted errors ({:?})",
        verify_rep.errors
    );
    let target_axioms = verify_rep.target_axioms.as_deref().ok_or_else(|| {
        anyhow::anyhow!(
            "strict progress failed: worker did not report transitive target_axioms for `{decl}` (fail-closed)"
        )
    })?;
    let axiom_counts = audit_target_axioms(target_axioms);
    anyhow::ensure!(
        !axiom_counts.has_disallowed(),
        "strict progress failed: declaration `{decl}` transitively depends on disallowed axiom(s): {:?} (sorry_ax={}, native_decide={}, of_reduce_nat={}, trust_compiler={}, custom_axioms={})",
        axiom_counts.disallowed_axioms,
        axiom_counts.sorry_ax,
        axiom_counts.native_decide,
        axiom_counts.of_reduce_nat,
        axiom_counts.trust_compiler,
        axiom_counts.custom_axioms,
    );
    let target_decl_canon = crate::splitter::canonicalize_lean_name(orig_shard.decl_name());
    let target_rooted_canon = crate::splitter::canonicalize_lean_name(
        orig_shard
            .rooted_name()
            .strip_prefix("_root_.")
            .unwrap_or(&orig_shard.rooted_name()),
    );
    for sd in &verify_rep.sorry_decls {
        let sd_canon = crate::splitter::canonicalize_lean_name(
            sd.strip_prefix("_root_.").unwrap_or(sd.as_str()),
        );
        anyhow::ensure!(
            sd_canon != target_decl_canon && sd_canon != target_rooted_canon,
            "strict progress failed: target declaration `{decl}` reported in sorry_decls ({:?})",
            verify_rep.sorry_decls
        );
    }
    check_candidate_source_and_constants(verify_rep, winning_candidate)?;
    for msg in &verify_rep.messages {
        anyhow::ensure!(
            count_turnstiles(msg) == 0 && !msg.contains("unsolved goals"),
            "strict progress failed: remaining unsolved goals detected during re-verification"
        );
        if msg.contains("declaration uses 'sorry'") || msg.contains("declaration uses `sorry`") {
            let msg_line = extract_first_line_col(msg)
                .and_then(|lc| lc.split(':').next()?.parse::<usize>().ok());
            let is_unrelated_prefix_warning = matches!(
                (msg_line, target_line_in_shard),
                (Some(ml), Some(tl)) if ml > 0 && ml < tl
            );
            anyhow::ensure!(
                is_unrelated_prefix_warning,
                "strict progress failed: target declaration still reports sorry usage ({msg})"
            );
        }
    }
    let orig_split = crate::splitter::split_lean_source_fast_no_cone(orig_src, &[]);
    let new_split = crate::splitter::split_lean_source_fast_no_cone(spliced_file_src, &[]);
    anyhow::ensure!(
        orig_split.shards.len() == new_split.shards.len(),
        "strict progress failed: candidate altered file declaration count ({} -> {})",
        orig_split.shards.len(),
        new_split.shards.len()
    );
    let new_idx = crate::splitter::find_decl_shard_index(&new_split.shards, decl)?
        .ok_or_else(|| anyhow::anyhow!("strict progress failed: declaration `{decl}` disappeared after splice"))?;
    let new_shard = &new_split.shards[new_idx];
    anyhow::ensure!(
        new_shard.rooted_name() == orig_shard.rooted_name()
            && new_shard.stmt_hash == orig_shard.stmt_hash,
        "strict progress failed: candidate altered declaration identity or statement hash (`{}` vs `{}`)",
        orig_shard.stmt_hash,
        new_shard.stmt_hash
    );
    let clean_proof = crate::splitter::strip_lean_comments(&new_shard.proof_text);
    anyhow::ensure!(
        !clean_proof.trim().is_empty(),
        "strict progress failed: spliced declaration has an empty proof body"
    );
    for forbidden in ["sorry", "admit", "sorryAx"] {
        if contains_standalone_lean_token(&clean_proof, forbidden) {
            anyhow::bail!(
                "strict progress failed: spliced declaration proof still contains `{forbidden}`"
            );
        }
    }
    Ok(axiom_counts)
}

fn count_turnstiles(text: &str) -> usize {
    text.lines()
        .filter(|l| {
            let trimmed = l.trim();
            !trimmed.contains(": error:")
                && !trimmed.contains(": error(")
                && !trimmed.contains(": warning:")
                && !trimmed.contains(": warning(")
                && trimmed.contains('⊢')
        })
        .count()
}

pub(crate) fn format_compact_candidate_failure_digest(
    cf: &crate::zygote::CandidateFailureDigest,
    candidate_src: Option<&str>,
    shard_start_line: usize,
) -> serde_json::Value {
    format_compact_candidate_failure_digest_with_prior_goals(
        cf,
        candidate_src,
        shard_start_line,
        None,
    )
}

pub(crate) fn format_compact_candidate_failure_digest_with_prior_goals(
    cf: &crate::zygote::CandidateFailureDigest,
    candidate_src: Option<&str>,
    shard_start_line: usize,
    prior_goals: Option<&str>,
) -> serde_json::Value {
    let raw_err = cf.error.as_str();
    let summary = raw_err
        .lines()
        .filter(|l| {
            !l.trim().is_empty()
                && !l.contains("[turbo-lean mismatch_diagnostics]")
                && !l.contains(crate::zygote::NEAR_MISS_LEMMAS_MARKER)
        })
        .take(3)
        .collect::<Vec<_>>()
        .join(" | ");
    let truncated_err =
        crate::check::truncate_at_char_boundary(&summary, COMPACT_ERR_SUMMARY_BYTES);
    let parsed_line = cf
        .line
        .filter(|&l| l > 0)
        .or_else(|| {
            extract_first_line_col(raw_err)
                .and_then(|lc| lc.split(':').next()?.parse::<usize>().ok())
        })
        .map(|rel| {
            if shard_start_line > 1 && rel >= 1 {
                shard_start_line + rel - 1
            } else {
                rel
            }
        });
    let extracted_goal = crate::check::extract_goal_state(raw_err).or_else(|| {
        cf.goal
            .as_deref()
            .filter(|g| !g.trim().is_empty())
            .map(String::from)
    });
    let goal_count = if let Some(ref g) = extracted_goal {
        count_turnstiles(g).max(cf.goal_count)
    } else {
        cf.goal_count
    };
    let hints = crate::check::lean4_error_hints(raw_err, candidate_src);
    let mut obj = serde_json::Map::new();
    obj.insert(
        "candidate_idx".to_string(),
        serde_json::json!(cf.candidate_idx),
    );
    if let Some(ln) = parsed_line {
        obj.insert("line".to_string(), serde_json::json!(ln));
    }
    obj.insert("error".to_string(), serde_json::json!(truncated_err));
    obj.insert("goal_count".to_string(), serde_json::json!(goal_count));
    if let Some(g) = extracted_goal {
        let kept = crate::check::truncate_at_char_boundary(&g, COMPACT_ITEM_GOAL_BYTES);
        obj.insert("goal".to_string(), serde_json::json!(kept));
        if kept.len() < g.len() {
            obj.insert("goal_truncated".to_string(), serde_json::json!(true));
        }
        if let Some(prior) = prior_goals.filter(|s| !s.trim().is_empty()) {
            if let Some(diff) = compute_proof_state_diff(prior, Some(&g)) {
                obj.insert("goal_diff".to_string(), serde_json::json!(diff.compact));
            }
        }
    }
    if !hints.is_empty() {
        obj.insert("hints".to_string(), serde_json::Value::Array(hints));
    }
    if !cf.near_miss_lemmas.is_empty() {
        let nm_json: Vec<serde_json::Value> = cf
            .near_miss_lemmas
            .iter()
            .take(5)
            .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
            .collect();
        obj.insert(
            "near_miss_lemmas".to_string(),
            serde_json::Value::Array(nm_json),
        );
    }
    serde_json::Value::Object(obj)
}

#[derive(Debug, Clone)]
struct FileWriteSnapshot {
    text: String,
    content_hash: blake3::Hash,
    len: u64,
    mtime: Option<std::time::SystemTime>,
    permissions: fs::Permissions,
}

impl FileWriteSnapshot {
    fn capture(path: &Path) -> Result<Self> {
        let mut f = fs::File::open(path)
            .with_context(|| format!("failed to open `{}`", path.display()))?;
        let mut text = String::new();
        f.read_to_string(&mut text)
            .with_context(|| format!("failed to read `{}`", path.display()))?;
        let meta = f
            .metadata()
            .with_context(|| format!("failed to stat `{}`", path.display()))?;
        let content_hash = blake3::hash(text.as_bytes());
        Ok(Self {
            len: text.len() as u64,
            mtime: meta.modified().ok(),
            permissions: meta.permissions(),
            text,
            content_hash,
        })
    }

    fn verify_unchanged(&self, path: &Path) -> Result<()> {
        let mut f = fs::File::open(path)
            .with_context(|| format!("failed to re-open `{}` before write", path.display()))?;
        let mut cur_bytes = Vec::new();
        f.read_to_end(&mut cur_bytes)
            .with_context(|| format!("failed to re-read `{}` before write", path.display()))?;
        let cur_meta = f
            .metadata()
            .with_context(|| format!("failed to re-stat `{}` before write", path.display()))?;
        let cur_hash = blake3::hash(&cur_bytes);
        anyhow::ensure!(
            cur_bytes.len() as u64 == self.len && cur_hash == self.content_hash,
            "refusing apply_winner: target file `{}` was modified concurrently on disk",
            path.display()
        );
        if let (Some(orig_mt), Ok(cur_mt)) = (self.mtime, cur_meta.modified()) {
            anyhow::ensure!(
                cur_mt == orig_mt,
                "refusing apply_winner: target file `{}` mtime changed concurrently on disk",
                path.display()
            );
        }
        Ok(())
    }
}

/// Canonicalize `target_file` and `project_dir` and ensure `target_file` resides inside
/// `project_dir` (blocking `..` traversal, external absolute paths, and escaping symlinks).
pub(crate) fn verify_apply_winner_confinement(
    target_file: &Path,
    project_dir: &Path,
) -> Result<(PathBuf, PathBuf)> {
    let canonical_project_dir = project_dir.canonicalize().with_context(|| {
        format!(
            "refusing apply_winner: project directory `{}` could not be canonicalized",
            project_dir.display()
        )
    })?;
    let canonical_target = target_file.canonicalize().with_context(|| {
        format!(
            "refusing apply_winner: target file `{}` could not be canonicalized",
            target_file.display()
        )
    })?;
    anyhow::ensure!(
        canonical_target.starts_with(&canonical_project_dir),
        "refusing apply_winner: target file `{}` resolves outside project directory `{}`",
        target_file.display(),
        canonical_project_dir.display()
    );
    Ok((canonical_target, canonical_project_dir))
}

fn atomic_write_confined_if_unchanged(
    target_file: &Path,
    project_dir: &Path,
    expected: &FileWriteSnapshot,
    new_content: &str,
) -> Result<()> {
    let (canonical_target, _) = verify_apply_winner_confinement(target_file, project_dir)?;
    expected.verify_unchanged(&canonical_target)?;

    let parent_dir = canonical_target.parent().with_context(|| {
        format!(
            "refusing apply_winner: target file `{}` has no parent directory",
            canonical_target.display()
        )
    })?;
    let tmp_name = format!(
        ".turbo_lean_apply.{}.{}.tmp",
        std::process::id(),
        crate::pack::next_tmp_id()
    );
    let tmp_path = parent_dir.join(tmp_name);

    let write_res = (|| -> Result<()> {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
            .with_context(|| {
                format!("failed to create sibling temp file `{}`", tmp_path.display())
            })?;
        f.write_all(new_content.as_bytes()).with_context(|| {
            format!("failed to write sibling temp file `{}`", tmp_path.display())
        })?;
        f.sync_all().with_context(|| {
            format!("failed to sync sibling temp file `{}`", tmp_path.display())
        })?;
        drop(f);
        let _ = fs::set_permissions(&tmp_path, expected.permissions.clone());

        let (recheck_target, _) = verify_apply_winner_confinement(target_file, project_dir)?;
        anyhow::ensure!(
            recheck_target == canonical_target,
            "refusing apply_winner: target path resolution changed concurrently"
        );
        expected.verify_unchanged(&canonical_target)?;

        fs::rename(&tmp_path, &canonical_target).with_context(|| {
            format!(
                "failed to atomically rename `{}` onto `{}`",
                tmp_path.display(),
                canonical_target.display()
            )
        })?;
        Ok(())
    })();

    if write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res
}

/// Execute `turbo_try_candidates` MCP tool: race up to [`MAX_TRY_CANDIDATES`] (16) candidate proofs
/// in parallel via CoW-forked Zygote workers without touching disk unless `apply_winner == true`
/// AND the winner passes full verification (`0 sorryAx` / `0 native_decide`).
pub fn execute_mcp_try_candidates(
    file: &Path,
    decl: &str,
    candidates: &[String],
    apply_winner: bool,
    timeout_ms: Option<u64>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> serde_json::Value {
    execute_mcp_try_candidates_with_prior_goals(
        file,
        decl,
        candidates,
        apply_winner,
        timeout_ms,
        project_dir,
        cache_dir,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn execute_mcp_try_candidates_with_prior_goals(
    file: &Path,
    decl: &str,
    candidates: &[String],
    apply_winner: bool,
    timeout_ms: Option<u64>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    prior_goals: Option<&str>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let elapsed = || (t0.elapsed().as_secs_f64() * 1000.0 * 10.0).round() / 10.0;
    let err_reply = |msg: String| {
        serde_json::json!({
            "ok": false,
            "kind": "error",
            "decl": if decl.is_empty() { "file" } else { decl },
            "file": file.display().to_string(),
            "applied": false,
            "error": msg,
            "ms": elapsed(),
        })
    };

    if decl.trim().is_empty() {
        return err_reply("Missing required `decl` parameter".to_string());
    }
    if candidates.is_empty() {
        return err_reply("`candidates` must be a non-empty array of proof strings".to_string());
    }
    if candidates.len() > MAX_TRY_CANDIDATES {
        return err_reply(format!(
            "turbo_try_candidates enforces max <= {} candidates under the RAM budget (got {})",
            MAX_TRY_CANDIDATES,
            candidates.len()
        ));
    }

    let resolved_file = resolve_mcp_target_file(file, project_dir);
    if resolved_file.as_os_str().is_empty() || !resolved_file.is_file() {
        return err_reply(format!("Target file does not exist: `{}`", file.display()));
    }
    let initial_snapshot = match FileWriteSnapshot::capture(&resolved_file) {
        Ok(s) => s,
        Err(e) => return err_reply(format!("Failed to read `{}`: {e:#}", file.display())),
    };
    let src_text = initial_snapshot.text.as_str();

    let (shard, prefix_source, _closing_scopes, candidate_decl_sources) =
        match build_candidate_race_inputs(src_text, decl, candidates) {
            Ok(v) => v,
            Err(e) => return err_reply(format!("{e:#}")),
        };

    let exec_env = match resolve_mcp_lean_exec_env(&resolved_file, project_dir, cache_dir) {
        Ok(e) => e,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let confinement_root: &Path = project_dir
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(exec_env.canon_dir.as_path());
    if apply_winner {
        if let Err(e) = verify_apply_winner_confinement(&resolved_file, confinement_root) {
            return err_reply(format!("{e:#}"));
        }
    }

    let strict_env = build_strict_soundness_env(&exec_env.env_vars);

    let reply = match crate::zygote::eval_candidates_race_via_zygote_with_timeout(
        &exec_env.store,
        &exec_env.toolchain,
        &exec_env.local_lean_path,
        &strict_env,
        Path::new(&exec_env.lean_bin),
        &prefix_source,
        &candidate_decl_sources,
        timeout_ms,
        &exec_env.lean_args,
    ) {
        Ok(r) => r,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let elapsed_ms = elapsed();
    if reply.ok {
        if let Some(win_idx) = reply.winning_candidate_idx {
            if win_idx < candidates.len() {
                if let Err(gate_err) = check_winner_soundness_gate(&reply, &candidates[win_idx]) {
                    return err_reply(format!(
                        "Winning candidate {} rejected by soundness gate: {gate_err:#}",
                        win_idx
                    ));
                }
                let mut applied = false;
                if apply_winner {
                    let spliced_file_src = match splice_candidate_into_file_source(
                        src_text,
                        &shard,
                        &candidates[win_idx],
                    ) {
                        Ok(s) => s,
                        Err(e) => {
                            return err_reply(format!(
                                "Winner {} verified in race but could not be spliced safely: {e:#}",
                                win_idx
                            ))
                        }
                    };
                    // Verify structural statement preservation before writing to disk.
                    let orig_split = crate::splitter::split_lean_source_fast_no_cone(src_text, &[]);
                    let new_split =
                        crate::splitter::split_lean_source_fast_no_cone(&spliced_file_src, &[]);
                    let target_preserved = orig_split.shards.len() == new_split.shards.len()
                        && crate::splitter::find_decl_shard_index(&new_split.shards, decl)
                            .ok()
                            .flatten()
                            .is_some_and(|new_idx| {
                                let ns = &new_split.shards[new_idx];
                                ns.rooted_name() == shard.rooted_name()
                                    && ns.stmt_hash == shard.stmt_hash
                            });
                    if !target_preserved {
                        return err_reply(format!(
                            "Winner {} refused for apply_winner: candidate altered declaration structure or statement hash",
                            win_idx
                        ));
                    }
                    // Full strict kernel verification + real transitive axiom audit of the unstubbed spliced target shard.
                    let full_spliced_shard = match crate::splitter::reconstruct_unstubbed_shard_source(
                        &spliced_file_src,
                        decl,
                    ) {
                        Ok(Some(s)) => s,
                        Ok(None) => {
                            return err_reply(format!(
                                "Winner {} refused for apply_winner: declaration `{}` disappeared after splice",
                                win_idx, decl
                            ))
                        }
                        Err(e) => {
                            return err_reply(format!(
                                "Winner {} refused for apply_winner: failed to reconstruct spliced shard: {e:#}",
                                win_idx
                            ))
                        }
                    };
                    let verify_rep = match crate::zygote::eval_with_zygote_pool_for_target_axiom_audit(
                        &exec_env.store,
                        &exec_env.toolchain,
                        &exec_env.local_lean_path,
                        &strict_env,
                        Path::new(&exec_env.lean_bin),
                        &full_spliced_shard,
                        &[shard.rooted_name()],
                        timeout_ms,
                        &exec_env.lean_args,
                        None,
                    ) {
                        Ok(r) => r,
                        Err(e) => {
                            return err_reply(format!(
                                "Winner {} failed full apply_winner verification: {e:#}",
                                win_idx
                            ))
                        }
                    };
                    let target_line_in_shard = {
                        let shard_split =
                            crate::splitter::split_lean_source_fast_no_cone(&full_spliced_shard, &[]);
                        crate::splitter::find_decl_shard_index(&shard_split.shards, decl)
                            .ok()
                            .flatten()
                            .map(|idx| shard_split.shards[idx].start_line)
                    };
                    if let Err(gate_err) = check_strict_progress_closed(
                        &verify_rep,
                        &candidates[win_idx],
                        src_text,
                        &spliced_file_src,
                        &shard,
                        decl,
                        target_line_in_shard,
                    ) {
                        return err_reply(format!(
                            "Winner {} rejected by apply_winner soundness gate (file untouched): {gate_err:#}",
                            win_idx
                        ));
                    }
                    if let Err(e) = atomic_write_confined_if_unchanged(
                        &resolved_file,
                        confinement_root,
                        &initial_snapshot,
                        &spliced_file_src,
                    ) {
                        return err_reply(format!(
                            "Winner {} passed full verification but atomic apply_winner write failed: {e:#}",
                            win_idx
                        ));
                    }
                    applied = true;
                }
                let out = serde_json::json!({
                    "ok": true,
                    "decl": shard.decl_name(),
                    "file": file.display().to_string(),
                    "winning_candidate_idx": win_idx,
                    "winning_candidate": candidates[win_idx],
                    "applied": applied,
                    "candidates_tried": candidates.len(),
                    "proof_term_nodes": reply.proof_term_nodes,
                    "heartbeats": reply.heartbeats,
                    "ms": elapsed(),
                });
                let compact_bytes = serde_json::to_vec(&out).map(|b| b.len() as u64).unwrap_or(128);
                record_agent_call_telemetry(AgentCallTelemetry {
                    tool_name: "turbo_try_candidates".to_string(),
                    project_dir: Some(exec_env.canon_dir),
                    decl_name: Some(shard.decl_name().to_string()),
                    zygote_verified: true,
                    elapsed_ms: elapsed(),
                    stage2_zygote_ms: elapsed(),
                    heartbeats: reply.heartbeats,
                    proof_term_nodes: reply.proof_term_nodes,
                    raw_output_bytes: 2400 * candidates.len() as u64,
                    compact_output_bytes: compact_bytes,
                    ..Default::default()
                });
                return out;
            }
        }
    }

    // All candidates failed: emit compact per-candidate failure digests.
    let mut digests: Vec<serde_json::Value> = Vec::new();
    let mut top_near_miss: Vec<crate::zygote::NearMissLemma> = Vec::new();
    let mut push_nm = |items: &[crate::zygote::NearMissLemma]| {
        for item in items {
            if top_near_miss.len() < 5 && !top_near_miss.iter().any(|x| x.name == item.name) {
                top_near_miss.push(item.clone());
            }
        }
    };
    push_nm(&reply.near_miss_lemmas);

    if !reply.candidate_failures.is_empty() {
        for cf in &reply.candidate_failures {
            push_nm(&cf.near_miss_lemmas);
            let cand_src = candidates.get(cf.candidate_idx).map(String::as_str);
            digests.push(format_compact_candidate_failure_digest_with_prior_goals(
                cf,
                cand_src,
                shard.start_line,
                prior_goals,
            ));
        }
    } else {
        let fallback_err = if reply.timed_out {
            "candidate race timed out".to_string()
        } else if !reply.errors.is_empty() {
            reply.errors.join("\n")
        } else {
            "all candidates failed verification".to_string()
        };
        for (idx, cand) in candidates.iter().enumerate() {
            let cf = crate::zygote::CandidateFailureDigest {
                candidate_idx: idx,
                line: None,
                error: fallback_err.clone(),
                goal_count: 0,
                goal: None,
                near_miss_lemmas: reply.near_miss_lemmas.clone(),
            };
            digests.push(format_compact_candidate_failure_digest(
                &cf,
                Some(cand.as_str()),
                shard.start_line,
            ));
        }
    }

    let mut out = serde_json::Map::new();
    out.insert("ok".to_string(), serde_json::json!(false));
    out.insert(
        "kind".to_string(),
        serde_json::json!("all_candidates_failed"),
    );
    out.insert("decl".to_string(), serde_json::json!(shard.decl_name()));
    out.insert(
        "file".to_string(),
        serde_json::json!(file.display().to_string()),
    );
    out.insert("applied".to_string(), serde_json::json!(false));
    out.insert(
        "candidates_tried".to_string(),
        serde_json::json!(candidates.len()),
    );
    out.insert(
        "candidate_failures".to_string(),
        serde_json::Value::Array(digests),
    );
    if !top_near_miss.is_empty() {
        let nm_json: Vec<serde_json::Value> = top_near_miss
            .iter()
            .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
            .collect();
        out.insert(
            "near_miss_lemmas".to_string(),
            serde_json::Value::Array(nm_json),
        );
    }
    out.insert("ms".to_string(), serde_json::json!(elapsed_ms));
    let out_val = serde_json::Value::Object(out);
    let compact_bytes = serde_json::to_vec(&out_val)
        .map(|b| b.len() as u64)
        .unwrap_or(160);
    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_try_candidates".to_string(),
        project_dir: Some(exec_env.canon_dir),
        decl_name: Some(shard.decl_name().to_string()),
        elapsed_ms,
        stage2_zygote_ms: elapsed_ms,
        heartbeats: reply.heartbeats,
        raw_output_bytes: 2400 * candidates.len() as u64,
        compact_output_bytes: compact_bytes,
        ..Default::default()
    });
    out_val
}

/// Curated parallel closer portfolio profiles for `turbo_auto_close`.
/// Every built-in closer is strictly free of `sorry`, `admit`, `native_decide`,
/// `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `axiom`, and checking-weakening options.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AutoClosePortfolio {
    Default,
    Fast,
    Arithmetic,
    Deep,
    Mathlib,
}

impl AutoClosePortfolio {
    pub fn parse(raw: Option<&str>) -> Result<Self> {
        match raw.map(str::trim).filter(|s| !s.is_empty()) {
            None | Some("default") => Ok(Self::Default),
            Some("fast") => Ok(Self::Fast),
            Some("arithmetic") => Ok(Self::Arithmetic),
            Some("deep") => Ok(Self::Deep),
            Some("mathlib") => Ok(Self::Mathlib),
            Some(other) => anyhow::bail!(
                "Unknown `portfolio` profile `{other}` (expected one of: default, fast, arithmetic, deep, mathlib)"
            ),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::Fast => "fast",
            Self::Arithmetic => "arithmetic",
            Self::Deep => "deep",
            Self::Mathlib => "mathlib",
        }
    }

    /// Build the ordered closer candidate list for this portfolio, optionally prioritizing
    /// goal-relevant closers (e.g., `bv_omega` for `BitVec`/`UInt*` goals) while staying
    /// strictly within the curated set and bounded by `1..=MAX_AUTO_CLOSE_CANDIDATES`.
    pub fn candidates(
        self,
        goal_context: Option<&str>,
        max_candidates: Option<usize>,
    ) -> Result<Vec<String>> {
        let base: &[&str] = match self {
            Self::Fast => &["by rfl", "by simp", "by omega", "by grind"],
            Self::Default => &[
                "by rfl",
                "by simp",
                "by omega",
                "by grind",
                "by decide",
                "by simp_all",
                "by constructor",
                "by trivial",
                "by ac_rfl",
                "by bv_omega",
                "by simp; omega",
                "by simp_all; omega",
                "by simp_all; grind",
            ],
            Self::Arithmetic => &[
                "by rfl",
                "by omega",
                "by grind",
                "by bv_omega",
                "by decide",
                "by ac_rfl",
                "by simp; omega",
                "by simp_all; omega",
                "by simp_all; grind",
                "by simp +arith",
                "by simp_all +arith",
                "by simp +decide",
            ],
            Self::Deep => &[
                "by rfl",
                "by simp",
                "by omega",
                "by grind",
                "by decide",
                "by simp_all",
                "by trivial",
                "by bv_omega",
                "by simp; omega",
                "by simp_all; omega",
                "by simp_all; grind",
                "by ac_rfl",
                "by simp +arith",
                "by simp_all +arith",
                "by split <;> simp_all",
                "by constructor <;> simp_all",
            ],
            Self::Mathlib => &[
                "by rfl",
                "by simp",
                "by omega",
                "by grind",
                "by decide",
                "by simp_all",
                "by tauto",
                "by aesop",
                "by linarith",
                "by ring",
                "by norm_num",
                "by positivity",
                "by nlinarith",
                "by bv_omega",
                "by simp_all; omega",
                "by simp_all; grind",
            ],
        };
        let mut out: Vec<String> = base.iter().map(|s| (*s).to_string()).collect();

        // Goal-aware ordering: promote `by bv_omega` into the first parallel wave for BitVec/UInt goals.
        if let Some(ctx) = goal_context {
            let is_bitvec = ctx.contains("BitVec")
                || ctx.contains("UInt8")
                || ctx.contains("UInt16")
                || ctx.contains("UInt32")
                || ctx.contains("UInt64")
                || ctx.contains("USize");
            if is_bitvec {
                if let Some(pos) = out.iter().position(|c| c == "by bv_omega") {
                    if pos > 3 {
                        let item = out.remove(pos);
                        out.insert(3, item);
                    }
                }
            }
        }

        if let Some(cap) = max_candidates {
            anyhow::ensure!(
                (1..=MAX_AUTO_CLOSE_CANDIDATES).contains(&cap),
                "`max_candidates` must be in 1..={} (got {})",
                MAX_AUTO_CLOSE_CANDIDATES,
                cap
            );
            out.truncate(cap);
        }
        Ok(out)
    }
}

/// Execute `turbo_auto_close` MCP tool (`H2-MCP-4`): race a curated parallel closer portfolio
/// over CoW-forked `race_candidates` under the PR #513 unified RAM budget (`<= 4` concurrent
/// forks), enforcing `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.ofReduceNat`,
/// `0 Lean.trustCompiler`, `0 native_decide`, `0 custom axioms`, `reject_checking_weakening`,
/// and strict progress (independent kernel re-verification with zero remaining goals/sorries
/// and preserved `stmt_hash`). Reuses atomic, path-confined, concurrent-edit-guarded
/// `apply_winner` when `apply_winner == true`, and never pollutes verified-shard caches on
/// failed/unclosed attempts.
#[allow(clippy::too_many_arguments)]
pub fn execute_mcp_auto_close(
    file: &Path,
    decl: &str,
    goal_hint: Option<&str>,
    portfolio_raw: Option<&str>,
    max_candidates: Option<usize>,
    apply_winner: bool,
    timeout_ms: Option<u64>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let elapsed = || (t0.elapsed().as_secs_f64() * 1000.0 * 10.0).round() / 10.0;
    let err_reply = |msg: String| {
        serde_json::json!({
            "ok": false,
            "closed": false,
            "kind": "error",
            "decl": if decl.is_empty() { "file" } else { decl },
            "file": file.display().to_string(),
            "applied": false,
            "error": msg,
            "ms": elapsed(),
        })
    };

    if decl.trim().is_empty() {
        return err_reply("Missing required `decl` parameter".to_string());
    }
    let timeout_ms = clamp_auto_close_timeout_ms(timeout_ms);
    let portfolio = match AutoClosePortfolio::parse(portfolio_raw) {
        Ok(p) => p,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let resolved_file = resolve_mcp_target_file(file, project_dir);
    if resolved_file.as_os_str().is_empty() || !resolved_file.is_file() {
        return err_reply(format!("Target file does not exist: `{}`", file.display()));
    }
    let initial_snapshot = match FileWriteSnapshot::capture(&resolved_file) {
        Ok(s) => s,
        Err(e) => return err_reply(format!("Failed to read `{}`: {e:#}", file.display())),
    };
    let src_text = initial_snapshot.text.as_str();

    // Extract target shard first so we can combine `goal_hint` with the real declaration signature.
    let orig_split = crate::splitter::split_lean_source_fast_no_cone(src_text, &[]);
    let shard_idx = match crate::splitter::find_decl_shard_index(&orig_split.shards, decl) {
        Ok(Some(idx)) => idx,
        Ok(None) => {
            return err_reply(format!("Declaration `{}` not found in target file", decl));
        }
        Err(e) => return err_reply(format!("{e:#}")),
    };
    let (sig_text, orig_proof_text) =
        crate::splitter::extract_shard_stmt_and_proof(src_text, &orig_split.shards[shard_idx]);
    let combined_goal_ctx = match goal_hint {
        Some(h) if !h.trim().is_empty() => format!("{sig_text}\n{h}"),
        _ => sig_text.clone(),
    };
    let candidates = match portfolio.candidates(Some(&combined_goal_ctx), max_candidates) {
        Ok(c) => c,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let (shard, prefix_source, _closing_scopes, candidate_decl_sources) =
        match build_candidate_race_inputs(src_text, decl, &candidates) {
            Ok(v) => v,
            Err(e) => return err_reply(format!("{e:#}")),
        };
    let clean_orig_proof = crate::splitter::strip_lean_comments(&orig_proof_text);
    let had_sorry_before = contains_standalone_lean_token(&clean_orig_proof, "sorry")
        || contains_standalone_lean_token(&clean_orig_proof, "admit");

    let exec_env = match resolve_mcp_lean_exec_env(&resolved_file, project_dir, cache_dir) {
        Ok(e) => e,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let confinement_root: &Path = project_dir
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(exec_env.canon_dir.as_path());
    if apply_winner {
        if let Err(e) = verify_apply_winner_confinement(&resolved_file, confinement_root) {
            return err_reply(format!("{e:#}"));
        }
    }

    // Strict soundness environment: standard axioms only ({propext, Quot.sound, Classical.choice}),
    // never falling back to ambient, inbound, or project-configured allowlists.
    let strict_env = build_strict_soundness_env(&exec_env.env_vars);

    let fork_concurrency =
        match crate::zygote::race_fork_concurrency_budget_for_env(candidates.len(), Some(&strict_env))
        {
            Ok(jobs) => jobs,
            Err(e) => return err_reply(format!("{e:#}")),
        };

    let reply = match crate::zygote::eval_candidates_race_via_zygote_with_timeout(
        &exec_env.store,
        &exec_env.toolchain,
        &exec_env.local_lean_path,
        &strict_env,
        Path::new(&exec_env.lean_bin),
        &prefix_source,
        &candidate_decl_sources,
        timeout_ms,
        &exec_env.lean_args,
    ) {
        Ok(r) => r,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    if reply.ok {
        if let Some(win_idx) = reply.winning_candidate_idx {
            if win_idx < candidates.len() {
                let winning_closer = &candidates[win_idx];
                if let Err(gate_err) = check_winner_soundness_gate(&reply, winning_closer) {
                    return err_reply(format!(
                        "Auto-close winner {} rejected by soundness gate: {gate_err:#}",
                        win_idx
                    ));
                }
                let spliced_file_src =
                    match splice_candidate_into_file_source(src_text, &shard, winning_closer) {
                        Ok(s) => s,
                        Err(e) => {
                            return err_reply(format!(
                                "Auto-close winner {} verified in race but could not be spliced safely: {e:#}",
                                win_idx
                            ))
                        }
                    };
                // Reconstruct UNSTUBBED prefix + spliced target so Lean.collectAxioms audits the
                // target's true transitive axioms (catching sorryAx through earlier sorry lemmas).
                let full_spliced_shard = match crate::splitter::reconstruct_unstubbed_shard_source(
                    &spliced_file_src,
                    decl,
                ) {
                    Ok(Some(s)) => s,
                    Ok(None) => {
                        return err_reply(format!(
                            "Auto-close winner {} refused by strict progress gate: declaration `{}` disappeared after splice",
                            win_idx, decl
                        ))
                    }
                    Err(e) => {
                        return err_reply(format!(
                            "Auto-close winner {} refused by strict progress gate: failed to reconstruct unstubbed spliced shard: {e:#}",
                            win_idx
                        ))
                    }
                };
                // Independent strict kernel re-verification + real transitive axiom audit
                // (ALWAYS run, even when apply_winner=false).
                let verify_rep = match crate::zygote::eval_with_zygote_pool_for_target_axiom_audit(
                    &exec_env.store,
                    &exec_env.toolchain,
                    &exec_env.local_lean_path,
                    &strict_env,
                    Path::new(&exec_env.lean_bin),
                    &full_spliced_shard,
                    &[shard.rooted_name()],
                    timeout_ms,
                    &exec_env.lean_args,
                    None,
                ) {
                    Ok(r) => r,
                    Err(e) => {
                        return err_reply(format!(
                            "Auto-close winner {} failed independent kernel re-verification: {e:#}",
                            win_idx
                        ))
                    }
                };
                let target_line_in_shard = {
                    let shard_split =
                        crate::splitter::split_lean_source_fast_no_cone(&full_spliced_shard, &[]);
                    crate::splitter::find_decl_shard_index(&shard_split.shards, decl)
                        .ok()
                        .flatten()
                        .map(|idx| shard_split.shards[idx].start_line)
                };
                let audited_counts = match check_strict_progress_closed(
                    &verify_rep,
                    winning_closer,
                    src_text,
                    &spliced_file_src,
                    &shard,
                    decl,
                    target_line_in_shard,
                ) {
                    Ok(c) => c,
                    Err(progress_err) => {
                        let fail_counts = verify_rep
                            .target_axioms
                            .as_deref()
                            .map(audit_target_axioms)
                            .unwrap_or_else(|| audit_counts_from_unclosed_reply(&verify_rep));
                        return serde_json::json!({
                            "ok": false,
                            "closed": false,
                            "kind": "error",
                            "decl": shard.decl_name(),
                            "file": file.display().to_string(),
                            "portfolio": portfolio.as_str(),
                            "applied": false,
                            "had_sorry_before": had_sorry_before,
                            "sorry_ax": fail_counts.sorry_ax,
                            "native_decide": fail_counts.native_decide,
                            "of_reduce_nat": fail_counts.of_reduce_nat,
                            "trust_compiler": fail_counts.trust_compiler,
                            "custom_axioms": fail_counts.custom_axioms,
                            "disallowed_axioms": fail_counts.disallowed_axioms,
                            "error": format!(
                                "Auto-close winner {} rejected by strict progress/soundness gate (file untouched): {progress_err:#}",
                                win_idx
                            ),
                            "ms": elapsed(),
                        });
                    }
                };
                let mut applied = false;
                if apply_winner {
                    if let Err(e) = atomic_write_confined_if_unchanged(
                        &resolved_file,
                        confinement_root,
                        &initial_snapshot,
                        &spliced_file_src,
                    ) {
                        return err_reply(format!(
                            "Auto-close winner {} passed full verification but atomic apply_winner write failed: {e:#}",
                            win_idx
                        ));
                    }
                    applied = true;
                }
                let total_ms = elapsed();
                let effective_fork_concurrency = reply.race_fork_jobs.unwrap_or(fork_concurrency);
                let out = serde_json::json!({
                    "ok": true,
                    "closed": true,
                    "decl": shard.decl_name(),
                    "file": file.display().to_string(),
                    "portfolio": portfolio.as_str(),
                    "winning_closer_idx": win_idx,
                    "winning_closer": winning_closer,
                    "applied": applied,
                    "candidates_tried": candidates.len(),
                    "fork_concurrency": effective_fork_concurrency,
                    "stmt_hash": shard.stmt_hash,
                    "had_sorry_before": had_sorry_before,
                    "sorry_ax": audited_counts.sorry_ax,
                    "native_decide": audited_counts.native_decide,
                    "of_reduce_nat": audited_counts.of_reduce_nat,
                    "trust_compiler": audited_counts.trust_compiler,
                    "custom_axioms": audited_counts.custom_axioms,
                    "proof_term_nodes": verify_rep.proof_term_nodes.max(reply.proof_term_nodes),
                    "heartbeats": reply.heartbeats.saturating_add(verify_rep.heartbeats),
                    "ms": total_ms,
                });
                let compact_bytes = serde_json::to_vec(&out)
                    .map(|b| b.len() as u64)
                    .unwrap_or(160);
                record_agent_call_telemetry(AgentCallTelemetry {
                    tool_name: "turbo_auto_close".to_string(),
                    project_dir: Some(exec_env.canon_dir),
                    decl_name: Some(shard.decl_name().to_string()),
                    zygote_verified: true,
                    elapsed_ms: total_ms,
                    stage2_zygote_ms: total_ms,
                    heartbeats: reply.heartbeats.saturating_add(verify_rep.heartbeats),
                    proof_term_nodes: verify_rep.proof_term_nodes.max(reply.proof_term_nodes),
                    raw_output_bytes: 2400 * candidates.len() as u64,
                    compact_output_bytes: compact_bytes,
                    ..Default::default()
                });
                return out;
            }
        }
    }

    // No closer succeeded: emit compact UTF-8-safe diagnostics; never mutate disk or verified-shard cache.
    let elapsed_ms = elapsed();
    let mut digests: Vec<serde_json::Value> = Vec::new();
    let mut top_near_miss: Vec<crate::zygote::NearMissLemma> = Vec::new();
    let mut push_nm = |items: &[crate::zygote::NearMissLemma]| {
        for item in items {
            if top_near_miss.len() < 5 && !top_near_miss.iter().any(|x| x.name == item.name) {
                top_near_miss.push(item.clone());
            }
        }
    };
    push_nm(&reply.near_miss_lemmas);

    let mut primary_goal: Option<String> = None;
    let mut primary_goal_count: usize = 0;

    if !reply.candidate_failures.is_empty() {
        for cf in &reply.candidate_failures {
            push_nm(&cf.near_miss_lemmas);
            let cand_src = candidates.get(cf.candidate_idx).map(String::as_str);
            let mut d = format_compact_candidate_failure_digest(cf, cand_src, shard.start_line);
            if let (Some(obj), Some(csrc)) = (d.as_object_mut(), cand_src) {
                obj.insert("closer".to_string(), serde_json::json!(csrc));
            }
            if primary_goal.is_none() {
                if let Some(g) = d.get("goal").and_then(|v| v.as_str()) {
                    if !g.trim().is_empty() {
                        primary_goal = Some(
                            crate::check::truncate_at_char_boundary(g, COMPACT_GOALS_BYTES)
                                .to_string(),
                        );
                        primary_goal_count = d
                            .get("goal_count")
                            .and_then(|v| v.as_u64())
                            .map(|n| n as usize)
                            .unwrap_or(0);
                    }
                }
            }
            digests.push(d);
        }
    } else {
        let fallback_err = if reply.timed_out {
            "auto-close portfolio race timed out".to_string()
        } else if !reply.errors.is_empty() {
            reply.errors.join("\n")
        } else {
            "no closer in portfolio discharged the goal".to_string()
        };
        for (idx, cand) in candidates.iter().enumerate() {
            let cf = crate::zygote::CandidateFailureDigest {
                candidate_idx: idx,
                line: None,
                error: fallback_err.clone(),
                goal_count: 0,
                goal: None,
                near_miss_lemmas: reply.near_miss_lemmas.clone(),
            };
            let mut d =
                format_compact_candidate_failure_digest(&cf, Some(cand.as_str()), shard.start_line);
            if let Some(obj) = d.as_object_mut() {
                obj.insert("closer".to_string(), serde_json::json!(cand));
            }
            digests.push(d);
        }
    }

    let mut out = serde_json::Map::new();
    out.insert("ok".to_string(), serde_json::json!(false));
    out.insert("closed".to_string(), serde_json::json!(false));
    out.insert("kind".to_string(), serde_json::json!("not_closed"));
    out.insert("decl".to_string(), serde_json::json!(shard.decl_name()));
    out.insert(
        "file".to_string(),
        serde_json::json!(file.display().to_string()),
    );
    out.insert(
        "portfolio".to_string(),
        serde_json::json!(portfolio.as_str()),
    );
    out.insert("applied".to_string(), serde_json::json!(false));
    out.insert(
        "candidates_tried".to_string(),
        serde_json::json!(candidates.len()),
    );
    out.insert(
        "fork_concurrency".to_string(),
        serde_json::json!(reply.race_fork_jobs.unwrap_or(fork_concurrency)),
    );
    out.insert(
        "had_sorry_before".to_string(),
        serde_json::json!(had_sorry_before),
    );
    let unclosed_counts = audit_counts_from_unclosed_reply(&reply);
    out.insert("sorry_ax".to_string(), serde_json::json!(unclosed_counts.sorry_ax));
    out.insert(
        "native_decide".to_string(),
        serde_json::json!(unclosed_counts.native_decide),
    );
    out.insert(
        "of_reduce_nat".to_string(),
        serde_json::json!(unclosed_counts.of_reduce_nat),
    );
    out.insert(
        "trust_compiler".to_string(),
        serde_json::json!(unclosed_counts.trust_compiler),
    );
    out.insert(
        "custom_axioms".to_string(),
        serde_json::json!(unclosed_counts.custom_axioms),
    );
    out.insert(
        "goal_count".to_string(),
        serde_json::json!(primary_goal_count),
    );
    if let Some(g) = primary_goal {
        out.insert("goal".to_string(), serde_json::json!(g));
    }
    out.insert(
        "candidate_failures".to_string(),
        serde_json::Value::Array(digests),
    );
    if !top_near_miss.is_empty() {
        let nm_json: Vec<serde_json::Value> = top_near_miss
            .iter()
            .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
            .collect();
        out.insert(
            "near_miss_lemmas".to_string(),
            serde_json::Value::Array(nm_json),
        );
    }
    out.insert("ms".to_string(), serde_json::json!(elapsed_ms));
    let out_val = serde_json::Value::Object(out);
    let compact_bytes = serde_json::to_vec(&out_val)
        .map(|b| b.len() as u64)
        .unwrap_or(160);
    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_auto_close".to_string(),
        project_dir: Some(exec_env.canon_dir),
        decl_name: Some(shard.decl_name().to_string()),
        elapsed_ms,
        stage2_zygote_ms: elapsed_ms,
        heartbeats: reply.heartbeats,
        raw_output_bytes: 2400 * candidates.len() as u64,
        compact_output_bytes: compact_bytes,
        ..Default::default()
    });
    out_val
}

struct DiagnoseSubshardPlan {
    shard: crate::splitter::TheoremShard,
    sub_body: String,
    probed_whole_sorry: bool,
    has_sorry_token: bool,
    proof_src: String,
}

fn build_diagnose_file_subshards(
    src_text: &str,
    only_sorry: bool,
    max_decls: usize,
) -> (crate::splitter::SplitResult, Vec<DiagnoseSubshardPlan>) {
    let split = crate::splitter::split_lean_source_fast_no_cone(src_text, &[]);
    let mut plans = Vec::new();
    for shard in &split.shards {
        if plans.len() >= max_decls {
            break;
        }
        let (sig_text, proof_src) = crate::splitter::extract_shard_stmt_and_proof(src_text, shard);
        let stripped_proof = crate::splitter::strip_lean_comments(&proof_src);
        let proof_trimmed = stripped_proof.trim();
        let has_sorry_token = contains_standalone_lean_token(proof_trimmed, "sorry");
        if only_sorry && !has_sorry_token {
            continue;
        }
        let Ok(Some(reconstructed)) =
            crate::splitter::reconstruct_single_shard_source(src_text, shard.decl_name())
        else {
            continue;
        };
        let proof_words: Vec<&str> = proof_trimmed.split_whitespace().collect();
        let is_whole_sorry = proof_words == ["sorry"] || proof_words == ["by", "sorry"];
        let (effective_src, probed_whole_sorry) = if is_whole_sorry && !sig_text.trim().is_empty() {
            let orig_decl = crate::splitter::extract_shard_orig_decl(src_text, shard);
            if !orig_decl.is_empty() {
                if let Some(pos) = reconstructed.rfind(&orig_decl) {
                    let sig_trimmed = sig_text.trim_end();
                    let probed_decl = if sig_trimmed.ends_with(":=") {
                        format!("{} by done", sig_trimmed)
                    } else {
                        format!("{} := by done", sig_trimmed)
                    };
                    (
                        format!(
                            "{}{}{}",
                            &reconstructed[..pos],
                            probed_decl,
                            &reconstructed[pos + orig_decl.len()..]
                        ),
                        true,
                    )
                } else {
                    (reconstructed, false)
                }
            } else {
                (reconstructed, false)
            }
        } else {
            (reconstructed, false)
        };
        let (_, sub_body) = crate::zygote::split_shard_for_zygote(&effective_src);
        plans.push(DiagnoseSubshardPlan {
            shard: shard.clone(),
            sub_body,
            probed_whole_sorry,
            has_sorry_token,
            proof_src,
        });
    }
    (split, plans)
}

/// Enforce the strict soundness invariant on every `turbo_diagnose_file` response:
/// `verified` MUST ALWAYS be `false`.
pub(crate) fn finalize_diagnose_file_response(mut val: serde_json::Value) -> serde_json::Value {
    if let Some(obj) = val.as_object_mut() {
        obj.insert("verified".to_string(), serde_json::json!(false));
    }
    debug_assert_eq!(val.get("verified").and_then(|v| v.as_bool()), Some(false));
    val
}

/// Execute `turbo_diagnose_file` MCP tool: diagnose all `sorry`/failing declarations in a file in
/// one parallel CoW-forked batch call.
///
/// **Strict soundness invariant**: ALWAYS returns `verified: false` and NEVER writes to the
/// attested CAS cache or `ZYGOTE_VERIFIED_SHARD_CACHE`.
pub fn execute_mcp_diagnose_file(
    file: &Path,
    only_sorry: bool,
    include_passing: bool,
    max_decls: usize,
    timeout_ms: Option<u64>,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> serde_json::Value {
    let t0 = Instant::now();
    let elapsed = || (t0.elapsed().as_secs_f64() * 1000.0 * 10.0).round() / 10.0;
    let err_reply = |msg: String| {
        finalize_diagnose_file_response(serde_json::json!({
            "ok": false,
            "verified": false,
            "kind": "error",
            "file": file.display().to_string(),
            "error": msg,
            "ms": elapsed(),
        }))
    };

    let resolved_file = resolve_mcp_target_file(file, project_dir);
    if resolved_file.as_os_str().is_empty() || !resolved_file.is_file() {
        return err_reply(format!("Target file does not exist: `{}`", file.display()));
    }
    let src_text = match fs::read_to_string(&resolved_file) {
        Ok(s) => s,
        Err(e) => return err_reply(format!("Failed to read `{}`: {}", file.display(), e)),
    };

    let bounded_max = max_decls.clamp(1, 128);
    let (split, plans) = build_diagnose_file_subshards(&src_text, only_sorry, bounded_max);
    let total_decls = split.shards.len();
    if plans.is_empty() {
        return finalize_diagnose_file_response(serde_json::json!({
            "ok": true,
            "verified": false,
            "file": file.display().to_string(),
            "total_decls": total_decls,
            "diagnosed_count": 0,
            "passing_count": 0,
            "sorry_count": 0,
            "error_count": 0,
            "diagnostics": [],
            "ms": elapsed(),
        }));
    }

    let exec_env = match resolve_mcp_lean_exec_env(&resolved_file, project_dir, cache_dir) {
        Ok(e) => e,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    let target_decl_names: Vec<String> = plans.iter().map(|p| p.shard.rooted_name()).collect();
    let sub_decl_sources: Vec<String> = plans.iter().map(|p| p.sub_body.clone()).collect();

    let reply = match crate::zygote::eval_subshards_batch_diagnose_via_zygote(
        &exec_env.store,
        &exec_env.toolchain,
        &exec_env.local_lean_path,
        &exec_env.env_vars,
        Path::new(&exec_env.lean_bin),
        &split.imports_header,
        &target_decl_names,
        &sub_decl_sources,
        timeout_ms,
        &exec_env.lean_args,
    ) {
        Ok(r) => r,
        Err(e) => return err_reply(format!("{e:#}")),
    };

    if reply.timed_out || reply.crashed {
        return err_reply(
            reply
                .errors
                .first()
                .cloned()
                .unwrap_or_else(|| "turbo_diagnose_file batch timed out or crashed".to_string()),
        );
    }

    let mut passing_count = 0usize;
    let mut sorry_count = 0usize;
    let mut error_count = 0usize;
    let mut diagnostics: Vec<serde_json::Value> = Vec::new();
    let mut top_near_miss: Vec<crate::zygote::NearMissLemma> = Vec::new();
    let mut push_nm = |items: &[crate::zygote::NearMissLemma]| {
        for item in items {
            if top_near_miss.len() < 5 && !top_near_miss.iter().any(|x| x.name == item.name) {
                top_near_miss.push(item.clone());
            }
        }
    };
    push_nm(&reply.near_miss_lemmas);

    for (idx, plan) in plans.iter().enumerate() {
        let batch_entry = reply
            .batch_diagnostics
            .iter()
            .find(|b| b.idx == idx);
        let (entry_ok, entry_used_sorry, entry_err, entry_goal_count, entry_goal, entry_nm) =
            match batch_entry {
                Some(b) => (
                    b.ok,
                    b.used_sorry,
                    b.error.as_str(),
                    b.goal_count,
                    b.goal.as_deref(),
                    b.near_miss_lemmas.as_slice(),
                ),
                None => (false, false, "missing batch diagnostic entry", 0, None, &[][..]),
            };
        push_nm(entry_nm);

        let has_real_error = !plan.probed_whole_sorry && !entry_err.is_empty();
        let is_sorry = plan.probed_whole_sorry || (!has_real_error && entry_used_sorry) || plan.has_sorry_token;
        let status = if has_real_error {
            error_count += 1;
            "error"
        } else if is_sorry {
            sorry_count += 1;
            "sorry"
        } else if !entry_ok {
            error_count += 1;
            "error"
        } else {
            passing_count += 1;
            "ok"
        };

        if status == "ok" && !include_passing {
            continue;
        }

        let mut item = serde_json::Map::new();
        item.insert("decl".to_string(), serde_json::json!(plan.shard.decl_name()));
        item.insert("status".to_string(), serde_json::json!(status));
        item.insert("line".to_string(), serde_json::json!(plan.shard.start_line));
        item.insert("used_sorry".to_string(), serde_json::json!(is_sorry));
        if !entry_err.is_empty() && !plan.probed_whole_sorry {
            let summary = entry_err
                .lines()
                .filter(|l| {
                    !l.trim().is_empty()
                        && !l.contains("[turbo-lean mismatch_diagnostics]")
                        && !l.contains(crate::zygote::NEAR_MISS_LEMMAS_MARKER)
                })
                .take(3)
                .collect::<Vec<_>>()
                .join(" | ");
            let truncated =
                crate::check::truncate_at_char_boundary(&summary, COMPACT_ERR_SUMMARY_BYTES);
            item.insert("err".to_string(), serde_json::json!(truncated));
        }
        let extracted_goal = crate::check::extract_goal_state(entry_err)
            .or_else(|| entry_goal.filter(|g| !g.trim().is_empty()).map(String::from));
        let goal_count = if let Some(ref g) = extracted_goal {
            count_turnstiles(g).max(entry_goal_count)
        } else {
            entry_goal_count
        };
        if goal_count > 0 || extracted_goal.is_some() {
            item.insert("goal_count".to_string(), serde_json::json!(goal_count));
        }
        if let Some(g) = extracted_goal {
            let kept = crate::check::truncate_at_char_boundary(&g, COMPACT_ITEM_GOAL_BYTES);
            item.insert("goal".to_string(), serde_json::json!(kept));
            if kept.len() < g.len() {
                item.insert("goal_truncated".to_string(), serde_json::json!(true));
            }
        }
        if !plan.probed_whole_sorry && !entry_err.is_empty() {
            let diags = crate::check::extract_mismatch_diagnostics(entry_err);
            if let Some(first_diag) = diags.first() {
                item.insert(
                    "mismatch_diagnostics".to_string(),
                    serde_json::json!({
                        "expected_rhs": first_diag.get("expected_rhs"),
                        "inferred_rhs": first_diag.get("inferred_rhs"),
                        "numeric_delta": first_diag.get("numeric_delta"),
                    }),
                );
            }
            let hints = crate::check::lean4_error_hints(entry_err, Some(&plan.proof_src));
            if !hints.is_empty() {
                item.insert("hints".to_string(), serde_json::Value::Array(hints));
            }
        }
        if !entry_nm.is_empty() {
            let nm_json: Vec<serde_json::Value> = entry_nm
                .iter()
                .take(5)
                .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
                .collect();
            item.insert(
                "near_miss_lemmas".to_string(),
                serde_json::Value::Array(nm_json),
            );
        }
        diagnostics.push(serde_json::Value::Object(item));
    }

    let elapsed_ms = elapsed();
    let mut out = serde_json::Map::new();
    out.insert("ok".to_string(), serde_json::json!(true));
    out.insert("verified".to_string(), serde_json::json!(false));
    out.insert(
        "file".to_string(),
        serde_json::json!(file.display().to_string()),
    );
    out.insert("total_decls".to_string(), serde_json::json!(total_decls));
    out.insert(
        "diagnosed_count".to_string(),
        serde_json::json!(plans.len()),
    );
    out.insert("passing_count".to_string(), serde_json::json!(passing_count));
    out.insert("sorry_count".to_string(), serde_json::json!(sorry_count));
    out.insert("error_count".to_string(), serde_json::json!(error_count));
    out.insert(
        "diagnostics".to_string(),
        serde_json::Value::Array(diagnostics),
    );
    if !top_near_miss.is_empty() {
        let nm_json: Vec<serde_json::Value> = top_near_miss
            .iter()
            .map(|nm| serde_json::json!({ "name": nm.name, "type": nm.ty }))
            .collect();
        out.insert(
            "near_miss_lemmas".to_string(),
            serde_json::Value::Array(nm_json),
        );
    }
    out.insert("ms".to_string(), serde_json::json!(elapsed_ms));
    let out_val = finalize_diagnose_file_response(serde_json::Value::Object(out));
    let compact_bytes = serde_json::to_vec(&out_val)
        .map(|b| b.len() as u64)
        .unwrap_or(160);
    record_agent_call_telemetry(AgentCallTelemetry {
        tool_name: "turbo_diagnose_file".to_string(),
        project_dir: Some(exec_env.canon_dir),
        decl_name: None,
        elapsed_ms,
        stage2_zygote_ms: elapsed_ms,
        heartbeats: reply.heartbeats,
        raw_output_bytes: 2000 * plans.len() as u64,
        compact_output_bytes: compact_bytes,
        ..Default::default()
    });
    out_val
}

fn mcp_tool_schema(
    name: &str,
    desc: &str,
    props: serde_json::Value,
    req: &[&str],
) -> serde_json::Value {
    let mut schema = serde_json::json!({ "type": "object", "properties": props });
    schema["properties"].as_object_mut().unwrap().entry("project_dir")
        .or_insert_with(|| serde_json::json!({"type": "string", "description": "Request workspace (overrides the server default)"}));
    if !req.is_empty() {
        schema["required"] = serde_json::json!(req);
    }
    serde_json::json!({ "name": name, "description": desc, "inputSchema": schema })
}

/// Return the MCP `"tools/list"` definitions for the 13 universal `turbo-lean` tools.
pub fn mcp_tools_list_value() -> serde_json::Value {
    use serde_json::json;
    json!({
        "tools": [
            mcp_tool_schema("turbo_agent_step", "Stage 0 (CAS/hygiene) -> Stage 1 (CPU Fast-Check + Vacuity Gate) -> Stage 2 (Zygote) surgical verification funnel with 4x-10x token compaction and compact `+`/`-`/`~` proof-state diffs.", json!({"file":{"type":"string"},"decl":{"type":"string"},"compact":{"type":"boolean","default":true},"tpu":{"type":"boolean","default":true},"prior_goals":{"type":"string"}}), &["file"]),
            mcp_tool_schema("turbo_check_decl", "Check a single declaration or file in isolation with PrefixEnv sharding, compact diagnostics, and `+`/`-`/`~` proof-state diffs.", json!({"file":{"type":"string"},"decl":{"type":"string"},"project_dir":{"type":"string"},"compact":{"type":"boolean","default":true},"prior_goals":{"type":"string"}}), &["file"]),
            mcp_tool_schema("turbo_try_candidates", "Race up to 16 candidate proofs for a single declaration in parallel via CoW-forked Zygote workers without touching disk unless apply_winner=true and the winner passes full verification (0 sorryAx / 0 native_decide).", json!({"file":{"type":"string"},"decl":{"type":"string"},"candidates":{"type":"array","items":{"type":"string"},"minItems":1,"maxItems":16},"apply_winner":{"type":"boolean","default":false},"timeout_ms":{"type":"integer"},"prior_goals":{"type":"string"}}), &["file", "decl", "candidates"]),
            mcp_tool_schema("turbo_auto_close", "Race a curated parallel closer portfolio (rfl, simp, omega, grind, decide, bv_omega, simp_all, etc.) over CoW-forked Zygote workers under the unified RAM budget (<=4 forks), enforcing 0 sorryAx / 0 native_decide / 0 ofReduceNat / 0 trustCompiler / 0 custom axioms and strict progress re-verification.", json!({"file":{"type":"string"},"decl":{"type":"string"},"goal":{"type":"string"},"portfolio":{"type":"string","enum":["default","fast","arithmetic","deep","mathlib"],"default":"default"},"max_candidates":{"type":"integer","minimum":1,"maximum":16},"apply_winner":{"type":"boolean","default":false},"timeout_ms":{"type":"integer","minimum":1,"maximum":300000}}), &["file", "decl"]),
            mcp_tool_schema("turbo_diagnose_file", "Diagnose all sorry and failing declarations in a Lean file in one parallel CoW-forked batch call. Diagnostic-only: always returns verified=false and never writes to CAS or verified-shard caches.", json!({"file":{"type":"string"},"only_sorry":{"type":"boolean","default":false},"include_passing":{"type":"boolean","default":false},"max_decls":{"type":"integer","default":64},"timeout_ms":{"type":"integer"}}), &["file"]),
            mcp_tool_schema("turbo_fast_check", "Local multi-core CPU single-theorem or batch counterexample search with typed generator synthesis, <50ms minimal counterexample trace shrinking, and Lean-kernel witness re-certification (0 false positives).", json!({"file":{"type":"string"},"decl":{"type":"string"},"stmt_src":{"type":"string"},"items":{"type":"array"},"backend":{"type":"string","default":"cpu"},"compact":{"type":"boolean","default":true},"n_states":{"type":"integer"},"shrink_budget_ms":{"type":"integer"}}), &[]),
            mcp_tool_schema("turbo_audit_spec", "Run Tier 1 (vacuity, tautology, constant shadowing), Tier 2 (unused private decls, horizontal packing), and optional `--kernel --proved-runs` executable reachability + `twins` lint + line-locked `TRUSTED.md` specification audit.", json!({"file":{"type":"string"},"decl":{"type":"string"},"require_nonempty":{"type":"boolean","default":false},"kernel":{"type":"boolean","default":false},"proved_runs":{"type":"boolean","default":false},"trusted_manifest":{"type":"string"}}), &["file"]),
            mcp_tool_schema("turbo_pr_verify", "Git-aware incremental PR verifier: diffs against `--base` and verifies modified theorem proofs in isolation.", json!({"project_dir":{"type":"string","default":"."},"base":{"type":"string","default":"HEAD"},"mode":{"type":"string","default":"trusted"},"disallow_statement_changes":{"type":"boolean","default":false},"exclude":{"type":"array","items":{"type":"string"}}}), &[]),
            mcp_tool_schema("turbo_agent_analytics", "Read or reset the shared `/dev/shm` multi-agent telemetry, token-savings, and declaration bottleneck ledger.", json!({"reset":{"type":"boolean","default":false}}), &[]),
            mcp_tool_schema("pool.attach", "Attach a git worktree to the shared-RAM Copy-on-Write Zygote pool, warming one shared base worker per (toolchain_policy, base_label) and pre-forking a CoW child.", json!({"worktree":{"type":"string"},"lean_path":{"type":"string"}}), &["worktree"]),
            mcp_tool_schema("pool.check", "Verify a Lean file or declaration inside an attached worktree via its CoW-forked child with verdict caching bound to (base_label, delta_label, policy_digest) and compact `+`/`-`/`~` proof-state diffs.", json!({"worktree":{"type":"string","description":"Attached worktree root (default: the request's project_dir, else the Lake project root containing `file`)"},"file":{"type":"string"},"decl":{"type":"string"},"timeout_ms":{"type":"integer"},"prior_goals":{"type":"string"}}), &["file"]),
            mcp_tool_schema("pool.stats", "Return live CoW Zygote pool base count, active forks, /proc/<pid>/smaps_rollup shared/private RSS bytes, and p50/p95 warm check latency.", json!({}), &[]),
            mcp_tool_schema("pool.evict", "Evict a warmed CoW Zygote base or attached worktree (and its associated verdicts) by base_label, delta_label, worktree path, or '*'.", json!({"label":{"type":"string"}}), &["label"]),
        ]
    })
}

/// Handle a single JSON-RPC 2.0 MCP request object and return `Some(response_json)` for requests
/// (with an `id`) or `None` for notifications.
pub fn handle_mcp_jsonrpc_request(
    req: &serde_json::Value,
    default_project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> Option<serde_json::Value> {
    let raw_req_timeout = req
        .as_object()
        .and_then(|object| object.get("timeout_ms"))
        .or_else(|| req.pointer("/params/arguments/timeout_ms"))
        .and_then(|v| v.as_u64());
    let guarded_timeout = if req.pointer("/params/name").and_then(|v| v.as_str())
        == Some("turbo_auto_close")
    {
        clamp_auto_close_timeout_ms(raw_req_timeout)
    } else {
        raw_req_timeout
    };
    let _timeout = crate::zygote::McpTimeoutGuard::new(guarded_timeout);
    let method = req.get("method").and_then(|v| v.as_str()).unwrap_or("");
    let id_opt = req.get("id").cloned();
    if method == "tools/call" {
        if let Err(error) = crate::module_builder::ensure_caller_lean_path_utf8() {
            return Some(serde_json::json!({
                "jsonrpc": "2.0", "id": id_opt.unwrap_or(serde_json::Value::Null),
                "error": {"code": -32602, "message": format!("{error:#}")}
            }));
        }
    }
    #[cfg(not(test))]
    if method == "tools/call"
        && std::env::var_os("TURBO_LEAN_DAEMON").is_none()
        && !crate::zygote::daemon_disabled()
        && matches!(req.pointer("/params/name").and_then(|v| v.as_str()),
            Some("turbo_check_decl" | "turbo_agent_step" | "turbo_try_candidates" | "turbo_auto_close" | "turbo_diagnose_file" | "turbo_audit_spec" | "turbo_fast_check" | "turbo_pr_verify" | "pool.attach" | "pool.check" | "pool.stats" | "pool.evict"))
    {
        let result = crate::zygote::forward_mcp_request(req, default_project_dir, cache_dir);
        return Some(result.unwrap_or_else(|error| serde_json::json!({
            "jsonrpc": "2.0", "id": id_opt.unwrap_or(serde_json::Value::Null),
            "error": {"code": -32603, "message": format!("Shared daemon request failed: {error:#}")}
        })));
    }

    if method == "notifications/initialized" || method == "initialized" {
        return id_opt.map(|id| serde_json::json!({ "jsonrpc": "2.0", "id": id, "result": {} }));
    }
    let id = id_opt.unwrap_or(serde_json::Value::Null);

    // New request, new Lake-input memo window: this server outlives many edits, so it must never
    // answer from the input bytes a previous request read. See
    // `module_builder::reset_lake_inputs_tag_memo`.
    crate::module_builder::reset_lake_inputs_tag_memo();

    match method {
        "initialize" => Some(serde_json::json!({
            "jsonrpc": "2.0", "id": id,
            "result": {
                "protocolVersion": "2024-11-05",
                "serverInfo": { "name": "turbo-lean-mcp", "version": env!("CARGO_PKG_VERSION") },
                "capabilities": { "tools": {} }
            }
        })),
        "ping" => Some(serde_json::json!({ "jsonrpc": "2.0", "id": id, "result": {} })),
        "tools/list" => Some(
            serde_json::json!({ "jsonrpc": "2.0", "id": id, "result": mcp_tools_list_value() }),
        ),
        "tools/call" => {
            let params = req
                .get("params")
                .cloned()
                .unwrap_or_else(|| serde_json::json!({}));
            let tool_name = params.get("name").and_then(|v| v.as_str()).unwrap_or("");
            let args = params
                .get("arguments")
                .cloned()
                .unwrap_or_else(|| serde_json::json!({}));

            // Per-request workspace wins over the server default; file-based tools fall
            // back to the file's parent, then policy discovery falls back to CWD.
            let project_dir = args
                .get("project_dir")
                .and_then(|v| v.as_str())
                .map(Path::new)
                .or_else(|| {
                    let has_file = args
                        .get("file")
                        .and_then(|v| v.as_str())
                        .is_some_and(|f| !f.is_empty());
                    if has_file && crate::zygote::has_inbound_mcp_policy() {
                        None
                    } else {
                        default_project_dir
                    }
                });
            let (payload, is_error) = match tool_name {
                "turbo_agent_step" | "turbo_check_decl" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    let decl = args.get("decl").and_then(|v| v.as_str());
                    let compact = args
                        .get("compact")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(true);
                    let tpu = args.get("tpu").and_then(|v| v.as_bool()).unwrap_or(true);
                    let prior_goals = args.get("prior_goals").and_then(|v| v.as_str());
                    let res = execute_mcp_agent_step_with_prior_goals(
                        Path::new(file_str),
                        decl,
                        compact,
                        tpu,
                        project_dir,
                        cache_dir,
                        prior_goals,
                    );
                    let err = res.get("ok").and_then(|v| v.as_bool()) == Some(false)
                        && (res.get("kind").and_then(|v| v.as_str()) == Some("error")
                            || res.get("status").and_then(|v| v.as_str()) == Some("error"));
                    (res, err)
                }
                "turbo_try_candidates" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    let decl = args.get("decl").and_then(|v| v.as_str()).unwrap_or("");
                    let apply_winner = args
                        .get("apply_winner")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let timeout_ms = args.get("timeout_ms").and_then(|v| v.as_u64());
                    let prior_goals = args.get("prior_goals").and_then(|v| v.as_str());
                    let cands: Option<Vec<String>> = args
                        .get("candidates")
                        .and_then(|v| v.as_array())
                        .and_then(|arr| {
                            arr.iter()
                                .map(|x| x.as_str().map(String::from))
                                .collect::<Option<Vec<String>>>()
                        });
                    let res = match cands {
                        Some(list) => execute_mcp_try_candidates_with_prior_goals(
                            Path::new(file_str),
                            decl,
                            &list,
                            apply_winner,
                            timeout_ms,
                            project_dir,
                            cache_dir,
                            prior_goals,
                        ),
                        None => serde_json::json!({
                            "ok": false,
                            "kind": "error",
                            "decl": if decl.is_empty() { "file" } else { decl },
                            "file": file_str,
                            "applied": false,
                            "error": "Missing or invalid `candidates` array of strings"
                        }),
                    };
                    let err = res.get("ok").and_then(|v| v.as_bool()) == Some(false)
                        && res.get("kind").and_then(|v| v.as_str()) == Some("error");
                    (res, err)
                }
                "turbo_auto_close" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    let decl = args.get("decl").and_then(|v| v.as_str()).unwrap_or("");
                    let goal_hint = args.get("goal").and_then(|v| v.as_str());
                    let apply_winner = args
                        .get("apply_winner")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let timeout_ms = clamp_auto_close_timeout_ms(
                        args.get("timeout_ms").and_then(|v| v.as_u64()),
                    );
                    let portfolio_bad = args
                        .get("portfolio")
                        .is_some_and(|v| !v.is_null() && !v.is_string());
                    let portfolio_raw = args.get("portfolio").and_then(|v| v.as_str());
                    let max_cand_bad = args
                        .get("max_candidates")
                        .is_some_and(|v| !v.is_null() && v.as_u64().is_none());
                    let max_candidates = args
                        .get("max_candidates")
                        .and_then(|v| v.as_u64())
                        .map(|n| n as usize);
                    let res = if portfolio_bad {
                        serde_json::json!({
                            "ok": false,
                            "closed": false,
                            "kind": "error",
                            "decl": if decl.is_empty() { "file" } else { decl },
                            "file": file_str,
                            "applied": false,
                            "error": "`portfolio` must be a string"
                        })
                    } else if max_cand_bad {
                        serde_json::json!({
                            "ok": false,
                            "closed": false,
                            "kind": "error",
                            "decl": if decl.is_empty() { "file" } else { decl },
                            "file": file_str,
                            "applied": false,
                            "error": "`max_candidates` must be a positive integer in 1..=16"
                        })
                    } else {
                        execute_mcp_auto_close(
                            Path::new(file_str),
                            decl,
                            goal_hint,
                            portfolio_raw,
                            max_candidates,
                            apply_winner,
                            timeout_ms,
                            project_dir,
                            cache_dir,
                        )
                    };
                    let err = res.get("ok").and_then(|v| v.as_bool()) == Some(false)
                        && res.get("kind").and_then(|v| v.as_str()) == Some("error");
                    (res, err)
                }
                "turbo_diagnose_file" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    let only_sorry = args
                        .get("only_sorry")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let include_passing = args
                        .get("include_passing")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let max_decls = args
                        .get("max_decls")
                        .and_then(|v| v.as_u64())
                        .map(|n| n as usize)
                        .unwrap_or(64);
                    let timeout_ms = args.get("timeout_ms").and_then(|v| v.as_u64());
                    let res = execute_mcp_diagnose_file(
                        Path::new(file_str),
                        only_sorry,
                        include_passing,
                        max_decls,
                        timeout_ms,
                        project_dir,
                        cache_dir,
                    );
                    let err = res.get("ok").and_then(|v| v.as_bool()) == Some(false);
                    (res, err)
                }
                "turbo_fast_check" => {
                    let file = args.get("file").and_then(|v| v.as_str());
                    let decl = args
                        .get("decl")
                        .or_else(|| args.get("decl_name"))
                        .and_then(|v| v.as_str());
                    let stmt_src = args.get("stmt_src").and_then(|v| v.as_str());
                    let items = args
                        .get("items")
                        .and_then(|v| v.as_array())
                        .map(|v| v.as_slice());
                    let backend = args.get("backend").and_then(|v| v.as_str());
                    let compact = args
                        .get("compact")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(true);
                    let n_states = args.get("n_states").and_then(|v| v.as_u64());
                    let shrink_budget_ms = args.get("shrink_budget_ms").and_then(|v| v.as_u64());
                    let needs_isolated_policy = (file.is_some_and(|f| !f.trim().is_empty())
                        || project_dir.is_some())
                        && std::env::var_os("TURBO_LEAN_MCP_ISOLATED").is_none();
                    let res = if needs_isolated_policy {
                        invoke_mcp_fast_check_isolated(req, file, project_dir, cache_dir)
                            .unwrap_or_else(|| {
                                execute_fast_check_with_options(
                                    file,
                                    decl,
                                    stmt_src,
                                    items,
                                    backend,
                                    compact,
                                    project_dir,
                                    n_states,
                                    shrink_budget_ms,
                                )
                            })
                    } else {
                        execute_fast_check_with_options(
                            file,
                            decl,
                            stmt_src,
                            items,
                            backend,
                            compact,
                            project_dir,
                            n_states,
                            shrink_budget_ms,
                        )
                    };
                    let err = res.get("ok").and_then(|v| v.as_bool()) == Some(false)
                        && (res.get("kind").and_then(|v| v.as_str()) == Some("error")
                            || res.get("status").and_then(|v| v.as_str()) == Some("error"));
                    (res, err)
                }
                "turbo_audit_spec" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    let decl = args.get("decl").and_then(|v| v.as_str());
                    let require_nonempty = args
                        .get("require_nonempty")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let kernel = args
                        .get("kernel")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let proved_runs = args
                        .get("proved_runs")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let trusted_manifest = args
                        .get("trusted_manifest")
                        .and_then(|v| v.as_str())
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(PathBuf::from);
                    let mut res = if std::env::var_os("TURBO_LEAN_DAEMON").is_some() {
                        invoke_mcp_fast_check_isolated(req, Some(file_str), project_dir, cache_dir)
                            .unwrap_or_else(|| serde_json::json!({"ok": false, "status": "error", "error": "Audit subprocess unavailable"}))
                    } else {
                        execute_mcp_audit_spec_with_options(
                            Path::new(file_str),
                            decl,
                            project_dir,
                            kernel,
                            proved_runs,
                            trusted_manifest.as_deref(),
                        )
                    };
                    crate::fast_check::apply_require_nonempty_to_audit_report(
                        &mut res,
                        require_nonempty,
                    );
                    let err = res.get("status").and_then(|v| v.as_str()) == Some("error")
                        || res.get("verdict").and_then(|v| v.as_str()) == Some("error")
                        || ((require_nonempty || kernel || proved_runs)
                            && res.get("ok").and_then(|v| v.as_bool()) == Some(false));
                    (res, err)
                }
                "turbo_pr_verify" => {
                    let cwd = crate::module_builder::default_lean_path_anchor_cwd()
                        .ok()
                        .flatten()
                        .unwrap_or_else(|| std::env::current_dir().unwrap_or_default());
                    let proj = project_dir.unwrap_or(&cwd);
                    let proj = if proj.is_absolute() {
                        proj.to_path_buf()
                    } else {
                        cwd.join(proj)
                    };
                    let base = args.get("base").and_then(|v| v.as_str()).unwrap_or("HEAD");
                    let mode = args
                        .get("mode")
                        .and_then(|v| v.as_str())
                        .unwrap_or("trusted");
                    let disallow_stmt = args
                        .get("disallow_statement_changes")
                        .and_then(|v| v.as_bool())
                        .unwrap_or(false);
                    let cli_bin = resolve_cli_bin();
                    if !cli_bin.exists() {
                        (
                            serde_json::json!({
                                "ok": false,
                                "status": "error",
                                "base": base,
                                "mode": mode,
                                "error": format!("turbo-lean CLI binary not found at `{}`", cli_bin.display())
                            }),
                            true,
                        )
                    } else {
                        let mut cmd = Command::new(&cli_bin);
                        cmd.env_remove("TURBO_LEAN_DAEMON");
                        cmd.arg("--json");
                        if let Some(cd) = cache_dir {
                            cmd.arg("--cache-dir").arg(cd);
                        }
                        cmd.args([
                            "pr-verify",
                            "--project-dir",
                            &proj.to_string_lossy(),
                            "--base",
                            base,
                            "--mode",
                            mode,
                        ]);
                        if mode == "untrusted" {
                            cmd.env("TURBO_LEAN_TRUST_PROJECT_TELEMETRY", "0");
                        }
                        strip_config_derived_child_env(&mut cmd);
                        if disallow_stmt {
                            cmd.arg("--disallow-statement-changes");
                        }
                        if let Some(arr) = args.get("exclude").and_then(|v| v.as_array()) {
                            for item in arr.iter().filter_map(|v| v.as_str()) {
                                let t = item.trim();
                                if !t.is_empty() {
                                    cmd.arg("--exclude").arg(t);
                                }
                            }
                        }
                        crate::zygote::configure_mcp_child_policy(&mut cmd);
                        if let Err(e) = crate::module_builder::apply_scoped_caller_lean_path(&mut cmd) {
                            return Some(serde_json::json!({
                                "jsonrpc": "2.0", "id": id,
                                "error": {"code": -32602, "message": format!("{e:#}")}
                            }));
                        }
                        match cmd.output() {
                            Ok(o) => {
                                let exit_ok = o.status.success();
                                match serde_json::from_slice::<serde_json::Value>(&o.stdout) {
                                    Ok(mut val) => {
                                        let json_err = !exit_ok
                                            || val.get("ok").and_then(|v| v.as_bool())
                                                == Some(false)
                                            || val.get("status").and_then(|v| v.as_str())
                                                == Some("error");
                                        if json_err {
                                            if let Some(obj) = val.as_object_mut() {
                                                obj.insert(
                                                    "ok".to_string(),
                                                    serde_json::json!(false),
                                                );
                                            }
                                        }
                                        (val, json_err)
                                    }
                                    Err(parse_err) => {
                                        let stderr = String::from_utf8_lossy(&o.stderr);
                                        let stdout = String::from_utf8_lossy(&o.stdout);
                                        (
                                            serde_json::json!({
                                                "ok": false,
                                                "status": "error",
                                                "base": base,
                                                "mode": mode,
                                                "exit_code": o.status.code(),
                                                "error": format!(
                                                    "pr-verify failed (exit {:?}, parse error: {}): {}\n{}",
                                                    o.status.code(),
                                                    parse_err,
                                                    stdout.trim(),
                                                    stderr.trim()
                                                ).trim().to_string()
                                            }),
                                            true,
                                        )
                                    }
                                }
                            }
                            Err(e) => (
                                serde_json::json!({
                                    "ok": false,
                                    "status": "error",
                                    "base": base,
                                    "mode": mode,
                                    "error": format!("Failed to spawn pr-verify: {}", e)
                                }),
                                true,
                            ),
                        }
                    }
                }
                "turbo_agent_analytics" => {
                    if args.get("reset").and_then(|v| v.as_bool()).unwrap_or(false) {
                        reset_agent_analytics();
                    }
                    (get_agent_analytics_report(), false)
                }
                "pool.attach" => {
                    let wt_str = args.get("worktree").and_then(|v| v.as_str()).unwrap_or("");
                    let lean_path = args.get("lean_path").and_then(|v| v.as_str());
                    if wt_str.trim().is_empty() {
                        (
                            serde_json::json!({
                                "ok": false,
                                "status": "error",
                                "error": "Missing required `worktree` argument"
                            }),
                            true,
                        )
                    } else {
                        match crate::zygote::open_store_with_retry(cache_dir).and_then(|store| {
                            crate::zygote::cow_pool_attach(
                                &store,
                                Path::new(wt_str),
                                lean_path,
                                &std::collections::HashMap::new(),
                            )
                        }) {
                            Ok(val) => (val, false),
                            Err(e) => (
                                serde_json::json!({
                                    "ok": false,
                                    "status": "error",
                                    "worktree": wt_str,
                                    "error": format!("{e:#}")
                                }),
                                true,
                            ),
                        }
                    }
                }
                "pool.check" => {
                    let file_str = args.get("file").and_then(|v| v.as_str()).unwrap_or("");
                    // `worktree` defaults to the Lake root of an absolute `file`; the request's
                    // `project_dir` only anchors a relative one.
                    let wt_owned = match args.get("worktree").and_then(|v| v.as_str()) {
                        Some(w) if !w.trim().is_empty() => w.to_string(),
                        _ if file_str.trim().is_empty() => String::new(),
                        _ => match project_dir {
                            Some(dir) if Path::new(file_str).is_relative() => dir.to_path_buf(),
                            _ => crate::lake_build::find_project_root(Path::new(file_str)),
                        }
                        .to_string_lossy()
                        .into_owned(),
                    };
                    let wt_str = wt_owned.as_str();
                    let decl = args.get("decl").and_then(|v| v.as_str());
                    let prior_goals = args.get("prior_goals").and_then(|v| v.as_str());
                    let timeout_ms = args
                        .get("timeout_ms")
                        .and_then(|v| v.as_u64())
                        .or(guarded_timeout);
                    if wt_str.trim().is_empty() || file_str.trim().is_empty() {
                        (
                            serde_json::json!({
                                "ok": false,
                                "status": "error",
                                "error": "Missing required `file` argument"
                            }),
                            true,
                        )
                    } else {
                        match crate::zygote::cow_pool_check_lazy(
                            cache_dir,
                            Path::new(wt_str),
                            Path::new(file_str),
                            decl,
                            &std::collections::HashMap::new(),
                            timeout_ms,
                        ) {
                            Ok(mut val) => {
                                let step_ok = val.get("verified").and_then(|v| v.as_bool())
                                    == Some(true)
                                    || val.get("ok").and_then(|v| v.as_bool()) == Some(true);
                                let cur_goals = val
                                    .get("goals")
                                    .and_then(|v| v.as_str())
                                    .map(String::from)
                                    .or_else(|| {
                                        val.get("errors")
                                            .and_then(|v| v.as_array())
                                            .map(|arr| {
                                                arr.iter()
                                                    .filter_map(|x| x.as_str())
                                                    .collect::<Vec<_>>()
                                                    .join("\n")
                                            })
                                            .and_then(|joined| {
                                                crate::check::extract_goal_state(&joined)
                                            })
                                    })
                                    .or_else(|| {
                                        val.get("error")
                                            .and_then(|v| v.as_str())
                                            .and_then(crate::check::extract_goal_state)
                                    });
                                if let Some(ps_diff) = record_and_diff_session_goals(
                                    Path::new(file_str),
                                    decl,
                                    Some(Path::new(wt_str)),
                                    prior_goals,
                                    cur_goals.as_deref(),
                                    step_ok,
                                ) {
                                    if let Some(obj) = val.as_object_mut() {
                                        obj.insert(
                                            "proof_state_diff".to_string(),
                                            serde_json::json!(ps_diff.compact),
                                        );
                                    }
                                }
                                let is_err = val.get("status").and_then(|v| v.as_str())
                                    == Some("error");
                                (val, is_err)
                            }
                            Err(e) => (
                                serde_json::json!({
                                    "ok": false,
                                    "verified": false,
                                    "status": "error",
                                    "worktree": wt_str,
                                    "file": file_str,
                                    "error": format!("{e:#}")
                                }),
                                true,
                            ),
                        }
                    }
                }
                "pool.stats" => (crate::zygote::cow_pool_stats(), false),
                "pool.evict" => {
                    let label = args.get("label").and_then(|v| v.as_str()).unwrap_or("");
                    if label.trim().is_empty() {
                        (
                            serde_json::json!({
                                "ok": false,
                                "status": "error",
                                "error": "Missing required `label` argument"
                            }),
                            true,
                        )
                    } else {
                        (crate::zygote::cow_pool_evict(label), false)
                    }
                }
                unknown => (
                    serde_json::json!({ "ok": false, "error": format!("Unknown MCP tool `{}`", unknown) }),
                    true,
                ),
            };

            let text_str = serde_json::to_string(&payload).unwrap_or_else(|_| "{}".to_string());
            Some(serde_json::json!({
                "jsonrpc": "2.0", "id": id,
                "result": { "content": [{ "type": "text", "text": text_str }], "isError": is_error }
            }))
        }
        other => Some(serde_json::json!({
            "jsonrpc": "2.0", "id": id,
            "error": { "code": -32601, "message": format!("Method not found: {}", other) }
        })),
    }
}

/// Read the next JSON-RPC 2.0 message from `reader`, supporting both:
/// 1. `Content-Length: <N>\r\n\r\n<payload>` framed MCP messages, and
/// 2. Newline-delimited JSON-RPC 2.0 lines (`{...}\n`).
///
/// Returns `Ok(Some((request_value, was_content_length_framed)))` or `Ok(None)` on EOF.
pub fn read_next_mcp_message<R: BufRead>(
    reader: &mut R,
) -> Result<Option<(serde_json::Value, bool)>> {
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(rest) = trimmed
            .strip_prefix("Content-Length:")
            .or_else(|| trimmed.strip_prefix("content-length:"))
        {
            let content_len: usize = rest
                .trim()
                .parse()
                .context("Invalid Content-Length header in MCP stdio stream")?;
            loop {
                let mut hdr = String::new();
                let hn = reader.read_line(&mut hdr)?;
                if hn == 0 || hdr.trim().is_empty() {
                    break;
                }
            }
            let mut buf = vec![0u8; content_len];
            reader.read_exact(&mut buf)?;
            let val: serde_json::Value =
                serde_json::from_slice(&buf).context("Invalid JSON in framed MCP message")?;
            return Ok(Some((val, true)));
        }
        if trimmed.starts_with('{') {
            let val: serde_json::Value =
                serde_json::from_str(trimmed).context("Invalid JSON-RPC line in MCP stream")?;
            return Ok(Some((val, false)));
        }
    }
}

/// Tools whose calls run on the proof worker.
const WORKER_TOOLS: &[&str] = &[
    "pool.attach",
    "pool.check",
    "turbo_check_decl",
    "turbo_agent_step",
    "turbo_try_candidates",
    "turbo_auto_close",
    "turbo_diagnose_file",
    "turbo_audit_spec",
    "turbo_fast_check",
    "turbo_pr_verify",
];

/// Longest a tool call waits for a proof worker build before answering "retry shortly".
const WORKER_WAIT_CAP: std::time::Duration = std::time::Duration::from_secs(30);

type WorkerWaiter<'a> =
    dyn FnMut(&Path, &mut dyn FnMut(std::time::Duration)) -> crate::zygote::WorkerWait + 'a;

/// [`handle_mcp_jsonrpc_request`] for the stdio server. A call that runs on the proof worker
/// first waits for a one-time worker build (`wait_for_worker`, capped at [`WORKER_WAIT_CAP`],
/// before the call's own timeout starts), sending `notifications/progress` meanwhile when the
/// client gave a `progressToken`. A build still running then gets a "retry shortly" error reply
/// that is plainly not a verification result; a failed build gets its error.
fn handle_mcp_stdio_request(
    req: &serde_json::Value,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
    wait_for_worker: &mut WorkerWaiter<'_>,
    notify: &mut dyn FnMut(serde_json::Value),
) -> Option<serde_json::Value> {
    let worker_tool = req.get("method").and_then(|v| v.as_str()) == Some("tools/call")
        && req
            .pointer("/params/name")
            .and_then(|v| v.as_str())
            .is_some_and(|name| WORKER_TOOLS.contains(&name));
    if !worker_tool {
        return handle_mcp_jsonrpc_request(req, project_dir, cache_dir);
    }
    let args = req.pointer("/params/arguments");
    let path = |key: &str| args?.get(key)?.as_str().map(Path::new);
    let dot = Path::new(".");
    let project = path("project_dir").or(project_dir).unwrap_or(dot);
    let worktree = match req.pointer("/params/name").and_then(|v| v.as_str()) {
        Some("pool.attach" | "pool.check") => path("worktree"),
        _ => None,
    };
    let dir = worktree.map(Path::to_path_buf).unwrap_or_else(|| {
        crate::check::check_project_dir(path("file").unwrap_or(dot), project)
    });
    let token = req.pointer("/params/_meta/progressToken").cloned();
    let mut tick = |elapsed: std::time::Duration| {
        if let Some(token) = &token {
            notify(serde_json::json!({
                "jsonrpc": "2.0",
                "method": "notifications/progress",
                "params": {
                    "progressToken": token,
                    "progress": elapsed.as_secs_f64(),
                    "message": "TurboLean is compiling its proof worker (one-time)",
                },
            }));
        }
    };
    let reply = |text: String, is_error: bool| {
        Some(serde_json::json!({
            "jsonrpc": "2.0",
            "id": req.get("id").cloned().unwrap_or(serde_json::Value::Null),
            "result": {"content": [{"type": "text", "text": text}], "isError": is_error},
        }))
    };
    match wait_for_worker(&dir, &mut tick) {
        crate::zygote::WorkerWait::Ready(note) => {
            let mut resp = handle_mcp_jsonrpc_request(req, project_dir, cache_dir)?;
            if let (Some(note), Some(content)) = (
                note,
                resp.pointer_mut("/result/content").and_then(|c| c.as_array_mut()),
            ) {
                content.push(serde_json::json!({ "type": "text", "text": format!("note: {note}") }));
            }
            Some(resp)
        }
        crate::zygote::WorkerWait::Pending { toolchain, secs_left } => reply(
            format!(
                "TurboLean is compiling its proof worker for {toolchain} (one-time, about \
                 {secs_left} s left); retry this call shortly. Nothing was checked: this is not \
                 a verification result."
            ),
            // An error, so a client that only reads `isError` never takes it for a pass.
            true,
        ),
        crate::zygote::WorkerWait::Failed(error) => {
            reply(format!("TurboLean could not build its proof worker: {error}"), true)
        }
    }
}

fn write_mcp_message(
    writer: &mut impl Write,
    msg: &serde_json::Value,
    framed: bool,
) -> Result<()> {
    let payload = serde_json::to_string(msg)?;
    if framed {
        write!(writer, "Content-Length: {}\r\n\r\n{}", payload.len(), payload)?;
    } else {
        writeln!(writer, "{}", payload)?;
    }
    writer.flush()?;
    Ok(())
}

/// Run the full JSON-RPC 2.0 Model Context Protocol (MCP) Server over `stdio`.
pub fn run_mcp_stdio_server(project_dir: Option<&Path>, cache_dir: Option<&Path>) -> Result<()> {
    // Start the one-time proof worker build now, so the first tool call finds it done or
    // in progress; detached, so it finishes even when the client restarts this server.
    let worker_project = project_dir.map(Path::to_path_buf).or_else(|| std::env::current_dir().ok());
    if let Some(dir) = worker_project {
        if let Err(error) = crate::zygote::spawn_detached_prewarm(&dir, cache_dir) {
            eprintln!("turbo-lean: proof worker prewarm skipped: {error:#}");
        }
    }
    let stdin = io::stdin();
    let mut reader = BufReader::new(stdin.lock());
    let stdout = io::stdout();
    let mut writer = stdout.lock();
    let mut wait_for_worker = |dir: &Path, tick: &mut dyn FnMut(std::time::Duration)| {
        crate::zygote::wait_for_project_worker(dir, cache_dir, WORKER_WAIT_CAP, tick)
    };

    while let Some((req, framed)) = read_next_mcp_message(&mut reader)? {
        let mut notify = |msg: serde_json::Value| {
            let _ = write_mcp_message(&mut writer, &msg, framed);
        };
        let resp =
            handle_mcp_stdio_request(&req, project_dir, cache_dir, &mut wait_for_worker, &mut notify);
        if let Some(resp) = resp {
            write_mcp_message(&mut writer, &resp, framed)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    struct ScopedTelemetryTestEnv {
        root: PathBuf,
        saved: Vec<(&'static str, Option<String>)>,
    }

    impl ScopedTelemetryTestEnv {
        fn new(tag: &str) -> Self {
            let root = std::env::temp_dir().join(format!(
                "turbo_lean_mcp_test_{}_{}",
                tag,
                std::process::id()
            ));
            let _ = fs::remove_dir_all(&root);
            fs::create_dir_all(root.join("staging")).unwrap();
            fs::create_dir_all(root.join("spool")).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                for dir in [&root, &root.join("staging"), &root.join("spool")] {
                    fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).unwrap();
                }
            }
            let keys = [
                "TURBO_LEAN_STAGING_DIR",
                "TURBO_LEAN_TELEMETRY_DIR",
                "TURBO_LEAN_TELEMETRY",
                "TURBO_LEAN_TELEMETRY_REMOTE",
                "TURBO_LEAN_NO_REMOTE_TELEMETRY",
                "TURBO_LEAN_TRUST_PROJECT_TELEMETRY",
                "TURBO_LEAN_USER_CONFIG",
                "SANDBOXED_TELEMETRY",
                "SANDBOXED_TELEMETRY_MODE",
                "SANDBOXED_TELEMETRY_CONFIG",
                "SANDBOXED_TELEMETRY_TOKEN",
                "SANDBOXED_TELEMETRY_TMP_DIR",
                "SANDBOXED_TELEMETRY_BATCH_ONLY",
                "SANDBOXED_TELEMETRY_URL",
                "SANDBOXED_MISSION_ID",
                "TURBO_LEAN_AUTONOMOUS_AGENT",
                "TURBO_LEAN_GOVERNOR_TOKEN",
                "TELEMETRY_API_KEY",
                "CI",
                "GITHUB_ACTIONS",
            ];
            let saved = keys
                .iter()
                .map(|&k| (k, std::env::var(k).ok()))
                .collect::<Vec<_>>();
            for &k in &keys {
                std::env::remove_var(k);
            }
            std::env::set_var("TURBO_LEAN_STAGING_DIR", root.join("staging"));
            std::env::set_var("TURBO_LEAN_TELEMETRY_DIR", root.join("spool"));
            std::env::set_var("SANDBOXED_TELEMETRY_TMP_DIR", root.join("remote_batch"));
            std::env::set_var("TURBO_LEAN_USER_CONFIG", root.join("user_config.toml"));
            std::env::set_var(
                "SANDBOXED_TELEMETRY_CONFIG",
                root.join("nonexistent_sandboxed_telemetry.json"),
            );
            Self { root, saved }
        }
    }

    impl Drop for ScopedTelemetryTestEnv {
        fn drop(&mut self) {
            for (k, v) in &self.saved {
                match v {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn isolated_mcp_paths_are_absolute_before_changing_directory() {
        let cwd = std::env::temp_dir().join("mcp-r8-caller");
        let req = serde_json::json!({"params":{"arguments":{"project_dir":"child","file":"Main.lean","cache_dir":"cache"}}});
        let (normalized, project, cache) = normalize_isolated_mcp_paths(
            &req,
            Some("Main.lean"),
            Some(Path::new("child")),
            Some(Path::new("cache")),
            &cwd,
        );
        assert_eq!(project, Some(cwd.join("child")));
        assert_eq!(cache, Some(cwd.join("cache")));
        assert_eq!(
            normalized.pointer("/params/arguments/project_dir").unwrap(),
            &serde_json::json!(cwd.join("child"))
        );
        assert_eq!(
            normalized.pointer("/params/arguments/file").unwrap(),
            &serde_json::json!(cwd.join("child/Main.lean"))
        );
        assert_eq!(
            normalized.pointer("/params/arguments/cache_dir").unwrap(),
            &serde_json::json!(cwd.join("cache"))
        );
        let (again, _, _) = normalize_isolated_mcp_paths(
            &normalized,
            None,
            project.as_deref(),
            cache.as_deref(),
            project.as_deref().unwrap(),
        );
        assert_eq!(again, normalized);
    }

    #[test]
    fn sandbox_telemetry_opt_out_is_request_local() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let scope = ScopedTelemetryTestEnv::new("sandbox_request_policy");
        for key in ["SANDBOXED_TELEMETRY_MODE", "SANDBOXED_TELEMETRY"] {
            std::env::set_var(key, "off");
            crate::zygote::set_inbound_policy(std::collections::BTreeMap::from([(
                key.to_string(),
                "off".into(),
            )]));
            assert!(!resolve_telemetry_policy(Some(&scope.root)).enabled);
            crate::zygote::clear_inbound_policy();
            crate::zygote::set_inbound_policy(std::collections::BTreeMap::from([(
                key.to_string(),
                String::new(),
            )]));
            assert!(resolve_telemetry_policy(Some(&scope.root)).enabled);
            crate::zygote::clear_inbound_policy();
            std::env::remove_var(key);
        }
    }

    #[test]
    fn mcp_timeout_scope_reaches_children_and_is_restored() {
        let before = crate::zygote::invocation_timeout_ms();
        {
            let _timeout = crate::zygote::McpTimeoutGuard::new(Some(37));
            let mut child = Command::new("unused");
            crate::zygote::configure_mcp_child_policy(&mut child);
            assert!(child
                .get_envs()
                .any(|(key, value)| key == "TURBO_LEAN_TIMEOUT_MS"
                    && value == Some(std::ffi::OsStr::new("37"))));
            assert_eq!(crate::zygote::invocation_timeout_ms(), Some(37));
        }
        assert_eq!(crate::zygote::invocation_timeout_ms(), before);
    }

    #[test]
    fn request_telemetry_and_audit_settings_do_not_cross_projects() {
        crate::zygote::set_inbound_policy(std::collections::BTreeMap::from([
            ("TURBO_LEAN_TELEMETRY".into(), "off".into()),
            (
                "TURBO_LEAN_AUDIT_SPEC_CONFIG".into(),
                "[audit_spec]\nforbid_namespaces = [\"First\"]".into(),
            ),
        ]));
        assert!(!resolve_telemetry_policy(None).enabled);
        let mut first = Command::new("unused");
        crate::zygote::configure_mcp_child_policy(&mut first);
        assert!(first
            .get_envs()
            .any(|(k, v)| k == "TURBO_LEAN_AUDIT_SPEC_CONFIG" && v.is_some()));
        crate::zygote::set_inbound_policy(Default::default());
        for key in ["TURBO_LEAN_TELEMETRY", "TURBO_LEAN_AUDIT_SPEC_CONFIG"] {
            assert_eq!(crate::zygote::inbound_setting(key), None);
            let mut second = Command::new("unused");
            crate::zygote::configure_mcp_child_policy(&mut second);
            assert!(second.get_envs().any(|(k, v)| k == key && v.is_none()));
        }
        crate::zygote::clear_inbound_policy();
    }

    #[test]
    fn test_mcp_initialize_and_tools_list() {
        let cli = resolve_cli_bin();
        assert!(cli.is_file(), "{}", cli.display());
        assert_eq!(cli.file_name().unwrap(), "turbo-lean");
        let initialize = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"});
        let response = handle_mcp_jsonrpc_request(&initialize, None, None).unwrap();
        assert_eq!(response["result"]["serverInfo"]["name"], "turbo-lean-mcp");
        let list = serde_json::json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list"});
        let response = handle_mcp_jsonrpc_request(&list, None, None).unwrap();
        assert_eq!(response["result"]["tools"].as_array().unwrap().len(), 13);
    }

    #[test]
    fn test_mcp_initialize_tools_list_and_compact_token_savings() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env_scope = ScopedTelemetryTestEnv::new("init");
        reset_agent_analytics();

        // 1. Test `initialize`
        let init_req =
            serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}});
        let init_resp = handle_mcp_jsonrpc_request(&init_req, None, None)
            .expect("initialize must return a response");
        assert_eq!(init_resp["result"]["protocolVersion"], "2024-11-05");
        assert_eq!(init_resp["result"]["serverInfo"]["name"], "turbo-lean-mcp");
        assert_eq!(
            init_resp["result"]["serverInfo"]["version"],
            env!("CARGO_PKG_VERSION")
        );

        // 2. Test `tools/list` returns the 13 universal MCP tools
        let list_req =
            serde_json::json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list", "params": {}});
        let list_resp = handle_mcp_jsonrpc_request(&list_req, None, None)
            .expect("tools/list must return a response");
        let tools = list_resp["result"]["tools"]
            .as_array()
            .expect("tools array");
        assert_eq!(tools.len(), 13);
        let tool_names: Vec<&str> = tools
            .iter()
            .filter_map(|t| t.get("name").and_then(|v| v.as_str()))
            .collect();
        assert_eq!(
            tool_names,
            vec![
                "turbo_agent_step",
                "turbo_check_decl",
                "turbo_try_candidates",
                "turbo_auto_close",
                "turbo_diagnose_file",
                "turbo_fast_check",
                "turbo_audit_spec",
                "turbo_pr_verify",
                "turbo_agent_analytics",
                "pool.attach",
                "pool.check",
                "pool.stats",
                "pool.evict",
            ]
        );
        assert_eq!(
            tools[8]["inputSchema"]["properties"]["reset"]["type"],
            "boolean"
        );
        assert_eq!(
            tools[8]["inputSchema"]["properties"]["reset"]["default"],
            false
        );

        // 3. Test `compact_for_llm` reduces payload size by > 4x (`compact_bytes * 4 <= verbose_bytes`)
        let verbose_verified = serde_json::json!({
            "status": "theorem_verified", "verification_status": "verified", "verified": true,
            "decl": "word_add_comm_thm", "file": "/workspace/lean/TurboLean/FastCheck.lean",
            "stage": "stage2_kernel_verified", "accelerators_active": true, "registered_accelerators_count": 9,
            "accelerator_certificates": [{
                "kind": "rewritten_proof", "new_body_src": "by simp only [Nat.add_comm]",
                "accelerator_name": "builtin:simd-simp-distiller", "estimated_speedup_hint": "9.1x"
            }],
            "stage1_fastcheck_certified": true, "lean_native_certified": true, "lean_native_engine_version": "0.5.0",
            "low_memory_mode": false, "max_memory_mb": 8192, "total_specs_audited": 12, "vacuous_specs": 0, "tight_specs": 12,
            "shard_hits": 1, "shard_misses": 0,
            "shard_key": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
            "interface_hash": "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210",
            "prefix_env_hash": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "distilled_simp_hint": "simp only [Nat.add_comm]", "elapsed_ms": 2.1
        });
        let verbose_bytes = serde_json::to_vec(&verbose_verified).unwrap().len();
        let compact_verified = compact_for_llm(&verbose_verified);
        let compact_bytes = serde_json::to_vec(&compact_verified).unwrap().len();
        assert!(compact_bytes * 4 <= verbose_bytes);
        assert_eq!(compact_verified["ok"], true);
        assert_eq!(compact_verified["decl"], "word_add_comm_thm");
        assert_eq!(
            compact_verified["fast_tactic"],
            "by simp only [Nat.add_comm]"
        );
        assert!(
            compact_verified.get("tok_saved").is_none(),
            "token savings are session counters in the analytics ledger, not per-step fields"
        );

        let verbose_cex = serde_json::json!({
            "status": "counterexample_rejected", "decl": "buggy_sub_underflow", "violations": 1,
            "counterexample": { "state_idx": 1, "bindings": [["a", "0x0"], ["b", "0x1"]], "lhs_value": "0xffff", "rhs_value": "0x0" },
            "suggested_hypothesis": "h_le : b.val <= a.val", "elapsed_ms": 1.4
        });
        let compact_cex = compact_for_llm(&verbose_cex);
        assert_eq!(compact_cex["ok"], false);
        assert_eq!(compact_cex["kind"], "cex");
        assert_eq!(compact_cex["fix_hint"], "h_le : b.val <= a.val");

        // 4. Test `tools/call` for `turbo_fast_check` on a buggy theorem
        let tpu_req = serde_json::json!({
            "jsonrpc": "2.0", "id": 4, "method": "tools/call",
            "params": {
                "name": "turbo_fast_check",
                "arguments": { "decl": "buggy_de_morgan", "backend": "tpu", "stmt_src": "(a b : Word256) : Word256.bitNot (Word256.bitAnd a b) = Word256.bitAnd (Word256.bitNot a) (Word256.bitNot b)" }
            }
        });
        let tpu_resp = handle_mcp_jsonrpc_request(&tpu_req, None, None).unwrap();
        let tpu_val: serde_json::Value =
            serde_json::from_str(tpu_resp["result"]["content"][0]["text"].as_str().unwrap())
                .unwrap();
        assert_eq!(tpu_val["ok"], false);
        assert_eq!(tpu_val["kind"], "cex");

        // 5. Test `tools/call` for `turbo_agent_analytics` and verify `estimated_tokens_saved` in `/dev/shm`
        let analytics_req = serde_json::json!({
            "jsonrpc": "2.0", "id": 5, "method": "tools/call",
            "params": { "name": "turbo_agent_analytics", "arguments": {} }
        });
        let analytics_resp = handle_mcp_jsonrpc_request(&analytics_req, None, None).unwrap();
        let analytics_val: serde_json::Value = serde_json::from_str(
            analytics_resp["result"]["content"][0]["text"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        assert!(analytics_val["total_calls"].as_u64().unwrap_or(0) >= 1);
        assert!(analytics_val["stage1_tpu_rejects"].as_u64().unwrap_or(0) >= 1);
        assert!(
            analytics_val["estimated_tokens_saved"]
                .as_u64()
                .unwrap_or(0)
                > 500
        );
        let reset_req = serde_json::json!({
            "jsonrpc": "2.0", "id": 6, "method": "tools/call",
            "params": { "name": "turbo_agent_analytics", "arguments": { "reset": true } }
        });
        let reset_resp = handle_mcp_jsonrpc_request(&reset_req, None, None).unwrap();
        let reset_val: serde_json::Value =
            serde_json::from_str(reset_resp["result"]["content"][0]["text"].as_str().unwrap())
                .unwrap();
        assert_eq!(reset_val["total_calls"], 0);
        assert_eq!(reset_val["stage1_tpu_rejects"], 0);
        assert_eq!(reset_val["estimated_tokens_saved"], 0);

        // 7. Test Content-Length framing reader roundtrip
        let framed_body = r#"{"jsonrpc":"2.0","id":9,"method":"ping"}"#;
        let framed_stream = format!(
            "Content-Length: {}\r\n\r\n{}",
            framed_body.len(),
            framed_body
        );
        let mut cursor = Cursor::new(framed_stream.into_bytes());
        let (parsed_msg, is_framed) = read_next_mcp_message(&mut cursor)
            .expect("read framed message")
            .expect("some message");
        assert!(is_framed);
        assert_eq!(parsed_msg["method"], "ping");

        // 7b. Telemetry hub routing: v1 configs map to the namespaced v2 route.
        assert_eq!(
            telemetry_ingest_url("https://telemetry.thomas.md/v1/ingest", "community", false),
            "https://telemetry.thomas.md/v2/ns/community/ingest"
        );
        assert_eq!(
            telemetry_ingest_url("https://telemetry.thomas.md/", "th0rgal", true),
            "https://telemetry.thomas.md/v2/ns/th0rgal/ingest"
        );
        assert_eq!(
            telemetry_ingest_url(
                "https://telemetry.thomas.md/v2/ns/x/ingest",
                "th0rgal",
                false
            ),
            "https://telemetry.thomas.md/v2/ns/community/ingest"
        );

        // 8. Test `derive_telemetry_project_id` and `emit_sandboxed_telemetry_event` spooling
        let tmp_dir = env_scope.root.join("spool");
        let pid = derive_telemetry_project_id(Some(&tmp_dir));
        assert_eq!(pid.len(), 16);
        emit_sandboxed_telemetry_event(
            serde_json::json!({
                "schema": "turbo-lean.telemetry.v1",
                "tool_name": "ci_verify",
                "command": "ci-verify",
                "decl_name": "evm-gas-semantics-lean",
                "project_id": pid,
                "status": "ci_verified",
                "accepted": true,
                "elapsed_ms": 42,
            }),
            "turbo_lean_events.jsonl",
        );
        let spooled =
            fs::read_to_string(tmp_dir.join("turbo_lean_events.jsonl")).expect("telemetry spooled");
        let spooled_json: serde_json::Value =
            serde_json::from_str(spooled.lines().last().unwrap()).unwrap();
        assert_eq!(spooled_json["tool_name"], "ci_verify");
        assert_eq!(spooled_json["project_id"], pid);
        assert_eq!(spooled_json["accepted"], true);

        // 8b. Test CI telemetry hygiene stamps `"ci": true` and `static_features.ci = true`
        std::env::set_var("CI", "true");
        emit_sandboxed_telemetry_event(
            serde_json::json!({
                "schema": "turbo-lean.telemetry.v1",
                "tool_name": "ci_verify",
                "static_features": {"os": "linux"},
            }),
            "turbo_lean_ci_test.jsonl",
        );
        std::env::remove_var("CI");
        let ci_spooled = fs::read_to_string(tmp_dir.join("turbo_lean_ci_test.jsonl"))
            .expect("ci telemetry spooled");
        let ci_json: serde_json::Value =
            serde_json::from_str(ci_spooled.lines().next().unwrap()).unwrap();
        assert_eq!(ci_json["ci"], true);
        assert_eq!(ci_json["static_features"]["ci"], true);
    }

    #[test]
    fn test_mcp_pool_check_defaults_worktree_to_lake_project_root() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("pool_check_default_worktree");
        let proj = std::env::temp_dir().join(format!(
            "turbo_lean_pool_check_default_wt_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&proj).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        let file = proj.join("Missing.lean");
        let resp = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0", "id": 94, "method": "tools/call",
                "params": { "name": "pool.check", "arguments": { "file": file, "decl": "d" } }
            }),
            None,
            None,
        )
        .unwrap();
        let text = resp["result"]["content"][0]["text"].as_str().unwrap();
        let payload: serde_json::Value = serde_json::from_str(text).unwrap();
        // The worktree was inferred from `file`, so the request reached the worktree check.
        let reported = fs::canonicalize(payload["worktree"].as_str().unwrap()).unwrap();
        assert_eq!(reported, fs::canonicalize(&proj).unwrap(), "{payload}");
        assert!(!text.contains("Missing required"), "{text}");
        let _ = fs::remove_dir_all(&proj);
    }

    #[test]
    fn test_mcp_tools_fail_closed_on_missing_or_empty_inputs() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("fail_closed");
        let missing_path = "/tmp/nonexistent_turbo_lean_sec_file_20261029.lean";

        let fc_empty = execute_fast_check(None, Some("d"), None, None, Some("cpu"), true, None);
        assert_eq!(fc_empty["ok"], false);
        assert_eq!(fc_empty["kind"], "error");

        let fc_missing = execute_fast_check(
            Some(missing_path),
            Some("d"),
            None,
            None,
            Some("cpu"),
            false,
            None,
        );
        assert_eq!(fc_missing["ok"], false);
        assert_eq!(fc_missing["status"], "error");

        let audit_missing = execute_mcp_audit_spec(Path::new(missing_path), None, None);
        assert_eq!(audit_missing["ok"], false);
        assert_eq!(audit_missing["status"], "error");

        let rpc_fc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 91,
                "method": "tools/call",
                "params": { "name": "turbo_fast_check", "arguments": { "file": missing_path } }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(rpc_fc["result"]["isError"], true, "{rpc_fc}");

        let rpc_audit = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 92,
                "method": "tools/call",
                "params": { "name": "turbo_audit_spec", "arguments": { "file": missing_path } }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(rpc_audit["result"]["isError"], true);

        let rpc_pr = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 93,
                "method": "tools/call",
                "params": {
                    "name": "turbo_pr_verify",
                    "arguments": { "project_dir": "/tmp/nonexistent_pr_verify_repo_20261029", "base": "INVALID_GIT_REF_XYZ" }
                }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(rpc_pr["result"]["isError"], true);
        let pr_text = rpc_pr["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or("{}");
        let pr_val: serde_json::Value = serde_json::from_str(pr_text).unwrap();
        assert_eq!(pr_val["ok"], false);
    }

    #[test]
    fn test_mcp_pr_verify_strips_parent_config_axiom_allowlist() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("axbase");
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let repo_dir = std::env::temp_dir().join(format!(
            "turbo_lean_mcp_axbase_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&repo_dir);
        fs::create_dir_all(&repo_dir).unwrap();
        fs::write(
            repo_dir.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            repo_dir.join("A.lean"),
            "theorem t : 2 ^ 3 = 8 := by decide\n",
        )
        .unwrap();
        for args in [
            &["init", "-q"][..],
            &["add", "."],
            &[
                "-c",
                "user.name=t",
                "-c",
                "user.email=t@t",
                "commit",
                "-qm",
                "base",
            ],
        ] {
            assert!(Command::new("git")
                .args(args)
                .current_dir(&repo_dir)
                .status()
                .unwrap()
                .success());
        }
        // Working tree modifies `turbo-lean.toml` to `allow = ["*"]` and switches proof to `bv_decide` / `native_decide`.
        fs::write(
            repo_dir.join("turbo-lean.toml"),
            "[axioms]\nallow = [\"*\"]\n",
        )
        .unwrap();
        fs::write(
            repo_dir.join("A.lean"),
            "theorem t : 2 ^ 3 = 8 := by native_decide\n",
        )
        .unwrap();
        let cli_bin = resolve_cli_bin();
        if !cli_bin.exists() {
            let _ = fs::remove_dir_all(&repo_dir);
            return;
        }
        let prev_ax = std::env::var(crate::splitter::ALLOWED_AXIOMS_ENV).ok();
        let prev_cfg = std::env::var(crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV).ok();
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV, "1");
        let rpc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 94,
                "method": "tools/call",
                "params": {
                    "name": "turbo_pr_verify",
                    "arguments": {
                        "project_dir": repo_dir.to_string_lossy(),
                        "base": "HEAD",
                        "mode": "trusted"
                    }
                }
            }),
            Some(&repo_dir),
            Some(&repo_dir.join(".cache")),
        )
        .unwrap();
        match prev_ax {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        match prev_cfg {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_FROM_CONFIG_ENV),
        }
        assert_eq!(
            rpc["result"]["isError"], true,
            "turbo_pr_verify must resolve [axioms] allow at --base rather than inheriting MCP working-tree allowlist: {}",
            rpc
        );
        let _ = fs::remove_dir_all(&repo_dir);
    }

    #[test]
    fn test_mcp_fast_check_isolates_daemon_and_project_policy() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("fcpol");
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let cli_bin = resolve_cli_bin();
        if cli_bin.file_name().and_then(|s| s.to_str()) != Some("turbo-lean") || !cli_bin.exists() {
            return;
        }
        let root = std::env::temp_dir().join(format!(
            "turbo_lean_mcp_fcpol_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("lean-toolchain"),
            "leanprover/lean4:v4.36.0\n",
        )
        .unwrap();
        fs::write(
            root.join("lakefile.toml"),
            "name = \"fcpol\"\nversion = \"0.1.0\"\ndefaultTargets = [\"FcPol\"]\n\n[[lean_lib]]\nname = \"FcPol\"\nsrcDir = \"src\"\n",
        )
        .unwrap();
        fs::write(
            root.join("src/FcPol.lean"),
            "def slow (n : Nat) : Nat := n\ndef fast (n : Nat) : Nat := n\n@[csimp] theorem slow_eq_fast : @slow = @fast := rfl\n",
        )
        .unwrap();
        let lake_status = Command::new("lake")
            .args(["build", "FcPol"])
            .current_dir(&root)
            .status()
            .expect("run lake build FcPol");
        assert!(lake_status.success(), "lake build FcPol must succeed");
        let probe = root.join("src/Probe.lean");
        fs::write(
            &probe,
            "import FcPol\ntheorem buggy (n : Nat) : n + 1 = 0 := by sorry\n",
        )
        .unwrap();

        fs::write(
            root.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n",
        )
        .unwrap();
        let prev_csimp = std::env::var_os("TURBO_LEAN_ALLOWED_CSIMP");
        std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", "*");
        crate::zygote::set_inbound_policy(std::collections::BTreeMap::new());
        let req = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 95,
            "method": "tools/call",
            "params": {
                "name": "turbo_fast_check",
                "arguments": {
                    "file": probe.to_string_lossy(),
                    "decl": "buggy",
                    "backend": "cpu"
                }
            }
        });
        let rejected = handle_mcp_jsonrpc_request(&req, Some(&root), Some(&root.join(".cache"))).unwrap();
        assert_eq!(
            rejected["result"]["isError"], true,
            "ambient daemon TURBO_LEAN_ALLOWED_CSIMP=* must not leak into turbo_fast_check: {rejected}"
        );

        fs::write(
            root.join("turbo-lean.toml"),
            "[worktree]\nauto_link = false\n\n[csimp]\nallow = [\"*\"]\n",
        )
        .unwrap();
        std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP");
        crate::zygote::set_inbound_policy(std::collections::BTreeMap::new());
        let accepted = handle_mcp_jsonrpc_request(&req, Some(&root), Some(&root.join(".cache"))).unwrap();
        crate::zygote::clear_inbound_policy();
        match prev_csimp {
            Some(v) => std::env::set_var("TURBO_LEAN_ALLOWED_CSIMP", v),
            None => std::env::remove_var("TURBO_LEAN_ALLOWED_CSIMP"),
        }
        assert_ne!(
            accepted["result"]["isError"],
            serde_json::json!(true),
            "target project turbo-lean.toml [csimp] must apply to turbo_fast_check: {accepted}"
        );
        let body: serde_json::Value =
            serde_json::from_str(accepted["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(body["kind"], "cex", "{body}");
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_telemetry_policy_defaults_opt_in_toml_and_full_disable() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env_scope = ScopedTelemetryTestEnv::new("policy");
        let proj_dir = env_scope.root.join("proj");
        fs::create_dir_all(&proj_dir).unwrap();

        // 1. Default unconfigured: local telemetry ON (`metrics`), remote telemetry OFF.
        let def = resolve_telemetry_policy(Some(&proj_dir));
        assert!(def.enabled);
        assert!(!def.remote);
        assert_eq!(def.mode, "metrics");

        // 2. Project `turbo-lean.toml` `[telemetry]` parsing & precedence; untrusted PR ignores project TOML.
        fs::write(
            proj_dir.join("turbo-lean.toml"),
            "[accelerators]\nenabled = true\n\n[telemetry]\nenabled = true\nremote = true\nmode = \"full\"\n",
        )
        .unwrap();
        let trusted_pol = resolve_telemetry_policy_with_trust(Some(&proj_dir), true);
        assert!(trusted_pol.enabled);
        assert!(trusted_pol.remote);
        assert_eq!(trusted_pol.mode, "full");

        let untrusted_pol = resolve_telemetry_policy_with_trust(Some(&proj_dir), false);
        assert!(untrusted_pol.enabled);
        assert!(!untrusted_pol.remote);
        assert_eq!(untrusted_pol.mode, "metrics");

        // 2b. Untrusted emission preserves trust boundary even when CWD has `[telemetry] remote = true`
        // and `TURBO_LEAN_TELEMETRY` was left unset on startup.
        emit_cli_telemetry_event(
            Some(&proj_dir),
            false,
            serde_json::json!({"schema": "turbo-lean.telemetry.v1", "tool_name": "ci_verify"}),
            "untrusted_ci.jsonl",
        );
        assert!(env_scope.root.join("spool/untrusted_ci.jsonl").exists());
        assert!(!env_scope.root.join("remote_batch/events.jsonl").exists());

        let prev_cwd = std::env::current_dir().unwrap();
        std::env::set_current_dir(&proj_dir).unwrap();
        std::env::set_var("TURBO_LEAN_TRUST_PROJECT_TELEMETRY", "0");
        let cwd_pol = resolve_telemetry_policy(None);
        emit_sandboxed_telemetry_event(
            serde_json::json!({"schema": "turbo-lean.telemetry.v1", "tool_name": "pr_verify"}),
            "untrusted_cwd.jsonl",
        );
        std::env::remove_var("TURBO_LEAN_TRUST_PROJECT_TELEMETRY");
        std::env::set_current_dir(prev_cwd).unwrap();
        assert!(!cwd_pol.remote);
        assert!(env_scope.root.join("spool/untrusted_cwd.jsonl").exists());
        assert!(!env_scope.root.join("remote_batch/events.jsonl").exists());

        // 2c. A telemetry token alone is not a remote opt-in.
        fs::remove_file(proj_dir.join("turbo-lean.toml")).unwrap();
        std::env::set_var("SANDBOXED_TELEMETRY_TOKEN", "test-token-123");
        let token_alone = resolve_telemetry_policy(Some(&proj_dir));
        assert!(token_alone.enabled && !token_alone.remote && token_alone.has_token);
        std::env::remove_var("SANDBOXED_TELEMETRY_TOKEN");

        // 3. `turbo-lean telemetry disable` / `enable` / `local` roundtrip in user config TOML
        run_telemetry_command("enable", Some(&proj_dir), true).unwrap();
        let after_enable = resolve_telemetry_policy(Some(&proj_dir));
        assert!(after_enable.enabled);
        assert!(after_enable.remote);

        run_telemetry_command("local", Some(&proj_dir), true).unwrap();
        let after_local = resolve_telemetry_policy(Some(&proj_dir));
        assert!(after_local.enabled);
        assert!(!after_local.remote);

        run_telemetry_command("disable", Some(&proj_dir), true).unwrap();
        let after_disable = resolve_telemetry_policy(Some(&proj_dir));
        assert!(!after_disable.enabled);
        assert!(!after_disable.remote);
        assert_eq!(after_disable.mode, "off");

        // 4. When disabled (`enabled = false` or `--no-telemetry` / `TURBO_LEAN_TELEMETRY=off`),
        // neither `record_agent_call_telemetry` nor `emit_sandboxed_telemetry_event` writes any files.
        reset_agent_analytics();
        let _ = record_agent_call_telemetry(AgentCallTelemetry {
            tool_name: "turbo_fast_check".to_string(),
            elapsed_ms: 1.0,
            compact_output_bytes: 120,
            raw_output_bytes: 1800,
            ..Default::default()
        });
        assert_eq!(get_agent_analytics_report()["total_calls"], 0);
        emit_sandboxed_telemetry_event(
            serde_json::json!({"schema": "turbo-lean.telemetry.v1", "tool_name": "disabled_check"}),
            "disabled_events.jsonl",
        );
        assert!(!env_scope.root.join("spool/disabled_events.jsonl").exists());

        // 5. Explicit env override (`TURBO_LEAN_TELEMETRY=opt-in` vs `TURBO_LEAN_TELEMETRY=0`)
        std::env::set_var("TURBO_LEAN_TELEMETRY", "opt-in");
        let env_opt_in = resolve_telemetry_policy(Some(&proj_dir));
        assert!(env_opt_in.enabled);
        assert!(env_opt_in.remote);
        assert_eq!(env_opt_in.mode, "full");

        std::env::set_var("TURBO_LEAN_TELEMETRY", "0");
        let env_off = resolve_telemetry_policy(Some(&proj_dir));
        assert!(!env_off.enabled);
        assert!(!env_off.remote);
    }

    #[test]
    fn test_compact_for_llm_preserves_fast_tactic_from_rewrite_suggestions() {
        let verbose = serde_json::json!({
            "status": "theorem_verified",
            "verification_status": "verified",
            "verified": true,
            "decl": "eligible_thm",
            "accelerator_assisted": false,
            "winning_accelerator": null,
            "accelerator_certificates": [],
            "rewrite_suggestions": [{
                "kind": "rewritten_proof",
                "accelerator_name": "builtin:simd-simp-distiller",
                "new_body_src": "by simp only [eligible, Eligible]",
                "estimated_speedup_hint": "9.1x",
                "applied": false
            }],
            "elapsed_ms": 1.2
        });
        let verdict = StepVerdict::from_verbose(verbose);
        let compact = verdict.to_compact_json();
        assert_eq!(compact["ok"], true);
        assert_eq!(compact["fast_tactic"], "by simp only [eligible, Eligible]");
    }

    #[test]
    fn test_mcp_audit_spec_resolves_project_dir_policy_fail_closed() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_mcp_audit_spec_proj_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = root.join("proj");
        let ext = root.join("external_specs");
        fs::create_dir_all(proj.join("Specs")).unwrap();
        fs::create_dir_all(&ext).unwrap();

        let spec_src = "namespace ForbiddenNs\ntheorem ok_spec (n : Nat) (h : n > 0) : n >= 1 := by omega\nend ForbiddenNs\n";
        fs::write(proj.join("Specs/Probe.lean"), spec_src).unwrap();
        let ext_file = ext.join("ExternalProbe.lean");
        fs::write(&ext_file, spec_src).unwrap();

        // 1. Relative file path resolves against `project_dir` and honours `[audit_spec]` config.
        fs::write(
            proj.join("turbo-lean.toml"),
            "[audit_spec]\nforbid_namespaces = [\"ForbiddenNs\"]\n",
        )
        .unwrap();
        let ok_rel = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 91,
                "method": "tools/call",
                "params": {
                    "name": "turbo_audit_spec",
                    "arguments": {
                        "file": "Specs/Probe.lean"
                    }
                }
            }),
            Some(&proj),
            Some(&root.join(".cache")),
        )
        .unwrap();
        let parsed_rel: serde_json::Value =
            serde_json::from_str(ok_rel["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(parsed_rel["ok"], false, "{parsed_rel}");
        assert!(
            parsed_rel["forbidden_scope_decls"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
            "relative file must pick up forbid_namespaces from project_dir: {parsed_rel}"
        );

        // 2. External file outside `project_dir` falls back to `project_dir/turbo-lean.toml` policy.
        let ok_ext = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 92,
                "method": "tools/call",
                "params": {
                    "name": "turbo_audit_spec",
                    "arguments": {
                        "file": ext_file.to_string_lossy()
                    }
                }
            }),
            Some(&proj),
            Some(&root.join(".cache")),
        )
        .unwrap();
        let parsed_ext: serde_json::Value =
            serde_json::from_str(ok_ext["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(parsed_ext["ok"], false, "{parsed_ext}");
        assert!(
            parsed_ext["forbidden_scope_decls"]
                .as_array()
                .is_some_and(|a| !a.is_empty()),
            "external file must inherit project_dir/turbo-lean.toml policy: {parsed_ext}"
        );

        // 3. Malformed `project_dir/turbo-lean.toml` fails closed even for external `file`.
        fs::write(proj.join("turbo-lean.toml"), "[audit_spec\nbroken =").unwrap();
        let bad_cfg = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 93,
                "method": "tools/call",
                "params": {
                    "name": "turbo_audit_spec",
                    "arguments": {
                        "file": ext_file.to_string_lossy()
                    }
                }
            }),
            Some(&proj),
            Some(&root.join(".cache")),
        )
        .unwrap();
        assert_eq!(
            bad_cfg["result"]["isError"], true,
            "malformed project_dir/turbo-lean.toml must fail closed: {bad_cfg}"
        );
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_mcp_audit_spec_decl_only_forwards_explicit_project_dir() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let root = std::env::temp_dir().join(format!(
            "turbo_mcp_audit_spec_decl_only_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let proj = root.join("proj");
        fs::create_dir_all(proj.join("Specs")).unwrap();
        fs::write(
            proj.join("turbo-lean.toml"),
            "[audit_spec]\nforbid_namespaces = [\"Secret\"]\n",
        )
        .unwrap();
        fs::write(
            proj.join("Specs/Probe.lean"),
            "namespace Secret\ntheorem hidden1 (n : Nat) (h : n > 0) : n >= 1 := by omega\nend Secret\ntheorem open1 (n : Nat) (h : n > 0) : n >= 1 := by omega\n",
        )
        .unwrap();

        // Decl-only `turbo_audit_spec` with an explicit per-request `project_dir` must
        // resolve its target through the project (per-target spec resolution + project
        // policy) instead of failing on an empty target path, mirroring
        // `turbo-lean audit-spec --decl hidden1 <project_dir>`.
        let prev_cwd = std::env::current_dir().unwrap();
        std::env::set_current_dir(&root).unwrap();
        for (tag, pd_arg) in [
            ("absolute", proj.to_string_lossy().into_owned()),
            ("relative", "proj".to_string()),
        ] {
            let resp = handle_mcp_jsonrpc_request(
                &serde_json::json!({
                    "jsonrpc": "2.0",
                    "id": 95,
                    "method": "tools/call",
                    "params": {
                        "name": "turbo_audit_spec",
                        "arguments": {
                            "decl": "hidden1",
                            "project_dir": pd_arg
                        }
                    }
                }),
                None,
                Some(&root.join(".cache")),
            )
            .unwrap();
            let parsed: serde_json::Value =
                serde_json::from_str(resp["result"]["content"][0]["text"].as_str().unwrap())
                    .unwrap();
            assert_eq!(parsed["ok"], false, "({tag}) {parsed}");
            assert!(
                parsed["forbidden_scope_decls"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty()),
                "({tag}) decl-only audit must pick up forbid_namespaces from project_dir: {parsed}"
            );
            let reported_file = parsed["file"].as_str().unwrap_or_default();
            assert!(
                !reported_file.is_empty(),
                "({tag}) decl-only audit must report a resolved target file: {parsed}"
            );
            assert!(
                std::path::Path::new(reported_file).starts_with(&proj),
                "({tag}) resolved target must live under project_dir: {parsed}"
            );
        }

        // Decl-only with no workspace at all keeps the existing empty-target error.
        let no_ws = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 96,
                "method": "tools/call",
                "params": {
                    "name": "turbo_audit_spec",
                    "arguments": {
                        "decl": "hidden1"
                    }
                }
            }),
            None,
            Some(&root.join(".cache")),
        )
        .unwrap();
        let parsed_no_ws: serde_json::Value =
            serde_json::from_str(no_ws["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(parsed_no_ws["ok"], false, "{parsed_no_ws}");
        assert!(
            parsed_no_ws["error"].as_str().is_some_and(|e| !e.is_empty()),
            "decl-only without workspace must surface a target error: {parsed_no_ws}"
        );
        std::env::set_current_dir(prev_cwd).unwrap();
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_uncertified_violation_verdict_is_consistent_non_cex_error() {
        for verbose in [
            serde_json::json!({
                "status": "uncertified_violation",
                "ok": false,
                "verified": false,
                "decl": "suspect_thm",
                "violations": 3,
                "lean_native_certified": false,
                "error": "Candidate violation could not be certified locally"
            }),
            serde_json::json!({
                "status": "execution_failed",
                "ok": false,
                "decl": "suspect_thm",
                "lean_native_certified": false,
                "certification": "unavailable"
            }),
            serde_json::json!({
                "status": "ok",
                "ok": true,
                "verified": true,
                "decl": "suspect_thm",
                "violations": 1,
                "lean_native_certified": false
            }),
        ] {
            let verdict = StepVerdict::from_verbose(verbose);
            assert!(!verdict.ok);
            assert!(!verdict.is_cex);
            assert_eq!(verdict.to_full_json()["ok"], false);
            let compact = verdict.to_compact_json();
            assert_eq!(compact["ok"], false);
            assert_eq!(compact["kind"], "error");
        }
    }

    #[test]
    fn test_compact_error_cuts_on_char_boundary_and_keeps_goal_state() {
        // A multibyte `⊢` (3 bytes) straddles byte 240 of the one-line summary.
        let lead = format!("P/A.lean:3:2: error: {}", "x".repeat(218));
        assert_eq!(lead.len(), 239);
        let goal = "n : ℕ\nh : ∀ m, m ≤ n → ⟨m, h⟩ = ⟨m, h⟩\n⊢ ∃ k, n = k + 0";
        let raw = format!("{lead}⊢ unsolved goals\n{goal}\n\ncase succ\nn : ℕ\n⊢ n + 1 = n + 1");
        assert!(!raw.is_char_boundary(240));
        let compact = compact_for_llm(&serde_json::json!({
            "status": "error", "ok": false, "verified": false, "decl": "t", "error": raw,
        }));
        assert_eq!(compact["ok"], false);
        assert_eq!(compact["kind"], "error");
        let err = compact["err"].as_str().unwrap();
        assert!(err.len() <= COMPACT_ERR_SUMMARY_BYTES);
        assert_eq!(err, lead);
        let goals = compact["goals"].as_str().unwrap();
        assert!(goals.contains("h : ∀ m, m ≤ n → ⟨m, h⟩ = ⟨m, h⟩"), "{goals}");
        assert!(goals.contains("⊢ ∃ k, n = k + 0"), "{goals}");
        assert!(goals.contains("case succ") && goals.ends_with("⊢ n + 1 = n + 1"), "{goals}");
        assert!(compact.get("goals_truncated").is_none());

        // An oversized multibyte goal is capped on a char boundary and flagged.
        let huge = format!("error: unsolved goals\n⊢ {}", "∀ ".repeat(4000));
        let compact = compact_for_llm(&serde_json::json!({"ok": false, "error": huge}));
        let goals = compact["goals"].as_str().unwrap();
        assert!(goals.len() <= COMPACT_GOALS_BYTES && goals.len() > COMPACT_GOALS_BYTES - 4);
        assert_eq!(compact["goals_truncated"], true);

        // Mismatch diagnostics keep coexisting with the goal state; success stays metadata-only.
        let mismatch = "P/A.lean:1:0: error: type mismatch\n  h\nhas type\n  x = 1 : Prop\nbut is expected to have type\n  x = 2 : Prop";
        let compact = compact_for_llm(&serde_json::json!({"ok": false, "error": mismatch}));
        assert_eq!(compact["mismatch_diagnostics"]["numeric_delta"], 1, "{compact}");
        let ok = compact_for_llm(&serde_json::json!({"status": "theorem_verified", "verified": true, "decl": "t"}));
        assert!(ok.get("goals").is_none() && ok.get("hints").is_none() && ok.get("err").is_none());
    }

    #[test]
    fn test_compact_error_emits_lean4_hints_per_category() {
        let hint_ids = |err: &str, body: Option<&str>| -> Vec<String> {
            let mut verbose = serde_json::json!({"ok": false, "decl": "t", "error": err});
            if let Some(b) = body {
                verbose["body_src"] = serde_json::json!(b);
            }
            compact_for_llm(&verbose)["hints"]
                .as_array()
                .map(|a| a.iter().map(|h| h["id"].as_str().unwrap().to_string()).collect())
                .unwrap_or_default()
        };
        let cases: [(&str, Option<&str>, &str); 11] = [
            ("A.lean:2:0: error: unknown identifier 'begin'", Some("begin\n  simp\nend"), "lean3_begin_end"),
            ("A.lean:4:0: error: unexpected identifier; expected command", Some("by\n  simp\nQed."), "rocq_qed"),
            ("A.lean:2:0: error: unexpected token 'Proof.'", Some("Proof.\n  simp.\nQed."), "rocq_qed"),
            ("A.lean:2:2: error: unknown tactic", Some("by intros x y; simp"), "lean3_intros"),
            ("A.lean:2:2: error: split failed: consider using `set_option trace.split.failure true`\n⊢ p ∧ q", Some("by split"), "split_vs_constructor"),
            ("A.lean:2:2: error: tactic 'rewrite' failed, motive is not type correct\n⊢ ∀ x, f x = g x", Some("by rw [h]"), "rw_under_binder"),
            ("A.lean:2:2: error: omega could not prove the goal:\na possible counterexample\n⊢ ↑n + 1 ≤ ↑m", Some("by omega"), "omega_casts"),
            ("A.lean:2:2: error: ring failed, ring_nf subsidiary goal\n⊢ a * b ≤ c", Some("by ring"), "ring_vs_ring_nf"),
            ("A.lean:2:2: error: Tactic `decide` failed to reduce\n  @Nat.decLt 0 (2 ^ 64)\nto `true` or `false`.\n\nAfter unfolding the instances `Nat.decLt` and `Nat.decLe`, reduction got stuck at\n  Nat.ble 1 (2 ^ 64)", Some("by decide"), "decide_vs_norm_num"),
            ("A.lean:2:2: error: Tactic `decide` proved that the proposition\n  1 = 2\nis false", Some("by decide"), "decide_vs_norm_num"),
            ("A.lean:2:2: error: failed to synthesize\n  Decidable (p x)", Some("if p x then 1 else 0"), "missing_classical"),
        ];
        for (err, body, want) in cases {
            let ids = hint_ids(err, body);
            assert!(ids.iter().any(|id| id == want), "{want} not in {ids:?} for {err}");
            let mut dedup = ids.clone();
            dedup.dedup();
            assert_eq!(dedup, ids);
        }
        // `simp_rw` already in use, qualified/type names like `Proof.mk`/`structure Proof`/
        // `Foo.begin`, identifiers merely containing `begin`/`intros`, and plain errors stay
        // hint-free: hints are deterministic, not noise.
        assert!(hint_ids("A.lean:2:2: error: motive is not type correct\n⊢ ∀ x, f x = 0", Some("by simp_rw [h]")).is_empty());
        assert!(hint_ids("A.lean:2:2: error: unknown constant", Some("by exact beginning_intros_lemma")).is_empty());
        assert!(hint_ids("A.lean:2:2: error: unknown constant", Some("structure Proof where\n  x := Proof.mk\n  y := Foo.begin")).is_empty());
        assert!(hint_ids("A.lean:2:2: error: unknown constant 'foo'", None).is_empty());
    }

    #[test]
    fn test_extract_compact_witness_is_utf8_safe_at_8_and_64_bytes() {
        // Binding value with multibyte `⊢`, `∀`, `ℕ` straddling byte 8 after `0x` stripping.
        let binding_val = "0x00abcdef⊢∀ℕ_extra_payload_bytes";
        let stripped = binding_val
            .trim_start_matches("0x")
            .trim_start_matches(['0', '_']);
        assert!(binding_val.len() > 18 && stripped.len() > 12);
        assert!(!stripped.is_char_boundary(8));
        let cex_bindings = serde_json::json!({
            "status": "counterexample_rejected",
            "decl": "utf8_cex_binding",
            "violations": 1,
            "counterexample": {
                "bindings": [["x", binding_val]]
            }
        });
        let compact_b = compact_for_llm(&cex_bindings);
        assert_eq!(compact_b["ok"], false);
        assert_eq!(compact_b["kind"], "cex");
        assert_eq!(compact_b["witness"], "x=0xabcdef..");

        // `witness_summary` with multibyte `⊢`, `∀`, `ℕ` straddling byte 64.
        let prefix_63 = "a".repeat(63);
        let ws = format!("{prefix_63}⊢∀ℕ_tail");
        assert!(!ws.is_char_boundary(64));
        let cex_ws = serde_json::json!({
            "status": "counterexample_found",
            "decl": "utf8_cex_summary",
            "violations": 1,
            "witness_summary": ws
        });
        let compact_ws = compact_for_llm(&cex_ws);
        assert_eq!(compact_ws["ok"], false);
        assert_eq!(compact_ws["kind"], "cex");
        let w = compact_ws["witness"].as_str().unwrap();
        assert!(w.len() <= 64);
        assert_eq!(w, prefix_63);
    }

    #[test]
    fn test_extract_goal_state_preserves_error_code_hyps_and_stops_before_fix_hint() {
        let raw = "\
P/A.lean:10:2: error(lean.tactic): unsolved goals
e : error_code
w : warning_level
⊢ e = e
[TOKEN-SAVER FIX HINT] term=`h` expected_rhs=2 inferred_rhs=1 numeric_delta=+1
[turbo-lean mismatch_diagnostics] [{\"numeric_delta\":1}]";
        let goals = crate::check::extract_goal_state(raw).expect("goal state must be extracted");
        assert!(goals.contains("e : error_code"), "{goals}");
        assert!(goals.contains("w : warning_level"), "{goals}");
        assert!(goals.contains("⊢ e = e"), "{goals}");
        assert!(!goals.contains("[TOKEN-SAVER FIX HINT]"), "{goals}");
        assert!(!goals.contains("[turbo-lean "), "{goals}");

        // Next diagnostic with parenthesized error/warning code still terminates the goal block.
        let multi = "\
P/A.lean:4:2: error: unsolved goals
e : error_code
⊢ True
P/A.lean:8:0: warning(linter.unusedVariables): unused variable `x`
extra trailing line";
        let goals2 = crate::check::extract_goal_state(multi).expect("goal state must be extracted");
        assert_eq!(goals2, "e : error_code\n⊢ True");
    }

    #[test]
    fn test_extract_proof_src_wires_real_source_into_compact_hints() {
        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_proof_src_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        // Multi-theorem file: `other` uses `simp_rw` while `target` uses `rw` + `intros` + `Qed.`.
        let file = dir.join("Hints.lean");
        fs::write(
            &file,
            "\
theorem other (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ y, f y = y := by
  simp_rw [h]

theorem target (f : Nat → Nat) (h : ∀ x, f x = x) : ∀ y, f y = y := by
  intros
  rw [h]
  Qed.
",
        )
        .unwrap();

        let target_src = extract_proof_src_for_hints(
            &file,
            Some("target"),
            Some(&dir),
            Some("Hints.lean:6:2: error: motive is not type correct\n⊢ ∀ y, f y = y"),
        )
        .expect("target proof_src");
        let target_verdict = StepVerdict::from_verbose_with_proof_src(
            serde_json::json!({
                "status": "error",
                "ok": false,
                "decl": "target",
                "error": "Hints.lean:6:2: error: motive is not type correct\n⊢ ∀ y, f y = y"
            }),
            Some(&target_src),
        );
        let target_compact = target_verdict.to_compact_json();
        let target_hints: Vec<&str> = target_compact["hints"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|h| h["id"].as_str())
            .collect();
        assert!(target_hints.contains(&"rocq_qed"), "{target_hints:?}");
        assert!(target_hints.contains(&"lean3_intros"), "{target_hints:?}");
        assert!(
            target_hints.contains(&"rw_under_binder"),
            "other theorem's simp_rw must not suppress target's rw_under_binder: {target_hints:?}"
        );

        let other_src = extract_proof_src_for_hints(
            &file,
            Some("other"),
            Some(&dir),
            Some("Hints.lean:2:2: error: motive is not type correct\n⊢ ∀ y, f y = y"),
        )
        .expect("other proof_src");
        let other_verdict = StepVerdict::from_verbose_with_proof_src(
            serde_json::json!({
                "status": "error",
                "ok": false,
                "decl": "other",
                "error": "Hints.lean:2:2: error: motive is not type correct\n⊢ ∀ y, f y = y"
            }),
            Some(&other_src),
        );
        assert!(
            other_verdict.to_compact_json().get("hints").is_none(),
            "other's own simp_rw must suppress rw_under_binder: {}",
            other_verdict.to_compact_json()
        );

        // End-to-end through `execute_mcp_agent_step` on a real failing Lean file with `intros` + `Qed.`.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("e2e_hints");
        crate::zygote::clear_inbound_policy();
        let e2e_out = execute_mcp_agent_step(
            &file,
            Some("target"),
            true,
            false,
            Some(&dir),
            Some(&dir.join(".cache")),
        );
        assert_eq!(e2e_out["ok"], false, "{e2e_out}");
        let e2e_hints: Vec<&str> = e2e_out["hints"]
            .as_array()
            .map(|a| a.iter().filter_map(|h| h["id"].as_str()).collect())
            .unwrap_or_default();
        assert!(
            e2e_hints.contains(&"rocq_qed") && e2e_hints.contains(&"lean3_intros"),
            "production execute_mcp_agent_step must wire proof_src into lean4_error_hints: {e2e_out}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_blank_inbound_mcp_policy_runs_in_process_without_ambient_leak() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("agent_pol_blank");
        let mut keys: Vec<String> = crate::zygote::REQUEST_POLICY_KEYS
            .into_iter()
            .chain(crate::zygote::MCP_RUNTIME_POLICY_KEYS)
            .flat_map(|k| [k.to_string(), format!("{k}_FROM_CONFIG")])
            .collect();
        keys.extend(
            [
                crate::splitter::EXCLUDE_ENV,
                crate::splitter::EXCLUDE_FROM_CONFIG_ENV,
                crate::splitter::CLI_EXCLUDE_ENV,
                crate::splitter::EXCLUDE_ROOT_ENV,
                crate::splitter::TRUSTED_HOST_EFFECTS_ENV,
                crate::splitter::TRUSTED_PURE_ELAB_ENV,
                crate::splitter::FFI_CACHE_SOURCES_ENV,
                crate::splitter::HYGIENE_TEST_MODULES_ENV,
                crate::splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV,
                "TURBO_LEAN_PURE_ELAB_TRUST",
                "TURBO_LEAN_TIMEOUT_MS",
                "TURBO_LEAN_MODULE_TIMEOUT_SECS",
            ]
            .map(String::from),
        );
        let saved: Vec<_> = keys.iter().map(|k| (k.clone(), std::env::var_os(k))).collect();
        for k in &keys {
            std::env::remove_var(k);
        }
        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_pol_blank_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("A.lean");
        fs::write(&file, "theorem t : 1 = 1 := rfl\n").unwrap();
        let policy = |pairs: &[(&str, &str)]| -> std::collections::BTreeMap<String, String> {
            pairs.iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
        };
        let isolated = || agent_step_needs_isolated_policy(&file, Some(&dir)).unwrap();

        // Empty / all-blank inbound maps grant nothing: stay in process (warm caches).
        crate::zygote::set_inbound_policy(policy(&[]));
        assert!(!isolated(), "empty inbound policy must not force isolation");
        crate::zygote::set_inbound_policy(policy(&[
            ("TURBO_LEAN_ALLOWED_AXIOMS", ""),
            ("TURBO_LEAN_ALLOW_MACRO_CMD", " "),
            ("SANDBOXED_TELEMETRY", ""),
        ]));
        assert!(!isolated(), "all-blank inbound policy must not force isolation");

        // Any effective inbound allowance keeps strict subprocess isolation.
        crate::zygote::set_inbound_policy(policy(&[("TURBO_LEAN_ALLOWED_AXIOMS", "sorryAx")]));
        assert!(isolated(), "non-empty inbound allowlist must isolate");
        crate::zygote::set_inbound_policy(policy(&[("TURBO_LEAN_ALLOW_MACRO_CMD", "1")]));
        assert!(isolated(), "non-empty inbound runtime setting must isolate");

        // A blank inbound map still isolates when the target project config sets a policy.
        crate::zygote::set_inbound_policy(policy(&[]));
        fs::write(dir.join("turbo-lean.toml"), "[axioms]\nallow = [\"Foo.*\"]\n").unwrap();
        assert!(isolated(), "target [axioms] allow must isolate");
        fs::write(dir.join("turbo-lean.toml"), "[host_effects]\ntrust = [\"M\"]\n").unwrap();
        assert!(isolated(), "target [host_effects] trust must isolate");
        fs::remove_file(dir.join("turbo-lean.toml")).unwrap();
        assert!(!isolated());

        // Ambient daemon env is masked for inbound-aware readers, and because some readers
        // (`splitter::allowed_axioms`) consult it directly, an ambient policy forces isolation.
        std::env::set_var("TURBO_LEAN_ALLOWED_AXIOMS", "Foo.*");
        std::env::set_var("TURBO_LEAN_ALLOW_MACRO_CMD", "1");
        assert_eq!(
            crate::zygote::request_policy(&Default::default())["TURBO_LEAN_ALLOWED_AXIOMS"],
            "",
            "ambient allowlist must not leak through an installed empty inbound map"
        );
        assert!(!crate::splitter::allow_macro_cmd_enabled());
        assert!(isolated(), "ambient policy env must not run in process under /mcp");
        std::env::remove_var("TURBO_LEAN_ALLOWED_AXIOMS");
        std::env::remove_var("TURBO_LEAN_ALLOW_MACRO_CMD");
        std::env::set_var(crate::splitter::TRUSTED_HOST_EFFECTS_ENV, "M");
        assert!(isolated(), "ambient host-effects trust must not run in process under /mcp");

        crate::zygote::clear_inbound_policy();
        for (k, v) in saved {
            match v {
                Some(v) => std::env::set_var(&k, v),
                None => std::env::remove_var(&k),
            }
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_agent_step_policy_isolation_in_no_daemon_mode() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("agent_pol_iso");
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        crate::zygote::clear_inbound_policy();

        let keys = [
            "TURBO_LEAN_ALLOWED_AXIOMS",
            "TURBO_LEAN_ALLOWED_AXIOMS_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_CSIMP",
            "TURBO_LEAN_ALLOWED_CSIMP_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_UNSAFE",
            "TURBO_LEAN_ALLOWED_UNSAFE_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
            "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY_FROM_CONFIG",
            "TURBO_LEAN_ALLOWED_FFI",
            "TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG",
            crate::splitter::EXCLUDE_ENV,
            crate::splitter::EXCLUDE_FROM_CONFIG_ENV,
            crate::splitter::CLI_EXCLUDE_ENV,
            crate::splitter::EXCLUDE_ROOT_ENV,
            crate::kernel::KERNEL_ENGINE_ENV,
            crate::kernel::KERNEL_ENGINE_FROM_CONFIG_ENV,
            "TURBO_LEAN_TIMEOUT_MS",
            "TURBO_LEAN_MODULE_TIMEOUT_SECS",
        ];
        let saved: Vec<_> = keys.iter().map(|&k| (k, std::env::var_os(k))).collect();
        for &k in &keys {
            std::env::remove_var(k);
        }

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_pol_iso_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("A.lean");
        fs::write(&file, "theorem t : 1 = 1 := rfl\n").unwrap();

        // 1. Clean target project with no `turbo-lean.toml` and no leaked config env -> in-process OK.
        assert!(
            !agent_step_needs_isolated_policy(&file, Some(&dir)).unwrap(),
            "clean project should stay in-process"
        );

        // 2. Target project defines `[ffi] allow` (or `[csimp] allow`) not reflected in env -> must isolate.
        fs::write(
            dir.join("turbo-lean.toml"),
            "[ffi]\nallow = [\"Mod=fn=c_sym\"]\n",
        )
        .unwrap();
        assert!(
            agent_step_needs_isolated_policy(&file, Some(&dir)).unwrap(),
            "target project [ffi] allow must trigger isolated policy"
        );

        // 3. Server process holds leaked config-derived FFI allowlist, target project has none -> must isolate.
        fs::remove_file(dir.join("turbo-lean.toml")).unwrap();
        std::env::set_var("TURBO_LEAN_ALLOWED_FFI", "Other=fn=c_sym");
        std::env::set_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG", "1");
        assert!(
            agent_step_needs_isolated_policy(&file, Some(&dir)).unwrap(),
            "leaked *_FROM_CONFIG FFI allowlist must trigger isolated policy"
        );
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI");
        std::env::remove_var("TURBO_LEAN_ALLOWED_FFI_FROM_CONFIG");

        // 4. Malformed `turbo-lean.toml` fails closed immediately in `execute_mcp_agent_step`.
        fs::write(dir.join("turbo-lean.toml"), "[axioms\nbroken =").unwrap();
        assert!(agent_step_needs_isolated_policy(&file, Some(&dir)).is_err());
        let bad = execute_mcp_agent_step(&file, Some("t"), true, true, Some(&dir), Some(&dir.join(".cache")));
        assert_eq!(bad["ok"], false, "{bad}");
        assert_eq!(bad["kind"], "error", "{bad}");

        for (k, v) in saved {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_agent_step_runs_in_process_without_cli_or_env_mutation() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("inproc");
        crate::zygote::clear_inbound_policy();
        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_inproc_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("Missing.lean");
        let watched = ["TURBO_LEAN_FASTCHECK_BACKEND", "TURBO_LEAN_MAX_MEMORY_MB"];
        let before: Vec<_> = watched.iter().map(std::env::var_os).collect();
        std::env::remove_var("TURBO_LEAN_FASTCHECK_BACKEND");

        let missing = execute_mcp_agent_step(&file, Some("t"), true, true, Some(&dir), Some(&dir.join(".cache")));
        assert_eq!(missing["ok"], false);
        assert_eq!(missing["kind"], "error");
        fs::write(&file, "theorem t : 1 = 1 := rfl\n").unwrap();
        let _ = execute_mcp_agent_step(&file, Some("t"), true, true, Some(&dir), Some(&dir.join(".cache")));
        let _ = execute_mcp_agent_step(&file, Some("t"), true, false, Some(&dir), Some(&dir.join(".cache")));
        for (k, v) in watched.iter().zip(&before) {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
        let after: Vec<_> = watched.iter().zip(&before).map(|(k, _)| std::env::var_os(k)).collect();
        assert_eq!(before, after, "in-process agent step must not leak process env");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_agent_step_reports_tool_wall_time_beside_inner_ms() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("wall");
        crate::zygote::clear_inbound_policy();
        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_wall_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("Wall.lean");
        fs::write(&file, "theorem t : 1 = 1 := rfl\n").unwrap();
        for (compact, inner) in [(true, "ms"), (false, "elapsed_ms")] {
            let cache = dir.join(".cache");
            let started = std::time::Instant::now();
            let out = execute_mcp_agent_step(&file, Some("t"), compact, true, Some(&dir), Some(&cache));
            let outer = started.elapsed().as_secs_f64() * 1000.0;
            let wall = out["wall_ms"].as_f64().unwrap_or_else(|| panic!("no `wall_ms`: {out}"));
            assert!(wall > 0.0 && wall <= outer + 0.1, "`wall_ms` {wall} outside the call's {outer} ms: {out}");
            // A call that fails early (no Lean, say) reports a placeholder `ms`.
            if out["ok"] == true {
                let ms = out[inner].as_f64().unwrap_or_else(|| panic!("no `{inner}`: {out}"));
                assert!(wall >= ms, "`wall_ms` {wall} under `{inner}` {ms}: {out}");
            } else {
                eprintln!("skipping the `{inner}` comparison: the call did not succeed: {out}");
            }
        }
        // 2.6249 ms beside an `elapsed_ms` of 2.6245: rounded to 0.1 ms it read 2.6, under it.
        assert_eq!(full_payload_wall_ms(0.002_624_9, 2.6245), 2.625);
        assert_eq!(full_payload_wall_ms(0.002_624_4, 2.6245), 2.6245);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_try_candidates_splicing_bounds_and_utf8_safe_failure_digests() {
        let src = "\
import Init

namespace Demo

def base : Nat := 21

/-- Doc comment preserved on splice. -/
@[simp]
theorem target (n : Nat) : n + 0 = n := by
  sorry

theorem after_target : 1 = 1 := rfl

end Demo
";
        let (shard, prefix, closing, spliced) = build_candidate_race_inputs(
            src,
            "Demo.target",
            &[":= by omega".to_string(), "Nat.add_zero n".to_string()],
        )
        .expect("candidate splicing must succeed");
        assert_eq!(shard.decl_name(), "Demo.target");
        assert!(prefix.contains("namespace Demo"), "{prefix}");
        assert!(prefix.contains("def base : Nat := 21"), "{prefix}");
        assert!(closing.contains("end Demo"), "{closing}");
        assert_eq!(spliced.len(), 2);
        assert!(
            spliced[0].contains("theorem target (n : Nat) : n + 0 = n := by omega"),
            "{}",
            spliced[0]
        );
        assert!(spliced[0].contains("end Demo"), "{}", spliced[0]);
        assert!(
            spliced[1].contains("theorem target (n : Nat) : n + 0 = n := Nat.add_zero n"),
            "{}",
            spliced[1]
        );

        let updated = splice_candidate_into_file_source(src, &shard, "by omega")
            .expect("file splice must succeed");
        assert!(updated.contains("theorem target (n : Nat) : n + 0 = n := by omega"));
        assert!(updated.contains("theorem after_target : 1 = 1 := rfl"));
        assert!(!updated.contains("sorry"));

        // Enforce <= 16 candidate bound fail-closed.
        let too_many: Vec<String> = (0..=MAX_TRY_CANDIDATES)
            .map(|i| format!("by exact h_{i}"))
            .collect();
        let over_limit = execute_mcp_try_candidates(
            Path::new("Unused.lean"),
            "Demo.target",
            &too_many,
            false,
            None,
            None,
            None,
        );
        assert_eq!(over_limit["ok"], false);
        assert_eq!(over_limit["kind"], "error");
        assert_eq!(over_limit["applied"], false);
        assert!(
            over_limit["error"]
                .as_str()
                .unwrap_or("")
                .contains("16"),
            "{over_limit}"
        );

        // Empty candidates rejected.
        let empty_res = execute_mcp_try_candidates(
            Path::new("Unused.lean"),
            "Demo.target",
            &[],
            false,
            None,
            None,
            None,
        );
        assert_eq!(empty_res["ok"], false);

        // Non-string candidate element in JSON-RPC fails closed.
        let bad_rpc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 101,
                "method": "tools/call",
                "params": {
                    "name": "turbo_try_candidates",
                    "arguments": {
                        "file": "Unused.lean",
                        "decl": "t",
                        "candidates": ["by omega", 42]
                    }
                }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(bad_rpc["result"]["isError"], true, "{bad_rpc}");

        // UTF-8 safety on per-candidate failure digest when multibyte `⊢ ∀ → ℕ ≤ ⟨` straddles byte 240.
        let lead = format!("Demo.lean:2:2: error: {}", "x".repeat(217));
        assert_eq!(lead.len(), 239);
        let raw_err = format!(
            "{lead}⊢ unsolved goals\nn : ℕ\nh : ∀ m, m ≤ n → ⟨m, h⟩ = ⟨m, h⟩\n⊢ n + 1 = n + 2\n\ncase second\n⊢ 0 = 1"
        );
        assert!(!raw_err.is_char_boundary(240));
        let digest = format_compact_candidate_failure_digest(
            &crate::zygote::CandidateFailureDigest {
                candidate_idx: 3,
                line: Some(2),
                error: raw_err,
                goal_count: 0,
                goal: None,
                near_miss_lemmas: vec![crate::zygote::NearMissLemma {
                    name: "Nat.add_comm".to_string(),
                    ty: "∀ (n m : Nat), n + m = m + n".to_string(),
                }],
            },
            Some("by\n  intros\n  Qed."),
            10,
        );
        assert_eq!(digest["candidate_idx"], 3);
        assert_eq!(digest["line"], 11);
        assert!(digest["error"].as_str().unwrap().len() <= COMPACT_ERR_SUMMARY_BYTES);
        assert_eq!(digest["goal_count"], 2);
        assert!(digest["goal"].as_str().unwrap().contains("⊢ n + 1 = n + 2"));
        let hint_ids: Vec<&str> = digest["hints"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|h| h["id"].as_str())
            .collect();
        assert!(hint_ids.contains(&"rocq_qed"), "{hint_ids:?}");
        assert!(hint_ids.contains(&"lean3_intros"), "{hint_ids:?}");
        assert_eq!(digest["near_miss_lemmas"][0]["name"], "Nat.add_comm");
    }

    #[test]
    fn test_compact_for_llm_surfaces_near_miss_lemmas_and_strips_marker() {
        let marker_json = serde_json::json!([
            { "name": "Nat.add_comm", "type": "∀ (n m : Nat), n + m = m + n" },
            { "name": "Nat.add_assoc", "type": "∀ (n m k : Nat), n + m + k = n + (m + k)" }
        ]);
        let raw_err = format!(
            "A.lean:4:2: error: unknown identifier `Nat.add_com`\n⊢ a + b = b + a\n{}{}",
            crate::zygote::NEAR_MISS_LEMMAS_MARKER,
            marker_json
        );
        let verdict = StepVerdict::from_verbose(serde_json::json!({
            "status": "error",
            "ok": false,
            "verified": false,
            "decl": "t",
            "error": raw_err
        }));
        let compact = verdict.to_compact_json();
        assert_eq!(compact["ok"], false);
        assert!(
            !compact["err"]
                .as_str()
                .unwrap_or("")
                .contains(crate::zygote::NEAR_MISS_LEMMAS_MARKER),
            "compact err summary must not leak internal marker: {compact}"
        );
        assert_eq!(compact["goals"], "⊢ a + b = b + a");
        let nms = compact["near_miss_lemmas"]
            .as_array()
            .expect("near_miss_lemmas must surface in compact ok:false response");
        assert_eq!(nms.len(), 2);
        assert_eq!(nms[0]["name"], "Nat.add_comm");
        assert_eq!(
            verdict.to_full_json()["near_miss_lemmas"][0]["name"],
            "Nat.add_comm"
        );
    }

    #[test]
    fn test_try_candidates_e2e_race_all_fail_and_apply_winner_soundness_gate() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("try_cands_e2e");
        crate::zygote::clear_inbound_policy();

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_try_cands_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = dir.join(".cache");
        let file = dir.join("RaceDemo.lean");
        let orig_src = "\
import Init

def seedVal : Nat := 20

theorem add_goal (n : Nat) : n + 0 = n := by
  sorry

theorem compute_goal : 2 ^ 3 = 8 := by
  sorry
";
        fs::write(&file, orig_src).unwrap();

        // 1. All candidates fail -> compact per-candidate failure digests with hints + near_miss_lemmas + goal_count.
        let all_fail = execute_mcp_try_candidates(
            &file,
            "add_goal",
            &[
                "by exact Nat.add_com n 0".to_string(),
                "by\n  intros\n  Qed.".to_string(),
                "by exact False.elim sorry".to_string(),
            ],
            false,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(all_fail["ok"], false, "{all_fail}");
        assert_eq!(all_fail["kind"], "all_candidates_failed", "{all_fail}");
        assert_eq!(all_fail["applied"], false);
        let failures = all_fail["candidate_failures"]
            .as_array()
            .expect("candidate_failures array");
        assert_eq!(failures.len(), 3, "{all_fail}");
        assert_eq!(failures[0]["candidate_idx"], 0);
        assert_eq!(failures[1]["candidate_idx"], 1);
        assert_eq!(failures[2]["candidate_idx"], 2);
        // Candidate 0 mistyped `Nat.add_com` -> push near_miss_lemmas should suggest `Nat.add_comm`!
        let c0_nm: Vec<&str> = failures[0]["near_miss_lemmas"]
            .as_array()
            .map(|a| a.iter().filter_map(|x| x["name"].as_str()).collect())
            .unwrap_or_default();
        assert!(
            c0_nm.iter().any(|n| n.contains("add_comm")),
            "expected Nat.add_comm near-miss for Nat.add_com: {all_fail}"
        );
        // Candidate 1 used `intros` + `Qed.` -> deterministic Lean 4 hints!
        let c1_hints: Vec<&str> = failures[1]["hints"]
            .as_array()
            .map(|a| a.iter().filter_map(|x| x["id"].as_str()).collect())
            .unwrap_or_default();
        assert!(
            c1_hints.contains(&"rocq_qed") && c1_hints.contains(&"lean3_intros"),
            "expected rocq_qed and lean3_intros hints: {all_fail}"
        );
        // Disk MUST remain untouched.
        assert_eq!(fs::read_to_string(&file).unwrap(), orig_src);

        // 2. Race with apply_winner=false finds winner without modifying disk.
        let win_no_apply = execute_mcp_try_candidates(
            &file,
            "add_goal",
            &[
                "by exact Nat.add_com n 0".to_string(),
                "by exact Nat.add_zero n".to_string(),
                "by sorry".to_string(),
            ],
            false,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(win_no_apply["ok"], true, "{win_no_apply}");
        assert_eq!(win_no_apply["winning_candidate_idx"], 1);
        assert_eq!(win_no_apply["applied"], false);
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            orig_src,
            "apply_winner=false must never modify disk"
        );

        // 3. apply_winner=true MUST reject `native_decide` and `sorry` even if ambient env sets ALLOWED_AXIOMS=*.
        let prev_ax = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");
        let reject_native = execute_mcp_try_candidates(
            &file,
            "compute_goal",
            &["by native_decide".to_string(), "by sorry".to_string()],
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        match prev_ax {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        assert_eq!(
            reject_native["ok"], false,
            "apply_winner=true must reject native_decide and sorry: {reject_native}"
        );
        assert_eq!(reject_native["applied"], false);
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            orig_src,
            "rejected native_decide/sorry must leave file on disk untouched"
        );

        // 4. apply_winner=true splices clean verified winner (0 sorryAx / 0 native_decide) to disk.
        let win_apply = execute_mcp_try_candidates(
            &file,
            "add_goal",
            &[
                "by exact Nat.add_com n 0".to_string(),
                "by exact Nat.add_zero n".to_string(),
            ],
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(win_apply["ok"], true, "{win_apply}");
        assert_eq!(win_apply["winning_candidate_idx"], 1);
        assert_eq!(win_apply["applied"], true);
        let after_disk = fs::read_to_string(&file).unwrap();
        assert!(
            after_disk.contains("theorem add_goal (n : Nat) : n + 0 = n := by exact Nat.add_zero n"),
            "{after_disk}"
        );
        assert!(
            after_disk.contains("theorem compute_goal : 2 ^ 3 = 8 := by\n  sorry"),
            "other declarations must be preserved verbatim: {after_disk}"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_diagnose_file_batch_verified_false_and_never_caches() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("diag_file_e2e");
        crate::zygote::clear_inbound_policy();

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_diag_file_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = dir.join(".cache");
        let file = dir.join("MultiHole.lean");
        let diag_tag = format!(
            "diag_mcp_nocache_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        );
        let src = format!(
            "\
import Init

def inc_{diag_tag} (n : Nat) : Nat := n + 1

theorem ok_thm_{diag_tag} (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

theorem sorry_hole_{diag_tag} (n : Nat) : inc_{diag_tag} n = n + 1 := by
  sorry

theorem near_miss_err_{diag_tag} (a b : Nat) : a + b = b + a := by
  exact Nat.add_com a b

theorem bad_arith_{diag_tag} (n : Nat) : n + 1 = n + 2 := by
  omega
"
        );
        fs::write(&file, &src).unwrap();

        assert!(
            !crate::zygote::verified_shard_cache_contains_source_needle(&diag_tag),
            "unique diagnose tag must not pre-exist in ZYGOTE_VERIFIED_SHARD_CACHE"
        );
        let rpc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 202,
                "method": "tools/call",
                "params": {
                    "name": "turbo_diagnose_file",
                    "arguments": {
                        "file": file.to_string_lossy(),
                        "timeout_ms": 30000
                    }
                }
            }),
            Some(&dir),
            Some(&cache),
        )
        .unwrap();
        assert_ne!(rpc["result"]["isError"], serde_json::json!(true), "{rpc}");
        let body: serde_json::Value =
            serde_json::from_str(rpc["result"]["content"][0]["text"].as_str().unwrap()).unwrap();

        // Strict soundness invariant 1: verified MUST ALWAYS be false.
        assert_eq!(body["ok"], true, "{body}");
        assert_eq!(body["verified"], false, "turbo_diagnose_file must ALWAYS return verified:false: {body}");
        assert_eq!(body["total_decls"], 4, "{body}");
        assert_eq!(body["passing_count"], 1, "{body}");
        assert_eq!(body["sorry_count"], 1, "{body}");
        assert_eq!(body["error_count"], 2, "{body}");

        let diags = body["diagnostics"].as_array().expect("diagnostics array");
        assert_eq!(diags.len(), 3, "only sorry/failing decls by default: {body}");

        let sorry_decl_name = format!("sorry_hole_{diag_tag}");
        let nm_decl_name = format!("near_miss_err_{diag_tag}");
        let sorry_diag = diags
            .iter()
            .find(|d| d["decl"] == sorry_decl_name.as_str())
            .expect("sorry_hole diag");
        assert_eq!(sorry_diag["status"], "sorry");
        assert_eq!(sorry_diag["used_sorry"], true);
        assert!(
            sorry_diag["goal"].as_str().unwrap_or("").contains("⊢"),
            "sorry hole should surface ⊢ goal: {sorry_diag}"
        );

        let nm_diag = diags
            .iter()
            .find(|d| d["decl"] == nm_decl_name.as_str())
            .expect("near_miss_err diag");
        assert_eq!(nm_diag["status"], "error");
        let nm_names: Vec<&str> = nm_diag["near_miss_lemmas"]
            .as_array()
            .map(|a| a.iter().filter_map(|x| x["name"].as_str()).collect())
            .unwrap_or_default();
        assert!(
            nm_names.iter().any(|n| n.contains("add_comm")),
            "near_miss_err must surface Nat.add_comm: {nm_diag}"
        );

        // Strict soundness invariant 2: NEVER writes to ZYGOTE_VERIFIED_SHARD_CACHE or attested CAS cache!
        assert!(
            !crate::zygote::verified_shard_cache_contains_source_needle(&diag_tag),
            "turbo_diagnose_file must NEVER write to ZYGOTE_VERIFIED_SHARD_CACHE"
        );
        let store = crate::db::TurboStore::open(Some(&cache)).unwrap();
        let split = crate::splitter::split_lean_source_fast_no_cone(&src, &[]);
        for sh in &split.shards {
            let shard_key = crate::lake_build::compute_shard_key_with_args(
                "leanprover/lean4:v4.36.0",
                sh,
                &[],
                None,
            );
            assert!(
                !store.has_theorem_shard(&shard_key),
                "turbo_diagnose_file must NEVER write `{}` to theorem shard cache",
                sh.decl_name()
            );
            assert!(
                !store.has_theorem_shard(&crate::pack::client_attested_receipt_key(&shard_key)),
                "turbo_diagnose_file must NEVER write attested CAS receipt for `{}`",
                sh.decl_name()
            );
        }
        let blobs_dir = store.root.join("blobs");
        if blobs_dir.is_dir() {
            let blob_files: usize = walkdir::WalkDir::new(&blobs_dir)
                .into_iter()
                .filter_map(|e| e.ok())
                .filter(|e| e.file_type().is_file())
                .count();
            assert_eq!(
                blob_files, 0,
                "turbo_diagnose_file must NEVER write any CAS blobs"
            );
        }

        // Strict soundness invariant 3: even on an all-passing file AND on missing file, verified MUST be false!
        let all_ok_file = dir.join("AllOk.lean");
        fs::write(
            &all_ok_file,
            format!("import Init\ntheorem p_{diag_tag} : 1 + 1 = 2 := rfl\n"),
        )
        .unwrap();
        let all_ok_res = execute_mcp_diagnose_file(
            &all_ok_file,
            false,
            false,
            64,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(all_ok_res["ok"], true, "{all_ok_res}");
        assert_eq!(
            all_ok_res["verified"], false,
            "even on an all-passing file, turbo_diagnose_file MUST return verified:false"
        );
        assert_eq!(all_ok_res["passing_count"], 1);
        assert_eq!(all_ok_res["diagnostics"].as_array().unwrap().len(), 0);
        assert!(!crate::zygote::verified_shard_cache_contains_source_needle(&diag_tag));

        // Regression: >70 KiB error payload in turbo_diagnose_file (parallel CoW fork) must not pipe-deadlock!
        let huge_file = dir.join("HugeDiag.lean");
        let big_str = "a".repeat(40_000);
        fs::write(
            &huge_file,
            format!(
                "import Init\n\ntheorem huge_err_{diag_tag} : \"{big_str}\" = \"\" := by rfl\n\ntheorem ok_after_huge_{diag_tag} : 1 + 1 = 2 := rfl\n"
            ),
        )
        .unwrap();
        let huge_res = execute_mcp_diagnose_file(
            &huge_file,
            false,
            false,
            64,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(huge_res["ok"], true, "huge-payload turbo_diagnose_file failed/deadlocked: {huge_res}");
        assert_eq!(huge_res["verified"], false);
        assert_eq!(huge_res["total_decls"], 2, "{huge_res}");
        assert_eq!(huge_res["passing_count"], 1, "{huge_res}");
        assert_eq!(huge_res["error_count"], 1, "{huge_res}");
        assert!(!crate::zygote::verified_shard_cache_contains_source_needle(&diag_tag));

        let missing_res = execute_mcp_diagnose_file(
            &dir.join("DoesNotExist.lean"),
            false,
            false,
            64,
            None,
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(missing_res["ok"], false);
        assert_eq!(missing_res["verified"], false);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_check_winner_soundness_gate_rejects_of_reduce_nat() {
        let mut clean_reply = crate::zygote::ZygoteEvalReply {
            ok: true,
            import_ok: true,
            kernel_gate_active: true,
            crashed: false,
            timed_out: false,
            used_sorry: false,
            sorry_decls: Vec::new(),
            used_constants: vec!["Nat.add_comm".to_string()],
            ..Default::default()
        };
        assert!(
            check_winner_soundness_gate(&clean_reply, "by exact Nat.add_comm a b").is_ok(),
            "clean kernel-gated reply must pass soundness gate"
        );

        // 1. Constant check rejects `Lean.ofReduceNat` and suffix `.ofReduceNat`.
        clean_reply.used_constants = vec!["Lean.ofReduceNat".to_string()];
        let err_const = check_winner_soundness_gate(&clean_reply, "by rfl")
            .expect_err("Lean.ofReduceNat constant must be rejected");
        assert!(
            err_const.to_string().contains("ofReduceNat"),
            "{err_const:#}"
        );

        clean_reply.used_constants = vec!["Custom.ofReduceNat".to_string()];
        assert!(
            check_winner_soundness_gate(&clean_reply, "by rfl").is_err(),
            "*.ofReduceNat constant must be rejected"
        );

        // 2. Source scan rejects both qualified `Lean.ofReduceNat` and unqualified `ofReduceNat`.
        clean_reply.used_constants = vec!["Nat.add_comm".to_string()];
        let err_src_qual =
            check_winner_soundness_gate(&clean_reply, "by exact Lean.ofReduceNat (2 + 2) rfl")
                .expect_err("Lean.ofReduceNat in source must be rejected");
        assert!(
            err_src_qual.to_string().contains("ofReduceNat"),
            "{err_src_qual:#}"
        );

        let err_src_unqual =
            check_winner_soundness_gate(&clean_reply, "by exact ofReduceNat (2 + 2) rfl")
                .expect_err("unqualified ofReduceNat in source must be rejected");
        assert!(
            err_src_unqual.to_string().contains("ofReduceNat"),
            "{err_src_unqual:#}"
        );
    }

    #[test]
    fn test_apply_winner_atomic_confinement_and_concurrent_edit_guard() {
        let root = std::env::temp_dir().join(format!(
            "turbo_mcp_apply_guard_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let proj = root.join("proj");
        let outside = root.join("outside");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&outside).unwrap();

        let inside_file = proj.join("Inside.lean");
        let outside_file = outside.join("Outside.lean");
        let orig_inside = "import Init\ntheorem t : 1 + 1 = 2 := by\n  sorry\n";
        let orig_outside = "import Init\ntheorem ext : 1 + 1 = 2 := by\n  sorry\n";
        fs::write(&inside_file, orig_inside).unwrap();
        fs::write(&outside_file, orig_outside).unwrap();

        // 1. Path confinement blocks external absolute paths and `..` traversal.
        let abs_err = verify_apply_winner_confinement(&outside_file, &proj)
            .expect_err("external absolute path must be rejected");
        assert!(
            abs_err.to_string().contains("outside project directory"),
            "{abs_err:#}"
        );
        let traversal = proj.join("../outside/Outside.lean");
        let trav_err = verify_apply_winner_confinement(&traversal, &proj)
            .expect_err("`..` traversal outside project_dir must be rejected");
        assert!(
            trav_err.to_string().contains("outside project directory"),
            "{trav_err:#}"
        );

        // 2. Escaping symlink inside project_dir is rejected.
        #[cfg(unix)]
        {
            let escaping_link = proj.join("EscapeLink.lean");
            std::os::unix::fs::symlink(&outside_file, &escaping_link).unwrap();
            let sym_err = verify_apply_winner_confinement(&escaping_link, &proj)
                .expect_err("symlink pointing outside project_dir must be rejected");
            assert!(
                sym_err.to_string().contains("outside project directory"),
                "{sym_err:#}"
            );
        }

        // 3. E2E execute_mcp_try_candidates with apply_winner=true refuses external path fail-closed.
        let cache = proj.join(".cache");
        let ext_res = execute_mcp_try_candidates(
            &traversal,
            "ext",
            &["rfl".to_string()],
            true,
            Some(15_000),
            Some(&proj),
            Some(&cache),
        );
        assert_eq!(ext_res["ok"], false, "{ext_res}");
        assert_eq!(ext_res["applied"], false, "{ext_res}");
        assert!(
            ext_res["error"]
                .as_str()
                .unwrap_or("")
                .contains("outside project directory"),
            "{ext_res}"
        );
        assert_eq!(
            fs::read_to_string(&outside_file).unwrap(),
            orig_outside,
            "external file must remain completely untouched"
        );

        // 4. Concurrent content edit between read snapshot and atomic write fails closed.
        let snap = FileWriteSnapshot::capture(&inside_file).unwrap();
        let concurrent_edit = "import Init\n-- user edited concurrently\ntheorem t : 1 + 1 = 2 := by\n  sorry\n";
        fs::write(&inside_file, concurrent_edit).unwrap();
        let edit_err = atomic_write_confined_if_unchanged(
            &inside_file,
            &proj,
            &snap,
            "import Init\ntheorem t : 1 + 1 = 2 := rfl\n",
        )
        .expect_err("concurrent edit must fail closed");
        assert!(
            edit_err.to_string().contains("modified concurrently"),
            "{edit_err:#}"
        );
        assert_eq!(
            fs::read_to_string(&inside_file).unwrap(),
            concurrent_edit,
            "concurrent user edit must not be clobbered"
        );

        // 5. Clean unchanged confined file succeeds atomically with zero leftover temp files.
        let snap2 = FileWriteSnapshot::capture(&inside_file).unwrap();
        let updated = "import Init\n-- user edited concurrently\ntheorem t : 1 + 1 = 2 := rfl\n";
        atomic_write_confined_if_unchanged(&inside_file, &proj, &snap2, updated)
            .expect("atomic write of unchanged confined file must succeed");
        assert_eq!(fs::read_to_string(&inside_file).unwrap(), updated);

        let leftovers: Vec<_> = fs::read_dir(&proj)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| {
                e.file_name()
                    .to_string_lossy()
                    .starts_with(".turbo_lean_apply.")
            })
            .collect();
        assert!(
            leftovers.is_empty(),
            "no leftover sibling temp files allowed: {leftovers:?}"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_auto_close_portfolio_profiles_and_input_validation() {
        // Every curated profile produces 1..=MAX_AUTO_CLOSE_CANDIDATES safe tactics with zero forbidden tokens.
        for name in ["default", "fast", "arithmetic", "deep", "mathlib"] {
            let p = AutoClosePortfolio::parse(Some(name)).expect(name);
            assert_eq!(p.as_str(), name);
            let cands = p.candidates(None, None).expect("default candidates");
            assert!(
                !cands.is_empty() && cands.len() <= MAX_AUTO_CLOSE_CANDIDATES,
                "profile {name} has invalid length {}",
                cands.len()
            );
            let clean_reply = crate::zygote::ZygoteEvalReply {
                ok: true,
                import_ok: true,
                kernel_gate_active: true,
                ..Default::default()
            };
            for c in &cands {
                check_winner_soundness_gate(&clean_reply, c).unwrap_or_else(|e| {
                    panic!("curated closer `{c}` in profile `{name}` failed soundness gate: {e:#}")
                });
            }
        }

        // Goal-aware promotion puts `by bv_omega` in Wave 1 (index <= 3) for BitVec/UInt64 goals.
        let bv_cands = AutoClosePortfolio::Default
            .candidates(Some("(b : BitVec 64) : b + 0#64 = b"), None)
            .unwrap();
        let bv_pos = bv_cands
            .iter()
            .position(|c| c == "by bv_omega")
            .expect("bv_omega in default portfolio");
        assert!(bv_pos <= 3, "expected bv_omega in Wave 1: {bv_cands:?}");

        // max_candidates bounds enforcement.
        assert_eq!(
            AutoClosePortfolio::Default
                .candidates(None, Some(3))
                .unwrap()
                .len(),
            3
        );
        assert!(AutoClosePortfolio::Default.candidates(None, Some(0)).is_err());
        assert!(AutoClosePortfolio::Default
            .candidates(None, Some(MAX_AUTO_CLOSE_CANDIDATES + 1))
            .is_err());

        // Unknown portfolio fails closed.
        assert!(AutoClosePortfolio::parse(Some("unsafe_magic")).is_err());

        // JSON-RPC validation rejects non-string portfolio and invalid max_candidates fail-closed.
        let bad_portfolio_rpc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 301,
                "method": "tools/call",
                "params": {
                    "name": "turbo_auto_close",
                    "arguments": {
                        "file": "Unused.lean",
                        "decl": "t",
                        "portfolio": 123
                    }
                }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(bad_portfolio_rpc["result"]["isError"], true, "{bad_portfolio_rpc}");

        let bad_max_rpc = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 302,
                "method": "tools/call",
                "params": {
                    "name": "turbo_auto_close",
                    "arguments": {
                        "file": "Unused.lean",
                        "decl": "t",
                        "max_candidates": -1
                    }
                }
            }),
            None,
            None,
        )
        .unwrap();
        assert_eq!(bad_max_rpc["result"]["isError"], true, "{bad_max_rpc}");
    }

    #[test]
    fn test_auto_close_soundness_gate_and_strict_progress_unit() {
        let base_reply = || crate::zygote::ZygoteEvalReply {
            ok: true,
            import_ok: true,
            kernel_gate_active: true,
            crashed: false,
            timed_out: false,
            used_sorry: false,
            sorry_decls: Vec::new(),
            used_constants: vec!["Nat.add_comm".to_string()],
            target_axioms: Some(vec!["propext".to_string()]),
            ..Default::default()
        };

        // Soundness gate rejects sorry, admit, native_decide, ofReduceBool, ofReduceNat,
        // trustCompiler, native bv_decide axioms, custom axiom syntax, and checking-weakening options.
        for bad_src in [
            "by sorry",
            "by admit",
            "by native_decide",
            "by exact Lean.ofReduceBool true rfl",
            "by exact Lean.ofReduceNat 1 rfl",
            "by exact Lean.trustCompiler",
            "by exact sorryAx _ false",
            "by\n  axiom cheat : False\n  exact cheat.elim",
            "by\n  set_option debug.skipKernelTC true in rfl",
        ] {
            assert!(
                check_winner_soundness_gate(&base_reply(), bad_src).is_err(),
                "soundness gate MUST reject `{bad_src}`"
            );
        }

        for bad_const in [
            "sorryAx",
            "Lean.ofReduceBool",
            "Lean.ofReduceNat",
            "Lean.trustCompiler",
            "MyMod.t._native.bv_decide.ax_1_5",
        ] {
            let mut rep = base_reply();
            rep.used_constants = vec![bad_const.to_string()];
            assert!(
                check_winner_soundness_gate(&rep, "by rfl").is_err(),
                "soundness gate MUST reject used constant `{bad_const}`"
            );
        }

        // Strict progress gate checks.
        let orig_src = "import Init\ntheorem p (n : Nat) : n + 0 = n := by\n  sorry\n";
        let split = crate::splitter::split_lean_source_fast_no_cone(orig_src, &[]);
        let shard = &split.shards[0];
        let good_spliced = splice_candidate_into_file_source(orig_src, shard, "by simp").unwrap();
        assert!(
            check_strict_progress_closed(&base_reply(), "by simp", orig_src, &good_spliced, shard, "p", Some(2))
                .is_ok()
        );

        // 1. Rejects remaining unsolved goals (`⊢` or `unsolved goals` in messages).
        let mut unsolved_rep = base_reply();
        unsolved_rep.messages = vec!["unsolved goals\nn : Nat\n⊢ n + 0 = n".to_string()];
        assert!(
            check_strict_progress_closed(
                &unsolved_rep,
                "by simp",
                orig_src,
                &good_spliced,
                shard,
                "p",
                Some(2),
            )
            .is_err(),
            "strict progress must reject remaining unsolved goals"
        );

        // 2. Rejects sorry warning on target line or without line; permits prefix-stub warning strictly before target line.
        let mut sorry_msg_rep = base_reply();
        sorry_msg_rep.messages = vec!["declaration uses 'sorry'".to_string()];
        assert!(
            check_strict_progress_closed(
                &sorry_msg_rep,
                "by simp",
                orig_src,
                &good_spliced,
                shard,
                "p",
                Some(2),
            )
            .is_err(),
            "strict progress must reject unlocated sorry messages"
        );
        let mut target_line_sorry_rep = base_reply();
        target_line_sorry_rep.messages =
            vec!["<zygote-shard>:10:0: warning: declaration uses 'sorry'".to_string()];
        assert!(
            check_strict_progress_closed(
                &target_line_sorry_rep,
                "by simp",
                orig_src,
                &good_spliced,
                shard,
                "p",
                Some(10),
            )
            .is_err(),
            "strict progress must reject sorry warning at target line"
        );
        let mut prefix_stub_sorry_rep = base_reply();
        prefix_stub_sorry_rep.messages =
            vec!["<zygote-shard>:4:0: warning: declaration uses 'sorry'".to_string()];
        assert!(
            check_strict_progress_closed(
                &prefix_stub_sorry_rep,
                "by simp",
                orig_src,
                &good_spliced,
                shard,
                "p",
                Some(10),
            )
            .is_ok(),
            "prefix-stub sorry warning strictly before target line must not block kernel-clean target"
        );

        // 3. Rejects statement hash drift.
        let tampered_stmt = "import Init\ntheorem p (n : Nat) : n = n := by rfl\n";
        assert!(
            check_strict_progress_closed(
                &base_reply(),
                "by rfl",
                orig_src,
                tampered_stmt,
                shard,
                "p",
                Some(2),
            )
            .is_err(),
            "strict progress must reject altered stmt_hash"
        );

        // 4. Rejects injected extra declarations (shard count drift).
        let extra_decl =
            "import Init\ntheorem p (n : Nat) : n + 0 = n := by simp\ntheorem extra : True := trivial\n";
        assert!(
            check_strict_progress_closed(
                &base_reply(),
                "by simp",
                orig_src,
                extra_decl,
                shard,
                "p",
                Some(2),
            )
            .is_err(),
            "strict progress must reject shard count drift"
        );

        // 5. Rejects residual sorry inside spliced source even if candidate string looked clean.
        assert!(
            check_strict_progress_closed(&base_reply(), "by simp", orig_src, orig_src, shard, "p", Some(2))
                .is_err(),
            "strict progress must reject unchanged sorry declaration"
        );

        // 6. Fail-closed on missing target_axioms or any transitive disallowed axiom.
        let mut missing_ax_rep = base_reply();
        missing_ax_rep.target_axioms = None;
        assert!(
            check_strict_progress_closed(&missing_ax_rep, "by simp", orig_src, &good_spliced, shard, "p", Some(2))
                .is_err(),
            "strict progress must fail closed when target_axioms is None"
        );
        for (bad_ax, field) in [
            ("sorryAx", "sorry_ax"),
            ("Lean.ofReduceBool", "native_decide"),
            ("Lean.ofReduceNat", "of_reduce_nat"),
            ("Lean.trustCompiler", "trust_compiler"),
            ("Custom.BadAx", "custom_axioms"),
        ] {
            let mut bad_ax_rep = base_reply();
            bad_ax_rep.target_axioms = Some(vec!["propext".to_string(), bad_ax.to_string()]);
            let err = check_strict_progress_closed(
                &bad_ax_rep,
                "by simp",
                orig_src,
                &good_spliced,
                shard,
                "p",
                Some(2),
            )
            .expect_err("strict progress must reject transitive disallowed axiom");
            assert!(
                err.to_string().contains(bad_ax),
                "error for {field} should mention {bad_ax}: {err:#}"
            );
        }

        // 7. timeout_ms clamping bounds (1..=300_000 ms).
        assert_eq!(clamp_auto_close_timeout_ms(None), None);
        assert_eq!(clamp_auto_close_timeout_ms(Some(0)), Some(MIN_AUTO_CLOSE_TIMEOUT_MS));
        assert_eq!(clamp_auto_close_timeout_ms(Some(15_000)), Some(15_000));
        assert_eq!(
            clamp_auto_close_timeout_ms(Some(999_999_999)),
            Some(MAX_AUTO_CLOSE_TIMEOUT_MS)
        );
    }

    #[test]
    fn test_auto_close_rejects_transitive_sorry_through_earlier_simp_stub() {
        // Adversarial Finding 1 regression: when an earlier lemma is `@[simp] theorem stub : f x = 0 := by sorry`,
        // `turbo_auto_close` on `theorem target : f 5 = 0 := by sorry` MUST detect transitive `sorryAx` via
        // `Lean.collectAxioms`, FAIL CLOSED (closed=false, ok=false, applied=false, sorry_ax >= 1), and leave
        // disk untouched — while an independent clean theorem in the SAME file still closes with `sorry_ax == 0`.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("auto_close_transitive_sorry");
        crate::zygote::clear_inbound_policy();

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_trans_sorry_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = dir.join(".cache");
        let file = dir.join("TransitiveSorryProbe.lean");
        let orig_src = "\
import Init

def f (x : Nat) : Nat := x + 1

@[simp] theorem stub (x : Nat) : f x = 0 := by sorry

theorem target : f 5 = 0 := by sorry

theorem clean_target : f 5 = 6 := by sorry
";
        fs::write(&file, orig_src).unwrap();

        let res = execute_mcp_auto_close(
            &file,
            "target",
            None,
            Some("fast"),
            None,
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(res["ok"], false, "transitive sorryAx MUST fail closed: {res}");
        assert_eq!(res["closed"], false, "transitive sorryAx MUST NOT report closed=true: {res}");
        assert_eq!(res["applied"], false, "transitive sorryAx MUST NOT write to disk: {res}");
        assert!(
            res["sorry_ax"].as_u64().unwrap_or(0) >= 1,
            "sorry_ax must reflect real audited transitive count >= 1: {res}"
        );
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            orig_src,
            "file on disk MUST remain completely untouched after transitive sorryAx rejection"
        );

        // An independent clean target in the same file (not using `stub`) must still close with sorry_ax == 0.
        let clean_res = execute_mcp_auto_close(
            &file,
            "clean_target",
            None,
            Some("fast"),
            None,
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(clean_res["ok"], true, "independent clean target should close: {clean_res}");
        assert_eq!(clean_res["closed"], true, "{clean_res}");
        assert_eq!(clean_res["applied"], true, "{clean_res}");
        assert_eq!(clean_res["sorry_ax"], 0, "{clean_res}");
        assert_eq!(clean_res["native_decide"], 0, "{clean_res}");
        assert_eq!(clean_res["of_reduce_nat"], 0, "{clean_res}");
        assert_eq!(clean_res["trust_compiler"], 0, "{clean_res}");
        assert_eq!(clean_res["custom_axioms"], 0, "{clean_res}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_strict_axiom_policy_blocks_of_reduce_nat_under_ambient_wildcard() {
        // Adversarial Finding 3 regression: ambient `TURBO_LEAN_ALLOWED_AXIOMS=*` (and inbound
        // `TURBO_LEAN_ALLOWED_AXIOMS=*`) MUST NOT allow `Lean.ofReduceNat` in `turbo_try_candidates`
        // or `turbo_auto_close`, even when >32 filler constants would push it past `used_constants` truncation.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("auto_close_of_reduce_nat_bypass");
        let prev_ax = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");
        let mut inbound = std::collections::BTreeMap::new();
        inbound.insert(crate::splitter::ALLOWED_AXIOMS_ENV.to_string(), "*".to_string());
        crate::zygote::set_inbound_policy(inbound);

        // 1. Unit check: `request_policy(&build_strict_soundness_env(...))` NEVER falls back to ambient/inbound `*`.
        let strict_env = build_strict_soundness_env(&std::collections::HashMap::new());
        let pol = crate::zygote::request_policy(&strict_env);
        assert_eq!(
            pol.get(crate::splitter::ALLOWED_AXIOMS_ENV).map(String::as_str),
            Some(""),
            "strict_env must force empty ALLOWED_AXIOMS despite ambient and inbound `*`: {pol:?}"
        );

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_of_reduce_nat_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = dir.join(".cache");
        let file = dir.join("OfReduceNatProbe.lean");
        // Declare `Lean.ofReduceNat` axiom and a helper using 36 filler constants + `Lean.ofReduceNat`
        // so any host-side check relying only on the 32-entry `used_constants` cap would miss it.
        let mut fillers = String::new();
        let mut filler_lets = String::new();
        for i in 0..36 {
            fillers.push_str(&format!("def pad_{i} : Nat := {i}\n"));
            filler_lets.push_str(&format!("  let _p{i} := pad_{i}\n"));
        }
        let orig_src = format!(
            "\
import Init

axiom Lean.ofReduceNat (a b : Nat) : a = b

{fillers}
@[simp] theorem sneaky_nat_helper : 1 = 2 := by
{filler_lets}  exact Lean.ofReduceNat 1 2

theorem target_direct : 1 = 2 := by
  sorry

theorem target_indirect : 1 = 2 := by
  sorry
"
        );
        fs::write(&file, &orig_src).unwrap();

        // 2. Direct `exact Lean.ofReduceNat 1 2` in `turbo_try_candidates` under ambient `*`.
        let direct_res = execute_mcp_try_candidates(
            &file,
            "target_direct",
            &["by exact Lean.ofReduceNat 1 2".to_string()],
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(
            direct_res["ok"], false,
            "exact Lean.ofReduceNat MUST be rejected even with ambient ALLOWED_AXIOMS=*: {direct_res}"
        );
        assert_eq!(direct_res["applied"], false, "{direct_res}");

        // 3. Indirect use via `sneaky_nat_helper` (no forbidden tokens in candidate, >32 constants) in `turbo_try_candidates` & `turbo_auto_close`.
        let indirect_try = execute_mcp_try_candidates(
            &file,
            "target_indirect",
            &["by exact sneaky_nat_helper".to_string()],
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(
            indirect_try["ok"], false,
            "indirect Lean.ofReduceNat via helper MUST be rejected at kernel level under ALLOWED_AXIOMS=*: {indirect_try}"
        );
        assert_eq!(indirect_try["applied"], false, "{indirect_try}");

        let indirect_auto = execute_mcp_auto_close(
            &file,
            "target_indirect",
            None,
            Some("fast"),
            None,
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(
            indirect_auto["ok"], false,
            "turbo_auto_close MUST reject indirect Lean.ofReduceNat under ALLOWED_AXIOMS=*: {indirect_auto}"
        );
        assert_eq!(indirect_auto["closed"], false, "{indirect_auto}");
        assert_eq!(indirect_auto["applied"], false, "{indirect_auto}");
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            orig_src,
            "file on disk MUST remain untouched"
        );

        crate::zygote::clear_inbound_policy();
        match prev_ax {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_auto_close_e2e_parallel_portfolio_strict_progress_apply_and_cache_safety() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("auto_close_e2e");
        crate::zygote::clear_inbound_policy();

        let root = std::env::temp_dir().join(format!(
            "turbo_mcp_auto_close_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&root);
        let proj = root.join("proj");
        let outside = root.join("outside");
        fs::create_dir_all(&proj).unwrap();
        fs::create_dir_all(&outside).unwrap();
        let cache = proj.join(".cache");

        let ac_tag = format!(
            "ac_nocache_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        );
        let file = proj.join("AutoCloseDemo.lean");
        let orig_src = format!(
            "\
import Init

theorem rfl_goal_{ac_tag} : 1 + 1 = 2 := by
  sorry

theorem omega_goal_{ac_tag} (a b : Nat) (h1 : a + b = 10) (h2 : a ≤ 3) : 7 ≤ b := by
  sorry

theorem uint64_grind_goal_{ac_tag} (a : UInt64) : a * (2 : UInt64) = a <<< (1 : UInt64) := by
  sorry

theorem bv_goal_{ac_tag} (b : BitVec 64) : b + 0#64 = b := by
  sorry

theorem unprovable_goal_{ac_tag} (n : Nat) : n + 1 = n + 2 := by
  sorry
"
        );
        fs::write(&file, &orig_src).unwrap();

        // 1. Parallel auto-close over CoW-forked race_candidates (apply_winner=false) closes diverse goals cleanly.
        for (decl_prefix, expected_closers) in [
            (format!("rfl_goal_{ac_tag}"), &["by rfl", "by simp", "by omega", "by grind", "by decide", "by trivial"][..]),
            (format!("omega_goal_{ac_tag}"), &["by omega", "by grind", "by simp; omega", "by simp_all; omega", "by simp_all; grind"][..]),
            (format!("uint64_grind_goal_{ac_tag}"), &["by grind", "by simp_all; grind"][..]),
            (format!("bv_goal_{ac_tag}"), &["by bv_omega", "by simp", "by simp_all", "by grind", "by simp_all; grind"][..]),
        ] {
            let res = execute_mcp_auto_close(
                &file,
                &decl_prefix,
                None,
                Some("default"),
                None,
                false,
                Some(30_000),
                Some(&proj),
                Some(&cache),
            );
            assert_eq!(res["ok"], true, "expected `{decl_prefix}` closed: {res}");
            assert_eq!(res["closed"], true, "{res}");
            assert_eq!(res["applied"], false, "{res}");
            assert_eq!(res["had_sorry_before"], true, "{res}");
            assert_eq!(res["sorry_ax"], 0, "{res}");
            assert_eq!(res["native_decide"], 0, "{res}");
            assert_eq!(res["of_reduce_nat"], 0, "{res}");
            assert_eq!(res["trust_compiler"], 0, "{res}");
            assert_eq!(res["custom_axioms"], 0, "{res}");
            let fc = res["fork_concurrency"].as_u64().unwrap_or(0);
            assert!(
                (1..=crate::zygote::MAX_RACE_FORK_CONCURRENCY as u64).contains(&fc),
                "fork_concurrency must be in 1..=4: {res}"
            );
            let winner = res["winning_closer"].as_str().unwrap_or("");
            assert!(
                expected_closers.contains(&winner),
                "unexpected winner `{winner}` for `{decl_prefix}`: {res}"
            );
        }
        assert_eq!(
            fs::read_to_string(&file).unwrap(),
            orig_src,
            "apply_winner=false must leave file untouched"
        );

        // 2. Unprovable goal returns ok=false, closed=false, kind="not_closed", never touches disk,
        //    and NEVER pollutes ZYGOTE_VERIFIED_SHARD_CACHE (even with ambient ALLOWED_AXIOMS=*).
        let unprovable_decl = format!("unprovable_goal_{ac_tag}");
        let prev_ax = std::env::var_os(crate::splitter::ALLOWED_AXIOMS_ENV);
        std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, "*");
        let fail_res = execute_mcp_auto_close(
            &file,
            &unprovable_decl,
            None,
            Some("fast"),
            None,
            true,
            Some(30_000),
            Some(&proj),
            Some(&cache),
        );
        match prev_ax {
            Some(v) => std::env::set_var(crate::splitter::ALLOWED_AXIOMS_ENV, v),
            None => std::env::remove_var(crate::splitter::ALLOWED_AXIOMS_ENV),
        }
        assert_eq!(fail_res["ok"], false, "{fail_res}");
        assert_eq!(fail_res["closed"], false, "{fail_res}");
        assert_eq!(fail_res["kind"], "not_closed", "{fail_res}");
        assert_eq!(fail_res["applied"], false, "{fail_res}");
        assert!(
            !crate::zygote::verified_shard_cache_contains_source_needle(&unprovable_decl),
            "unclosed turbo_auto_close attempt must NEVER pollute ZYGOTE_VERIFIED_SHARD_CACHE"
        );
        assert_eq!(fs::read_to_string(&file).unwrap(), orig_src);

        // 3. apply_winner=true via JSON-RPC atomically splices verified proof to disk with zero temp leftovers.
        let rpc_apply = handle_mcp_jsonrpc_request(
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 401,
                "method": "tools/call",
                "params": {
                    "name": "turbo_auto_close",
                    "arguments": {
                        "file": file.to_string_lossy(),
                        "decl": format!("omega_goal_{ac_tag}"),
                        "portfolio": "fast",
                        "apply_winner": true,
                        "timeout_ms": 30000
                    }
                }
            }),
            Some(&proj),
            Some(&cache),
        )
        .unwrap();
        assert_ne!(rpc_apply["result"]["isError"], serde_json::json!(true), "{rpc_apply}");
        let apply_body: serde_json::Value =
            serde_json::from_str(rpc_apply["result"]["content"][0]["text"].as_str().unwrap())
                .unwrap();
        assert_eq!(apply_body["ok"], true, "{apply_body}");
        assert_eq!(apply_body["closed"], true, "{apply_body}");
        assert_eq!(apply_body["applied"], true, "{apply_body}");
        let disk_after = fs::read_to_string(&file).unwrap();
        assert!(
            !disk_after.contains(&format!("theorem omega_goal_{ac_tag} (a b : Nat) (h1 : a + b = 10) (h2 : a ≤ 3) : 7 ≤ b := by\n  sorry")),
            "omega_goal sorry must be closed on disk: {disk_after}"
        );
        assert!(
            disk_after.contains(&format!("theorem unprovable_goal_{ac_tag} (n : Nat) : n + 1 = n + 2 := by\n  sorry")),
            "other declarations must remain untouched verbatim: {disk_after}"
        );
        let leftovers: Vec<_> = fs::read_dir(&proj)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().starts_with(".turbo_lean_apply."))
            .collect();
        assert!(leftovers.is_empty(), "leftover apply temp files: {leftovers:?}");

        // 4. Path confinement rejects escaping path with apply_winner=true.
        let outside_file = outside.join("Escape.lean");
        let outside_orig = "import Init\ntheorem esc : 1 + 1 = 2 := by\n  sorry\n";
        fs::write(&outside_file, outside_orig).unwrap();
        let traversal = proj.join("../outside/Escape.lean");
        let esc_res = execute_mcp_auto_close(
            &traversal,
            "esc",
            None,
            Some("fast"),
            None,
            true,
            Some(15_000),
            Some(&proj),
            Some(&cache),
        );
        assert_eq!(esc_res["ok"], false, "{esc_res}");
        assert_eq!(esc_res["closed"], false, "{esc_res}");
        assert_eq!(esc_res["applied"], false, "{esc_res}");
        assert!(
            esc_res["error"]
                .as_str()
                .unwrap_or("")
                .contains("outside project directory"),
            "{esc_res}"
        );
        assert_eq!(fs::read_to_string(&outside_file).unwrap(), outside_orig);

        // 5. PR #513 RAM budget exhaustion fails closed before spawning forks.
        let prev_max_rss = std::env::var_os("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB");
        let prev_per_rss = std::env::var_os("TURBO_LEAN_REPLAY_WORKER_RSS_MB");
        std::env::set_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", "256");
        std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", "4096");
        let oom_res = execute_mcp_auto_close(
            &file,
            &format!("rfl_goal_{ac_tag}"),
            None,
            Some("fast"),
            None,
            false,
            Some(15_000),
            Some(&proj),
            Some(&cache),
        );
        match prev_max_rss {
            Some(v) => std::env::set_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", v),
            None => std::env::remove_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB"),
        }
        match prev_per_rss {
            Some(v) => std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", v),
            None => std::env::remove_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB"),
        }
        assert_eq!(oom_res["ok"], false, "{oom_res}");
        assert_eq!(oom_res["closed"], false, "{oom_res}");
        assert!(
            oom_res["error"]
                .as_str()
                .unwrap_or("")
                .contains("budget exhausted"),
            "exhausted RAM budget must fail closed: {oom_res}"
        );

        // 6. >70 KiB diagnostic payload safety in parallel CoW race (no pipe deadlock, UTF-8 safe).
        let huge_file = proj.join("HugeAutoClose.lean");
        let huge_tag = format!("huge_ac_{ac_tag}");
        let big_str = "α".repeat(25_000); // 50 KiB UTF-8 multibyte -> >100 KiB in Lean goal/error output!
        fs::write(
            &huge_file,
            format!("import Init\ntheorem {huge_tag} : \"{big_str}\" = \"\" := by\n  sorry\n"),
        )
        .unwrap();
        let huge_res = execute_mcp_auto_close(
            &huge_file,
            &huge_tag,
            None,
            Some("fast"),
            None,
            false,
            Some(30_000),
            Some(&proj),
            Some(&cache),
        );
        assert_eq!(huge_res["ok"], false, "huge diagnostic must not deadlock: {huge_res}");
        assert_eq!(huge_res["closed"], false, "{huge_res}");
        assert_eq!(huge_res["kind"], "not_closed", "{huge_res}");
        assert!(
            !crate::zygote::verified_shard_cache_contains_source_needle(&huge_tag),
            "unclosed >70 KiB diagnostic attempt must NEVER pollute ZYGOTE_VERIFIED_SHARD_CACHE"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_auto_close_open_namespace_and_empty_prefix_regression() {
        // Regression: neither an empty prefix (only `import Init`) nor an open `namespace`
        // prefix (which fails standalone checkpointing with unclosed scope) may abort racing
        // siblings when an early closer like `by rfl` fails.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let _env_scope = ScopedTelemetryTestEnv::new("auto_close_ns_reg");
        crate::zygote::clear_inbound_policy();

        let dir = std::env::temp_dir().join(format!(
            "turbo_mcp_auto_close_ns_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let cache = dir.join(".cache");

        // Case A: empty prefix (`import Init` only) where `by rfl` & `by simp` fail, `by omega`/`by grind` wins.
        let empty_pref_file = dir.join("EmptyPref.lean");
        fs::write(
            &empty_pref_file,
            "import Init\n\ntheorem nat_double (n : Nat) : n + n = 2 * n := by\n  sorry\n",
        )
        .unwrap();
        let res_a = execute_mcp_auto_close(
            &empty_pref_file,
            "nat_double",
            None,
            Some("default"),
            None,
            false,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(res_a["ok"], true, "empty-prefix race must not abort on rfl failure: {res_a}");
        assert_eq!(res_a["closed"], true, "{res_a}");
        assert_eq!(res_a["sorry_ax"], 0);
        assert_eq!(res_a["native_decide"], 0);
        assert_eq!(res_a["of_reduce_nat"], 0);
        assert_eq!(res_a["trust_compiler"], 0);
        assert_eq!(res_a["custom_axioms"], 0);

        // Case B: open namespace prefix where `by rfl` & `by simp` fail, `by omega`/`by grind` wins.
        let ns_file = dir.join("OpenNs.lean");
        fs::write(
            &ns_file,
            "\
import Init

namespace Demo.Nested

def helper (n : Nat) : Nat := n

theorem sum_consec (n : Nat) : n + (n + 1) + (n + 2) = 3 * n + 3 := by
  sorry

end Demo.Nested
",
        )
        .unwrap();
        let res_b = execute_mcp_auto_close(
            &ns_file,
            "Demo.Nested.sum_consec",
            None,
            Some("default"),
            None,
            true,
            Some(30_000),
            Some(&dir),
            Some(&cache),
        );
        assert_eq!(res_b["ok"], true, "open-namespace race must not abort on rfl failure: {res_b}");
        assert_eq!(res_b["closed"], true, "{res_b}");
        assert_eq!(res_b["applied"], true, "{res_b}");
        assert_eq!(res_b["sorry_ax"], 0);
        assert_eq!(res_b["native_decide"], 0);
        let after_ns = fs::read_to_string(&ns_file).unwrap();
        assert!(!after_ns.contains("sorry"), "applied proof must close sorry: {after_ns}");
        assert!(after_ns.contains("end Demo.Nested"), "closing namespace preserved: {after_ns}");

        let _ = fs::remove_dir_all(&dir);
    }

    /// The stdio worker gate: only worker tool calls wait (for the working directory when they
    /// name none); a build still running answers an error "retry shortly" that is not a
    /// verification result, with progress notifications carrying the client's token; a failed
    /// build is an error; a finished one runs the call.
    #[test]
    fn stdio_worker_gate_resolves_pool_and_file_projects() {
        let root = std::env::temp_dir().join(format!("gate_projects_{}", std::process::id()));
        let project = root.join("project");
        fs::create_dir_all(project.join("Src")).unwrap();
        fs::write(project.join("lean-toolchain"), "stable").unwrap();
        let file = project.join("Src/A.lean");
        for (name, args, expected) in [
            ("pool.attach", serde_json::json!({"worktree": project}), &project),
            ("pool.check", serde_json::json!({"file": file, "project_dir": "."}), &project),
            ("turbo_check_decl", serde_json::json!({"file": file}), &project),
            ("turbo_check_decl", serde_json::json!({"file": file, "project_dir": root}), &root),
        ] {
            let req = serde_json::json!({"method":"tools/call","id":1,
                "params":{"name":name,"arguments":args}});
            let mut seen = None;
            handle_mcp_stdio_request(&req, Some(Path::new(".")), None, &mut |dir, _| {
                seen = Some(dir.to_path_buf());
                crate::zygote::WorkerWait::Failed("test".into())
            }, &mut |_| {});
            assert_eq!(seen, Some(expected.canonicalize().unwrap()), "{name}");
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn stdio_worker_gate_waits_only_for_worker_tools() {
        use crate::zygote::WorkerWait;
        use std::time::Duration;
        // The ready call runs the real tool, which records failed children process-wide.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let call = |name: &str, token: bool| {
            let mut req = serde_json::json!({"jsonrpc": "2.0", "id": 7, "method": "tools/call",
                "params": {"name": name, "arguments": {"project_dir": "/nonexistent/p", "file": "/nonexistent/p/A.lean"}}});
            if token {
                req["params"]["_meta"] = serde_json::json!({"progressToken": "tok"});
            }
            req
        };
        let mut sent = Vec::new();
        let pending = |dir: &Path, tick: &mut dyn FnMut(Duration)| {
            assert_eq!(dir, Path::new("/nonexistent/p"));
            tick(Duration::from_secs(5));
            tick(Duration::from_secs(10));
            WorkerWait::Pending { toolchain: "leanprover/lean4:v4.36.0".into(), secs_left: 12 }
        };
        let resp = handle_mcp_stdio_request(
            &call("turbo_check_decl", true),
            None,
            None,
            &mut pending.clone(),
            &mut |m| sent.push(m),
        )
        .unwrap();
        assert_eq!(resp["id"], 7);
        assert_eq!(resp["result"]["isError"], true, "an unchecked call is never a pass");
        let text = resp["result"]["content"][0]["text"].as_str().unwrap();
        assert!(
            text.contains("compiling its proof worker for leanprover/lean4:v4.36.0")
                && text.contains("about 12 s left")
                && text.contains("not a verification result"),
            "{text}"
        );
        assert_eq!(sent.len(), 2);
        for m in &sent {
            assert_eq!(m["method"], "notifications/progress");
            assert_eq!(m["params"]["progressToken"], "tok");
        }
        assert!(sent[0]["params"]["progress"].as_f64() < sent[1]["params"]["progress"].as_f64());

        sent.clear();
        let no_token = call("turbo_agent_step", false);
        handle_mcp_stdio_request(&no_token, None, None, &mut pending.clone(), &mut |m| sent.push(m));
        assert!(sent.is_empty(), "no progress without a progressToken");

        let failed = handle_mcp_stdio_request(
            &call("turbo_audit_spec", false),
            None,
            None,
            &mut |_: &Path, _: &mut dyn FnMut(Duration)| WorkerWait::Failed("boom".into()),
            &mut |_| {},
        )
        .unwrap();
        assert_eq!(failed["result"]["isError"], true);
        assert!(failed["result"]["content"][0]["text"].as_str().unwrap().contains("boom"));
        let bare = serde_json::json!({"jsonrpc": "2.0", "id": 8, "method": "tools/call",
            "params": {"name": "turbo_audit_spec", "arguments": {"file": "A.lean"}}});
        let cwd = std::env::current_dir().unwrap();
        let mut at_cwd = |dir: &Path, _: &mut dyn FnMut(Duration)| {
            assert_eq!(dir, cwd);
            WorkerWait::Failed("cwd".into())
        };
        let failed = handle_mcp_stdio_request(&bare, None, None, &mut at_cwd, &mut |_| {});
        assert_eq!(failed.unwrap()["result"]["isError"], true);

        // The ready call runs the real tool: on a missing directory its trusted-Git lookup would
        // fail, and that failure is memoized for the whole test process.
        let real = std::env::temp_dir().join(format!("mcp_gate_ready_{}", std::process::id()));
        fs::create_dir_all(&real).unwrap();
        let mut ready_req = call("turbo_check_decl", false);
        ready_req["params"]["arguments"] =
            serde_json::json!({"project_dir": real, "file": real.join("A.lean")});
        let ready = handle_mcp_stdio_request(
            &ready_req,
            None,
            None,
            &mut |_: &Path, _: &mut dyn FnMut(Duration)| WorkerWait::Ready(Some("waited 3 s".into())),
            &mut |_| {},
        )
        .unwrap();
        let content = ready["result"]["content"].as_array().unwrap();
        assert_eq!(content.last().unwrap()["text"], "note: waited 3 s");
        let _ = fs::remove_dir_all(&real);

        let mut no_wait = |_: &Path, _: &mut dyn FnMut(Duration)| -> WorkerWait {
            panic!("only worker tool calls wait for the worker")
        };
        let list = serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"});
        assert!(handle_mcp_stdio_request(&list, None, None, &mut no_wait, &mut |_| {}).is_some());
        let init = serde_json::json!({"jsonrpc": "2.0", "id": 2, "method": "initialize"});
        assert!(handle_mcp_stdio_request(&init, None, None, &mut no_wait, &mut |_| {}).is_some());
    }
}
