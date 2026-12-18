use anyhow::Result;
use serde::{Deserialize, Serialize};
#[cfg(target_os = "linux")]
use std::fs;
use std::path::Path;
use std::process::Command;

#[cfg(target_os = "linux")]
use super::LifecycleProcess;

/// Measure the Resident Set Size (RSS) in MiB of process `pid`.
///
/// - On Linux: reads `/proc/<pid>/statm` (field 2 * page_size / 1 MiB) in `< 5 µs` with zero subprocesses.
/// - On macOS: reads `phys_footprint` from `proc_pid_rusage`. RSS there counts mapped `.olean` pages and
///   leaves out compressed and swapped pages.
/// - Fallback: invokes `ps -o rss= -p <pid>` and divides KiB by 1024.
pub fn measure_process_rss_mb(pid: u32) -> u64 {
    #[cfg(target_os = "linux")]
    {
        let statm_path = format!("/proc/{}/statm", pid);
        if let Ok(content) = fs::read_to_string(&statm_path) {
            let mut fields = content.split_whitespace();
            let _total_pages = fields.next();
            if let Some(rss_pages) = fields.next().and_then(|s| s.parse::<u64>().ok()) {
                let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
                let page_bytes = if page_size > 0 {
                    page_size as u64
                } else {
                    4096
                };
                return rss_pages.saturating_mul(page_bytes) / (1024 * 1024);
            }
        }
    }

    #[cfg(target_os = "macos")]
    {
        let mut info: libc::rusage_info_v0 = unsafe { std::mem::zeroed() };
        let rc = unsafe {
            libc::proc_pid_rusage(
                pid as i32,
                libc::RUSAGE_INFO_V0,
                (&mut info as *mut libc::rusage_info_v0).cast(),
            )
        };
        if rc == 0 {
            return info.ri_phys_footprint / (1024 * 1024);
        }
    }

    if let Ok(out) = crate::trusted_tools::system_command("ps").and_then(|mut command| {
        command
            .args(["-o", "rss=", "-p", &pid.to_string()])
            .output()
            .map_err(Into::into)
    }) {
        if out.status.success() {
            if let Ok(rss_kb) = String::from_utf8_lossy(&out.stdout).trim().parse::<u64>() {
                return rss_kb / 1024;
            }
        }
    }

    0
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct ZygoteLruEntry {
    pub(super) pid: u32,
    pub(super) last_used_ms: u64,
    pub(super) rss_mb: u64,
}

/// Machine-wide `/dev/shm` LRU RSS governor across all concurrent `ZygoteWorker` processes.
/// Bounds total resident memory across multi-worktree agent runs to `TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB`
/// (defaulting to the detected `MemoryBudgetGovernor::detect().budget_mb` clamped to `1024..=12288` MiB).
pub(super) fn max_total_zygote_rss_mb() -> u64 {
    std::env::var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&mb| mb >= 256)
        .unwrap_or_else(|| {
            crate::shm_cache::MemoryBudgetGovernor::detect()
                .budget_mb
                .clamp(2048, 12_288)
        })
}

pub(super) fn max_zygote_processes() -> usize {
    std::env::var("TURBO_LEAN_MAX_ZYGOTE_PROCESSES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n >= 1)
        .unwrap_or_else(|| {
            crate::shm_cache::MemoryBudgetGovernor::detect()
                .recommended_parallel_workers(1024)
                .clamp(8, 16)
        })
}

// A Linux fork clone dies with its master. Reserve both before signaling
// any process, even if the master was last used before its warm clone.
fn retained_zygotes(
    entries: &mut [ZygoteLruEntry],
    now_ms: u64,
    current_pid: u32,
    max_entries: usize,
    max_total_mb: u64,
    parent: impl Fn(u32) -> Option<u32>,
) -> std::collections::HashSet<u32> {
    entries.sort_by_key(|e| std::cmp::Reverse(e.last_used_ms));
    let rss: std::collections::HashMap<_, _> = entries.iter().map(|e| (e.pid, e.rss_mb)).collect();
    let mut kept = std::collections::HashSet::new();
    let mut used = 0u64;
    for e in entries.iter() {
        if kept.contains(&e.pid) {
            continue;
        }
        let master = parent(e.pid).filter(|p| rss.contains_key(p) && !kept.contains(p));
        let next = used.saturating_add(e.rss_mb).saturating_add(master.map_or(0, |p| rss[&p]));
        let fits = next <= max_total_mb && kept.len() + 1 + usize::from(master.is_some()) <= max_entries;
        if fits || e.pid == current_pid || e.pid == std::process::id()
            || now_ms.saturating_sub(e.last_used_ms) < 15_000
        {
            kept.insert(e.pid);
            kept.extend(master);
            used = next;
        }
    }
    kept
}

pub fn govern_machine_wide_zygote_rss(current_pid: u32, current_rss_mb: u64) {
    let max_total_mb = max_total_zygote_rss_mb();
    let max_entries = max_zygote_processes();
    let Some(shm_dir) = crate::shm_cache::ensure_verified_private_staging_dir(None) else {
        return;
    };
    let reg_path = shm_dir.join("zygote_lru_registry.json");
    let lock_path = shm_dir.join("zygote_lru_registry.lock");
    let now_ms = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0);

    crate::shm_cache::update_locked_shm_json(
        &reg_path,
        &lock_path,
        false,
        |entries: &mut Vec<ZygoteLruEntry>| {
            entries.retain_mut(|e| {
                if e.pid == current_pid {
                    return false;
                }
                #[cfg(unix)]
                if e.pid == 0 || unsafe { libc::kill(e.pid as i32, 0) != 0 } {
                    return false;
                }
                let rss = measure_process_rss_mb(e.pid);
                if rss == 0 {
                    return false;
                }
                e.rss_mb = rss;
                true
            });
            entries.push(ZygoteLruEntry {
                pid: current_pid,
                last_used_ms: now_ms,
                rss_mb: current_rss_mb,
            });
            let kept = retained_zygotes(entries, now_ms, current_pid, max_entries, max_total_mb, |pid| {
                #[cfg(target_os = "linux")]
                {
                    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
                    // Field 2 (comm) can contain spaces and parentheses. PPID is field 4.
                    stat.rsplit_once(") ")?.1.split_whitespace().nth(1)?.parse().ok()
                }
                #[cfg(not(target_os = "linux"))]
                { let _ = pid; None }
            });
            entries.retain(|entry| {
                if kept.contains(&entry.pid) {
                    return true;
                }
                #[cfg(target_os = "linux")]
                if let Some(process) = LifecycleProcess::open(entry.pid, None, None) {
                    process.signal(libc::SIGTERM);
                }
                false
            });
            entries.sort_by_key(|e| e.last_used_ms);
        },
    );
}

pub(crate) const STRICT_STANDARD_AXIOMS_ENV: &str = "TURBO_LEAN_STRICT_STANDARD_AXIOMS";

pub(crate) const REQUEST_POLICY_KEYS: [&str; 5] = [
    "TURBO_LEAN_ALLOWED_AXIOMS",
    "TURBO_LEAN_ALLOWED_CSIMP",
    "TURBO_LEAN_ALLOWED_UNSAFE",
    "TURBO_LEAN_ALLOWED_IMPLEMENTED_BY",
    "TURBO_LEAN_ALLOWED_FFI",
];

pub(crate) const MCP_RUNTIME_POLICY_KEYS: [&str; 6] = [
    "TURBO_LEAN_ALLOW_MACRO_CMD",
    "TURBO_LEAN_AUDIT_SPEC_CONFIG",
    "TURBO_LEAN_KERNEL_ENGINE",
    "TURBO_LEAN_TELEMETRY",
    "SANDBOXED_TELEMETRY_MODE",
    "SANDBOXED_TELEMETRY",
];

thread_local! {
    pub(super) static MCP_TIMEOUT: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    pub(super) static INBOUND_POLICY: std::cell::RefCell<Option<std::collections::BTreeMap<String, String>>> = const { std::cell::RefCell::new(None) };
    static LEAN_PHASE_STARTED: std::cell::Cell<Option<std::time::Instant>> = const { std::cell::Cell::new(None) };
}

/// Default budget of one Lean request when no request timeout is set.
pub(crate) const DEFAULT_LEAN_REQUEST_BUDGET_MS: u64 = 90_000;
/// Default total budget of an invocation's Lean-request phase when no request timeout is set.
pub(crate) const DEFAULT_LEAN_PHASE_BUDGET_MS: u64 = 15 * 60 * 1000;

/// Marks where this thread's Lean-request phase started (after `import_refresh`): without an
/// explicit request timeout the default total cap counts from here, so the one-time import replay
/// of a large dependency is not charged to it. Restores the previous mark on drop.
pub(crate) struct LeanPhaseGuard(Option<std::time::Instant>);

impl LeanPhaseGuard {
    pub(crate) fn start() -> Self {
        Self::resume(Some(std::time::Instant::now()))
    }

    /// Carry a mark (`lean_phase_mark()` of the spawning thread) into a worker thread.
    pub(crate) fn resume(mark: Option<std::time::Instant>) -> Self {
        Self(LEAN_PHASE_STARTED.with(|slot| slot.replace(mark)))
    }
}

impl Drop for LeanPhaseGuard {
    fn drop(&mut self) {
        LEAN_PHASE_STARTED.with(|slot| slot.set(self.0));
    }
}

pub(crate) fn lean_phase_mark() -> Option<std::time::Instant> {
    LEAN_PHASE_STARTED.with(|slot| slot.get())
}

fn elapsed_ms(t: std::time::Instant) -> u64 {
    t.elapsed().as_millis().min(u64::MAX as u128) as u64
}

/// What is left of the default Lean-phase cap, counted from this thread's `LeanPhaseGuard` mark,
/// else from `started`.
fn default_lean_phase_left_ms(started: Option<std::time::Instant>) -> u64 {
    lean_phase_mark()
        .or(started)
        .map_or(DEFAULT_LEAN_PHASE_BUDGET_MS, |t| {
            DEFAULT_LEAN_PHASE_BUDGET_MS.saturating_sub(elapsed_ms(t))
        })
}

pub(crate) struct McpTimeoutGuard(Option<u64>);

impl McpTimeoutGuard {
    pub(crate) fn new(timeout: Option<u64>) -> Self {
        Self(MCP_TIMEOUT.with(|slot| slot.replace(timeout.or_else(invocation_timeout_ms))))
    }
}

impl Drop for McpTimeoutGuard {
    fn drop(&mut self) {
        MCP_TIMEOUT.with(|slot| slot.set(self.0));
    }
}

pub(crate) fn set_inbound_policy(policy: std::collections::BTreeMap<String, String>) {
    INBOUND_POLICY.with(|p| *p.borrow_mut() = Some(policy));
}

pub(crate) fn clear_inbound_policy() {
    INBOUND_POLICY.with(|p| *p.borrow_mut() = None);
    MCP_TIMEOUT.with(|slot| slot.set(None));
}

pub(super) fn normalize_mcp_runtime_setting(key: &str, value: String) -> String {
    let trimmed = value.trim();
    if key == "TURBO_LEAN_AUDIT_SPEC_CONFIG"
        && !trimmed.is_empty()
        && !trimmed.starts_with('{')
        && !trimmed.contains('\n')
        && !trimmed.contains('=')
        && Path::new(trimmed).is_relative()
    {
        if let Ok(cwd) = std::env::current_dir() {
            return cwd.join(trimmed).to_string_lossy().into_owned();
        }
    }
    value
}

pub(super) fn mcp_caller_policy() -> std::collections::BTreeMap<String, String> {
    let mut policy = INBOUND_POLICY
        .with(|p| p.borrow().clone())
        .unwrap_or_else(|| {
            REQUEST_POLICY_KEYS
                .into_iter()
                .chain(MCP_RUNTIME_POLICY_KEYS)
                .filter_map(|key| {
                    if std::env::var(format!("{key}_FROM_CONFIG")).as_deref() == Ok("1") {
                        None
                    } else {
                        std::env::var(key).ok().map(|value| {
                            (key.to_string(), normalize_mcp_runtime_setting(key, value))
                        })
                    }
                })
                .collect()
        });
    for key in ["SANDBOXED_TELEMETRY_MODE", "SANDBOXED_TELEMETRY"] {
        policy.entry(key.to_string()).or_default();
    }
    policy
}

pub(crate) fn has_inbound_mcp_policy() -> bool {
    INBOUND_POLICY.with(|policy| policy.borrow().is_some())
}

/// An inbound `/mcp` caller policy is installed and every value is blank: it grants nothing
/// beyond the strict default, it only masks the ambient env for inbound-aware readers (C2-a).
pub(crate) fn inbound_mcp_policy_is_blank() -> bool {
    INBOUND_POLICY.with(|policy| {
        policy
            .borrow()
            .as_ref()
            .is_some_and(|p| p.values().all(|v| v.trim().is_empty()))
    })
}

pub(crate) fn inbound_setting(key: &str) -> Option<String> {
    INBOUND_POLICY
        .with(|p| p.borrow().as_ref().map(|p| p.get(key).cloned()))
        .unwrap_or_else(|| std::env::var(key).ok())
}

pub(crate) fn configure_mcp_child_policy(cmd: &mut Command) {
    for key in REQUEST_POLICY_KEYS
        .into_iter()
        .chain(MCP_RUNTIME_POLICY_KEYS)
    {
        cmd.env_remove(key).env_remove(format!("{key}_FROM_CONFIG"));
    }
    cmd.envs(mcp_caller_policy());
    cmd.env_remove("TURBO_LEAN_TIMEOUT_MS");
    if let Some(timeout) = invocation_timeout_ms() {
        cmd.env("TURBO_LEAN_TIMEOUT_MS", timeout.to_string());
    }
}

pub(crate) fn is_strict_standard_axioms_env(
    env: &std::collections::HashMap<String, String>,
) -> bool {
    env.get(STRICT_STANDARD_AXIOMS_ENV)
        .cloned()
        .or_else(|| {
            INBOUND_POLICY.with(|p| {
                p.borrow()
                    .as_ref()
                    .and_then(|p| p.get(STRICT_STANDARD_AXIOMS_ENV).cloned())
            })
        })
        .or_else(|| std::env::var(STRICT_STANDARD_AXIOMS_ENV).ok())
        .is_some_and(|v| v.trim() == "1")
}

pub(crate) fn request_policy(
    env: &std::collections::HashMap<String, String>,
) -> std::collections::BTreeMap<String, String> {
    let strict_standard = is_strict_standard_axioms_env(env);
    REQUEST_POLICY_KEYS
        .into_iter()
        .map(|key| {
            if strict_standard {
                // Strict standard-axioms-only mode (`turbo_auto_close` / `turbo_try_candidates`):
                // NEVER fall back to ambient, inbound, or project-configured allowlists.
                return (key.to_string(), String::new());
            }
            let value = match env.get(key) {
                Some(explicit) => explicit.clone(),
                None => INBOUND_POLICY
                    .with(|p| {
                        p.borrow()
                            .as_ref()
                            .map(|p| p.get(key).cloned().unwrap_or_default())
                    })
                    .or_else(|| std::env::var(key).ok())
                    .unwrap_or_default(),
            };
            let mut tags: Vec<_> = value
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            tags.sort_unstable();
            tags.dedup();
            (key.to_string(), tags.join(","))
        })
        .collect()
}

pub(crate) fn invocation_timeout_ms() -> Option<u64> {
    MCP_TIMEOUT.with(|slot| slot.get()).or_else(|| {
        std::env::var("TURBO_LEAN_TIMEOUT_MS")
            .ok()?
            .trim()
            .parse()
            .ok()
    })
}

/// Per-audit / `.olean`-reader budget in milliseconds (`TURBO_LEAN_AUDIT_TIMEOUT_SECS`,
/// defaulting to 120 s in untrusted mode and 300 s in trusted mode).
pub(crate) fn audit_timeout_ms(is_untrusted: bool) -> u64 {
    std::env::var("TURBO_LEAN_AUDIT_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(if is_untrusted { 120 } else { 300 })
        .saturating_mul(1000)
}

/// Effective `.olean` declaration-identity reader budget in milliseconds: the full
/// `audit_timeout_ms(is_untrusted)`, capped by what is left since `started` of an explicit request
/// timeout (`TURBO_LEAN_TIMEOUT_MS` / MCP), else by what is left of the default Lean-phase cap.
/// The audit budget itself is per reader: a cold import replay must not leave it at zero.
pub(crate) fn decl_identity_reader_budget_ms(
    is_untrusted: bool,
    started: Option<std::time::Instant>,
) -> u64 {
    let audit_ms = audit_timeout_ms(is_untrusted);
    match (invocation_timeout_ms().filter(|ms| *ms > 0), started) {
        (Some(req), Some(t0)) => audit_ms.min(remaining_timeout_ms(Some(req), t0)),
        (Some(req), None) => audit_ms.min(req),
        (None, started) => audit_ms.min(default_lean_phase_left_ms(started)),
    }
}

/// Share an explicit request budget (`timeout_ms`, else `TURBO_LEAN_TIMEOUT_MS` / MCP), counted from
/// `started`, across worker attempts and a stock-Lean fallback. Without one, each request gets the
/// 90 s default, capped by the 15 min default total of the Lean-request phase (`LeanPhaseGuard`).
pub(crate) fn remaining_timeout_ms(timeout_ms: Option<u64>, started: std::time::Instant) -> u64 {
    match timeout_ms.or_else(invocation_timeout_ms).filter(|ms| *ms > 0) {
        Some(ms) => ms.saturating_sub(elapsed_ms(started)),
        None => DEFAULT_LEAN_REQUEST_BUDGET_MS.min(default_lean_phase_left_ms(Some(started))),
    }
}

/// `eval --timeout-ms` semantics: `0` means "no artificial timeout" (`None`), never a zero budget.
pub(crate) fn eval_request_timeout_ms(timeout_ms: u64) -> Option<u64> {
    (timeout_ms > 0).then_some(timeout_ms)
}

/// Knobs that govern per-module compile and audit/replay timeouts, named in timeout errors.
pub(crate) const MODULE_TIMEOUT_KNOB_HINT: &str = "raise the per-module budget with `[build] module_timeout_secs` in turbo-lean.toml or `TURBO_LEAN_MODULE_TIMEOUT_SECS` (audit / kernel-replay readers: `TURBO_LEAN_AUDIT_TIMEOUT_SECS`; Lean requests: `[zygote] timeout_secs` in turbo-lean.toml or `TURBO_LEAN_TIMEOUT_MS`, set per run by `check --timeout` / `eval --timeout-ms`)";

/// Attach `MODULE_TIMEOUT_KNOB_HINT` to any error whose chain reports a timeout (idempotent).
pub(crate) fn with_timeout_knob_hint(err: anyhow::Error) -> anyhow::Error {
    let rendered = format!("{err:#}");
    if rendered.contains("timed out") && !rendered.contains("TURBO_LEAN_MODULE_TIMEOUT_SECS") {
        err.context(format!("timeout: {MODULE_TIMEOUT_KNOB_HINT}"))
    } else {
        err
    }
}

/// Default estimated resident memory of one `--kernel-replay-closure` worker (MiB), overridable
/// with `TURBO_LEAN_REPLAY_WORKER_RSS_MB`.
pub(crate) const DEFAULT_REPLAY_WORKER_RSS_MB: u64 = 4096;

/// Effective kernel-replay worker budget derived from `--jobs` / `TURBO_LEAN_JOBS` and
/// `--max-memory-mb` / `TURBO_LEAN_MAX_MEMORY_MB` (`MemoryBudgetGovernor`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ReplayWorkerBudget {
    /// Number of concurrent replay worker processes.
    pub parallelism: usize,
    /// Per-worker memory share in MiB (`budget_mb / parallelism`) when a memory budget is set.
    pub per_worker_memory_mb: Option<u64>,
    /// Replay closure batch cap: `Some(1)` (one module per process) when the per-worker share
    /// cannot hold two estimated closures.
    pub batch_cap: Option<usize>,
}

/// Pure replay budget resolution: `jobs` (explicit `--jobs`, else `cpus`) is clamped by how many
/// `est_worker_rss_mb` workers fit in `max_memory_mb`; untrusted replay stays single-worker.
pub(crate) fn replay_worker_budget_from(
    jobs: Option<usize>,
    max_memory_mb: Option<u64>,
    cpus: usize,
    est_worker_rss_mb: u64,
    is_untrusted: bool,
) -> ReplayWorkerBudget {
    let est = est_worker_rss_mb.max(256);
    let requested = if is_untrusted {
        1
    } else {
        jobs.filter(|&n| n > 0).unwrap_or(cpus).max(1)
    };
    let Some(budget_mb) = max_memory_mb.filter(|&mb| mb > 0) else {
        return ReplayWorkerBudget {
            parallelism: requested,
            per_worker_memory_mb: None,
            batch_cap: None,
        };
    };
    let fit = usize::try_from(budget_mb / est)
        .unwrap_or(usize::MAX)
        .max(1);
    let parallelism = requested.min(fit).max(1);
    let per_worker_mb = (budget_mb / parallelism as u64).max(1);
    // Only force single-module replay batches when even one worker's share falls
    // below the baseline per-worker RSS estimate. Comparing against `2 * est` was
    // always true whenever `requested >= budget_mb / est` (since `x / floor(x) < 2`),
    // silently disabling `--kernel-replay-closure` batching for every `--max-memory-mb`
    // build and spawning one subprocess per module. Multi-module closure batches still
    // fall back per-module if a single oversized closure hits the memory cap.
    ReplayWorkerBudget {
        parallelism,
        per_worker_memory_mb: Some(per_worker_mb),
        batch_cap: (per_worker_mb < est).then_some(1),
    }
}

/// Headroom multiplier for the hard per-worker `RLIMIT_DATA` over the budget share:
/// `RLIMIT_DATA` limits writable private VIRTUAL memory, which runs ahead of the RSS the share
/// was sized from (malloc arenas, pthread stacks, allocator slack).
pub(crate) const RLIMIT_DATA_HEADROOM_MULT: u64 = 2;

/// Floor (MiB) applied to the budget share before the `RLIMIT_DATA` headroom: a tight share
/// (the governor documents 256 and 512 MiB values) still gets a workable `2 x 2048` MiB cap
/// while scheduling width, batch sizing and the RSS watchdog enforce the real share. The cap is
/// monotone in the budget, so raising `--max-memory-mb` can never newly fail a worker.
pub(crate) const RLIMIT_DATA_SHARE_FLOOR_MB: u64 = 2048;

/// Hard per-worker `RLIMIT_DATA` (MiB) derived from a per-worker RSS share. `RLIMIT_DATA`
/// meters writable private virtual mappings — the heap, malloc arenas and pthread stacks (a
/// 256 MiB `LEAN_STACK_SIZE_KB` worker stack counts against it) — not resident memory, so a cap
/// equal to the RSS-sized share would fail workers whose resident use fits the budget; the
/// share is floored at `RLIMIT_DATA_SHARE_FLOOR_MB` and widened by `RLIMIT_DATA_HEADROOM_MULT`.
pub(crate) fn rlimit_mb_for_worker_share(share_mb: u64) -> u64 {
    share_mb
        .max(RLIMIT_DATA_SHARE_FLOOR_MB)
        .saturating_mul(RLIMIT_DATA_HEADROOM_MULT)
}

impl ReplayWorkerBudget {
    /// The hard `RLIMIT_DATA` (MiB) of one replay/audit child: the headroomed operator share, and
    /// none without an operator budget. A cgroup-derived cap would meter virtual private writable
    /// mappings against an RSS-sized budget: a lone single-module replay with 13.5 GiB RSS died of
    /// `bad_alloc` under a 17,327 MiB cgroup-derived cap (EXP-C04 Stage 1). Without an operator
    /// budget the cgroup's own `memory.max` / `memory.high` bound RSS, and memory admission (D3)
    /// bounds how many children run beside it.
    pub(crate) fn child_rlimit_mb(&self) -> Option<u64> {
        self.per_worker_memory_mb.map(rlimit_mb_for_worker_share)
    }

    /// Apply the per-worker cap as a real `RLIMIT_DATA` on the spawned worker: rlimits survive
    /// `exec`, so the cap reaches the worker whatever it execs into, and it binds in the child
    /// itself where the parent-side RSS watchdog only samples between polls. `RLIMIT_AS` is
    /// deliberately NOT capped by default: a replay worker's address space also includes the
    /// mmapped (read-only, file-backed) `.olean` closure, so an AS cap sized from an RSS budget
    /// fails replays whose mappings exceed it even though resident memory fits.
    /// `TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER=<n>` opts into `RLIMIT_AS = n x` the
    /// headroom-applied `rlimit_mb` passed here. Fail-open inside the child: a worker that
    /// cannot lower its limits still runs, and the RSS watchdog remains the backstop.
    pub(crate) fn apply_worker_rlimit(cmd: &mut Command, rlimit_mb: u64) {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            let data_bytes = rlimit_mb.saturating_mul(1024 * 1024);
            // Read the opt-in in the parent: `pre_exec` runs post-fork, where only
            // async-signal-safe calls are sound.
            let as_bytes = std::env::var("TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER")
                .ok()
                .and_then(|s| s.trim().parse::<u64>().ok())
                .filter(|&n| n > 0)
                .map(|n| data_bytes.saturating_mul(n));
            unsafe {
                cmd.pre_exec(move || {
                    let data_lim = libc::rlimit {
                        rlim_cur: data_bytes as libc::rlim_t,
                        rlim_max: data_bytes as libc::rlim_t,
                    };
                    let _ = libc::setrlimit(libc::RLIMIT_DATA, &data_lim);
                    if let Some(bytes) = as_bytes {
                        let as_lim = libc::rlimit {
                            rlim_cur: bytes as libc::rlim_t,
                            rlim_max: bytes as libc::rlim_t,
                        };
                        let _ = libc::setrlimit(libc::RLIMIT_AS, &as_lim);
                    }
                    Ok(())
                });
            }
        }
        #[cfg(not(unix))]
        {
            let _ = (cmd, rlimit_mb);
        }
    }

    /// A named explanation when a replay worker's failure may trace to the per-worker
    /// memory cap. The ALLOCATION SIGNATURE on stderr decides first: an
    /// `RLIMIT_DATA` breach surfaces as a failed allocation (ENOMEM /
    /// `std::bad_alloc` / "out of memory"), and a C++ `bad_alloc` that nobody catches
    /// reaches `std::terminate` and ABORTS, so the definite attribution must not be
    /// masked by the SIGABRT that delivery takes. A signal exit WITHOUT the signature
    /// gets the "may have been" note: SIGKILL in particular proves nothing by itself
    /// (a cgroup OOM kill is memory, an operator kill is not), so it stays
    /// non-definite and keeps the bisection that isolates the module. Empty when no
    /// cap was applied or nothing points at memory.
    ///
    /// Both notes state the one real condition: the cap is
    /// `RLIMIT_DATA_HEADROOM_MULT x max(budget / workers, RLIMIT_DATA_SHARE_FLOOR_MB)`,
    /// so raising `--max-memory-mb` and lowering the worker count move the SAME
    /// quotient, and neither moves the cap until that quotient exceeds the floor.
    pub(crate) fn memory_kill_note(
        status: &std::process::ExitStatus,
        stderr: &str,
        rlimit_mb: Option<u64>,
    ) -> String {
        let Some(mb) = rlimit_mb else {
            return String::new();
        };
        let lever = format!(
            "the cap is {RLIMIT_DATA_HEADROOM_MULT}x the per-worker share, floored at \
             {RLIMIT_DATA_SHARE_FLOOR_MB} MiB, so it rises only once --max-memory-mb / \
             TURBO_LEAN_MAX_MEMORY_MB divided by the worker count (--jobs / \
             TURBO_LEAN_JOBS, or TURBO_LEAN_REPLAY_JOBS where set) exceeds \
             {RLIMIT_DATA_SHARE_FLOOR_MB} MiB; raise the budget or lower the worker \
             count until it does"
        );
        let lower = stderr.to_ascii_lowercase();
        let alloc_signature = [
            "out of memory",
            "bad_alloc",
            "enomem",
            "cannot allocate memory",
            "memory allocation failed",
        ]
        .iter()
        .any(|needle| lower.contains(needle));
        #[cfg(unix)]
        let signal = {
            use std::os::unix::process::ExitStatusExt;
            status.signal()
        };
        #[cfg(not(unix))]
        let signal: Option<i32> = None;
        if alloc_signature && !status.success() {
            let died = signal
                .map(|sig| format!(" (the worker died with signal {sig} delivering it)"))
                .unwrap_or_default();
            return format!(
                "\nworker failed to allocate under the per-worker memory cap of {mb} MiB \
                 (RLIMIT_DATA from --max-memory-mb / TURBO_LEAN_MAX_MEMORY_MB){died}; \
                 {lever}"
            );
        }
        if let Some(sig) = signal {
            return format!(
                "\nworker died with signal {sig}; it may have been out of memory under \
                 the per-worker cap of {mb} MiB (RLIMIT_DATA from --max-memory-mb / \
                 TURBO_LEAN_MAX_MEMORY_MB), or it may have died for an unrelated \
                 reason; {lever}, then retry"
            );
        }
        String::new()
    }

    /// True when `err`'s chain carries the memory-cap attribution `memory_kill_note`
    /// writes (either note): the scheduler uses it to recognize a capped or timed-out
    /// union replay and carry its knob-naming diagnostic onto the errors of the
    /// smaller-unit retries that follow, instead of losing the attribution when the
    /// work is redone through the (now equally capped) audit fallback.
    pub(crate) fn error_names_memory_cap(err: &anyhow::Error) -> bool {
        let msg = format!("{err:#}");
        msg.contains("per-worker cap of") || msg.contains("per-worker memory cap of")
    }

    /// True only for the DEFINITE memory-cap attribution — the allocation-failure note
    /// (`"per-worker memory cap of"`), never the "may have been" signal note. A proven
    /// cap hit routes a multi-module batch to the half-size-then-per-module recovery
    /// (a worker loads the union of its modules' closures, so smaller slices can pass
    /// where the whole batch could not) and, at the outermost call, decorates a
    /// still-failing error that itself names the cap with the whole-batch
    /// attribution; a SIGSEGV or SIGKILL with no allocation signature takes
    /// the plain bisection path with no decoration. An abort DELIVERING an allocation
    /// failure (SIGABRT with `bad_alloc` on stderr) is definite: `memory_kill_note`
    /// checks the stderr signature before the signal. The signature is a substring
    /// match on the child's stderr, so output that merely quotes an allocation phrase
    /// (a declaration name like `enomem_on_full` in a kernel rejection) can classify as
    /// definite; the cost is only the extra recovery routing — halves and singles still
    /// decide every module's real verdict — never a wrong verdict.
    pub(crate) fn error_names_definite_memory_cap(err: &anyhow::Error) -> bool {
        format!("{err:#}").contains("per-worker memory cap of")
    }
}

/// Append the [`ReplayWorkerBudget::memory_kill_note`] for a failed worker to `err`.
/// The note goes INTO the message (one flattened text, the style the replay `bail!`
/// sites use), never as an outer context layer, so a consumer that prints the error
/// with `{}` still sees the exit code, module list and stderr beside the attribution.
pub(crate) fn append_memory_kill_note(
    err: anyhow::Error,
    status: &std::process::ExitStatus,
    stderr: &str,
    rlimit_mb: Option<u64>,
) -> anyhow::Error {
    let note = ReplayWorkerBudget::memory_kill_note(status, stderr, rlimit_mb);
    if note.is_empty() {
        err
    } else {
        anyhow::anyhow!("{err:#}{note}")
    }
}

/// Context for a kernel-reader execution error: a typed
/// [`crate::module_builder::CommandTimedOut`] names the budget that bound the run (in
/// milliseconds, so a sub-second request-budget remnant never reads "0s") and the knob
/// in `knob_hint`; any other execution error keeps `plain` as its context.
pub(crate) fn reader_timeout_context(
    err: anyhow::Error,
    what: &str,
    timeout: std::time::Duration,
    knob_hint: &str,
    plain: &'static str,
) -> anyhow::Error {
    if err
        .downcast_ref::<crate::module_builder::CommandTimedOut>()
        .is_some()
    {
        err.context(format!(
            "{what} exceeded its {} ms budget ({knob_hint})",
            timeout.as_millis()
        ))
    } else {
        err.context(plain)
    }
}

fn positive_env<T: std::str::FromStr + PartialOrd + Default>(key: &str) -> Option<T> {
    std::env::var(key)
        .ok()
        .and_then(|s| s.trim().parse::<T>().ok())
        .filter(|v| *v > T::default())
}

/// Worker count for memory-heavy kernel-replay / audit children: the memory-bounded
/// `TURBO_LEAN_REPLAY_JOBS` (exported by [`export_replay_worker_budget`]) else `TURBO_LEAN_JOBS`.
/// The compile scheduler keeps reading `TURBO_LEAN_JOBS` alone, so a replay clamp never
/// throttles `build` / `seed-oleans` compile parallelism.
pub(crate) fn replay_jobs_env() -> Option<usize> {
    positive_env("TURBO_LEAN_REPLAY_JOBS").or_else(|| positive_env("TURBO_LEAN_JOBS"))
}

/// Live replay budget from `jobs` (else `TURBO_LEAN_JOBS`), `TURBO_LEAN_MAX_MEMORY_MB` (else the
/// cgroup-capped detected budget, D1) and `TURBO_LEAN_REPLAY_WORKER_RSS_MB`.
pub(crate) fn replay_worker_budget_with_jobs(
    jobs: Option<usize>,
    is_untrusted: bool,
) -> ReplayWorkerBudget {
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let explicit_mb = positive_env("TURBO_LEAN_MAX_MEMORY_MB");
    replay_worker_budget_resolved(
        jobs.filter(|&n| n > 0)
            .or_else(|| positive_env("TURBO_LEAN_JOBS")),
        explicit_mb,
        explicit_mb.is_none().then(crate::shm_cache::cgroup_capped_budget_mb).flatten(),
        cpus,
        positive_env("TURBO_LEAN_REPLAY_WORKER_RSS_MB").unwrap_or(DEFAULT_REPLAY_WORKER_RSS_MB),
        is_untrusted,
    )
}

/// [`replay_worker_budget_from`] for an operator budget `explicit_mb`, else the detected
/// `cgroup_mb`. D1: a cgroup-detected budget narrows the worker count (and batch size) so N
/// workers fit under `memory.high` / `memory.max`, but it is not an operator-chosen per-worker
/// cap: no per-worker share, hence no `RLIMIT_DATA`, is derived from it (same rule as the
/// unbudgeted zygote spawn path).
pub(crate) fn replay_worker_budget_resolved(
    jobs: Option<usize>,
    explicit_mb: Option<u64>,
    cgroup_mb: Option<u64>,
    cpus: usize,
    est_worker_rss_mb: u64,
    is_untrusted: bool,
) -> ReplayWorkerBudget {
    let mut budget =
        replay_worker_budget_from(jobs, explicit_mb.or(cgroup_mb), cpus, est_worker_rss_mb, is_untrusted);
    if explicit_mb.is_none() {
        budget.per_worker_memory_mb = None;
    }
    budget
}

/// Export the effective `--jobs` / `--max-memory-mb` budget for kernel replay. `check --jobs`
/// (`export_jobs`) becomes `TURBO_LEAN_JOBS` for the whole command (#435). Under a memory budget
/// the clamped replay worker count goes to `TURBO_LEAN_REPLAY_JOBS` only (read via
/// [`replay_jobs_env`]), and the batch cap / per-worker RSS share to
/// `TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE` / `TURBO_LEAN_WORKER_RSS_LIMIT_MB`; explicit user values
/// of those three are never overridden. `budget_jobs` (e.g. `seed-oleans --jobs`, which scopes
/// `TURBO_LEAN_JOBS` itself) only feeds the replay budget.
pub(crate) fn export_replay_worker_budget(export_jobs: Option<usize>, budget_jobs: Option<usize>) {
    if let Some(jobs) = export_jobs.filter(|&n| n > 0) {
        std::env::set_var("TURBO_LEAN_JOBS", jobs.to_string());
    }
    if positive_env::<u64>("TURBO_LEAN_MAX_MEMORY_MB").is_none() {
        return;
    }
    let budget = replay_worker_budget_with_jobs(export_jobs.or(budget_jobs), false);
    if std::env::var_os("TURBO_LEAN_REPLAY_JOBS").is_none() {
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", budget.parallelism.to_string());
    }
    if let Some(cap) = budget.batch_cap {
        if std::env::var_os("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE").is_none() {
            std::env::set_var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE", cap.to_string());
        }
    }
    if let Some(mb) = budget.per_worker_memory_mb {
        if std::env::var_os("TURBO_LEAN_WORKER_RSS_LIMIT_MB").is_none() {
            std::env::set_var("TURBO_LEAN_WORKER_RSS_LIMIT_MB", mb.to_string());
        }
    }
}

/// Default resident estimate (MiB) of one warm `ZygoteWorker` running a parallel declaration-replay
/// shard; `TURBO_LEAN_REPLAY_WORKER_RSS_MB` overrides it as for kernel replay.
pub(crate) const DEFAULT_ZYGOTE_SHARD_WORKER_RSS_MB: u64 = 1024;

/// Hard ceiling on concurrent CoW-forked candidate children in `race_candidates`
/// (matches `TurboLean.ZygoteFork.raceForkConcurrency`).
pub const MAX_RACE_FORK_CONCURRENCY: usize = 4;

/// Pure RAM-budgeted fork concurrency for CoW `race_candidates`:
/// `min(requested.clamp(1, MAX_RACE_FORK_CONCURRENCY), effective_replay_jobs(...))`.
/// Returns `None` when not even a single worker fits the RAM budget (fail-closed).
pub(crate) fn race_fork_concurrency_from(
    requested: Option<usize>,
    candidate_count: usize,
    cpus: usize,
    max_total_rss_mb: u64,
    per_worker_rss_mb: u64,
    available_mb: u64,
) -> Option<usize> {
    let cap = candidate_count.clamp(1, MAX_RACE_FORK_CONCURRENCY);
    let want = requested
        .filter(|&n| n > 0)
        .unwrap_or_else(|| cpus.max(1))
        .min(cap)
        .max(1);
    effective_replay_jobs(want, max_total_rss_mb, per_worker_rss_mb, available_mb)
        .map(|n| n.min(MAX_RACE_FORK_CONCURRENCY))
}

/// Resolve the PR #513 unified RAM-budgeted CoW fork concurrency (`1..=4`) for a `race_candidates`
/// / `turbo_auto_close` request, honoring `TURBO_LEAN_RACE_FORK_JOBS`, `TURBO_LEAN_REPLAY_JOBS`,
/// `TURBO_LEAN_JOBS`, `TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB`, and `TURBO_LEAN_REPLAY_WORKER_RSS_MB`.
/// Fails closed if not even one worker fits the configured RAM budget.
pub fn race_fork_concurrency_budget_for_env(
    candidate_count: usize,
    env_vars: Option<&std::collections::HashMap<String, String>>,
) -> Result<usize> {
    let env_req = env_vars
        .and_then(|m| m.get("TURBO_LEAN_RACE_FORK_JOBS"))
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
        .or_else(|| positive_env::<usize>("TURBO_LEAN_RACE_FORK_JOBS"))
        .or_else(replay_jobs_env);
    let cpus = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);
    let per = positive_env("TURBO_LEAN_REPLAY_WORKER_RSS_MB")
        .unwrap_or(DEFAULT_ZYGOTE_SHARD_WORKER_RSS_MB);
    let total = max_total_zygote_rss_mb();
    // Account for 1 resident warm parent Zygote worker (consistent with `parallel_replay_plan`).
    let available = crate::shm_cache::MemoryBudgetGovernor::detect()
        .budget_mb
        .saturating_add(per);
    race_fork_concurrency_from(env_req, candidate_count, cpus, total, per, available).ok_or_else(
        || {
            anyhow::anyhow!(
                "race_candidates RAM budget exhausted: one {per} MiB worker (`TURBO_LEAN_REPLAY_WORKER_RSS_MB`) does not fit `TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB` = {total} MiB / {available} MiB available: fail-closed"
            )
        },
    )
}

/// Convenience wrapper for [`race_fork_concurrency_budget_for_env`] using ambient process env.
pub fn race_fork_concurrency_budget(candidate_count: usize) -> Result<usize> {
    race_fork_concurrency_budget_for_env(candidate_count, None)
}

/// H2.3 unified replay width `min(requested, ⌊max_total_rss / per_worker⌋, ⌊available / per_worker⌋)`;
/// `None` when not one worker fits, so the caller fails closed instead of risking an OOM.
pub(crate) fn effective_replay_jobs(
    requested: usize,
    max_total_rss_mb: u64,
    per_worker_rss_mb: u64,
    available_mb: u64,
) -> Option<usize> {
    let fit = |mb: u64| usize::try_from(mb / per_worker_rss_mb.max(1)).unwrap_or(usize::MAX);
    Some(requested.min(fit(max_total_rss_mb)).min(fit(available_mb))).filter(|&n| n > 0)
}

/// Live plan for replaying `blocks` declaration shards in parallel, `resident` of them on already
/// warm pooled workers (whose RSS is resident, so they need no fresh RAM): `(jobs, slots)`, where
/// `slots = ⌊TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB / per_worker⌋` bounds live workers process-wide.
pub(crate) fn parallel_replay_plan(blocks: usize, resident: usize) -> Result<(usize, usize)> {
    let per = positive_env("TURBO_LEAN_REPLAY_WORKER_RSS_MB")
        .unwrap_or(DEFAULT_ZYGOTE_SHARD_WORKER_RSS_MB);
    let total = max_total_zygote_rss_mb();
    let available = crate::shm_cache::MemoryBudgetGovernor::detect()
        .budget_mb
        .saturating_add(per.saturating_mul(resident as u64));
    let requested = replay_jobs_env().unwrap_or(blocks).min(blocks);
    let jobs = effective_replay_jobs(requested, total, per, available).ok_or_else(|| {
        anyhow::anyhow!("parallel replay budget exhausted: one {per} MiB worker (`TURBO_LEAN_REPLAY_WORKER_RSS_MB`) does not fit `TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB` = {total} MiB / {available} MiB available: fail-closed")
    })?;
    Ok((
        jobs,
        effective_replay_jobs(usize::MAX, total, per, u64::MAX).unwrap_or(1),
    ))
}

/// Process-wide count of live parallel-replay workers.
#[derive(Default)]
pub(crate) struct ReplayPermits {
    in_use: std::sync::Mutex<usize>,
    freed: std::sync::Condvar,
}

/// One live replay worker slot, released on drop (error, timeout and panic paths included).
pub(crate) struct ReplayPermit<'a>(&'a ReplayPermits);

impl ReplayPermits {
    pub(crate) const fn new() -> Self {
        Self {
            in_use: std::sync::Mutex::new(0),
            freed: std::sync::Condvar::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn in_use(&self) -> usize {
        *self.in_use.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Up to `want` permits while fewer than `cap` are live. Only the first is waited for (until
    /// `deadline`, then fail-closed); the rest are taken only if free, so a holder never waits for
    /// more and concurrent requests cannot deadlock on partial grants.
    pub(crate) fn acquire(
        &self,
        want: usize,
        cap: usize,
        deadline: std::time::Instant,
    ) -> Result<Vec<ReplayPermit<'_>>> {
        let mut n = self.in_use.lock().unwrap_or_else(|e| e.into_inner());
        while want > 0 && *n >= cap.max(1) {
            let left = deadline.saturating_duration_since(std::time::Instant::now());
            anyhow::ensure!(!left.is_zero(), "parallel replay budget exhausted: {cap} replay workers stay live until the request deadline: fail-closed");
            n = self
                .freed
                .wait_timeout(n, left)
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        let k = want.min(cap.max(1).saturating_sub(*n));
        *n += k;
        Ok((0..k).map(|_| ReplayPermit(self)).collect())
    }
}

impl Drop for ReplayPermit<'_> {
    fn drop(&mut self) {
        *self.0.in_use.lock().unwrap_or_else(|e| e.into_inner()) -= 1;
        self.0.freed.notify_all();
    }
}

// H2.3 (review F9): the wave runner `run_bounded` is gone — the cross-file replay
// fan-out runs on the work-stealing `run_request_queue_over_workers` in worker.rs, and
// the permit tests below drive the permits through that queue, the shape production
// uses.

pub(crate) fn run_lean_command(
    cmd: &mut Command,
    timeout_ms: Option<u64>,
) -> Result<std::process::Output> {
    anyhow::ensure!(
        timeout_ms != Some(0),
        "Lean request timed out before fallback (request budget exhausted: by default 90 s per Lean request and 15 min in total for the checking phase; raise it with `[zygote] timeout_secs` in turbo-lean.toml, `TURBO_LEAN_TIMEOUT_MS` or `check --timeout`, a total budget from the start of the check; 0 means the default, not unlimited)"
    );
    crate::module_builder::run_command_with_timeout(
        cmd,
        std::time::Duration::from_millis(
            timeout_ms
                .or_else(invocation_timeout_ms)
                .filter(|ms| *ms > 0)
                .unwrap_or(DEFAULT_LEAN_REQUEST_BUDGET_MS),
        ),
        false,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_zygotes_charge_each_master_once_and_release_idle_pairs() {
        let entry = |pid, last_used_ms| ZygoteLruEntry { pid, last_used_ms, rss_mb: 100 };
        let parent = |pid| matches!(pid, 2 | 3).then_some(1);
        for (slots, mb) in [(3, 900), (9, 300)] {
            for master_time in [0, 40_000] {
                let mut entries = [entry(1, master_time), entry(2, 39_999), entry(3, 39_998), entry(4, 1)];
                let kept = retained_zygotes(&mut entries, 40_000, 2, slots, mb, parent);
                assert_eq!(kept, [1, 2, 3].into());
                // Both clones are now eligible. Count a second clone only if
                // there is room for it as well as the shared master.
                entries.iter_mut().find(|e| e.pid == 4).unwrap().last_used_ms = 55_000;
                assert_eq!(retained_zygotes(&mut entries, 55_000, 4, slots, mb, parent), [1, 2, 4].into());
                for (slots, mb) in [(1, 900), (9, 100)] {
                    assert_eq!(retained_zygotes(&mut entries, 55_000, 4, slots, mb, parent), [4].into());
                }
            }
        }
    }

    #[test]
    fn test_eval_timeout_ms_zero_means_no_timeout() {
        assert_eq!(eval_request_timeout_ms(0), None);
        assert_eq!(eval_request_timeout_ms(1), Some(1));
        assert_eq!(eval_request_timeout_ms(3_600_000), Some(3_600_000));
    }

    #[test]
    fn test_eval_timeout_ms_zero_does_not_fail_fallback_immediately() {
        // `--timeout-ms 0` must reach `run_lean_command` as `None` (default budget), not a zero
        // budget that bails with "timed out before fallback" without spawning `lean`.
        let mut cmd = Command::new("/bin/sh");
        cmd.args(["-c", "true"]);
        let out = run_lean_command(&mut cmd, eval_request_timeout_ms(0))
            .expect("zero `--timeout-ms` must not be a zero budget");
        assert!(out.status.success());
    }

    #[test]
    fn test_replay_worker_budget_honors_jobs_and_memory() {
        // No budget: CPUs.
        let b = replay_worker_budget_from(None, None, 8, 4096, false);
        assert_eq!(b.parallelism, 8);
        assert_eq!(b.per_worker_memory_mb, None);
        assert_eq!(b.batch_cap, None);
        // `--jobs 1` reaches replay (#435).
        assert_eq!(
            replay_worker_budget_from(Some(1), None, 8, 4096, false).parallelism,
            1
        );
        assert_eq!(
            replay_worker_budget_from(Some(3), None, 8, 4096, false).parallelism,
            3
        );
        // `--max-memory-mb 10000` with 4 GiB workers on 8 cores: 2 workers, 5000 MiB each
        // (>= 4096 MiB baseline -> keeps closure batching).
        let b = replay_worker_budget_from(None, Some(10_000), 8, 4096, false);
        assert_eq!(b.parallelism, 2);
        assert_eq!(b.per_worker_memory_mb, Some(5_000));
        assert_eq!(b.batch_cap, None, "5000 MiB >= 4096 MiB worker share keeps closure batching");
        // `--max-memory-mb 6144` (lean-native) and `16384` (verity on 8 cores) both fit
        // their per-worker share and must not collapse closure replay to singletons.
        let b = replay_worker_budget_from(Some(2), Some(6_144), 4, 4096, false);
        assert_eq!(b.parallelism, 1);
        assert_eq!(b.per_worker_memory_mb, Some(6_144));
        assert_eq!(b.batch_cap, None);
        let b = replay_worker_budget_from(Some(8), Some(16_384), 8, 4096, false);
        assert_eq!(b.parallelism, 4);
        assert_eq!(b.per_worker_memory_mb, Some(4_096));
        assert_eq!(b.batch_cap, None);
        // `--jobs 1 --max-memory-mb 4000`: one worker below 4096 MiB baseline -> single-module batches.
        let b = replay_worker_budget_from(Some(1), Some(4_000), 8, 4096, false);
        assert_eq!(b.parallelism, 1);
        assert_eq!(b.per_worker_memory_mb, Some(4_000));
        assert_eq!(b.batch_cap, Some(1));
        // Generous budget: jobs bound, no batch shrink.
        let b = replay_worker_budget_from(Some(2), Some(64_000), 8, 4096, false);
        assert_eq!(b.parallelism, 2);
        assert_eq!(b.per_worker_memory_mb, Some(32_000));
        assert_eq!(b.batch_cap, None);
        // Untrusted replay is always single-worker.
        assert_eq!(
            replay_worker_budget_from(Some(8), Some(64_000), 8, 4096, true).parallelism,
            1
        );
        // Degenerate inputs never yield zero workers.
        assert_eq!(
            replay_worker_budget_from(Some(0), Some(1), 0, 4096, false).parallelism,
            1
        );
    }

    #[test]
    fn test_per_worker_rlimit_is_floored_headroomed_and_monotone() {
        let rlimit_of = |b: &ReplayWorkerBudget| b.per_worker_memory_mb.map(rlimit_mb_for_worker_share);
        // No budget: no cap.
        assert_eq!(
            rlimit_of(&replay_worker_budget_from(None, None, 8, 4096, false)),
            None
        );
        // 4 GiB budget, 2 GiB workers: two workers, a 2048 MiB share, x2 headroom.
        let b = replay_worker_budget_from(None, Some(4096), 8, 2048, false);
        assert_eq!(b.parallelism, 2);
        assert_eq!(b.per_worker_memory_mb, Some(2048));
        assert_eq!(rlimit_of(&b), Some(4096));
        // A sub-floor share still gets the generous floor cap: a REAL limit where a tight
        // budget would otherwise derive an unusable one, while width and batch sizing enforce
        // the real share.
        let tight = replay_worker_budget_from(None, Some(1024), 8, 256, false);
        assert_eq!(tight.per_worker_memory_mb, Some(256));
        assert_eq!(rlimit_of(&tight), Some(4096));
        // Monotone in the budget: a bigger share never shrinks the cap.
        let roomy = replay_worker_budget_from(Some(4), Some(12_288), 8, 2048, false);
        assert_eq!(roomy.per_worker_memory_mb, Some(3072));
        assert_eq!(rlimit_of(&roomy), Some(6144));
        // The headroom multiply saturates instead of overflowing.
        assert_eq!(rlimit_mb_for_worker_share(u64::MAX), u64::MAX);
    }

    #[test]
    #[cfg(unix)]
    fn test_worker_rlimit_reaches_the_spawned_process() {
        // The per-worker memory cap is a real `RLIMIT_DATA` on the spawned worker, not an
        // advisory ceiling (`ulimit -d` reports it in KiB). The address space stays uncapped
        // by default: the worker's mmapped (file-backed) `.olean` closure lives in AS but not
        // under `RLIMIT_DATA`, which meters writable private mappings (heap, malloc arenas,
        // pthread stacks).
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "ulimit -d; ulimit -v"]);
        ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, 512);
        let out = cmd.output().expect("spawn sh under the worker rlimit");
        assert!(out.status.success(), "{out:?}");
        let text = String::from_utf8_lossy(&out.stdout).to_string();
        let mut lines = text.lines().map(str::trim);
        assert_eq!(
            lines.next(),
            Some((512u64 * 1024).to_string().as_str()),
            "RLIMIT_DATA must be the 512 MiB per-worker cap: {text}"
        );
        let as_line = lines.next().unwrap_or_default();
        assert!(
            as_line == "unlimited"
                || as_line
                    .parse::<u64>()
                    .map(|kb| kb > 512 * 1024)
                    .unwrap_or(false),
            "RLIMIT_AS must not be capped to the budget share by default: {as_line}"
        );

        // Opt-in: an explicit multiplier caps RLIMIT_AS at a generous multiple of the cap.
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER");
        std::env::set_var("TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER", "4");
        let mut cmd2 = Command::new("sh");
        cmd2.args(["-c", "ulimit -v"]);
        ReplayWorkerBudget::apply_worker_rlimit(&mut cmd2, 512);
        let out2 = cmd2.output();
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER", v),
            None => std::env::remove_var("TURBO_LEAN_WORKER_RLIMIT_AS_MULTIPLIER"),
        }
        let out2 = out2.expect("spawn sh under the AS opt-in");
        assert!(out2.status.success(), "{out2:?}");
        assert_eq!(
            String::from_utf8_lossy(&out2.stdout).trim(),
            (4u64 * 512 * 1024).to_string(),
            "opt-in RLIMIT_AS = multiplier x the per-worker cap"
        );

        // Attribution: an rlimit breach is a failed allocation, never a SIGKILL, so a
        // signal death is only a "may have been"; the allocation signature is definite.
        use std::os::unix::process::ExitStatusExt;
        let killed = std::process::ExitStatus::from_raw(libc::SIGKILL);
        let note = ReplayWorkerBudget::memory_kill_note(&killed, "", Some(512));
        assert!(note.contains("may have been out of memory"), "{note}");
        assert!(note.contains("512 MiB"), "{note}");
        assert!(note.contains("--max-memory-mb"), "{note}");
        let plain_fail = std::process::ExitStatus::from_raw(1 << 8);
        let oom_note = ReplayWorkerBudget::memory_kill_note(
            &plain_fail,
            "terminate called after throwing an instance of 'std::bad_alloc'",
            Some(512),
        );
        assert!(
            oom_note.contains("failed to allocate under the per-worker memory cap of 512 MiB"),
            "{oom_note}"
        );
        assert!(
            ReplayWorkerBudget::memory_kill_note(&plain_fail, "unknown module prefix", Some(512))
                .is_empty(),
            "no allocation signature, no definite attribution"
        );
        assert!(
            ReplayWorkerBudget::memory_kill_note(&killed, "", None).is_empty(),
            "no cap, no attribution"
        );

        // The two note shapes drive the classifiers: both name the cap, only the
        // allocation-failure note is definite (the signal note keeps bisection).
        let definite = anyhow::anyhow!("replay failed").context(oom_note);
        assert!(ReplayWorkerBudget::error_names_memory_cap(&definite));
        assert!(ReplayWorkerBudget::error_names_definite_memory_cap(&definite));
        let maybe = anyhow::anyhow!("replay failed").context(note);
        assert!(ReplayWorkerBudget::error_names_memory_cap(&maybe));
        assert!(!ReplayWorkerBudget::error_names_definite_memory_cap(&maybe));
        assert!(!ReplayWorkerBudget::error_names_memory_cap(&anyhow::anyhow!(
            "unknown module prefix"
        )));
    }

    #[test]
    fn test_export_replay_worker_budget_sets_scheduler_env() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        const KEYS: [&str; 6] = [
            "TURBO_LEAN_JOBS",
            "TURBO_LEAN_REPLAY_JOBS",
            "TURBO_LEAN_MAX_MEMORY_MB",
            "TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE",
            "TURBO_LEAN_WORKER_RSS_LIMIT_MB",
            "TURBO_LEAN_REPLAY_WORKER_RSS_MB",
        ];
        let prev: Vec<_> = KEYS.iter().map(|k| (*k, std::env::var_os(k))).collect();
        let clear = || {
            for k in KEYS {
                std::env::remove_var(k);
            }
        };
        clear();

        // Neither flag: untouched.
        export_replay_worker_budget(None, None);
        for k in KEYS {
            assert!(std::env::var_os(k).is_none(), "{k} must stay unset");
        }

        // `check --jobs 1` is exported command-wide and reaches replay (#435).
        export_replay_worker_budget(Some(1), None);
        assert_eq!(std::env::var("TURBO_LEAN_JOBS").as_deref(), Ok("1"));
        assert_eq!(replay_jobs_env(), Some(1));
        assert_eq!(replay_worker_budget_with_jobs(None, false).parallelism, 1);
        assert!(std::env::var_os("TURBO_LEAN_REPLAY_JOBS").is_none());
        clear();

        // `--max-memory-mb 4000` alone: replay is clamped, compile `TURBO_LEAN_JOBS` is not.
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "4000");
        export_replay_worker_budget(None, None);
        assert!(
            std::env::var_os("TURBO_LEAN_JOBS").is_none(),
            "a memory budget must not clamp `build` compile parallelism"
        );
        assert_eq!(std::env::var("TURBO_LEAN_REPLAY_JOBS").as_deref(), Ok("1"));
        assert_eq!(replay_jobs_env(), Some(1));
        assert_eq!(
            std::env::var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE").as_deref(),
            Ok("1")
        );
        assert_eq!(
            std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB").as_deref(),
            Ok("4000")
        );
        clear();

        // `seed-oleans --jobs 4 --max-memory-mb 64000`: its own scoped `TURBO_LEAN_JOBS` is left
        // alone; the replay budget is sized from its `--jobs`.
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "64000");
        export_replay_worker_budget(None, Some(4));
        assert!(std::env::var_os("TURBO_LEAN_JOBS").is_none());
        assert_eq!(std::env::var("TURBO_LEAN_REPLAY_JOBS").as_deref(), Ok("4"));
        assert_eq!(
            std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB").as_deref(),
            Ok("16000")
        );
        assert!(std::env::var_os("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE").is_none());
        // The audit/replay cap sites size from the same worker count the fan-outs read
        // (`replay_jobs_env`), so the derived RLIMIT_DATA is the headroomed advertised
        // share — never a share recomputed from `TURBO_LEAN_JOBS` or the CPU count.
        let cap_budget = replay_worker_budget_with_jobs(replay_jobs_env(), false);
        assert_eq!(cap_budget.parallelism, 4);
        assert_eq!(cap_budget.per_worker_memory_mb, Some(16000));
        assert_eq!(
            cap_budget
                .per_worker_memory_mb
                .map(rlimit_mb_for_worker_share),
            Some(32000),
            "the cap is 2x the advertised 16000 MiB share"
        );
        // A later scoped `TURBO_LEAN_JOBS=4` (seed-oleans) stays the compile width while replay
        // keeps the memory-bounded count.
        std::env::set_var("TURBO_LEAN_JOBS", "8");
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", "2");
        assert_eq!(replay_jobs_env(), Some(2));
        // The cap sites follow the explicit replay width, not the compile width.
        assert_eq!(
            replay_worker_budget_with_jobs(replay_jobs_env(), false).parallelism,
            2
        );
        clear();

        // Explicit user batch size / RSS limit / replay jobs are preserved.
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "4000");
        std::env::set_var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE", "4");
        std::env::set_var("TURBO_LEAN_WORKER_RSS_LIMIT_MB", "3000");
        export_replay_worker_budget(Some(2), None);
        assert_eq!(std::env::var("TURBO_LEAN_JOBS").as_deref(), Ok("2"));
        assert_eq!(std::env::var("TURBO_LEAN_REPLAY_JOBS").as_deref(), Ok("1"));
        assert_eq!(replay_jobs_env(), Some(1));
        assert_eq!(
            std::env::var("TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE").as_deref(),
            Ok("4")
        );
        assert_eq!(
            std::env::var("TURBO_LEAN_WORKER_RSS_LIMIT_MB").as_deref(),
            Ok("3000")
        );
        clear();
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "4000");
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", "3");
        export_replay_worker_budget(None, None);
        assert_eq!(std::env::var("TURBO_LEAN_REPLAY_JOBS").as_deref(), Ok("3"));
        clear();

        // With no memory budget, an explicit TURBO_LEAN_REPLAY_JOBS is the cap-site
        // worker count as-is: never clamped by TURBO_LEAN_JOBS or the CPU count.
        // (Pin "no cgroup limit" so the test host's own cgroup cannot clamp it, D1.)
        crate::shm_cache::CGROUP_BUDGET_MB_OVERRIDE.with(|c| c.set(Some(None)));
        std::env::set_var("TURBO_LEAN_JOBS", "2");
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", "8");
        assert_eq!(
            replay_worker_budget_with_jobs(replay_jobs_env(), false).parallelism,
            8
        );
        clear();

        // D1: with no explicit budget, a cgroup-capped detected budget (8192 MiB) clamps the
        // replay width to what fits (2 x 4096 MiB) without deriving an RLIMIT_DATA share.
        crate::shm_cache::CGROUP_BUDGET_MB_OVERRIDE.with(|c| c.set(Some(Some(8192))));
        let b = replay_worker_budget_with_jobs(Some(8), false);
        assert_eq!(b.parallelism, 2);
        assert_eq!(b.per_worker_memory_mb, None);
        // An explicit `--max-memory-mb` stays authoritative over the detected budget.
        std::env::set_var("TURBO_LEAN_MAX_MEMORY_MB", "16384");
        let b = replay_worker_budget_with_jobs(Some(8), false);
        assert_eq!((b.parallelism, b.per_worker_memory_mb), (4, Some(4096)));
        crate::shm_cache::CGROUP_BUDGET_MB_OVERRIDE.with(|c| c.set(None));

        for (k, v) in prev {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
    }

    /// A detected cgroup budget clamps the replay width but never yields a child `RLIMIT_DATA`;
    /// an operator budget yields the headroomed per-worker share, as before.
    #[test]
    fn replay_child_rlimit_from_operator_budget_only_not_cgroup() {
        let resolve = |jobs, explicit, cgroup| replay_worker_budget_resolved(jobs, explicit, cgroup, 16, 4096, false);
        // EXP-C04 Stage 1: no operator budget, cgroup budget 17,327 MiB.
        let b = resolve(None, None, Some(17_327));
        assert_eq!((b.parallelism, b.per_worker_memory_mb, b.child_rlimit_mb()), (4, None, None));
        assert_eq!(resolve(Some(1), None, Some(17_327)).child_rlimit_mb(), None, "a lone child too");
        assert_eq!(resolve(None, None, None).child_rlimit_mb(), None);
        // Operator budget: 2 x max(budget / workers, 2048 MiB floor), whatever the cgroup says.
        for cgroup in [None, Some(8_192)] {
            let b = resolve(Some(4), Some(16_384), cgroup);
            assert_eq!((b.parallelism, b.child_rlimit_mb()), (4, Some(8_192)), "{cgroup:?}");
            assert_eq!(resolve(Some(1), Some(17_327), cgroup).child_rlimit_mb(), Some(34_654));
            assert_eq!(resolve(Some(8), Some(1_024), cgroup).child_rlimit_mb(), Some(4_096), "floored");
        }
    }

    #[test]
    fn test_timeout_errors_name_module_timeout_knob() {
        let err = anyhow::anyhow!("`lean` command timed out after 300000ms")
            .context("Failed to invoke `lean` compiler for module `Big`");
        let hinted = format!("{:#}", with_timeout_knob_hint(err));
        assert!(hinted.contains("[build] module_timeout_secs"), "{hinted}");
        assert!(
            hinted.contains("TURBO_LEAN_MODULE_TIMEOUT_SECS"),
            "{hinted}"
        );
        assert!(hinted.contains("Big"), "{hinted}");
        assert!(hinted.contains("[zygote] timeout_secs"), "{hinted}");
        // Idempotent.
        let twice = format!(
            "{:#}",
            with_timeout_knob_hint(with_timeout_knob_hint(anyhow::anyhow!("x timed out")))
        );
        assert_eq!(twice.matches("TURBO_LEAN_MODULE_TIMEOUT_SECS").count(), 1);
        // Non-timeout errors are untouched.
        let plain = format!("{:#}", with_timeout_knob_hint(anyhow::anyhow!("boom")));
        assert_eq!(plain, "boom");
    }

    #[test]
    fn test_exhausted_request_budget_names_working_knobs() {
        let mut cmd = Command::new("/bin/sh");
        let err = format!("{:#}", run_lean_command(&mut cmd, Some(0)).unwrap_err());
        assert!(err.contains("[zygote] timeout_secs"), "{err}");
        assert!(err.contains("TURBO_LEAN_TIMEOUT_MS"), "{err}");
        // `check` has no `--timeout-ms`, and a zero budget is the default, never unlimited.
        assert!(!err.contains("--timeout-ms"), "{err}");
    }

    #[test]
    fn test_effective_replay_jobs_unified_budget() {
        // RAM allows: scales up to the requested width.
        assert_eq!(effective_replay_jobs(4, 12_288, 1024, 64_000), Some(4));
        // `⌊max_total / per_worker⌋` and `⌊available / per_worker⌋` each cap it.
        assert_eq!(effective_replay_jobs(8, 4096, 1024, 64_000), Some(4));
        assert_eq!(effective_replay_jobs(8, 12_288, 1024, 2_500), Some(2));
        assert_eq!(effective_replay_jobs(4, 3_000, 1024, 64_000), Some(2));
        // Exhausted budget fails closed instead of spawning a worker that would OOM.
        assert_eq!(effective_replay_jobs(4, 512, 1024, 64_000), None);
        assert_eq!(effective_replay_jobs(4, 12_288, 1024, 1_000), None);
        assert_eq!(effective_replay_jobs(0, 12_288, 1024, 64_000), None);
        // Degenerate per-worker estimate never divides by zero.
        assert_eq!(effective_replay_jobs(3, 10, 0, 10), Some(3));
    }

    #[test]
    fn test_parallel_replay_plan_honors_env_budget() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        const KEYS: [&str; 4] = [
            "TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB",
            "TURBO_LEAN_REPLAY_WORKER_RSS_MB",
            "TURBO_LEAN_REPLAY_JOBS",
            "TURBO_LEAN_JOBS",
        ];
        let prev: Vec<_> = KEYS.iter().map(|k| (*k, std::env::var_os(k))).collect();
        for k in KEYS {
            std::env::remove_var(k);
        }
        std::env::set_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", "2048");
        std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", "1024");
        // Four resident workers guarantee RAM slots; the 2048 MiB total caps the width at 2.
        assert_eq!(parallel_replay_plan(4, 4).unwrap(), (2, 2));
        assert_eq!(parallel_replay_plan(1, 4).unwrap(), (1, 2));
        std::env::set_var("TURBO_LEAN_REPLAY_JOBS", "1");
        assert_eq!(parallel_replay_plan(4, 4).unwrap(), (1, 2));
        std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", "4096");
        let err = parallel_replay_plan(4, 4).unwrap_err().to_string();
        assert!(
            err.contains("budget exhausted") && err.contains("fail-closed"),
            "{err}"
        );
        for (k, v) in prev {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
    }

    /// Queue request body that tracks the live and peak concurrency.
    fn timed_probe(live: &std::sync::atomic::AtomicUsize, peak: &std::sync::atomic::AtomicUsize) {
        use std::sync::atomic::Ordering::SeqCst;
        peak.fetch_max(live.fetch_add(1, SeqCst) + 1, SeqCst);
        std::thread::sleep(std::time::Duration::from_millis(40));
        live.fetch_sub(1, SeqCst);
    }

    #[test]
    fn test_tight_total_rss_caps_concurrency_across_requests() {
        use super::super::worker::{run_request_queue_over_workers, QueueWorkerFate};
        use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
        // `TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB = 2048` with 1024 MiB workers: two live slots.
        let slots = effective_replay_jobs(usize::MAX, 2048, 1024, u64::MAX).unwrap();
        assert_eq!(slots, 2);
        let permits = ReplayPermits::new();
        let (live, peak, done) = (
            AtomicUsize::new(0),
            AtomicUsize::new(0),
            AtomicUsize::new(0),
        );
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
        std::thread::scope(|s| {
            for _ in 0..6 {
                s.spawn(|| {
                    let jobs = effective_replay_jobs(4, 12_288, 1024, 64_000).unwrap();
                    let held = permits.acquire(jobs, slots, deadline).unwrap();
                    assert!((1..=slots).contains(&held.len()));
                    // H2.3 (review F9): one queue worker per held permit, the shape the
                    // fan-out runs in production.
                    let (_, out) = run_request_queue_over_workers(
                        vec![(); held.len()],
                        4,
                        |_: &()| false,
                        |_w, _idx| {
                            timed_probe(&live, &peak);
                            ((), QueueWorkerFate::Healthy)
                        },
                    );
                    assert_eq!(out.iter().flatten().count(), 4);
                    done.fetch_add(1, SeqCst);
                });
            }
        });
        assert_eq!(done.load(SeqCst), 6, "every request completes: no deadlock");
        assert_eq!(
            peak.load(SeqCst),
            slots,
            "live replay workers never exceed the RSS slots"
        );
        assert_eq!(permits.in_use(), 0, "no leaked permits");
    }

    #[test]
    fn test_replay_permits_no_deadlock_or_leak_on_error_or_timeout() {
        use super::super::worker::{run_request_queue_over_workers, QueueWorkerFate};
        let permits = ReplayPermits::new();
        let soon = || std::time::Instant::now() + std::time::Duration::from_millis(50);
        let far = std::time::Instant::now() + std::time::Duration::from_secs(30);
        // Budget exhausted until the deadline: fail-closed error, promptly, nothing leaked.
        let held = permits.acquire(5, 2, far).unwrap();
        assert_eq!(held.len(), 2);
        let t0 = std::time::Instant::now();
        let err = permits.acquire(1, 2, soon()).err().unwrap().to_string();
        assert!(err.contains("fail-closed"), "{err}");
        assert!(t0.elapsed() < std::time::Duration::from_secs(5));
        assert_eq!(permits.in_use(), 2);
        // A waiter wakes as soon as a holder releases, and partial grants never wait.
        std::thread::scope(|s| {
            let waiter = s.spawn(|| permits.acquire(3, 2, far).map(|p| p.len()));
            std::thread::sleep(std::time::Duration::from_millis(30));
            drop(held);
            assert!((1..=2).contains(&waiter.join().unwrap().unwrap()));
        });
        assert_eq!(permits.in_use(), 0);
        // A fatal queue result stops scheduling; permits drop on the error return
        // (H2.3 review F9: the queue is the shape production runs). One queue worker
        // under the held permits keeps the stop boundary exact (review r2 F6: with two
        // workers a preempted holder can let every job run and the error never fires).
        let failing = || -> Result<usize> {
            let held = permits.acquire(2, 2, far)?;
            assert_eq!(held.len(), 2);
            let (_, out) = run_request_queue_over_workers(
                vec![(); 1],
                5,
                |&i: &usize| i == 1,
                |_w, idx| (idx, QueueWorkerFate::Healthy),
            );
            let replies = out.iter().flatten().count();
            anyhow::ensure!(replies == 5, "worker error after {replies} replies");
            Ok(replies)
        };
        let msg = failing().unwrap_err().to_string();
        assert_eq!(msg, "worker error after 2 replies");
        assert_eq!(permits.in_use(), 0);
        // A panicking replay thread unwinds through the permit guard as well.
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _held = permits.acquire(2, 2, far).unwrap();
            run_request_queue_over_workers(
                vec![(); 2],
                2,
                |_: &()| false,
                |_w, idx| {
                    assert_ne!(idx, 1);
                    ((), QueueWorkerFate::Healthy)
                },
            );
        }));
        assert!(panicked.is_err());
        assert_eq!(permits.in_use(), 0);
        assert!(permits.acquire(0, 2, soon()).unwrap().is_empty());
    }

    #[test]
    fn test_race_fork_concurrency_from_bounds_and_fail_closed() {
        // Never exceeds MAX_RACE_FORK_CONCURRENCY (4), even on 32 cores with huge RAM.
        assert_eq!(
            race_fork_concurrency_from(None, 16, 32, 65_536, 1024, 65_536),
            Some(MAX_RACE_FORK_CONCURRENCY)
        );
        // Explicit request > 4 is clamped to 4.
        assert_eq!(
            race_fork_concurrency_from(Some(16), 16, 32, 65_536, 1024, 65_536),
            Some(MAX_RACE_FORK_CONCURRENCY)
        );
        // Clamped by candidate count when fewer than 4 candidates.
        assert_eq!(
            race_fork_concurrency_from(None, 8, 8, 12_288, 1024, 64_000),
            Some(4)
        );
        assert_eq!(
            race_fork_concurrency_from(None, 2, 8, 12_288, 1024, 64_000),
            Some(2)
        );
        // Tight PR #513 RAM budget clamps below 4.
        assert_eq!(
            race_fork_concurrency_from(Some(4), 16, 16, 2048, 1024, 64_000),
            Some(2)
        );
        assert_eq!(
            race_fork_concurrency_from(Some(4), 16, 16, 12_288, 1024, 1500),
            Some(1)
        );
        // Exhausted RAM budget fails closed (None).
        assert_eq!(
            race_fork_concurrency_from(Some(4), 16, 16, 512, 1024, 64_000),
            None
        );
        assert_eq!(
            race_fork_concurrency_from(Some(4), 16, 16, 12_288, 1024, 512),
            None
        );
    }

    #[test]
    fn test_race_fork_concurrency_budget_honors_env_and_fails_closed() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        const KEYS: [&str; 5] = [
            "TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB",
            "TURBO_LEAN_REPLAY_WORKER_RSS_MB",
            "TURBO_LEAN_RACE_FORK_JOBS",
            "TURBO_LEAN_REPLAY_JOBS",
            "TURBO_LEAN_JOBS",
        ];
        let prev: Vec<_> = KEYS.iter().map(|k| (*k, std::env::var_os(k))).collect();
        for k in KEYS {
            std::env::remove_var(k);
        }
        std::env::set_var("TURBO_LEAN_MAX_TOTAL_ZYGOTE_RSS_MB", "2048");
        std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", "1024");
        assert_eq!(race_fork_concurrency_budget(16).unwrap(), 2);
        assert_eq!(race_fork_concurrency_budget(1).unwrap(), 1);
        std::env::set_var("TURBO_LEAN_RACE_FORK_JOBS", "8");
        assert_eq!(race_fork_concurrency_budget(16).unwrap(), 2);
        std::env::set_var("TURBO_LEAN_RACE_FORK_JOBS", "1");
        assert_eq!(race_fork_concurrency_budget(16).unwrap(), 1);
        std::env::set_var("TURBO_LEAN_REPLAY_WORKER_RSS_MB", "4096");
        let err = race_fork_concurrency_budget(16).unwrap_err().to_string();
        assert!(
            err.contains("budget exhausted") && err.contains("fail-closed"),
            "{err}"
        );
        for (k, v) in prev {
            match v {
                Some(v) => std::env::set_var(k, v),
                None => std::env::remove_var(k),
            }
        }
    }
}
