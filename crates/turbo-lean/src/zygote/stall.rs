//! Kernel-replay stall diagnosis (EXP-C05, D05-01 repair; Stage 2 §7.5). A stall is sustained
//! *effective ancestor* memory pressure plus no progress. Slowness alone is not a stall.
//!
//! Stage 1 (`7fc24dd`): two replay children pinned the job scope at `memory.high` for over
//! 10 minutes. No row was recorded, nothing was killed, and nothing failed.

use std::collections::VecDeque;
use std::path::Path;

/// One telemetry sample of the replay children and their cgroup ancestry.
#[derive(Clone, Debug, Default)]
pub(crate) struct Sample {
    pub t_s: u64,
    /// `memory.events` `high`, summed over this cgroup and every ancestor that has the file: it
    /// rises when any level throttles. `None`: unreadable.
    pub high_events: Option<u64>,
    /// The largest `memory.pressure` `full avg10` among those levels; `None`: no PSI.
    pub psi_full_avg10: Option<f64>,
    /// Identity of the set of levels `high_events` was summed over: a change (a level's file
    /// appearing or vanishing) makes the counter incomparable and restarts the window.
    pub scope: Option<u64>,
    /// Cumulative slices completed.
    pub completions: u64,
    /// Identity of the set of running children measured, `(slot, pid)` pairs. Ticks are compared
    /// only within one set: a child starting or ending, or a changed pid, restarts the window.
    /// `None`: no running child.
    pub live_set: Option<u64>,
    /// User CPU ticks (`CLK_TCK` per second) of exactly that set, read this sample for **every**
    /// member. Reclaim burns system time, so a child stuck in reclaim makes no user progress.
    /// `None`: at least one member unreadable (a gap: unknown progress, which is not zero
    /// progress).
    pub children_utime: Option<u64>,
    pub running: usize,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Health {
    /// Completions in the window.
    Progressing,
    /// No completions, but either no sustained pressure or user CPU advancing.
    SlowHealthy,
    /// Sustained pressure while user CPU still advances: no action.
    Pressure,
    /// Sustained pressure and no progress over the whole window.
    Stalled,
    /// Stalls cannot be diagnosed: neither `memory.events` nor PSI, or sustained pressure while
    /// the children's user CPU is unknown (unknown progress is not zero progress). The replay
    /// timeout bounds.
    Undiagnosable,
}

/// Over a full window, a stall needs both of:
/// - **sustained pressure**: `memory.events` `high` rose between every pair of consecutive
///   samples, or PSI `full avg10` was at least 20% in every sample;
/// - **no progress**: no completion, and the children's user CPU advanced less than 10% of one
///   CPU per running child.
///
/// No progress needs *evidence*: user CPU known for every running child in every sample of the
/// window. With only one pressure source, the window doubles. The window restarts when the
/// pressure sources, the counter scope, or the counter itself (a decrease) change.
pub(crate) struct StallDetector {
    window_s: u64,
    psi_threshold: f64,
    min_user_share: f64,
    clk_tck: u64,
    samples: VecDeque<Sample>,
}

/// `sysconf(_SC_CLK_TCK)`: the unit of `/proc/<pid>/stat` `utime` (100 when unknown).
pub(crate) fn clk_tck() -> u64 {
    #[cfg(unix)]
    {
        // SAFETY: `sysconf` reads a process constant.
        let t = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
        if t > 0 {
            return t as u64;
        }
    }
    100
}

impl StallDetector {
    pub fn new(window_s: u64) -> Self {
        Self::with_clk_tck(window_s, clk_tck())
    }

    pub fn with_clk_tck(window_s: u64, clk_tck: u64) -> Self {
        Self { window_s, psi_threshold: 20.0, min_user_share: 0.10, clk_tck: clk_tck.max(1), samples: VecDeque::new() }
    }

    /// Start a fresh window (after recovery acted).
    #[cfg(test)]
    pub fn reset(&mut self) {
        self.samples.clear();
    }

    pub fn assess(&mut self, s: Sample) -> Health {
        let events = s.high_events.is_some();
        let psi = s.psi_full_avg10.is_some();
        let window = if events && psi { self.window_s } else { self.window_s * 2 };
        // Nothing running: nothing can stall; the next window starts from scratch.
        if s.running == 0 || s.live_set.is_none() {
            self.samples.clear();
            return Health::SlowHealthy;
        }
        // A telemetry gap (some running child unreadable): no evidence across it. Drop the window
        // and start again from the next complete sample.
        if s.children_utime.is_none() {
            self.samples.clear();
            return Health::Undiagnosable;
        }
        // Incomparable with the window so far: restart it.
        if let Some(prev) = self.samples.back() {
            let sources_changed = prev.high_events.is_some() != events || prev.psi_full_avg10.is_some() != psi;
            let scope_changed = prev.scope != s.scope;
            let counter_back = matches!((prev.high_events, s.high_events), (Some(a), Some(b)) if b < a);
            let set_changed = prev.live_set != s.live_set;
            let ticks_back = matches!((prev.children_utime, s.children_utime), (Some(a), Some(b)) if b < a);
            if sources_changed || scope_changed || counter_back || set_changed || ticks_back {
                self.samples.clear();
            }
        }
        self.samples.push_back(s);
        let last_t = self.samples.back().map_or(0, |x| x.t_s);
        while self.samples.len() > 1 && self.samples[1].t_s + window <= last_t {
            self.samples.pop_front();
        }
        let (Some(first), Some(last)) = (self.samples.front(), self.samples.back()) else {
            return Health::SlowHealthy;
        };
        if last.completions > first.completions {
            return Health::Progressing;
        }
        if !events && !psi {
            return Health::Undiagnosable;
        }
        let span = last.t_s.saturating_sub(first.t_s);
        if span < window {
            return Health::SlowHealthy;
        }
        let samples: Vec<&Sample> = self.samples.iter().collect();
        let events_sustained = events
            && samples.len() > 1
            && samples.windows(2).all(|p| matches!((p[0].high_events, p[1].high_events), (Some(x), Some(y)) if y > x));
        let psi_sustained =
            psi && samples.iter().all(|x| x.psi_full_avg10.is_some_and(|p| p >= self.psi_threshold));
        if !(events_sustained || psi_sustained) {
            return Health::SlowHealthy;
        }
        // No-progress evidence: user CPU known in every sample of the window.
        if samples.iter().any(|x| x.children_utime.is_none()) {
            return Health::Undiagnosable;
        }
        let (a, b) = (first.children_utime.unwrap_or(0), last.children_utime.unwrap_or(0));
        let need = (self.min_user_share * span as f64 * self.clk_tck as f64 * last.running.max(1) as f64) as u64;
        if b.saturating_sub(a) >= need {
            Health::Pressure
        } else {
            Health::Stalled
        }
    }
}

/// Effective ancestor memory pressure.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct Pressure {
    pub high_events: Option<u64>,
    pub psi_full_avg10: Option<f64>,
    /// `memory.events` `oom_kill`, summed like `high_events` over levels shared with other
    /// processes. This is **pressure only**, never victim attribution: a sibling's OOM raises it.
    /// [`super::recovery::OomEvidence`] does not accept it.
    pub oom_kill_pressure: Option<u64>,
    /// Identity (FNV-1a of the paths) of the levels whose `memory.events` were read.
    pub scope: Option<u64>,
}

/// [`ancestor_pressure_at`] for this process's cgroup (v2) under `/sys/fs/cgroup`; no telemetry
/// without a v2 cgroup path.
pub(crate) fn ancestor_pressure() -> Pressure {
    let rel = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("0::").map(str::to_owned)));
    match rel {
        Some(rel) => ancestor_pressure_at(Path::new("/sys/fs/cgroup"), &rel),
        None => Pressure::default(),
    }
}

/// Pressure of the cgroup `rel` (relative to `root`) and every ancestor up to `root`:
/// `memory.events` `high` summed over the levels that have it (a rise anywhere is a rise), and
/// the largest PSI `full avg10`. A field is `None` when no level has it.
pub(crate) fn ancestor_pressure_at(root: &Path, rel: &str) -> Pressure {
    let mut out = Pressure::default();
    let mut path = root.join(rel.trim_start_matches('/'));
    loop {
        if let Ok(events) = std::fs::read_to_string(path.join("memory.events")) {
            let mut h = out.scope.unwrap_or(0xcbf2_9ce4_8422_2325);
            for byte in path.as_os_str().as_encoded_bytes().iter().chain(b"\0") {
                h = (h ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
            }
            out.scope = Some(h);
            if let Some(h) = events_field(&events, "high") {
                out.high_events = Some(out.high_events.unwrap_or(0).saturating_add(h));
            }
            if let Some(k) = events_field(&events, "oom_kill") {
                out.oom_kill_pressure = Some(out.oom_kill_pressure.unwrap_or(0).saturating_add(k));
            }
        }
        if let Some(p) = std::fs::read_to_string(path.join("memory.pressure")).ok().and_then(|t| psi_full_avg10(&t)) {
            out.psi_full_avg10 = Some(out.psi_full_avg10.map_or(p, |q: f64| q.max(p)));
        }
        if path == root || !path.starts_with(root) {
            break;
        }
        match path.parent() {
            Some(p) => path = p.to_path_buf(),
            None => break,
        }
    }
    out
}

/// Idle capacity follows replay_model::effective_capacity. MemAvailable is a last resort.
pub(crate) fn ancestor_idle_headroom_mb() -> Option<u64> {
    let rel = std::fs::read_to_string("/proc/self/cgroup")
        .ok()
        .and_then(|s| s.lines().find_map(|l| l.strip_prefix("0::").map(str::to_owned)));
    let operator = std::env::var("TURBO_LEAN_MAX_MEMORY_MB").ok()
        .and_then(|s| s.trim().parse::<u64>().ok()).filter(|v| *v > 0);
    idle_headroom_at(Path::new("/sys/fs/cgroup"), rel.as_deref(), operator)
        .or_else(|| events_field(&std::fs::read_to_string("/proc/meminfo").ok()?, "MemAvailable:").map(|kb| kb / 1024))
}

#[cfg(test)]
fn ancestor_idle_headroom_at(root: &Path, rel: &str) -> Option<u64> {
    idle_headroom_at(root, Some(rel), None)
}

/// Headroom (MiB) for a start with nothing of ours running: at each limited ancestor, the limit
/// less committed memory, committed being `memory.current` less `memory.stat` `inactive_file`;
/// the smallest binds. The operator cap competes at the job level only, even when the job has no
/// cgroup limit or counters (Director `c05-5b71-local.patch`).
///
/// `inactive_file` is a **reclaim estimate only** (Director): the kernel may or may not reclaim
/// it in time. It is credited here, for an idle start, and nowhere else: admission beside running
/// children charges `memory.current` in full, and the stall detector never reads it. A start it
/// let through is still bounded by the cgroup, `RLIMIT_DATA` and the stall stop.
fn idle_headroom_at(root: &Path, rel: Option<&str>, operator: Option<u64>) -> Option<u64> {
    let Some(rel) = rel else { return operator };
    let read_u64 = |p: std::path::PathBuf| -> Option<u64> { std::fs::read_to_string(p).ok()?.trim().parse().ok() };
    let mut best = operator;
    let mut job_cap = operator.map(|v| v.saturating_mul(1024 * 1024));
    let mut path = root.join(rel.trim_start_matches('/'));
    loop {
        let limit = [read_u64(path.join("memory.high")), read_u64(path.join("memory.max")), job_cap.take()].into_iter().flatten().min();
        if let (Some(limit), Some(current)) = (limit, read_u64(path.join("memory.current"))) {
            let inactive = std::fs::read_to_string(path.join("memory.stat"))
                .ok()
                .and_then(|t| events_field(&t, "inactive_file"))
                .unwrap_or(0);
            let h = limit.saturating_sub(current.saturating_sub(inactive)) / (1024 * 1024);
            best = Some(best.map_or(h, |b| b.min(h)));
        }
        if path == root || !path.starts_with(root) {
            break;
        }
        match path.parent() {
            Some(p) => path = p.to_path_buf(),
            None => break,
        }
    }
    best
}

/// `key value` field of a `memory.events`-style file.
fn events_field(text: &str, key: &str) -> Option<u64> {
    text.lines().find_map(|l| {
        let mut it = l.split_whitespace();
        (it.next() == Some(key)).then(|| it.next()?.parse().ok()).flatten()
    })
}

/// `full avg10=X` of a PSI file.
fn psi_full_avg10(text: &str) -> Option<f64> {
    let line = text.lines().find(|l| l.starts_with("full "))?;
    line.split_whitespace().find_map(|f| f.strip_prefix("avg10=")).and_then(|v| v.parse().ok())
}

/// User CPU ticks of process `pid` (`/proc/<pid>/stat` field 14).
pub(crate) fn process_user_ticks(pid: i32) -> Option<u64> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    // Fields after the parenthesized command name, which may itself contain spaces.
    let rest = &stat[stat.rfind(')')? + 2..];
    rest.split_whitespace().nth(11)?.parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn idle_operator_competes_at_job_only() {
        let root = std::env::temp_dir().join(format!("tl_op_{}", crate::pack::next_tmp_id()));
        let job = root.join("job");
        std::fs::create_dir_all(&job).unwrap();
        let probe = |cap| idle_headroom_at(&root, Some("/job"), cap);
        assert_eq!(idle_headroom_at(&root, None, Some(800)), Some(800));
        assert_eq!(probe(None), None);
        assert_eq!(probe(Some(800)), Some(800));
        let mb = 1024 * 1024u64;
        std::fs::write(job.join("memory.current"), (300 * mb).to_string()).unwrap();
        std::fs::write(job.join("memory.stat"), format!("inactive_file {}", 100 * mb)).unwrap();
        assert_eq!(probe(Some(800)), Some(600));
        assert_eq!(probe(Some(150)), Some(0));
        std::fs::write(root.join("memory.high"), (1400 * mb).to_string()).unwrap();
        std::fs::write(root.join("memory.current"), (900 * mb).to_string()).unwrap();
        assert_eq!(probe(Some(800)), Some(500));
        std::fs::remove_dir_all(root).unwrap();
    }


    #[test]
    fn ancestor_pressure_sums_events_and_takes_the_largest_psi() {
        let root = std::env::temp_dir().join(format!("tl_stall_{}", crate::pack::next_tmp_id()));
        let job = root.join("slice/job");
        std::fs::create_dir_all(&job).unwrap();
        std::fs::write(job.join("memory.events"), "low 0\nhigh 1063111\nmax 0\noom 0\noom_kill 0\n").unwrap();
        std::fs::write(job.join("memory.pressure"), "some avg10=56.00 avg60=56.08 avg300=44.49 total=1\nfull avg10=56.08 avg60=56.08 avg300=44.49 total=1\n").unwrap();
        std::fs::write(root.join("slice/memory.events"), "low 0\nhigh 5\nmax 0\n").unwrap();
        std::fs::write(root.join("slice/memory.pressure"), "some avg10=1.00 avg60=0 avg300=0 total=1\nfull avg10=0.50 avg60=0 avg300=0 total=1\n").unwrap();
        let p = ancestor_pressure_at(&root, "/slice/job");
        assert_eq!(p.high_events, Some(1_063_116));
        assert_eq!(p.oom_kill_pressure, Some(0), "oom_kill of the job level (the parent has no field)");
        assert_eq!(p.psi_full_avg10, Some(56.08));
        // No files anywhere: no telemetry.
        let bare = root.join("bare");
        std::fs::create_dir_all(&bare).unwrap();
        assert_eq!(ancestor_pressure_at(&bare, "/"), Pressure::default());
        // The scope identifies the levels read: dropping the parent's file changes it.
        let before = ancestor_pressure_at(&root, "/slice/job").scope;
        std::fs::remove_file(root.join("slice/memory.events")).unwrap();
        let after = ancestor_pressure_at(&root, "/slice/job").scope;
        assert!(before.is_some() && after.is_some() && before != after);
        let _ = std::fs::remove_dir_all(&root);
        assert!(process_user_ticks(std::process::id() as i32).is_some());
    }

    fn sample(t: u64, events: Option<u64>, psi: Option<f64>, completions: u64, utime: Option<u64>) -> Sample {
        Sample { t_s: t, high_events: events, psi_full_avg10: psi, scope: Some(7), completions, live_set: Some(1), children_utime: utime, running: 1 }
    }

    /// Director probe (3): sustained pressure with the children's user CPU unknown is not a stall
    /// at 120 s, nor ever. It is undiagnosable (the timeout bounds). Completions still show
    /// progress, and as soon as CPU is known again a fresh window is needed.
    #[test]
    fn unknown_cpu_progress_is_not_zero_progress() {
        let mut d = StallDetector::with_clk_tck(120, 100);
        let mut h = Health::Progressing;
        for t in (0..=600).step_by(5) {
            h = d.assess(sample(t, Some(t * 10), Some(60.0), 0, None));
            assert_ne!(h, Health::Stalled, "t={t}");
        }
        assert_eq!(h, Health::Undiagnosable);
        // One unknown sample is a gap: the window restarts after it, so a verdict needs a full
        // window of complete samples after the gap (t = 65 .. 185), never one straddling it.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=180).step_by(5) {
            h = d.assess(sample(t, Some(t * 10), Some(60.0), 0, if t == 60 { None } else { Some(0) }));
            assert_ne!(h, Health::Stalled, "t={t}");
        }
        assert_eq!(d.assess(sample(185, Some(1_850), Some(60.0), 0, Some(0))), Health::Stalled);
        // All samples unknown: never a verdict, completions or not.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=240).step_by(5) {
            h = d.assess(sample(t, Some(t * 10), Some(60.0), t / 100, None));
            assert_ne!(h, Health::Stalled);
        }
        assert_eq!(h, Health::Undiagnosable);
        // Known, flat CPU under sustained pressure: a stall.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=120).step_by(5) {
            h = d.assess(sample(t, Some(t * 10), Some(60.0), 0, Some(0)));
        }
        assert_eq!(h, Health::Stalled);
    }

    /// A change of counter scope (a level's file appearing or vanishing), of pressure sources, or a
    /// counter that goes backwards restarts the window: no verdict straddles it.
    #[test]
    fn window_restarts_when_the_counter_changes_scope() {
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=100).step_by(5) {
            d.assess(sample(t, Some(t * 10), Some(60.0), 0, Some(0)));
        }
        // At 105 s the sum covers a different set of levels.
        let mut s105 = sample(105, Some(5_000), Some(60.0), 0, Some(0));
        s105.scope = Some(8);
        assert_eq!(d.assess(s105), Health::SlowHealthy);
        for t in (110..=220).step_by(5) {
            let mut x = sample(t, Some(5_000 + t), Some(60.0), 0, Some(0));
            x.scope = Some(8);
            assert_ne!(d.assess(x), Health::Stalled, "t={t}: the window restarted at 105 s");
        }
        let mut x = sample(225, Some(5_225), Some(60.0), 0, Some(0));
        x.scope = Some(8);
        assert_eq!(d.assess(x), Health::Stalled, "a full window after the restart");
        // A counter going backwards restarts too.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=100).step_by(5) {
            d.assess(sample(t, Some(1_000 + t), Some(60.0), 0, Some(0)));
        }
        assert_eq!(d.assess(sample(105, Some(10), Some(60.0), 0, Some(0))), Health::SlowHealthy);
        // Losing PSI changes the sources: restart, with the doubled window.
        assert_eq!(d.assess(sample(110, Some(20), None, 0, Some(0))), Health::SlowHealthy);
    }

    /// The no-progress threshold is in real `CLK_TCK` units: 50 user ticks per second is half a
    /// CPU at 100 Hz (progress), but 5% at 1000 Hz (below the 10% floor).
    #[test]
    fn user_cpu_threshold_uses_clk_tck() {
        for (hz, expected) in [(100u64, Health::Pressure), (1_000, Health::Stalled)] {
            let mut d = StallDetector::with_clk_tck(120, hz);
            let mut h = Health::Progressing;
            for t in (0..=120).step_by(5) {
                h = d.assess(sample(t, Some(t * 10), Some(60.0), 0, Some(t * 50)));
            }
            assert_eq!(h, expected, "CLK_TCK {hz}");
        }
        assert!(clk_tck() >= 1);
    }

    /// The Director's case: telemetry lost after good samples. A partial live set (one child
    /// unreadable) is a gap. No tick from before the gap is reused, and a stall needs a full
    /// window of complete samples after it.
    #[test]
    fn telemetry_loss_after_good_samples_restarts_the_window() {
        let mut d = StallDetector::with_clk_tck(120, 100);
        // 0..100 s: complete, flat CPU, sustained pressure (not yet a full window).
        for t in (0..=100).step_by(5) {
            assert_ne!(d.assess(sample(t, Some(t * 10), Some(60.0), 0, Some(500))), Health::Stalled);
        }
        // 105, 110 s: one of the children unreadable.
        for t in [105, 110] {
            assert_eq!(d.assess(sample(t, Some(t * 10), Some(60.0), 0, None)), Health::Undiagnosable);
        }
        // Complete again from 115 s: the old samples (500 ticks at 0 s) are gone.
        for t in (115..=230).step_by(5) {
            assert_ne!(d.assess(sample(t, Some(t * 10), Some(60.0), 0, Some(500))), Health::Stalled, "t={t}");
        }
        assert_eq!(d.assess(sample(235, Some(2_350), Some(60.0), 0, Some(500))), Health::Stalled);
    }

    /// A different running set (a child started or ended, a changed or reused pid) or ticks going
    /// backwards restart the window: ticks of different processes are never compared. A sample
    /// with no running child resets too.
    #[test]
    fn live_set_changes_and_empty_sets_restart_the_window() {
        let with_set = |t: u64, set: u64, ticks: u64| {
            let mut x = sample(t, Some(t * 10), Some(60.0), 0, Some(ticks));
            x.live_set = Some(set);
            x
        };
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=100).step_by(5) {
            d.assess(with_set(t, 1, 9_000));
        }
        // At 105 s the pid changed: the new child's 10 ticks must not be read as a drop from 9,000.
        for t in (105..=220).step_by(5) {
            assert_ne!(d.assess(with_set(t, 2, 10)), Health::Stalled, "t={t}");
        }
        assert_eq!(d.assess(with_set(225, 2, 10)), Health::Stalled, "a full window within one set");
        // Same set, ticks going backwards (a reused pid read as the same identity): restart.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=100).step_by(5) {
            d.assess(with_set(t, 1, 9_000));
        }
        assert_eq!(d.assess(with_set(105, 1, 5)), Health::SlowHealthy);
        // No running child: reset.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=100).step_by(5) {
            d.assess(with_set(t, 1, 0));
        }
        let mut idle = with_set(105, 1, 0);
        idle.running = 0;
        idle.live_set = None;
        assert_eq!(d.assess(idle), Health::SlowHealthy);
        for t in (110..=225).step_by(5) {
            assert_ne!(d.assess(with_set(t, 1, 0)), Health::Stalled, "t={t}");
        }
    }

    /// Director probe `c05-1420-probe.rs`. Samples at t = 0..120 s step 10, with a fixed scope,
    /// `high` = t, PSI 30, user CPU `Some(0)`, no completions, and **no running child** until
    /// t = 120, where one child appears. Idle samples must not accumulate, so the first live sample
    /// is never `Stalled`. A full window of live samples is needed (t = 120 .. 240).
    #[test]
    fn idle_samples_never_count_toward_a_live_window() {
        let at = |t: u64, running: usize| Sample {
            t_s: t,
            high_events: Some(t),
            psi_full_avg10: Some(30.0),
            scope: Some(7),
            completions: 0,
            live_set: (running > 0).then_some(1),
            children_utime: Some(0),
            running,
        };
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..120).step_by(10) {
            assert_eq!(d.assess(at(t, 0)), Health::SlowHealthy, "t={t}: idle");
        }
        assert_ne!(d.assess(at(120, 1)), Health::Stalled, "the first live sample");
        for t in (130..240).step_by(10) {
            assert_ne!(d.assess(at(t, 1)), Health::Stalled, "t={t}: the live window is not full yet");
        }
        assert_eq!(d.assess(at(240, 1)), Health::Stalled, "a full live window");
        // An inconsistent sample (a live set but no running child) is idle too.
        let mut d = StallDetector::with_clk_tck(120, 100);
        for t in (0..=240).step_by(10) {
            let mut x = at(t, 1);
            x.running = 0;
            assert_eq!(d.assess(x), Health::SlowHealthy);
        }
    }

    /// Idle headroom over the ancestors: limits from `memory.high`/`memory.max` ("max" means
    /// none), committed = `memory.current` − `inactive_file`, the smallest binds; no limit
    /// anywhere means unknown.
    #[test]
    fn ancestor_idle_headroom_uses_limits_current_and_reclaimable_cache() {
        let mib = 1024 * 1024u64;
        let root = std::env::temp_dir().join(format!("tl_idle_head_{}", crate::pack::next_tmp_id()));
        let job = root.join("slice/job");
        std::fs::create_dir_all(&job).unwrap();
        let w = |p: &std::path::Path, f: &str, v: String| std::fs::write(p.join(f), v).unwrap();
        w(&job, "memory.high", format!("{}\n", 1_000 * mib));
        w(&job, "memory.max", "max\n".into());
        w(&job, "memory.current", format!("{}\n", 1_000 * mib));
        w(&job, "memory.stat", format!("anon {}\ninactive_file {}\n", 100 * mib, 900 * mib));
        assert_eq!(ancestor_idle_headroom_at(&root, "/slice/job"), Some(900), "reclaimable cache is not committed");
        w(&job, "memory.stat", format!("anon {}\ninactive_file 0\n", 1_000 * mib));
        assert_eq!(ancestor_idle_headroom_at(&root, "/slice/job"), Some(0), "measured zero headroom");
        // A tighter parent binds.
        let parent = root.join("slice");
        w(&parent, "memory.max", format!("{}\n", 500 * mib));
        w(&parent, "memory.current", format!("{}\n", 450 * mib));
        w(&job, "memory.stat", "inactive_file 0\n".into());
        w(&job, "memory.current", format!("{}\n", 10 * mib));
        assert_eq!(ancestor_idle_headroom_at(&root, "/slice/job"), Some(50));
        // No limits anywhere: unknown.
        let bare = root.join("bare");
        std::fs::create_dir_all(&bare).unwrap();
        w(&bare, "memory.current", "1\n".into());
        w(&bare, "memory.max", "max\n".into());
        assert_eq!(ancestor_idle_headroom_at(&bare, "/"), None);
        let _ = std::fs::remove_dir_all(&root);
    }
}

