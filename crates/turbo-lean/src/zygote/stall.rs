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
    /// Cumulative slices completed.
    pub completions: u64,
    /// Cumulative *user* CPU ticks (USER_HZ 100) of the replay children. Reclaim burns system
    /// time, so a child stuck in reclaim makes no user progress. `None`: unreadable.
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
    /// Neither `memory.events` nor PSI: stalls cannot be diagnosed (the replay timeout bounds).
    Undiagnosable,
}

/// Over a full window, a stall needs both of:
/// - **sustained pressure**: `memory.events` `high` rose between every pair of consecutive
///   samples, or PSI `full avg10` was at least 20% in every sample;
/// - **no progress**: no completion, and the children's user CPU advanced less than 10% of one
///   CPU per running child.
///
/// With only one pressure source, the window doubles.
pub(crate) struct StallDetector {
    window_s: u64,
    psi_threshold: f64,
    min_user_share: f64,
    samples: VecDeque<Sample>,
}

impl StallDetector {
    pub fn new(window_s: u64) -> Self {
        Self { window_s, psi_threshold: 20.0, min_user_share: 0.10, samples: VecDeque::new() }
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
        let user_progress = match (first.children_utime, last.children_utime) {
            (Some(a), Some(b)) => {
                let need = (self.min_user_share * span as f64 * 100.0 * last.running.max(1) as f64) as u64;
                b.saturating_sub(a) >= need
            }
            _ => false,
        };
        let samples: Vec<&Sample> = self.samples.iter().collect();
        let events_sustained = events
            && samples.len() > 1
            && samples.windows(2).all(|p| matches!((p[0].high_events, p[1].high_events), (Some(x), Some(y)) if y > x));
        let psi_sustained =
            psi && samples.iter().all(|x| x.psi_full_avg10.is_some_and(|p| p >= self.psi_threshold));
        match (events_sustained || psi_sustained, user_progress) {
            (true, false) => Health::Stalled,
            (true, true) => Health::Pressure,
            (false, _) => Health::SlowHealthy,
        }
    }
}

/// Effective ancestor memory pressure.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(crate) struct Pressure {
    pub high_events: Option<u64>,
    pub psi_full_avg10: Option<f64>,
    /// `memory.events` `oom_kill`, summed like `high_events` (OOM-kill evidence for
    /// [`super::recovery::OomEvidence`]).
    pub oom_kills: Option<u64>,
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
            if let Some(h) = events_field(&events, "high") {
                out.high_events = Some(out.high_events.unwrap_or(0).saturating_add(h));
            }
            if let Some(k) = events_field(&events, "oom_kill") {
                out.oom_kills = Some(out.oom_kills.unwrap_or(0).saturating_add(k));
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
        assert_eq!(p.oom_kills, Some(0), "oom_kill of the job level (the parent has no field)");
        assert_eq!(p.psi_full_avg10, Some(56.08));
        // No files anywhere: no telemetry.
        let bare = root.join("bare");
        std::fs::create_dir_all(&bare).unwrap();
        assert_eq!(ancestor_pressure_at(&bare, "/"), Pressure::default());
        let _ = std::fs::remove_dir_all(&root);
        assert!(process_user_ticks(std::process::id() as i32).is_some());
    }
}
