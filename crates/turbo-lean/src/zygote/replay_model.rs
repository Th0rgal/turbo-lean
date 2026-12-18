//! EXP-C05 Stage 2: deterministic model of kernel-replay memory control (test-only; not wired into
//! replay). Prediction and admission (which children may start) are kept apart from recovery (what
//! happens when running children stall or fail). A virtual clock and a simple kernel model let the
//! Stage 2 rules be checked against the Stage 1 numbers before any paid run.
//!
//! Stage 1 (lean.ci `xlarge`, `7fc24dd`): two children admitted on estimates (4,799 and 4,145 MiB)
//! grew to 34,081 MiB (a slice of about 32 modules, inferred from its argv word count) and
//! 11,876 MiB. The job scope was then pinned at `memory.high` (45.21 GiB) with no kill and no error,
//! and replay stopped advancing.

use std::collections::VecDeque;

// ----------------------------------------------------------------------------------------------
// Capacity: every ancestor
// ----------------------------------------------------------------------------------------------

/// One cgroup level, from the job scope up to the root.
#[derive(Clone, Debug, Default)]
pub(crate) struct CgroupLevel {
    pub path: String,
    pub high_mb: Option<u64>,
    pub max_mb: Option<u64>,
    /// `memory.current`: every page charged to the level, counted once by the kernel, kernel
    /// memory included.
    pub current_mb: u64,
    /// `memory.stat` `inactive_file`: the cheaply reclaimable file LRU, a disjoint subset of
    /// `memory.current` (shmem lives on the anon LRU). `None` when unreadable.
    pub inactive_file_mb: Option<u64>,
}

impl CgroupLevel {
    /// The level's limit: the smaller of `memory.high` and `memory.max` where set.
    pub fn limit_mb(&self) -> Option<u64> {
        match (self.high_mb, self.max_mb) {
            (Some(h), Some(m)) => Some(h.min(m)),
            (h, m) => h.or(m),
        }
    }

    /// Consumption: conservatively all of `memory.current`. A sum of `memory.stat` fields is
    /// *not* disjoint. A Director probe showed a 32 MiB `MAP_SHARED` anonymous mapping raising
    /// both `file_mapped` (0.25 → 32.25 MiB) and `shmem` (0 → 32 MiB), so `anon + file_mapped
    /// + shmem` counts it twice. Kernel charges are in `memory.current` too. Reclaimable page
    /// cache counts as well: stricter admission, never an overcommit.
    pub fn consumed_mb(&self) -> u64 {
        self.current_mb
    }

    /// Committed memory, for deciding whether a start with nothing of ours running is known to be
    /// exhausted: `memory.current` minus the reclaimable `inactive_file` LRU. That is a disjoint
    /// subset, so nothing is double counted, and every kernel charge stays. Without `memory.stat`,
    /// all of `memory.current`.
    pub fn committed_mb(&self) -> u64 {
        self.current_mb.saturating_sub(self.inactive_file_mb.unwrap_or(0))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum CapacitySource {
    Cgroup,
    Operator,
    MemAvailable,
    /// Nothing known: count-only scheduling, heavy slices serialized.
    Unknown,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Capacity {
    pub limit_mb: u64,
    pub headroom_mb: u64,
    /// The level (or source) whose headroom is the smallest.
    pub binding: String,
    pub source: CapacitySource,
    /// Whether the binding headroom was computed from counters that contain the replay
    /// children (the job scope or an ancestor). Only then may admission take their realized
    /// memory as already consumed.
    pub includes_children: bool,
    /// Headroom for a start with nothing of ours running: the smallest (limit − committed) over
    /// the limited levels; the operator limit; or `MemAvailable`. `None`: capacity unknown.
    pub idle_headroom_mb: Option<u64>,
}

/// Effective capacity.
///
/// - At every ancestor that has a limit, headroom = limit − `memory.current`; the smallest
///   headroom binds. Siblings under a shared parent count this way.
/// - An operator budget competes as one more level, charged with the job scope's
///   `memory.current` when that is known, and otherwise with nothing.
///
/// Fallbacks:
/// - with no limit anywhere, or the tree unreadable: the operator budget;
/// - then `MemAvailable`;
/// - otherwise [`CapacitySource::Unknown`].
///
/// Without the job's own counters ([`Capacity::includes_children`] false), admission charges
/// every child in full.
pub(crate) fn effective_capacity(
    levels: Option<&[CgroupLevel]>,
    operator_mb: Option<u64>,
    mem_available_mb: Option<u64>,
) -> Capacity {
    let mut best: Option<Capacity> = None;
    let mut consider = |c: Capacity| {
        if best.as_ref().is_none_or(|b| c.headroom_mb < b.headroom_mb) {
            best = Some(c);
        }
    };
    let job = levels.and_then(|l| l.first());
    let mut idle: Option<u64> = None;
    let mut idle_min = |h: u64| idle = Some(idle.map_or(h, |x: u64| x.min(h)));
    for level in levels.unwrap_or(&[]) {
        if let Some(limit) = level.limit_mb() {
            idle_min(limit.saturating_sub(level.committed_mb()));
        }
    }
    if let Some(op) = operator_mb {
        // An explicit operator limit is known even without counters: a start must fit it.
        idle_min(op.saturating_sub(job.map_or(0, CgroupLevel::committed_mb)));
    }
    if idle.is_none() {
        idle = mem_available_mb;
    }
    for level in levels.unwrap_or(&[]) {
        if let Some(limit) = level.limit_mb() {
            consider(Capacity {
                limit_mb: limit,
                headroom_mb: limit.saturating_sub(level.consumed_mb()),
                binding: level.path.clone(),
                source: CapacitySource::Cgroup,
                includes_children: true,
                idle_headroom_mb: None,
            });
        }
    }
    if let Some(op) = operator_mb {
        consider(Capacity {
            limit_mb: op,
            headroom_mb: op.saturating_sub(job.map_or(0, CgroupLevel::consumed_mb)),
            binding: "operator budget".into(),
            source: CapacitySource::Operator,
            includes_children: job.is_some(),
            idle_headroom_mb: None,
        });
    }
    if let Some(mut b) = best {
        b.idle_headroom_mb = idle;
        return b;
    }
    match mem_available_mb {
        Some(avail) => Capacity {
            limit_mb: avail,
            headroom_mb: avail,
            binding: "MemAvailable".into(),
            source: CapacitySource::MemAvailable,
            includes_children: false,
            idle_headroom_mb: Some(avail),
        },
        None => Capacity {
            limit_mb: 0,
            headroom_mb: 0,
            binding: "unknown".into(),
            source: CapacitySource::Unknown,
            includes_children: false,
            idle_headroom_mb: None,
        },
    }
}

// ----------------------------------------------------------------------------------------------
// Prediction and admission
// ----------------------------------------------------------------------------------------------

/// Prediction for a slice: the closure-size model's estimate, raised to an observed (calibrated)
/// peak when one is known for these modules.
pub(crate) fn predict_mb(model_est_mb: u64, calibrated_peak_mb: Option<u64>) -> u64 {
    model_est_mb.max(calibrated_peak_mb.unwrap_or(0))
}

/// A running child as admission sees it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Running {
    pub predicted_mb: u64,
    /// Its own observed memory; `None` without per-process telemetry.
    pub own_mb: Option<u64>,
}

/// Known memory outside the children: a resident process (the replay spine) and budget-shaping
/// reservations.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Outside {
    pub resident_mb: u64,
    pub reserved_mb: u64,
}

/// With an unknown capacity, a slice predicted at least this large runs alone.
pub(crate) const COUNT_ONLY_HEAVY_MB: u64 = 4_096;

/// Admission: a child predicted at `predicted_mb` starts only if it fits next to everything
/// already charged. Reservations for starts are held separately from consumption.
///
/// - **Counters contain the children** ([`Capacity::includes_children`]): their realized memory
///   and the resident process are already in `memory.current`. Charged on top are the starts'
///   reservations, Σ max(0, prediction − observed), plus the reserved budget and the newcomer.
///   A child without per-child telemetry keeps its whole prediction reserved.
/// - **Otherwise** (operator budget alone, `MemAvailable`): nothing realized is in the base. Every
///   child is charged at least max(prediction, observed), plus the known resident and reserved
///   memory, plus the newcomer.
/// - **Nothing running:** admitted (alone, bounded by the cgroup and the stall stop).
/// - **Unknown capacity:** admitted unless heavy and something else runs.
pub(crate) fn admit(cap: &Capacity, running: &[Running], outside: Outside, predicted_mb: u64) -> bool {
    if running.is_empty() {
        return start_alone(cap, predicted_mb) == StartAlone::Start;
    }
    if cap.source == CapacitySource::Unknown {
        return predicted_mb < COUNT_ONLY_HEAVY_MB && running.iter().all(|r| r.predicted_mb < COUNT_ONLY_HEAVY_MB);
    }
    let charged: u64 = if cap.includes_children {
        running
            .iter()
            .map(|r| r.predicted_mb.saturating_sub(r.own_mb.unwrap_or(0)))
            .fold(outside.reserved_mb, u64::saturating_add)
    } else {
        running
            .iter()
            .map(|r| r.predicted_mb.max(r.own_mb.unwrap_or(0)))
            .fold(outside.reserved_mb.saturating_add(outside.resident_mb), u64::saturating_add)
    };
    charged.saturating_add(predicted_mb) <= cap.headroom_mb
}

/// A start with nothing of ours running.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum StartAlone {
    /// Capacity unknown (bounded by the cgroup, `RLIMIT_DATA` and the stall stop), or the
    /// prediction fits the known headroom.
    Start,
    /// Known headroom (measured, an operator limit, or `MemAvailable`) is below the prediction.
    /// The scheduler waits a bounded time and rechecks, then splits the unit; a singleton that
    /// still does not fit stops the run as infeasible at this capacity. It never starts the child
    /// into a measured-exhausted limit.
    Exhausted { headroom_mb: u64 },
}

/// See [`StartAlone`]. Unknown capacity is not zero capacity, and zero headroom is not unknown.
pub(crate) fn start_alone(cap: &Capacity, predicted_mb: u64) -> StartAlone {
    match cap.idle_headroom_mb {
        Some(h) if predicted_mb > h => StartAlone::Exhausted { headroom_mb: h },
        _ => StartAlone::Start,
    }
}

// ----------------------------------------------------------------------------------------------
// Recovery: stall diagnosis
// ----------------------------------------------------------------------------------------------

pub(crate) use super::stall::{Health, Sample, StallDetector};

/// A running child as recovery sees it; `id` is its admission order (larger = younger).
#[derive(Clone, Copy, Debug)]
pub(crate) struct ChildView {
    pub id: u64,
    pub predicted_mb: u64,
    pub own_anon_mb: Option<u64>,
}

/// Who to cancel on a stall.
///
/// - Two or more children: the youngest other than the anchor. The anchor has the largest realized
///   memory, or the largest prediction without telemetry; it keeps running, as it would alone.
/// - A lone stalled child: itself (its slice failed for resources).
pub(crate) fn stall_victim(children: &[ChildView]) -> Option<u64> {
    let size = |c: &ChildView| c.own_anon_mb.unwrap_or(c.predicted_mb);
    let anchor = children.iter().rev().max_by_key(|c| size(c))?.id;
    if children.len() == 1 {
        return Some(anchor);
    }
    children.iter().filter(|c| c.id != anchor).max_by_key(|c| c.id).map(|c| c.id)
}

// ----------------------------------------------------------------------------------------------
// Recovery: failure classes and the bounded retry ladder
// ----------------------------------------------------------------------------------------------

/// The production classifier (`zygote/recovery.rs`): a cancellation request never overrides a
/// child's actual end; `SIGKILL` is explained only by a delivered owned cancellation or
/// attributable OOM evidence; a rejection mixed with an allocation marker is never retried.
pub(crate) use super::recovery::{classify, ChildEnd, FailureClass, OomEvidence};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Rung {
    /// Admitted beside others.
    Parallel,
    /// The whole slice, alone.
    SoloWhole,
    /// Halves (and, below them, singletons), serially, each alone.
    SoloParts,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Step {
    /// Run `unit`; alone unless the rung is [`Rung::Parallel`].
    Run { unit: Vec<String>, solo: bool },
    /// Every unit passed: record the whole slice (atomically).
    Commit,
    /// A correctness, timeout or unexplained failure: stop the run, no authority.
    Fail(String),
    /// A single module failed for resources while alone: infeasible at this capacity.
    Infeasible(String),
}

/// Bounded, resource-only retry for one slice.
///
/// 1. Parallel → the whole slice alone → its halves alone, serially → singletons of a failing half,
///    alone.
/// 2. A singleton failing for resources while alone is infeasible: stop.
/// 3. Any other failure stops at once and is never retried.
///
/// Nothing is recorded until every unit of the final rung passed, so a failed slice leaves no
/// partial authority. Child runs per slice are at most 2 + 2 + n.
pub(crate) struct Ladder {
    modules: Vec<String>,
    rung: Rung,
    units: VecDeque<Vec<String>>,
    terminal: Option<Step>,
    pub runs: usize,
}

impl Ladder {
    pub fn new(modules: Vec<String>) -> Self {
        let units = VecDeque::from([modules.clone()]);
        Self { modules, rung: Rung::Parallel, units, terminal: None, runs: 0 }
    }

    pub fn rung(&self) -> Rung {
        self.rung
    }

    pub fn next(&mut self) -> Step {
        if let Some(t) = &self.terminal {
            return t.clone();
        }
        match self.units.front() {
            Some(u) => Step::Run { unit: u.clone(), solo: self.rung != Rung::Parallel },
            None => Step::Commit,
        }
    }

    pub fn started(&mut self) {
        self.runs += 1;
    }

    /// Split the next unit into halves before running it (known exhausted capacity). `false` for a
    /// singleton (nothing left to split).
    pub fn split_front_for_capacity(&mut self) -> bool {
        match self.units.pop_front() {
            Some(u) if u.len() > 1 => {
                let mid = u.len() / 2;
                self.units.push_front(u[mid..].to_vec());
                self.units.push_front(u[..mid].to_vec());
                true
            }
            Some(u) => {
                self.units.push_front(u);
                false
            }
            None => false,
        }
    }

    pub fn on_success(&mut self) {
        self.units.pop_front();
    }

    pub fn on_failure(&mut self, class: FailureClass, detail: &str) {
        if class != FailureClass::Resource {
            self.terminal = Some(Step::Fail(format!("{class:?}: {detail}")));
            return;
        }
        let failed = self.units.pop_front().unwrap_or_default();
        match self.rung {
            Rung::Parallel => {
                self.rung = Rung::SoloWhole;
                self.units = VecDeque::from([self.modules.clone()]);
            }
            Rung::SoloWhole | Rung::SoloParts if failed.len() <= 1 => {
                self.terminal = Some(Step::Infeasible(failed.first().cloned().unwrap_or_default()));
            }
            Rung::SoloWhole => {
                self.rung = Rung::SoloParts;
                let mid = failed.len() / 2;
                self.units = VecDeque::from([failed[..mid].to_vec(), failed[mid..].to_vec()]);
            }
            Rung::SoloParts => {
                for m in failed.into_iter().rev() {
                    self.units.push_front(vec![m]);
                }
            }
        }
    }
}

// ----------------------------------------------------------------------------------------------
// Virtual-clock simulator
// ----------------------------------------------------------------------------------------------

/// A slice in the simulator: its child's memory is `base_mb` (the imported closure) plus the
/// memory of its own modules, realized linearly with progress.
#[derive(Clone, Debug)]
pub(crate) struct SliceSpec {
    pub modules: Vec<String>,
    pub predicted_mb: u64,
    pub base_mb: u64,
    pub module_mb: Vec<u64>,
    pub work_s_per_module: u64,
    /// `(module, after_s)`: the kernel rejects `module` after `after_s` seconds of a unit holding it.
    pub reject: Option<(String, u64)>,
}

impl SliceSpec {
    fn unit_peak_mb(&self, unit: &[String]) -> u64 {
        self.base_mb
            + unit
                .iter()
                .map(|m| self.module_mb[self.modules.iter().position(|x| x == m).unwrap()])
                .sum::<u64>()
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SimConfig {
    pub high_mb: u64,
    pub max_mb: u64,
    /// File pages the children keep mapped (the `.olean` closure).
    pub file_mapped_mb: u64,
    pub workers: usize,
    pub horizon_s: u64,
    /// Fraction of normal speed while the scope is above `memory.high`.
    pub throttle_rate: f64,
    pub recovery: bool,
    pub psi: bool,
    pub events: bool,
    pub per_child_rss: bool,
    /// Per-child user CPU readable (no-progress evidence for the stall rule).
    pub per_child_cpu: bool,
    /// Every attempt runs in its own cgroup with a private `oom_kill` counter (production: no).
    pub per_attempt_cgroups: bool,
    /// Memory of other consumers in the job's cgroup (not ours, not reclaimable).
    pub external_mb: u64,
    /// When the other consumers release their memory, if ever.
    pub external_release_at_s: Option<u64>,
    /// Bounded wait (s) before splitting or stopping a start into known exhausted capacity.
    pub max_start_wait_s: u64,
    pub window_s: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Event {
    Start { child: u64, slice: usize, unit: Vec<String>, solo: bool },
    Kill { child: u64 },
    Reap { child: u64, class: Option<FailureClass> },
    Release { child: u64 },
    Record { slice: usize },
    /// A unit was split before starting (known exhausted capacity).
    Split { slice: usize },
    Stop(String),
}

#[derive(Debug)]
pub(crate) struct SimResult {
    pub events: Vec<(u64, Event)>,
    /// `Ok` when every slice committed; `Err` with the stop reason; `Err("horizon")` when time ran out.
    pub outcome: Result<(), String>,
    pub max_concurrent: usize,
    pub runs: Vec<usize>,
}

struct Child {
    id: u64,
    slice: usize,
    unit: Vec<String>,
    progress_s: f64,
    work_s: f64,
    peak_mb: u64,
    predicted_mb: u64,
    utime: u64,
    cancelled: bool,
    end: Option<ChildEnd>,
    oom: bool,
}

impl Child {
    fn anon_mb(&self) -> u64 {
        (self.peak_mb as f64 * (self.progress_s / self.work_s).min(1.0)) as u64
    }
}

/// Run `slices` under `cfg`, one-second ticks.
///
/// Each tick:
/// 1. The kernel: OOM-kill the largest child above `memory.max`, throttle above `memory.high`.
/// 2. Reap ended children, then release their slots. Ladder bookkeeping follows; a slice commits
///    atomically.
/// 3. On a stop, cancel, reap and release every running child before returning.
/// 4. Recovery: stall diagnosis and one cancellation (kill, reap, then release).
/// 5. Admission: parallel-rung units on [`admit`]; retried units alone, after the parallel ones,
///    serially.
pub(crate) fn simulate(slices: &[SliceSpec], cfg: &SimConfig) -> SimResult {
    let mut ladders: Vec<Ladder> = slices.iter().map(|s| Ladder::new(s.modules.clone())).collect();
    let mut committed = vec![false; slices.len()];
    let mut queue: VecDeque<usize> = (0..slices.len()).collect();
    let mut solo_queue: VecDeque<usize> = VecDeque::new();
    let mut running: Vec<Child> = Vec::new();
    let mut events: Vec<(u64, Event)> = Vec::new();
    let mut detector = StallDetector::new(cfg.window_s);
    let (mut high_events, mut completions, mut next_id, mut max_concurrent) = (0u64, 0u64, 0u64, 0usize);
    let stop_all = |running: &mut Vec<Child>, events: &mut Vec<(u64, Event)>, t: u64, why: String| {
        events.push((t, Event::Stop(why.clone())));
        for c in running.drain(..) {
            events.push((t, Event::Kill { child: c.id }));
            events.push((t, Event::Reap { child: c.id, class: None }));
            events.push((t, Event::Release { child: c.id }));
        }
        Err(why)
    };
    let mut waiting_since: Option<u64> = None;
    for t in 0..cfg.horizon_s {
        let external = match cfg.external_release_at_s {
            Some(r) if t >= r => 0,
            _ => cfg.external_mb,
        };
        // 1. Kernel.
        let used: u64 = running.iter().map(Child::anon_mb).sum::<u64>() + cfg.file_mapped_mb + external;
        if used > cfg.max_mb {
            if let Some(c) = running.iter_mut().filter(|c| c.end.is_none()).max_by_key(|c| c.anon_mb()) {
                c.end = Some(ChildEnd::Signaled(9));
                c.oom = true;
            }
        }
        let throttled = used > cfg.high_mb;
        if throttled {
            high_events += 1 + running.len() as u64;
        }
        let psi_full = if throttled { 60.0 } else { 0.0 };
        let rate = if throttled { cfg.throttle_rate } else { 1.0 };
        for c in running.iter_mut().filter(|c| c.end.is_none()) {
            c.progress_s += rate;
            c.utime += (rate * 100.0) as u64;
            let spec = &slices[c.slice];
            if let Some((m, after)) = &spec.reject {
                if c.unit.contains(m) && c.progress_s >= *after as f64 {
                    c.end = Some(ChildEnd::Exited(1));
                    continue;
                }
            }
            if c.progress_s >= c.work_s {
                c.end = Some(ChildEnd::Exited(0));
            }
        }
        // 2. Reap, then release; ladder bookkeeping.
        let mut i = 0;
        while i < running.len() {
            let Some(end) = running[i].end else {
                i += 1;
                continue;
            };
            let c = running.remove(i);
            // The simulated recovery kill is always delivered by the owner. The kernel model's OOM
            // kill is attributable only with attempt-private cgroups; shared-level `memory.events`
            // is pressure, not victim attribution (production: none, so unknown).
            let oom = match (c.oom, cfg.per_attempt_cgroups) {
                (true, true) => OomEvidence::Attributable,
                (false, true) => OomEvidence::NotSeen,
                (_, false) => OomEvidence::Unknown,
            };
            let class = classify(end, c.cancelled, oom, true, "");
            events.push((t, Event::Reap { child: c.id, class }));
            events.push((t, Event::Release { child: c.id }));
            let ladder = &mut ladders[c.slice];
            match class {
                None => {
                    ladder.on_success();
                    completions += 1;
                }
                Some(k) => ladder.on_failure(k, &format!("{:?}", c.unit)),
            }
            match ladder.next() {
                Step::Commit => {
                    committed[c.slice] = true;
                    events.push((t, Event::Record { slice: c.slice }));
                }
                Step::Fail(why) => return finish(stop_all(&mut running, &mut events, t, why), events, max_concurrent, &ladders),
                Step::Infeasible(m) => {
                    let why = format!("infeasible at this capacity: `{m}` alone");
                    return finish(stop_all(&mut running, &mut events, t, why), events, max_concurrent, &ladders);
                }
                Step::Run { .. } => {
                    if ladder.rung() == Rung::Parallel {
                        queue.push_front(c.slice);
                    } else if !solo_queue.contains(&c.slice) {
                        solo_queue.push_back(c.slice);
                    }
                }
            }
        }
        if committed.iter().all(|&x| x) {
            return finish(Ok(()), events, max_concurrent, &ladders);
        }
        // 4. Recovery.
        if cfg.recovery && !running.is_empty() {
            let health = detector.assess(Sample {
                t_s: t,
                high_events: cfg.events.then_some(high_events),
                psi_full_avg10: cfg.psi.then_some(psi_full),
                scope: Some(1),
                completions,
                // The running set's identity and its absolute ticks, as the production monitor.
                live_set: Some(running.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, c| (h ^ c.id).wrapping_mul(0x0100_0000_01b3))),
                children_utime: cfg.per_child_cpu.then(|| running.iter().map(|c| c.utime).sum()),
                running: running.len(),
            });
            if health == Health::Stalled {
                let views: Vec<ChildView> = running
                    .iter()
                    .map(|c| ChildView { id: c.id, predicted_mb: c.predicted_mb, own_anon_mb: cfg.per_child_rss.then(|| c.anon_mb()) })
                    .collect();
                if let Some(victim) = stall_victim(&views) {
                    let c = running.iter_mut().find(|c| c.id == victim).unwrap();
                    c.cancelled = true;
                    c.end = Some(ChildEnd::Signaled(9));
                    events.push((t, Event::Kill { child: victim }));
                    detector.reset();
                }
            }
        }
        // 5. Admission. A unit's prediction is its share of the slice's prediction.
        let level_of = |running: &Vec<Child>| CgroupLevel {
            path: "job".into(),
            high_mb: Some(cfg.high_mb),
            max_mb: Some(cfg.max_mb),
            current_mb: running.iter().map(Child::anon_mb).sum::<u64>() + cfg.file_mapped_mb + external,
            inactive_file_mb: Some(0),
        };
        let unit_pred = |slice: usize, unit: &[String]| {
            (u128::from(slices[slice].predicted_mb) * unit.len() as u128).div_ceil(slices[slice].modules.len().max(1) as u128) as u64
        };
        // A start with nothing of ours running into known exhausted capacity: wait (bounded,
        // rechecked every tick), then split the unit, then stop at a singleton.
        enum Gate {
            Go,
            Wait,
            Split,
            Infeasible(String),
        }
        let mut gate = |slice: usize, unit: &[String], cap: &Capacity, ladder: &mut Ladder| -> Gate {
            let pred = unit_pred(slice, unit);
            let StartAlone::Exhausted { headroom_mb } = start_alone(cap, pred) else {
                waiting_since = None;
                return Gate::Go;
            };
            let since = *waiting_since.get_or_insert(t);
            if t - since < cfg.max_start_wait_s {
                return Gate::Wait;
            }
            waiting_since = None;
            if ladder.split_front_for_capacity() {
                Gate::Split
            } else {
                Gate::Infeasible(format!(
                    "infeasible at this capacity: `{}` predicted {pred} MiB, known headroom {headroom_mb} MiB after waiting {} s",
                    unit[0], cfg.max_start_wait_s
                ))
            }
        };
        let solo_running = running.iter().any(|c| ladders[c.slice].rung() != Rung::Parallel);
        while !solo_running && running.len() < cfg.workers {
            let Some(&slice) = queue.front() else { break };
            let Step::Run { unit, .. } = ladders[slice].next() else {
                queue.pop_front();
                continue;
            };
            let cap = effective_capacity(Some(std::slice::from_ref(&level_of(&running))), None, None);
            if running.is_empty() {
                match gate(slice, &unit, &cap, &mut ladders[slice]) {
                    Gate::Go => {}
                    Gate::Wait => break,
                    Gate::Split => {
                        events.push((t, Event::Split { slice }));
                        continue;
                    }
                    Gate::Infeasible(why) => return finish(stop_all(&mut running, &mut events, t, why), events, max_concurrent, &ladders),
                }
            } else {
                let views: Vec<Running> = running
                    .iter()
                    .map(|c| Running { predicted_mb: c.predicted_mb, own_mb: cfg.per_child_rss.then(|| c.anon_mb()) })
                    .collect();
                if !admit(&cap, &views, Outside::default(), unit_pred(slice, &unit)) {
                    break;
                }
            }
            queue.pop_front();
            running.push(start(slice, unit, false, &slices[slice], &mut next_id, &mut ladders[slice], &mut events, t));
        }
        if running.is_empty() && queue.is_empty() {
            if let Some(&slice) = solo_queue.front() {
                if let Step::Run { unit, .. } = ladders[slice].next() {
                    let cap = effective_capacity(Some(std::slice::from_ref(&level_of(&running))), None, None);
                    match gate(slice, &unit, &cap, &mut ladders[slice]) {
                        Gate::Go => {
                            solo_queue.pop_front();
                            // Re-queued by the reap step when its next unit is due.
                            running.push(start(slice, unit, true, &slices[slice], &mut next_id, &mut ladders[slice], &mut events, t));
                        }
                        Gate::Wait => {}
                        Gate::Split => events.push((t, Event::Split { slice })),
                        Gate::Infeasible(why) => return finish(stop_all(&mut running, &mut events, t, why), events, max_concurrent, &ladders),
                    }
                }
            }
        }
        max_concurrent = max_concurrent.max(running.len());
    }
    finish(Err("horizon".into()), events, max_concurrent, &ladders)
}

#[allow(clippy::too_many_arguments)]
fn start(
    slice: usize,
    unit: Vec<String>,
    solo: bool,
    spec: &SliceSpec,
    next_id: &mut u64,
    ladder: &mut Ladder,
    events: &mut Vec<(u64, Event)>,
    t: u64,
) -> Child {
    let id = *next_id;
    *next_id += 1;
    ladder.started();
    events.push((t, Event::Start { child: id, slice, unit: unit.clone(), solo }));
    Child {
        id,
        slice,
        work_s: (spec.work_s_per_module * unit.len() as u64) as f64,
        peak_mb: spec.unit_peak_mb(&unit),
        predicted_mb: spec.predicted_mb,
        unit,
        progress_s: 0.0,
        utime: 0,
        cancelled: false,
        end: None,
        oom: false,
    }
}

fn finish(outcome: Result<(), String>, events: Vec<(u64, Event)>, max_concurrent: usize, ladders: &[Ladder]) -> SimResult {
    SimResult { events, outcome, max_concurrent, runs: ladders.iter().map(|l| l.runs).collect() }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mods(prefix: &str, n: usize) -> Vec<String> {
        (0..n).map(|i| format!("{prefix}.M{i}")).collect()
    }

    /// Stage 1 job scope: `memory.high` 48,540,975,104 B = 46,293 MiB; `memory.max`
    /// 53,934,419,968 B = 51,435 MiB.
    const HIGH: u64 = 46_293;
    const MAX: u64 = 51_435;

    fn stage1_cfg(recovery: bool) -> SimConfig {
        SimConfig {
            high_mb: HIGH,
            max_mb: MAX,
            file_mapped_mb: 1_000,
            workers: 8,
            horizon_s: 20_000,
            throttle_rate: 0.0,
            recovery,
            psi: true,
            events: true,
            per_child_rss: true,
            per_child_cpu: true,
            per_attempt_cgroups: false,
            external_mb: 0,
            external_release_at_s: None,
            max_start_wait_s: 60,
            window_s: 120,
        }
    }

    /// The Stage 1 tail. Slice A: 32 modules (inferred from the argv word count), closure base
    /// 10,081 MiB + 32 × 750 MiB = a 34,081 MiB peak, predicted 4,799 MiB. Slice B: 32 modules,
    /// 6,076 MiB + 32 × 181.25 MiB ≈ 11,876 MiB, predicted 4,145 MiB.
    fn stage1_tail() -> Vec<SliceSpec> {
        vec![
            SliceSpec { modules: mods("A", 32), predicted_mb: 4_799, base_mb: 10_081, module_mb: vec![750; 32], work_s_per_module: 20, reject: None },
            SliceSpec { modules: mods("B", 32), predicted_mb: 4_145, base_mb: 6_076, module_mb: vec![181; 32], work_s_per_module: 20, reject: None },
        ]
    }

    fn kinds(r: &SimResult, pred: impl Fn(&Event) -> bool) -> Vec<(u64, Event)> {
        r.events.iter().filter(|(_, e)| pred(e)).cloned().collect()
    }

    /// Every cancellation is kill, then reap, then release, in that order; every release follows
    /// its reap; nothing is recorded after a stop.
    fn assert_protocol(r: &SimResult) {
        let mut reaped = std::collections::HashSet::new();
        let mut stopped = false;
        for (_, e) in &r.events {
            match e {
                Event::Reap { child, .. } => {
                    reaped.insert(*child);
                }
                Event::Release { child } => assert!(reaped.contains(child), "release before reap: {child}"),
                Event::Record { .. } => assert!(!stopped, "record after stop"),
                Event::Stop(_) => stopped = true,
                _ => {}
            }
        }
        let starts = kinds(r, |e| matches!(e, Event::Start { .. })).len();
        let releases = kinds(r, |e| matches!(e, Event::Release { .. })).len();
        assert_eq!(starts, releases, "every started child is reaped and released");
    }

    fn level(path: &str, high: Option<u64>, max: Option<u64>, current: u64) -> CgroupLevel {
        CgroupLevel { path: path.into(), high_mb: high, max_mb: max, current_mb: current, inactive_file_mb: None }
    }

    /// Capacity comes from `memory.current` at every ancestor; the smallest headroom binds. The
    /// Director's probe: a 32 MiB `MAP_SHARED` anonymous mapping raised `file_mapped` 0.25 →
    /// 32.25 MiB and `shmem` 0 → 32 MiB. Summing `memory.stat` fields would have charged 64.25 MiB
    /// for about 32 MiB, while `memory.current` charged it once.
    #[test]
    fn capacity_uses_memory_current_over_all_ancestors() {
        let job = level("job", Some(HIGH), Some(MAX), 30_000);
        let parent = level("parent", None, Some(MAX), 31_000);
        let root = level("root", None, None, 0);
        let cap = effective_capacity(Some(&[job.clone(), parent.clone(), root.clone()]), None, None);
        assert_eq!((cap.binding.as_str(), cap.headroom_mb, cap.includes_children), ("job", HIGH - 30_000, true));
        // A busy sibling under a tighter parent binds instead.
        let busy = level("parent", Some(40_000), Some(MAX), 32_000);
        let cap = effective_capacity(Some(&[job.clone(), busy, root.clone()]), None, None);
        assert_eq!((cap.binding.as_str(), cap.headroom_mb), ("parent", 8_000));
        // The probe in numbers (KiB precision): the mapping is charged once.
        let probe = level("job", Some(1_000_000), None, 33);
        assert_eq!(effective_capacity(Some(&[probe]), None, None).headroom_mb, 1_000_000 - 33);
        // An operator budget competes as one more level, charged with the job's counter.
        let cap = effective_capacity(Some(&[job.clone(), root.clone()]), Some(35_000), None);
        assert_eq!((cap.source, cap.headroom_mb, cap.includes_children), (CapacitySource::Operator, 5_000, true));
        // Fallbacks: no job counters, then MemAvailable, then unknown. None include the children.
        let op = effective_capacity(None, Some(1_000), None);
        assert_eq!((op.source, op.headroom_mb, op.includes_children), (CapacitySource::Operator, 1_000, false));
        let avail = effective_capacity(Some(&[root.clone()]), None, Some(60_000));
        assert_eq!((avail.source, avail.includes_children), (CapacitySource::MemAvailable, false));
        assert_eq!(effective_capacity(None, None, None).source, CapacitySource::Unknown);
    }

    /// Director: unknown capacity is not measured zero headroom. With `high` = `current` = 1000
    /// (the cgroup full of other consumers) a first 800 MiB start is *not* admitted; with nothing
    /// known it is. Reclaimable `inactive_file` page cache does not block a start, an explicit
    /// operator limit is known even without counters, and `MemAvailable` is known too.
    #[test]
    fn a_start_alone_distinguishes_unknown_capacity_from_exhausted_headroom() {
        let full = effective_capacity(Some(&[level("job", Some(1_000), None, 1_000)]), None, None);
        assert_eq!(start_alone(&full, 800), StartAlone::Exhausted { headroom_mb: 0 });
        assert!(!admit(&full, &[], Outside::default(), 800), "no unconditional first start");
        let unknown = effective_capacity(None, None, None);
        assert_eq!(start_alone(&unknown, 800), StartAlone::Start);
        let mut cached = level("job", Some(1_000), None, 1_000);
        cached.inactive_file_mb = Some(900);
        let cached = effective_capacity(Some(&[cached]), None, None);
        assert_eq!(start_alone(&cached, 800), StartAlone::Start, "reclaimable cache is not committed");
        assert_eq!(start_alone(&cached, 901), StartAlone::Exhausted { headroom_mb: 900 });
        let op = effective_capacity(None, Some(1_000), None);
        assert_eq!(start_alone(&op, 800), StartAlone::Start);
        assert_eq!(start_alone(&op, 1_200), StartAlone::Exhausted { headroom_mb: 1_000 }, "operator limit respected");
        let avail = effective_capacity(None, None, Some(500));
        assert_eq!(start_alone(&avail, 800), StartAlone::Exhausted { headroom_mb: 500 });
        // The smallest idle headroom over the levels binds.
        let tight_parent = effective_capacity(Some(&[level("job", Some(10_000), None, 1_000), level("parent", Some(5_000), None, 4_900)]), None, None);
        assert_eq!(start_alone(&tight_parent, 800), StartAlone::Exhausted { headroom_mb: 100 });
    }

    fn external_cfg(external: u64, release: Option<u64>) -> SimConfig {
        let mut cfg = stage1_cfg(true);
        cfg.external_mb = external;
        cfg.external_release_at_s = release;
        cfg.horizon_s = 5_000;
        cfg
    }

    fn small_slice(n: usize, predicted: u64) -> SliceSpec {
        SliceSpec { modules: mods("E", n), predicted_mb: predicted, base_mb: 100, module_mb: vec![50; n], work_s_per_module: 5, reject: None }
    }

    /// Known exhausted capacity, released while we wait: the start waits (bounded, rechecked
    /// every tick), then runs once the other consumers leave. Nothing is split.
    #[test]
    fn model_waits_for_exhausted_capacity_then_starts() {
        let r = simulate(&[small_slice(4, 4_000)], &external_cfg(46_000, Some(30)));
        assert_eq!(r.outcome, Ok(()), "{:?}", r.events);
        let first_start = r.events.iter().find(|(_, e)| matches!(e, Event::Start { .. })).unwrap().0;
        assert!(first_start >= 30, "not started into exhausted capacity: {first_start}");
        assert!(kinds(&r, |e| matches!(e, Event::Split { .. })).is_empty());
    }

    /// Never released, but halves fit: after the bounded wait the unit is split, the halves run
    /// serially, and the slice commits once (atomic).
    #[test]
    fn model_splits_into_exhausted_capacity_when_halves_fit() {
        // Headroom 46,293 - 1,000 mapped - 42,000 external = 3,293 MiB: 6,000 does not fit, 3,000 does.
        let r = simulate(&[small_slice(8, 6_000)], &external_cfg(42_000, None));
        assert_eq!(r.outcome, Ok(()), "{:?}", r.events);
        assert_eq!(kinds(&r, |e| matches!(e, Event::Split { .. })).len(), 1);
        assert_eq!(kinds(&r, |e| matches!(e, Event::Record { .. })), vec![kinds(&r, |e| matches!(e, Event::Record { .. }))[0].clone()]);
        let first_start = r.events.iter().find(|(_, e)| matches!(e, Event::Start { .. })).unwrap().0;
        assert!(first_start >= 60, "the bounded wait came first: {first_start}");
    }

    /// Never released and nothing fits: split down to singletons, then stop as infeasible at this
    /// capacity, naming the module. No child ever starts into the exhausted limit, nothing is
    /// recorded, and the run ends long before the horizon (no scheduler deadlock).
    #[test]
    fn model_stops_when_even_a_singleton_cannot_fit_exhausted_capacity() {
        // Headroom 293 MiB; 8 modules predicted 8,000 MiB (1,000 each).
        let r = simulate(&[small_slice(8, 8_000)], &external_cfg(45_000, None));
        let why = r.outcome.clone().unwrap_err();
        assert!(why.contains("infeasible at this capacity") && why.contains("E.M0"), "{why}");
        assert_eq!(kinds(&r, |e| matches!(e, Event::Split { .. })).len(), 3, "8 -> 4 -> 2 -> 1");
        assert!(kinds(&r, |e| matches!(e, Event::Start { .. })).is_empty());
        assert!(kinds(&r, |e| matches!(e, Event::Record { .. })).is_empty());
        assert!(r.events.last().unwrap().0 < 1_000, "bounded: ended at {}", r.events.last().unwrap().0);
    }

    /// Admission holds reservations for starts apart from consumption. Realized memory is taken as
    /// consumed only when the binding counters contain the children; otherwise every child is
    /// charged max(prediction, observed) plus the known resident and reserved memory.
    #[test]
    fn admission_never_subtracts_realized_memory_the_base_does_not_contain() {
        // The Director's probe: operator budget only (no job counters), a running child predicted
        // and observed at 800 MiB. Admitting 800 more would be 1,600 MiB in a 1,000 MiB budget.
        let op = effective_capacity(None, Some(1_000), None);
        let r800 = [Running { predicted_mb: 800, own_mb: Some(800) }];
        assert!(!admit(&op, &r800, Outside::default(), 800));
        assert!(admit(&op, &r800, Outside::default(), 200));
        assert!(!admit(&op, &r800, Outside::default(), 201));
        // A child observed above its prediction is charged its observation.
        assert!(!admit(&op, &[Running { predicted_mb: 100, own_mb: Some(900) }], Outside::default(), 101));
        // Known resident and reserved memory count without counters.
        assert!(!admit(&op, &[Running { predicted_mb: 100, own_mb: None }], Outside { resident_mb: 500, reserved_mb: 300 }, 101));
        assert!(admit(&op, &[Running { predicted_mb: 100, own_mb: None }], Outside { resident_mb: 500, reserved_mb: 300 }, 100));
        let avail = effective_capacity(None, None, Some(1_000));
        assert!(!admit(&avail, &r800, Outside::default(), 800), "MemAvailable alone: full charge");

        // With the job's counters, realized memory is in `memory.current` once. The Stage 1 pair
        // is admitted on estimates; once grown, nothing else starts.
        let cap0 = effective_capacity(Some(&[level("job", Some(HIGH), Some(MAX), 1_000)]), None, None);
        let a = Running { predicted_mb: 4_799, own_mb: Some(0) };
        assert!(admit(&cap0, &[], Outside::default(), 4_799));
        assert!(admit(&cap0, &[a], Outside::default(), 4_145), "estimates fit");
        let cap1 = effective_capacity(Some(&[level("job", Some(HIGH), Some(MAX), 46_957)]), None, None);
        let grown = [Running { predicted_mb: 4_799, own_mb: Some(34_081) }, Running { predicted_mb: 4_145, own_mb: Some(11_876) }];
        assert_eq!(cap1.headroom_mb, 0);
        assert!(!admit(&cap1, &grown, Outside::default(), 600), "no room beside the grown pair");
        // A just-started child reserves its unrealized prediction; the reserved budget adds on top.
        let cap2 = effective_capacity(Some(&[level("job", Some(HIGH), Some(MAX), 21_000)]), None, None);
        let fresh = [Running { predicted_mb: 20_000, own_mb: Some(20_000) }, Running { predicted_mb: 4_000, own_mb: Some(0) }];
        assert!(admit(&cap2, &fresh, Outside::default(), 21_293), "25,293 headroom = 4,000 reserved for a start + 21,293");
        assert!(!admit(&cap2, &fresh, Outside::default(), 21_294));
        assert!(!admit(&cap2, &fresh, Outside { resident_mb: 0, reserved_mb: 1 }, 21_293));
        // Without per-child telemetry the whole predictions stay reserved.
        let blind = [Running { predicted_mb: 20_000, own_mb: None }, Running { predicted_mb: 4_000, own_mb: None }];
        assert!(!admit(&cap2, &blind, Outside::default(), 2_000));
        // Unknown capacity: heavy slices run alone.
        let unknown = effective_capacity(None, None, None);
        assert!(admit(&unknown, &[Running { predicted_mb: 1_000, own_mb: None }], Outside::default(), 1_000));
        assert!(!admit(&unknown, &[Running { predicted_mb: 1_000, own_mb: None }], Outside::default(), 5_000));
        assert_eq!(predict_mb(4_799, Some(34_081)), 34_081);
    }

    fn sample(t: u64, events: Option<u64>, psi: Option<f64>, completions: u64, utime: u64) -> Sample {
        Sample { t_s: t, high_events: events, psi_full_avg10: psi, scope: Some(1), completions, live_set: Some(1), children_utime: Some(utime), running: 2 }
    }

    /// A stall needs sustained pressure and no progress over the whole window; slow healthy work,
    /// pressure with user progress, and a short burst are not stalls; a missing source doubles
    /// the window; no source at all is undiagnosable.
    #[test]
    fn stall_requires_sustained_pressure_and_no_progress() {
        let mut d = StallDetector::new(120);
        for t in (0..=110).step_by(10) {
            assert_ne!(d.assess(sample(t, Some(t * 30), Some(60.0), 5, 1_000)), Health::Stalled, "not before a full window");
        }
        assert_eq!(d.assess(sample(120, Some(3_600), Some(60.0), 5, 1_000)), Health::Stalled);
        // Slow healthy: no completions for long, no pressure, user CPU advancing.
        let mut d = StallDetector::new(120);
        let mut h = Health::Progressing;
        for t in (0..=600).step_by(10) {
            h = d.assess(sample(t, Some(0), Some(0.0), 0, t * 200));
        }
        assert_eq!(h, Health::SlowHealthy);
        // Pressure while user CPU still advances (above 10% per child): no stall.
        let mut d = StallDetector::new(120);
        for t in (0..=240).step_by(10) {
            h = d.assess(sample(t, Some(t), Some(60.0), 0, t * 50));
        }
        assert_eq!(h, Health::Pressure);
        // A burst of high events with quiet samples between: not sustained.
        let mut d = StallDetector::new(120);
        for t in (0..=240).step_by(10) {
            h = d.assess(sample(t, Some(if t % 40 == 0 { t } else { t.saturating_sub(10) }), Some(5.0), 0, 0));
        }
        assert_ne!(h, Health::Stalled);
        // Only high events (no PSI): the window doubles.
        let mut d = StallDetector::new(120);
        for t in (0..=230).step_by(10) {
            assert_ne!(d.assess(sample(t, Some(t), None, 0, 0)), Health::Stalled, "t={t}");
        }
        assert_eq!(d.assess(sample(240, Some(240), None, 0, 0)), Health::Stalled);
        // Neither source: never diagnosed (the replay timeout is the only bound).
        let mut d = StallDetector::new(120);
        for t in (0..=1_000).step_by(10) {
            h = d.assess(sample(t, None, None, 0, 0));
        }
        assert_eq!(h, Health::Undiagnosable);
        // Completions mean progress whatever the pressure.
        let mut d = StallDetector::new(120);
        for t in (0..=240).step_by(10) {
            h = d.assess(sample(t, Some(t), Some(90.0), t / 100, 0));
        }
        assert_eq!(h, Health::Progressing);
    }

    #[test]
    fn stall_victim_keeps_the_anchor() {
        let c = |id, p, a| ChildView { id, predicted_mb: p, own_anon_mb: a };
        assert_eq!(stall_victim(&[c(0, 4_799, Some(34_081)), c(1, 4_145, Some(11_876))]), Some(1));
        assert_eq!(stall_victim(&[c(0, 4_799, Some(11_876)), c(1, 4_145, Some(34_081))]), Some(0), "the anchor may be the youngest");
        assert_eq!(stall_victim(&[c(0, 4_799, Some(34_081)), c(1, 600, Some(900)), c(2, 600, Some(900))]), Some(2));
        assert_eq!(stall_victim(&[c(5, 1, Some(1))]), Some(5), "a lone stalled child is the victim");
        assert_eq!(stall_victim(&[c(0, 9_000, None), c(1, 1_000, None)]), Some(1), "by prediction without telemetry");
        assert_eq!(stall_victim(&[]), None);
    }

    /// The model uses the production classifier. The HOLD case: an `exit 1` with "kernel
    /// exception", after a requested (even delivered) cancellation, is `Correctness`, never
    /// `Resource`. The full race table is in `recovery::tests::race_table`.
    #[test]
    fn model_classifies_with_the_production_rules() {
        use ChildEnd::*;
        use FailureClass::*;
        use OomEvidence::*;
        assert_eq!(classify(Exited(1), true, NotSeen, true, "kernel exception"), Some(Correctness));
        assert_eq!(classify(Exited(1), false, NotSeen, true, "(kernel) mismatch\nstd::bad_alloc"), Some(Correctness), "mixed: never retried");
        assert_eq!(classify(Signaled(9), false, Unknown, true, ""), Some(Unexplained), "missing events explain nothing");
        assert_eq!(classify(Signaled(9), true, Unknown, true, ""), Some(Resource), "confirmed owned cancellation");
        assert_eq!(classify(Signaled(9), false, Attributable, true, ""), Some(Resource), "attributable OOM kill");
        assert_eq!(classify(TimedOut, true, Attributable, true, ""), Some(Timeout));
    }

    /// In the simulator, a kernel OOM kill is attributable only with attempt-private cgroups
    /// (then retried down the ladder). With shared-level `memory.events` only (production), or with
    /// none, it is unexplained: the run stops with no retry.
    #[test]
    fn model_retries_an_oom_kill_only_with_attributable_evidence() {
        let slices = vec![
            SliceSpec { modules: mods("A", 2), predicted_mb: 1_000, base_mb: 1_000, module_mb: vec![30_000, 30_000], work_s_per_module: 50, reject: None },
            SliceSpec { modules: mods("B", 1), predicted_mb: 1_000, base_mb: 1_000, module_mb: vec![100], work_s_per_module: 50, reject: None },
        ];
        // Above `memory.max` before `memory.high` throttles: high == max, no throttle slack.
        let mut cfg = stage1_cfg(true);
        cfg.high_mb = 40_000;
        cfg.max_mb = 40_000;
        cfg.throttle_rate = 1.0;
        cfg.per_attempt_cgroups = true;
        let with = simulate(&slices, &cfg);
        assert_ne!(with.runs[0], 1, "attributable: replayed down the ladder ({:?})", with.outcome);
        for (events, per_attempt) in [(true, false), (false, false)] {
            cfg.events = events;
            cfg.per_attempt_cgroups = per_attempt;
            let without = simulate(&slices, &cfg);
            assert!(without.outcome.clone().unwrap_err().starts_with("Unexplained"), "events={events}: {:?}", without.outcome);
            assert_eq!(without.runs[0], 1, "never retried without attributable evidence");
            assert!(without.events.iter().all(|(_, e)| *e != Event::Record { slice: 0 }));
        }
    }

    #[test]
    fn ladder_is_bounded_resource_only_and_atomic() {
        let m = mods("S", 8);
        // Resource all the way down to an infeasible singleton.
        let mut l = Ladder::new(m.clone());
        let mut runs = 0;
        loop {
            match l.next() {
                Step::Run { unit, solo } => {
                    runs += 1;
                    assert_eq!(solo, l.rung() != Rung::Parallel);
                    if unit.contains(&"S.M5".to_string()) {
                        l.on_failure(FailureClass::Resource, "oom");
                    } else {
                        l.on_success();
                    }
                }
                Step::Infeasible(module) => {
                    assert_eq!(module, "S.M5");
                    break;
                }
                other => panic!("{other:?}"),
            }
        }
        // Parallel, whole alone, the passing half and the failing half, then its singletons up to
        // M5: at most 2 + 2 + n runs.
        assert!(runs <= 2 + 2 + m.len(), "{runs}");
        assert_eq!(l.next(), Step::Infeasible("S.M5".into()), "terminal, no commit");
        // Correctness at any rung: stop, never retried.
        for fail_on_run in 1..=3 {
            let mut l = Ladder::new(m.clone());
            let mut n = 0;
            let end = loop {
                match l.next() {
                    Step::Run { .. } => {
                        n += 1;
                        if n == fail_on_run {
                            l.on_failure(FailureClass::Correctness, "rejected");
                        } else {
                            l.on_failure(FailureClass::Resource, "oom");
                        }
                    }
                    s => break s,
                }
            };
            assert!(matches!(end, Step::Fail(_)), "{end:?}");
            assert_eq!(n, fail_on_run, "no run after a correctness failure");
        }
        // Resource then success: one commit, after every unit passed.
        let mut l = Ladder::new(m.clone());
        assert!(matches!(l.next(), Step::Run { solo: false, .. }));
        l.on_failure(FailureClass::Resource, "stall");
        assert_eq!(l.next(), Step::Run { unit: m.clone(), solo: true });
        l.on_success();
        assert_eq!(l.next(), Step::Commit);
    }

    /// Without recovery the model reproduces Stage 1: both children admitted on estimates, the
    /// scope pinned at `memory.high`, nothing completes until the horizon.
    #[test]
    fn model_reproduces_the_stage1_stall_without_recovery() {
        let r = simulate(&stage1_tail(), &stage1_cfg(false));
        assert_eq!(r.outcome, Err("horizon".into()));
        assert!(kinds(&r, |e| matches!(e, Event::Record { .. })).is_empty());
        assert_eq!(kinds(&r, |e| matches!(e, Event::Start { .. })).len(), 2, "both admitted at t=0 on estimates");
        assert_eq!(r.max_concurrent, 2);
    }

    /// With recovery: after a full window of pressure without progress, the younger non-anchor
    /// child (B) is cancelled, reaped and only then released; A completes alone; B replays alone;
    /// both slices are recorded once; nothing is recorded for the cancelled attempt.
    #[test]
    fn model_recovers_the_stage1_tail() {
        let r = simulate(&stage1_tail(), &stage1_cfg(true));
        assert_eq!(r.outcome, Ok(()), "{:?}", r.events);
        assert_protocol(&r);
        let kills = kinds(&r, |e| matches!(e, Event::Kill { .. }));
        assert_eq!(kills.len(), 1, "{kills:?}");
        assert_eq!(kills[0].1, Event::Kill { child: 1 }, "B, the younger non-anchor");
        let records: Vec<usize> = kinds(&r, |e| matches!(e, Event::Record { .. }))
            .into_iter()
            .map(|(_, e)| if let Event::Record { slice } = e { slice } else { unreachable!() })
            .collect();
        assert_eq!(records, vec![0, 1], "A first, then B replayed alone");
        assert_eq!(r.runs, vec![1, 2]);
        let b_solo = kinds(&r, |e| matches!(e, Event::Start { slice: 1, solo: true, .. }));
        assert_eq!(b_solo.len(), 1);
        let a_record_t = r.events.iter().find(|(_, e)| *e == Event::Record { slice: 0 }).unwrap().0;
        assert!(b_solo[0].0 >= a_record_t, "B's solo run starts after A completed");
    }

    /// A slice that is too big even alone walks the ladder (whole, halves, singletons) and stops on
    /// the infeasible singleton; the slice gets no partial authority, every child is reaped and
    /// released, and nothing is recorded after the stop.
    #[test]
    fn model_stops_on_an_infeasible_singleton() {
        let mut big = mods("A", 8);
        big.sort();
        let mut module_mb = vec![500; 8];
        module_mb[5] = 60_000;
        let slices = vec![
            SliceSpec { modules: big, predicted_mb: 4_000, base_mb: 5_000, module_mb, work_s_per_module: 10, reject: None },
            SliceSpec { modules: mods("C", 2), predicted_mb: 1_000, base_mb: 1_000, module_mb: vec![100; 2], work_s_per_module: 5, reject: None },
        ];
        let r = simulate(&slices, &stage1_cfg(true));
        let why = r.outcome.clone().unwrap_err();
        assert!(why.contains("infeasible") && why.contains("A.M5"), "{why}");
        assert_protocol(&r);
        assert!(!kinds(&r, |e| matches!(e, Event::Record { .. })).contains(&(0, Event::Record { slice: 0 })));
        assert!(r.events.iter().all(|(_, e)| *e != Event::Record { slice: 0 }), "no partial authority for the failed slice");
        assert!(r.runs[0] <= 2 + 2 + 8, "{:?}", r.runs);
    }

    /// A correctness failure while others run stops at once: no retry, every running child is
    /// cancelled, reaped and released, and nothing is recorded afterwards.
    #[test]
    fn model_never_retries_a_correctness_failure() {
        let mut slices = stage1_tail();
        slices.push(SliceSpec {
            modules: mods("R", 4),
            predicted_mb: 1_000,
            base_mb: 1_000,
            module_mb: vec![100; 4],
            work_s_per_module: 30,
            reject: Some(("R.M2".into(), 40)),
        });
        let mut cfg = stage1_cfg(true);
        cfg.high_mb = 200_000;
        cfg.max_mb = 200_000;
        let r = simulate(&slices, &cfg);
        assert!(r.outcome.clone().unwrap_err().starts_with("Correctness"), "{:?}", r.outcome);
        assert_eq!(r.runs[2], 1, "never retried");
        assert_protocol(&r);
        assert!(r.events.iter().all(|(_, e)| *e != Event::Record { slice: 2 }));
    }

    /// Slow, healthy work (no pressure, no completions for a long time) is never cancelled, and
    /// mild pressure with user progress is not a stall either.
    #[test]
    fn model_leaves_slow_healthy_work_alone() {
        let slow = vec![SliceSpec { modules: mods("S", 2), predicted_mb: 2_000, base_mb: 2_000, module_mb: vec![1_000; 2], work_s_per_module: 3_000, reject: None }];
        let r = simulate(&slow, &stage1_cfg(true));
        assert_eq!(r.outcome, Ok(()));
        assert!(kinds(&r, |e| matches!(e, Event::Kill { .. })).is_empty());
        // Throttled at half speed (user CPU advancing): pressure, but no cancellation.
        let mut cfg = stage1_cfg(true);
        cfg.throttle_rate = 0.5;
        let r = simulate(&stage1_tail(), &cfg);
        assert_eq!(r.outcome, Ok(()));
        assert!(kinds(&r, |e| matches!(e, Event::Kill { .. })).is_empty(), "slow under pressure is not a stall");
    }

    /// Telemetry fallbacks:
    /// - no PSI: recovery still acts, after a doubled window;
    /// - no per-child RSS: the anchor is chosen by prediction;
    /// - neither high events nor PSI: no diagnosis, so the stall lasts until the horizon (the
    ///   replay timeout is the bound).
    #[test]
    fn model_telemetry_fallbacks() {
        // Per-child CPU unreadable: sustained pressure, but no no-progress evidence, so no
        // stall verdict and no recovery; the stall lasts until the horizon (the timeout bounds).
        let mut cfg = stage1_cfg(true);
        cfg.per_child_cpu = false;
        cfg.horizon_s = 3_000;
        let r = simulate(&stage1_tail(), &cfg);
        assert_eq!(r.outcome, Err("horizon".into()));
        assert!(kinds(&r, |e| matches!(e, Event::Kill { .. })).is_empty(), "unknown CPU is not zero progress");
        let mut cfg = stage1_cfg(true);
        cfg.psi = false;
        let r = simulate(&stage1_tail(), &cfg);
        assert_eq!(r.outcome, Ok(()));
        let with_psi = simulate(&stage1_tail(), &stage1_cfg(true));
        let kill_t = |r: &SimResult| r.events.iter().find(|(_, e)| matches!(e, Event::Kill { .. })).unwrap().0;
        assert!(kill_t(&r) > kill_t(&with_psi), "doubled window");
        let mut cfg = stage1_cfg(true);
        cfg.per_child_rss = false;
        let r = simulate(&stage1_tail(), &cfg);
        assert_eq!(r.outcome, Ok(()));
        assert!(kinds(&r, |e| *e == Event::Kill { child: 1 }).len() == 1, "by prediction, B (4,145) goes");
        let mut cfg = stage1_cfg(true);
        cfg.psi = false;
        cfg.events = false;
        cfg.horizon_s = 3_000;
        let r = simulate(&stage1_tail(), &cfg);
        assert_eq!(r.outcome, Err("horizon".into()));
        assert!(kinds(&r, |e| matches!(e, Event::Kill { .. })).is_empty());
    }
}
