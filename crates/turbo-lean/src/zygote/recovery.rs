//! Failure classes of kernel-replay children (EXP-C05 D05-01 repair; Stage 2 §7.6). Only a
//! resource failure may ever be retried, and only on positive evidence. A cancellation request
//! never changes how a child's end is read: a normal exit, a rejection, a timeout or a failed
//! delivery is classified by what actually happened.

/// How a child ended.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ChildEnd {
    Exited(i32),
    Signaled(i32),
    /// The replay timeout (the model's simulator; production reports timeouts as errors).
    #[cfg_attr(not(test), allow(dead_code))]
    TimedOut,
}

impl ChildEnd {
    pub(crate) fn of(status: &std::process::ExitStatus) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            if let Some(sig) = status.signal() {
                return ChildEnd::Signaled(sig);
            }
        }
        ChildEnd::Exited(status.code().unwrap_or(-1))
    }
}

/// Evidence that the kernel OOM killer killed *this* child.
///
/// Only a counter private to the attempt (its own cgroup's `oom_kill`) attributes a kill to it.
/// `oom_kill` at a level the attempt shares with others (the job scope, a parent slice) is
/// pressure, not victim attribution. A sibling's OOM raises it just as well (Director probe on the
/// summed ancestor counters). Replay does not run attempts in private cgroups, so production
/// evidence is [`OomEvidence::Unknown`] ([`OomEvidence::for_attempt`]), and an unowned `SIGKILL`
/// stays unexplained and terminal.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum OomEvidence {
    /// The attempt-private `oom_kill` counter rose between spawn and reap.
    Attributable,
    /// The counter was read at both ends and did not rise.
    NotSeen,
    /// No `memory.events` at one end or both: missing evidence explains nothing.
    Unknown,
}

impl OomEvidence {
    /// Evidence for one attempt from its **private** `oom_kill` counter, read at spawn and at reap.
    /// `None`: there is no private counter (shared levels never qualify), so the evidence is
    /// `Unknown`.
    pub(crate) fn for_attempt(private_counter: Option<(u64, u64)>) -> Self {
        match private_counter {
            Some((at_spawn, at_reap)) => Self::from_private_counters(Some(at_spawn), Some(at_reap)),
            None => OomEvidence::Unknown,
        }
    }

    /// From an attempt-private `oom_kill` counter read at spawn and at reap. Private: only
    /// [`Self::for_attempt`] reaches it, so summed or shared-level counters (pressure, such as
    /// `stall::Pressure::oom_kill_pressure`) can never be turned into `Attributable`.
    fn from_private_counters(at_spawn: Option<u64>, at_reap: Option<u64>) -> Self {
        match (at_spawn, at_reap) {
            (Some(a), Some(b)) if b > a => OomEvidence::Attributable,
            (Some(_), Some(_)) => OomEvidence::NotSeen,
            _ => OomEvidence::Unknown,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum FailureClass {
    /// Memory, on positive evidence: may be retried (bounded).
    Resource,
    /// The kernel or validator rejected a module, or diagnostics failed: never retried.
    Correctness,
    /// The replay timeout: not retried.
    Timeout,
    /// A kill or crash nothing attributes to memory: not retried.
    Unexplained,
}

/// Text of a rejection by the kernel or the replay validator.
pub(crate) const REJECTION_MARKERS: &[&str] = &[
    "(kernel)",
    "kernel exception",
    "failed kernel check",
    "[TurboLean.ReplayValidator]",
    "[TurboLean.KernelGate]",
    "[TurboLean.KernelReplay]",
    "uncaught exception",
];

/// Text of an allocation failure.
pub(crate) const ALLOCATION_MARKERS: &[&str] =
    &["std::bad_alloc", "out of memory", "Cannot allocate memory", "memory exhausted"];

/// Classify one child's end; `None` is success.
///
/// | End | Class |
/// | --- | --- |
/// | exit 0 with clean diagnostics | success, even if a cancellation was requested or delivered |
/// | **any** other end with a rejection marker, or failing diagnostics | `Correctness`: an explicit rejection stands before cancellation, OOM evidence, a timeout or an allocation marker |
/// | timeout | `Timeout`, whatever was requested |
/// | non-zero exit with only an allocation marker | `Resource` (the child's own evidence) |
/// | any other non-zero exit | `Correctness` |
/// | `SIGKILL` delivered by the owning wait loop (`owned_cancel_delivered`) | `Resource` |
/// | `SIGKILL` with [`OomEvidence::Attributable`] | `Resource` |
/// | any other `SIGKILL` (including missing `memory.events`) | `Unexplained` |
/// | other signals | `Unexplained` |
pub(crate) fn classify(
    end: ChildEnd,
    owned_cancel_delivered: bool,
    oom: OomEvidence,
    diagnostics_ok: bool,
    stderr: &str,
) -> Option<FailureClass> {
    let has = |markers: &[&str]| markers.iter().any(|m| stderr.contains(m));
    if end == ChildEnd::Exited(0) && diagnostics_ok {
        return None;
    }
    // An explicit rejection (or failing diagnostics) is the verdict, whatever ended the child.
    if has(REJECTION_MARKERS) || !diagnostics_ok {
        return Some(FailureClass::Correctness);
    }
    match end {
        ChildEnd::TimedOut => Some(FailureClass::Timeout),
        ChildEnd::Exited(0) => Some(FailureClass::Correctness),
        ChildEnd::Exited(_) if has(ALLOCATION_MARKERS) => Some(FailureClass::Resource),
        ChildEnd::Exited(_) => Some(FailureClass::Correctness),
        ChildEnd::Signaled(9) if owned_cancel_delivered || oom == OomEvidence::Attributable => Some(FailureClass::Resource),
        ChildEnd::Signaled(_) => Some(FailureClass::Unexplained),
    }
}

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

/// Bounded, resource-only retry for one slice (EXP-C05 §7.6), one implementation for the model
/// (`replay_model`) and the replay executor (`kernel_replay_modules_exec_pinned`).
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
    units: std::collections::VecDeque<Vec<String>>,
    terminal: Option<Step>,
    pub runs: usize,
}

impl Ladder {
    pub fn new(modules: Vec<String>) -> Self {
        let units = std::collections::VecDeque::from([modules.clone()]);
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
    /// singleton (nothing left to split). The model uses it; the executor's capacity split is the
    /// next §7.8 piece (until then, a start into known exhausted capacity stops the run).
    #[cfg_attr(not(test), allow(dead_code))]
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
                self.units = std::collections::VecDeque::from([self.modules.clone()]);
            }
            Rung::SoloWhole | Rung::SoloParts if failed.len() <= 1 => {
                self.terminal = Some(Step::Infeasible(failed.first().cloned().unwrap_or_default()));
            }
            Rung::SoloWhole => {
                self.rung = Rung::SoloParts;
                let mid = failed.len() / 2;
                self.units = std::collections::VecDeque::from([failed[..mid].to_vec(), failed[mid..].to_vec()]);
            }
            Rung::SoloParts => {
                for m in failed.into_iter().rev() {
                    self.units.push_front(vec![m]);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ChildEnd::*;
    use FailureClass::*;
    use OomEvidence::*;

    /// The race table. `requested` is listed to show that it never matters: the classifier does
    /// not even take it. Delivery counts only together with an observed `SIGKILL`.
    #[test]
    fn race_table() {
        let rows: &[(bool, bool, ChildEnd, OomEvidence, bool, &str, Option<FailureClass>, &str)] = &[
            // requested, delivered, end, oom, diagnostics_ok, stderr, expected, case
            (false, false, Exited(0), Unknown, true, "", None, "plain success"),
            (true, false, Exited(0), NotSeen, true, "", None, "request, failed delivery, child succeeds"),
            (true, true, Exited(0), NotSeen, true, "", None, "delivery raced a successful exit"),
            (true, true, Exited(0), NotSeen, false, "", Some(Correctness), "exit 0, failing diagnostics"),
            (true, true, Exited(1), NotSeen, true, "(kernel) declaration type mismatch", Some(Correctness), "rejection raced a delivered cancel"),
            (true, false, Exited(1), NotSeen, true, "[TurboLean.ReplayValidator] refers outside", Some(Correctness), "rejection, failed delivery"),
            (false, false, Exited(1), NotSeen, true, "(kernel) bad\nstd::bad_alloc", Some(Correctness), "mixed rejection + allocation marker"),
            (true, true, Exited(1), Attributable, true, "uncaught exception: std::bad_alloc", Some(Correctness), "mixed, even with OOM evidence and delivery"),
            (false, false, Exited(134), NotSeen, true, "terminate called after throwing an instance of 'std::bad_alloc'", Some(Resource), "allocation marker only"),
            (false, false, Exited(1), NotSeen, true, "something else", Some(Correctness), "unmarked non-zero exit"),
            (true, true, Signaled(9), NotSeen, true, "", Some(Resource), "confirmed owned cancellation + SIGKILL"),
            (true, false, Signaled(9), NotSeen, true, "", Some(Unexplained), "requested, delivery failed, someone else's SIGKILL"),
            (true, false, Signaled(9), Unknown, true, "", Some(Unexplained), "requested, not delivered, no events"),
            (false, false, Signaled(9), Attributable, true, "", Some(Resource), "attributable OOM kill"),
            (false, false, Signaled(9), Unknown, true, "", Some(Unexplained), "SIGKILL, memory.events missing"),
            (false, false, Signaled(9), NotSeen, true, "", Some(Unexplained), "SIGKILL, no OOM kill counted"),
            (true, true, Signaled(11), Attributable, true, "", Some(Unexplained), "SIGSEGV is never memory"),
            (true, true, TimedOut, Attributable, true, "", Some(Timeout), "timeout wins over request and evidence"),
            (false, false, TimedOut, Unknown, true, "std::bad_alloc", Some(Timeout), "timeout with an allocation marker"),
            // Explicit rejections stand before cancellation, OOM evidence and timeouts (Director probe).
            (true, true, Signaled(9), NotSeen, false, "kernel exception: declaration type mismatch", Some(Correctness), "rejection diagnostic + delivered SIGKILL"),
            (true, true, Signaled(9), NotSeen, true, "(kernel) declaration type mismatch", Some(Correctness), "rejection marker + delivered SIGKILL"),
            (false, false, Signaled(9), Attributable, true, "[TurboLean.ReplayValidator] refers outside", Some(Correctness), "rejection + attributable OOM"),
            (true, true, TimedOut, Unknown, true, "(kernel) bad", Some(Correctness), "rejection + timeout"),
            (true, true, Signaled(9), NotSeen, false, "", Some(Correctness), "failing diagnostics + delivered SIGKILL"),
        ];
        for &(requested, delivered, end, oom, diag, stderr, expected, case) in rows {
            let _ = requested;
            assert_eq!(classify(end, delivered, oom, diag, stderr), expected, "{case}");
        }
    }

    /// The Director's probe: the attempt's scope shows `oom_kill` 0 throughout and only a shared
    /// parent goes 0 → 1 (a sibling's OOM). The summed ancestor counter rises, which the old
    /// code read as `Attributable`. Production evidence never comes from shared levels:
    /// `for_attempt(None)` is `Unknown`, and the unowned `SIGKILL` is unexplained.
    #[test]
    fn a_shared_level_oom_never_attributes_a_kill() {
        let root = std::env::temp_dir().join(format!("tl_oom_attr_{}", crate::pack::next_tmp_id()));
        let scope = root.join("scope");
        std::fs::create_dir_all(&scope).unwrap();
        std::fs::write(scope.join("memory.events"), "oom_kill 0\n").unwrap();
        std::fs::write(root.join("memory.events"), "oom_kill 0\n").unwrap();
        let start = super::super::stall::ancestor_pressure_at(&root, "/scope").oom_kill_pressure;
        std::fs::write(root.join("memory.events"), "oom_kill 1\n").unwrap();
        let end = super::super::stall::ancestor_pressure_at(&root, "/scope").oom_kill_pressure;
        assert_eq!((start, end), (Some(0), Some(1)), "shared-level pressure rose");
        let evidence = OomEvidence::for_attempt(None);
        assert_eq!(evidence, Unknown);
        assert_eq!(classify(Signaled(9), false, evidence, true, ""), Some(Unexplained));
        // Only an attempt-private counter attributes.
        assert_eq!(OomEvidence::for_attempt(Some((0, 1))), Attributable);
        assert_eq!(OomEvidence::for_attempt(Some((2, 2))), NotSeen);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn oom_evidence_needs_both_counters_and_a_rise() {
        assert_eq!(OomEvidence::from_private_counters(Some(3), Some(4)), Attributable);
        assert_eq!(OomEvidence::from_private_counters(Some(3), Some(3)), NotSeen);
        assert_eq!(OomEvidence::from_private_counters(None, Some(4)), Unknown);
        assert_eq!(OomEvidence::from_private_counters(Some(3), None), Unknown);
        assert_eq!(OomEvidence::from_private_counters(None, None), Unknown);
    }

    #[cfg(unix)]
    #[test]
    fn child_end_reads_real_statuses() {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(ChildEnd::of(&std::process::ExitStatus::from_raw(9)), Signaled(9));
        assert_eq!(ChildEnd::of(&std::process::ExitStatus::from_raw(3 << 8)), Exited(3));
        assert_eq!(ChildEnd::of(&std::process::ExitStatus::from_raw(0)), Exited(0));
    }
}
