//! Failure classes of kernel-replay children (EXP-C05 D05-01 repair; Stage 2 §7.6). Only a
//! resource failure may ever be retried, and only on positive evidence. A cancellation request
//! never changes how a child's end is read: a normal exit, a rejection, a timeout or a failed
//! delivery is classified by what actually happened.

/// How a child ended.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ChildEnd {
    Exited(i32),
    Signaled(i32),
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

/// Evidence that the kernel OOM killer killed the child.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum OomEvidence {
    /// `memory.events` `oom_kill` rose, at a level containing the child, between its spawn and its
    /// reap.
    Attributable,
    /// The counter was read at both ends and did not rise.
    NotSeen,
    /// No `memory.events` at one end or both: missing evidence explains nothing.
    Unknown,
}

impl OomEvidence {
    /// From `oom_kill` counters read at spawn and at reap.
    pub(crate) fn from_counters(at_spawn: Option<u64>, at_reap: Option<u64>) -> Self {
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
/// | timeout | `Timeout`, whatever was requested |
/// | exit 0 with clean diagnostics | success, even if a cancellation was requested or delivered |
/// | exit 0 with failing diagnostics | `Correctness` |
/// | non-zero exit with a rejection marker | `Correctness`, also when an allocation marker is present (mixed: never retried) |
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
    match end {
        ChildEnd::TimedOut => Some(FailureClass::Timeout),
        ChildEnd::Exited(0) if diagnostics_ok => None,
        ChildEnd::Exited(0) => Some(FailureClass::Correctness),
        ChildEnd::Exited(_) if has(REJECTION_MARKERS) => Some(FailureClass::Correctness),
        ChildEnd::Exited(_) if has(ALLOCATION_MARKERS) => Some(FailureClass::Resource),
        ChildEnd::Exited(_) => Some(FailureClass::Correctness),
        ChildEnd::Signaled(9) if owned_cancel_delivered || oom == OomEvidence::Attributable => Some(FailureClass::Resource),
        ChildEnd::Signaled(_) => Some(FailureClass::Unexplained),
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
            (false, false, TimedOut, Unknown, true, "std::bad_alloc", Some(Timeout), "timeout with a marker"),
        ];
        for &(requested, delivered, end, oom, diag, stderr, expected, case) in rows {
            let _ = requested;
            assert_eq!(classify(end, delivered, oom, diag, stderr), expected, "{case}");
        }
    }

    #[test]
    fn oom_evidence_needs_both_counters_and_a_rise() {
        assert_eq!(OomEvidence::from_counters(Some(3), Some(4)), Attributable);
        assert_eq!(OomEvidence::from_counters(Some(3), Some(3)), NotSeen);
        assert_eq!(OomEvidence::from_counters(None, Some(4)), Unknown);
        assert_eq!(OomEvidence::from_counters(Some(3), None), Unknown);
        assert_eq!(OomEvidence::from_counters(None, None), Unknown);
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
