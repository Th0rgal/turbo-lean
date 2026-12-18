//! EXP-C04 H-C4c: CoW-forked spine replay (opt-in `TURBO_LEAN_REPLAY_SPINE=1`, Linux only).
//!
//! Classic independent replay starts one `--kernel-replay-closure` child per slice, and each child
//! deserializes its whole frontier closure privately. Here one `--kernel-replay-spine-server`
//! imports a spine (an import-closed module set below the routed slices) once, and every routed
//! slice is replayed in a `fork()` of it that shares the spine copy-on-write. The worker enforces
//! the soundness checks (`replaySliceAgainstSpine` in `ZygoteWorker.lean`); this side only ever
//! accepts the exact verdict `spine-replay ok` with clean diagnostics. Anything else (refusal,
//! kernel error, crash, timeout, dead server) falls back to the classic child for that slice, so
//! authority is never recorded without a passing replay.

use super::audit::{check_module_diagnostics, kernel_reader_command, replay_slice_rss_estimate_mb, ModuleCost};
use anyhow::Result;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const VERDICT_OK: &str = "spine-replay ok";
const VERDICT_REFUSED: &str = "spine-replay refused\t";
/// A forked child connects its channels right after `fork()`; this only bounds a lost child.
const CONNECT_TIMEOUT: Duration = Duration::from_secs(60);

pub(super) fn replay_spine_enabled() -> bool {
    cfg!(target_os = "linux") && std::env::var("TURBO_LEAN_REPLAY_SPINE").as_deref() == Ok("1")
}

fn pct_env(key: &str, default: u64) -> u64 {
    std::env::var(key)
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|p| (1..=100).contains(p))
        .unwrap_or(default)
}

/// The spine and the slices routed to it.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct SpinePlan {
    /// Minimal import roots whose closure is the spine.
    pub(super) roots: Vec<String>,
    /// Non-toolchain `.olean` bytes of the spine.
    pub(super) bytes: u64,
    pub(super) eligible: Vec<bool>,
}

/// Choose the spine greedily, heaviest slice first: a slice is routed when the union of the
/// spine so far and its frontier closure (the transitive imports of its members outside the slice)
/// still fits `cap_bytes`, none of its members is in that union, and the union contains no member
/// of a slice routed before. So every routed slice's closure lies in the spine and no routed module
/// is in it (the worker re-checks both). Slices touching an unknown cost stay classic.
pub(super) fn plan_replay_spine_with(
    batches: &[Vec<String>],
    cap_bytes: u64,
    lookup: impl Fn(&str) -> ModuleCost,
) -> Option<SpinePlan> {
    // Modules interned to ids, each with its imports as ids (`None`: unknown cost), so the
    // closures of hundreds of slices over a Mathlib-sized graph stay compact.
    let mut ids: HashMap<String, usize> = HashMap::new();
    let mut names: Vec<String> = Vec::new();
    let mut costs: Vec<Option<(Vec<usize>, u64)>> = Vec::new();
    let intern = |m: &str, ids: &mut HashMap<String, usize>, names: &mut Vec<String>| -> usize {
        *ids.entry(m.to_string()).or_insert_with(|| {
            names.push(m.to_string());
            names.len() - 1
        })
    };
    let cost_of = |i: usize, ids: &mut HashMap<String, usize>, names: &mut Vec<String>, costs: &mut Vec<Option<(Vec<usize>, u64)>>| {
        while costs.len() <= i {
            let m = names[costs.len()].clone();
            costs.push(match lookup(&m) {
                ModuleCost::Known(imps, bytes) => Some((imps.iter().map(|x| intern(x, ids, names)).collect(), bytes)),
                ModuleCost::Toolchain => Some((Vec::new(), 0)),
                ModuleCost::Unknown => None,
            });
        }
    };
    let members: Vec<Vec<usize>> =
        batches.iter().map(|b| b.iter().map(|m| intern(m, &mut ids, &mut names)).collect()).collect();
    // Per slice: frontier imports, frontier closure and its bytes, or `None` when unknown.
    let mut closures: Vec<Option<(Vec<usize>, Vec<usize>, u64)>> = Vec::new();
    for ms in &members {
        let mut frontier: Vec<usize> = Vec::new();
        let mut known = true;
        for &m in ms {
            cost_of(m, &mut ids, &mut names, &mut costs);
            match &costs[m] {
                Some((imps, _)) => frontier.extend(imps.iter().filter(|i| !ms.contains(i))),
                None => known = false,
            }
        }
        let mut seen: HashSet<usize> = HashSet::new();
        let mut work = frontier.clone();
        let mut total = 0u64;
        while known {
            let Some(m) = work.pop() else { break };
            if !seen.insert(m) {
                continue;
            }
            cost_of(m, &mut ids, &mut names, &mut costs);
            match &costs[m] {
                Some((imps, bytes)) => {
                    work.extend_from_slice(imps);
                    total = total.saturating_add(*bytes);
                }
                None => known = false,
            }
        }
        closures.push(known.then(|| (frontier, seen.into_iter().collect(), total)));
    }
    let mut order: Vec<usize> = (0..batches.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(closures[i].as_ref().map_or(0, |c| c.2)));
    let mut in_spine = vec![false; names.len()];
    let mut routed = vec![false; names.len()];
    let mut spine_bytes = 0u64;
    let mut roots: BTreeSet<usize> = BTreeSet::new();
    let mut eligible = vec![false; batches.len()];
    for i in order {
        let Some((frontier, closure, _)) = &closures[i] else { continue };
        let mut inside = vec![false; names.len()];
        closure.iter().for_each(|&m| inside[m] = true);
        if frontier.is_empty()
            || members[i].iter().any(|&m| in_spine[m] || inside[m])
            || closure.iter().any(|&m| routed[m])
        {
            continue;
        }
        let bytes_of = |m: usize| costs[m].as_ref().map_or(0, |c| c.1);
        let added: u64 = closure.iter().filter(|&&m| !in_spine[m]).map(|&m| bytes_of(m)).sum();
        if spine_bytes.saturating_add(added) > cap_bytes {
            continue;
        }
        spine_bytes += added;
        closure.iter().for_each(|&m| in_spine[m] = true);
        members[i].iter().for_each(|&m| routed[m] = true);
        roots.extend(frontier.iter().copied());
        eligible[i] = true;
    }
    if !eligible.contains(&true) {
        return None;
    }
    // Keep only roots no spine module imports: the closure stays the same.
    let mut imported = vec![false; names.len()];
    for (m, c) in costs.iter().enumerate() {
        if in_spine.get(m) == Some(&true) {
            c.iter().flat_map(|c| &c.0).for_each(|&i| imported[i] = true);
        }
    }
    let mut roots: Vec<String> = roots.into_iter().filter(|&r| !imported[r]).map(|r| names[r].clone()).collect();
    roots.sort();
    Some(SpinePlan { roots, bytes: spine_bytes, eligible })
}

/// What a spine replay request ended with.
#[derive(Debug)]
pub(super) enum SpineOutcome {
    Passed,
    /// The worker declined the slice (checks a/c) without replaying it.
    Refused(String),
    /// Kernel error, check (b), crash, timeout, panic or protocol error.
    Failed(String),
}

/// Classify a forked child's captured output: only the exact `ok` verdict with no runtime panic in
/// its diagnostics (the classic `check_replay_diagnostics` rule) passes.
pub(super) fn classify_spine_output(stdout: &str, stderr: &str, slice: &[String]) -> SpineOutcome {
    if stdout == format!("{VERDICT_OK}\n") {
        return match check_module_diagnostics(stdout, stderr, Some(VERDICT_OK), slice) {
            Ok(()) => SpineOutcome::Passed,
            Err(e) => SpineOutcome::Failed(format!("{e:#}")),
        };
    }
    if let Some(reason) = stdout.strip_prefix(VERDICT_REFUSED).and_then(|r| r.strip_suffix('\n')) {
        if !reason.contains('\n') {
            return SpineOutcome::Refused(reason.to_string());
        }
    }
    let err = stderr.trim();
    SpineOutcome::Failed(if err.is_empty() { format!("no verdict (stdout {stdout:?})") } else { err.to_string() })
}

/// One running `--kernel-replay-spine-server`.
pub(super) struct SpineServer {
    child: std::process::Child,
    stdin: Option<std::process::ChildStdin>,
    lines: std::sync::mpsc::Receiver<String>,
    poisoned: Arc<AtomicBool>,
    stderr_tail: Arc<Mutex<String>>,
    dir: PathBuf,
    next: u64,
    _pinned: Option<std::os::fd::OwnedFd>,
}

impl SpineServer {
    pub(super) fn start(
        store_root: &Path,
        cfg: &crate::module_builder::ProjectConfig,
        lean_path_env: &str,
        roots: &[String],
        pinned_dir_raw_fd: Option<i32>,
        rlimit_mb: Option<u64>,
        ready_timeout: Duration,
    ) -> Result<Self> {
        use std::os::unix::fs::DirBuilderExt;
        use std::os::unix::process::CommandExt;
        anyhow::ensure!(!roots.is_empty(), "empty replay spine");
        let (mut cmd, _) = kernel_reader_command(store_root, cfg, lean_path_env, &[], false)?;
        if let Some(mb) = rlimit_mb {
            super::ReplayWorkerBudget::apply_worker_rlimit(&mut cmd, mb);
        }
        // The pinned closure snapshot directory, as `run_command_with_timeout_pinned_fd` passes it.
        let pinned = match pinned_dir_raw_fd {
            Some(src) => {
                use std::os::fd::{AsRawFd, FromRawFd};
                let dup = unsafe { libc::fcntl(src, libc::F_DUPFD_CLOEXEC, 32) };
                anyhow::ensure!(dup >= 0, "cannot duplicate the pinned snapshot dir fd {src}");
                let owned = unsafe { std::os::fd::OwnedFd::from_raw_fd(dup) };
                let rest = lean_path_env.split_once(':').map(|(_, r)| r).filter(|r| !r.is_empty());
                cmd.env("LEAN_PATH", match rest {
                    Some(rest) => format!("/proc/self/fd/{dup}:{rest}"),
                    None => format!("/proc/self/fd/{dup}"),
                });
                let fd = owned.as_raw_fd();
                unsafe {
                    cmd.pre_exec(move || {
                        let flags = libc::fcntl(fd, libc::F_GETFD);
                        if flags < 0 || libc::fcntl(fd, libc::F_SETFD, flags & !libc::FD_CLOEXEC) < 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
                Some(owned)
            }
            None => None,
        };
        unsafe {
            cmd.pre_exec(|| {
                let none = libc::rlimit { rlim_cur: 0, rlim_max: 0 };
                if libc::setrlimit(libc::RLIMIT_CORE, &none) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        cmd.arg("--kernel-replay-spine-server")
            .args(roots)
            // A panic aborts the server (and any fork) instead of leaving a damaged spine alive;
            // without dumping its multi-GiB image into the project directory.
            .env("LEAN_ABORT_ON_PANIC", "1")
            .process_group(0)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped());
        // Socket paths must fit `sun_path` (108 bytes) in the worker.
        let tmp = std::env::temp_dir();
        let base = if tmp.as_os_str().len() <= 24 { tmp } else { PathBuf::from("/tmp") };
        let dir = base.join(format!("tl-spine-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        std::fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let mut child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&dir);
                return Err(e.into());
            }
        };
        let stdout = child.stdout.take().expect("piped stdout");
        let stderr = child.stderr.take().expect("piped stderr");
        let (tx, lines) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for line in std::io::BufReader::new(stdout).lines() {
                let Ok(line) = line else { break };
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        let poisoned = Arc::new(AtomicBool::new(false));
        let stderr_tail = Arc::new(Mutex::new(String::new()));
        let (p, tail) = (poisoned.clone(), stderr_tail.clone());
        std::thread::spawn(move || {
            for line in std::io::BufReader::new(stderr).lines() {
                let Ok(line) = line else { break };
                if super::is_runtime_panic_text(&line) {
                    p.store(true, Ordering::SeqCst);
                }
                let mut t = tail.lock().unwrap_or_else(|e| e.into_inner());
                if t.len() < 64 * 1024 {
                    t.push_str(&line);
                    t.push('\n');
                }
            }
        });
        let stdin = child.stdin.take();
        let mut server = Self { child, stdin, lines, poisoned, stderr_tail, dir, next: 0, _pinned: pinned };
        match server.lines.recv_timeout(ready_timeout) {
            Ok(l) if l.starts_with("spine-ready ") && !server.poisoned.load(Ordering::SeqCst) => Ok(server),
            other => {
                server.shutdown();
                let tail = server.stderr_tail.lock().map(|t| t.clone()).unwrap_or_default();
                anyhow::bail!("replay spine server did not start ({other:?}): {}", tail.trim())
            }
        }
    }

    /// Ask the server to fork a child for `slice`; the returned request owns the child's channels.
    fn submit(&mut self, slice: &[String]) -> Result<SpineRequest> {
        anyhow::ensure!(
            !slice.is_empty() && slice.iter().all(|m| !m.trim().is_empty() && !m.contains(['\t', '\n', '\r'])),
            "slice module names cannot be sent to the replay spine"
        );
        self.next += 1;
        let out_path = self.dir.join(format!("r{}", self.next));
        let err_path = self.dir.join(format!("r{}.err", self.next));
        let out = std::os::unix::net::UnixListener::bind(&out_path)?;
        let err = std::os::unix::net::UnixListener::bind(&err_path)?;
        out.set_nonblocking(true)?;
        err.set_nonblocking(true)?;
        let mut req = SpineRequest { pid: 0, out, err, paths: [out_path, err_path] };
        let stdin = self.stdin.as_mut().ok_or_else(|| anyhow::anyhow!("replay spine server stopped"))?;
        writeln!(stdin, "replay\t{}\t{}", req.paths[0].display(), slice.join("\t"))?;
        stdin.flush()?;
        let reply = self.lines.recv_timeout(CONNECT_TIMEOUT)?;
        req.pid = reply
            .strip_prefix("forked ")
            .and_then(|p| p.trim().parse::<i32>().ok())
            .filter(|&p| p > 0)
            .ok_or_else(|| anyhow::anyhow!("replay spine server answered {reply:?}"))?;
        Ok(req)
    }

    fn shutdown(&mut self) {
        self.stdin.take();
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            if matches!(self.child.try_wait(), Ok(Some(_))) {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        // The forks share the server's process group and die with it (`PR_SET_PDEATHSIG`).
        unsafe {
            libc::kill(-(self.child.id() as i32), libc::SIGKILL);
        }
        let _ = self.child.wait();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

impl Drop for SpineServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

struct SpineRequest {
    pid: i32,
    out: std::os::unix::net::UnixListener,
    err: std::os::unix::net::UnixListener,
    paths: [PathBuf; 2],
}

impl Drop for SpineRequest {
    fn drop(&mut self) {
        for p in &self.paths {
            let _ = std::fs::remove_file(p);
        }
    }
}

impl SpineRequest {
    /// Collect the child's stdout and stderr until both close, killing it after `timeout`.
    fn finish(self, timeout: Duration) -> Result<(String, String)> {
        let deadline = Instant::now() + CONNECT_TIMEOUT;
        let accept = |l: &std::os::unix::net::UnixListener| -> Result<std::os::unix::net::UnixStream> {
            loop {
                match l.accept() {
                    Ok((s, _)) => {
                        s.set_nonblocking(false)?;
                        return Ok(s);
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                        std::thread::sleep(Duration::from_millis(2));
                    }
                    Err(e) => return Err(anyhow::anyhow!("replay spine child {} did not connect: {e}", self.pid)),
                }
            }
        };
        let (mut out, mut err) = (accept(&self.out)?, accept(&self.err)?);
        let (tx, rx) = std::sync::mpsc::channel();
        let tx2 = tx.clone();
        let read_out = std::thread::spawn(move || {
            let mut b = Vec::new();
            let _ = out.read_to_end(&mut b);
            let _ = tx.send(());
            b
        });
        let read_err = std::thread::spawn(move || {
            let mut b = Vec::new();
            let _ = err.read_to_end(&mut b);
            let _ = tx2.send(());
            b
        });
        let end = Instant::now() + timeout;
        let mut timed_out = false;
        for _ in 0..2 {
            if rx.recv_timeout(end.saturating_duration_since(Instant::now())).is_err() {
                timed_out = true;
                // The child still holds its sockets open, so `pid` is still that child.
                unsafe {
                    libc::kill(self.pid, libc::SIGKILL);
                }
                break;
            }
        }
        let out = read_out.join().unwrap_or_default();
        let err = read_err.join().unwrap_or_default();
        anyhow::ensure!(!timed_out, "replay spine child {} timed out after {timeout:?}", self.pid);
        Ok((String::from_utf8_lossy(&out).into_owned(), String::from_utf8_lossy(&err).into_owned()))
    }
}

/// A started spine and the routing state of one `kernel_replay_modules_exec_pinned` run.
pub(super) struct SpineRouting {
    server: Mutex<Option<SpineServer>>,
    pub(super) plan: SpinePlan,
    /// Per-slice admission estimate of a fork (its own members' bytes, not the closure).
    pub(super) fork_est_mb: Vec<u64>,
    /// Estimated resident memory of the server, reserved while it runs.
    pub(super) spine_est_mb: u64,
    remaining: AtomicUsize,
    pub(super) jobs: usize,
}

impl SpineRouting {
    /// Plan and start the spine for `batches`, or `None` (classic replay) when nothing routes or
    /// the server does not come up.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn start(
        store_root: &Path,
        cfg: &crate::module_builder::ProjectConfig,
        lean_path_env: &str,
        batches: &[Vec<String>],
        budget_mb: u64,
        pinned_dir_raw_fd: Option<i32>,
        ready_timeout: Duration,
        lookup: impl Fn(&str) -> ModuleCost,
    ) -> Option<Self> {
        // The spine's estimated RSS may take `TURBO_LEAN_REPLAY_SPINE_PCT`% (default 50) of the
        // budget; invert `replay_slice_rss_estimate_mb` (512 MiB + 150% of the bytes).
        let spine_cap_mb = budget_mb.saturating_mul(pct_env("TURBO_LEAN_REPLAY_SPINE_PCT", 50)) / 100;
        let cap_bytes = spine_cap_mb.saturating_sub(512).saturating_mul(1024 * 1024) / 3 * 2;
        let own_bytes: Vec<u64> = batches
            .iter()
            .map(|b| {
                b.iter()
                    .map(|m| match lookup(m) {
                        ModuleCost::Known(_, bytes) => bytes,
                        _ => 0,
                    })
                    .sum()
            })
            .collect();
        let plan = plan_replay_spine_with(batches, cap_bytes, lookup)?;
        let spine_est_mb = replay_slice_rss_estimate_mb(plan.bytes);
        let routed = plan.eligible.iter().filter(|&&e| e).count();
        let jobs = std::env::var("TURBO_LEAN_REPLAY_SPINE_JOBS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
            .min(routed);
        let started = Instant::now();
        let server = match SpineServer::start(
            store_root,
            cfg,
            lean_path_env,
            &plan.roots,
            pinned_dir_raw_fd,
            Some(budget_mb),
            ready_timeout,
        ) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("[turbo-lean] kernel replay spine unavailable, replaying classically: {e:#}");
                return None;
            }
        };
        eprintln!(
            "[turbo-lean] kernel replay spine: {} root(s), {} MiB of .olean (estimate {spine_est_mb} MiB), ready in {:.1}s; {routed} of {} slice(s) routed, {jobs} fork job(s)",
            plan.roots.len(),
            plan.bytes / (1024 * 1024),
            started.elapsed().as_secs_f64(),
            batches.len()
        );
        Some(Self {
            server: Mutex::new(Some(server)),
            fork_est_mb: own_bytes.into_iter().map(replay_slice_rss_estimate_mb).collect(),
            plan,
            spine_est_mb,
            remaining: AtomicUsize::new(routed),
            jobs,
        })
    }

    pub(super) fn routes(&self, idx: usize) -> bool {
        self.plan.eligible.get(idx).copied().unwrap_or(false)
    }

    /// Replay one routed slice in a fork of the spine.
    pub(super) fn replay(&self, slice: &[String], timeout: Duration) -> SpineOutcome {
        let req = {
            let mut guard = self.server.lock().unwrap_or_else(|e| e.into_inner());
            let Some(server) = guard.as_mut() else {
                return SpineOutcome::Failed("replay spine server is not running".into());
            };
            match server.submit(slice) {
                Ok(req) => req,
                Err(e) => {
                    // A server that cannot fork is dropped: the rest replays classically.
                    *guard = None;
                    return SpineOutcome::Failed(format!("replay spine server failed: {e:#}"));
                }
            }
        };
        let outcome = match req.finish(timeout) {
            Ok((stdout, stderr)) => classify_spine_output(&stdout, &stderr, slice),
            Err(e) => SpineOutcome::Failed(format!("{e:#}")),
        };
        let guard = self.server.lock().unwrap_or_else(|e| e.into_inner());
        match (outcome, guard.as_ref()) {
            (SpineOutcome::Passed, Some(s)) if !s.poisoned.load(Ordering::SeqCst) => SpineOutcome::Passed,
            (SpineOutcome::Passed, _) => SpineOutcome::Failed("replay spine server panicked or stopped".into()),
            (other, _) => other,
        }
    }

    /// Account one finished routed slice; returns `true` when it was the last (the server stops).
    pub(super) fn finish_one(&self) -> bool {
        if self.remaining.fetch_sub(1, Ordering::SeqCst) == 1 {
            self.server.lock().unwrap_or_else(|e| e.into_inner()).take();
            return true;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn known(imps: &[&str], mb: u64) -> ModuleCost {
        ModuleCost::Known(imps.iter().map(|s| s.to_string()).collect(), mb * 1024 * 1024)
    }

    fn slices(s: &[&[&str]]) -> Vec<Vec<String>> {
        s.iter().map(|b| b.iter().map(|m| m.to_string()).collect()).collect()
    }

    /// A chain `A <- B <- C <- {D, E}` over the toolchain `Init`: the heaviest slices route over the
    /// largest spine that fits, slices inside that spine stay classic, and unknown costs never
    /// route.
    #[test]
    fn spine_plan_routes_heavy_slices_over_a_closed_spine() {
        let lookup = |m: &str| match m {
            "Init" => ModuleCost::Toolchain,
            "A" => known(&["Init"], 100),
            "B" => known(&["A"], 100),
            "C" => known(&["B"], 100),
            "D" | "E" => known(&["C"], 10),
            "U" => known(&["Missing"], 10),
            _ => ModuleCost::Unknown,
        };
        let mb = 1024 * 1024;
        let batches = slices(&[&["A"], &["B"], &["C"], &["D"], &["E"], &["U"]]);
        let plan = plan_replay_spine_with(&batches, 300 * mb, lookup).unwrap();
        assert_eq!(plan.eligible, [false, false, false, true, true, false]);
        assert_eq!(plan.roots, ["C"]);
        assert_eq!(plan.bytes, 300 * mb);
        // A smaller cap routes the slice just above the largest closure that fits.
        let plan = plan_replay_spine_with(&batches, 250 * mb, lookup).unwrap();
        assert_eq!(plan.eligible, [false, false, true, false, false, false]);
        assert_eq!((plan.roots.as_slice(), plan.bytes), (&["B".to_string()][..], 200 * mb));
        // A slice whose members are in its own frontier closure is never routed, and nothing fits
        // under a tiny cap.
        assert!(plan_replay_spine_with(&slices(&[&["B"]]), mb / 2, lookup).is_none());
        let plan = plan_replay_spine_with(&slices(&[&["B", "D"], &["E"]]), 300 * mb, lookup).unwrap();
        assert_eq!(plan.eligible, [false, true]);
    }

    #[test]
    fn spine_output_accepts_only_the_exact_clean_verdict() {
        let slice = ["M".to_string()];
        assert!(matches!(classify_spine_output("spine-replay ok\n", "", &slice), SpineOutcome::Passed));
        for (out, err) in [
            ("spine-replay ok\n", "PANIC at foo"),
            ("spine-replay ok\nspine-replay ok\n", ""),
            ("spine-replay ok", ""),
            ("", "uncaught exception: (kernel) declaration type mismatch"),
            ("spine-replay refused\ta\nb\n", ""),
        ] {
            assert!(matches!(classify_spine_output(out, err, &slice), SpineOutcome::Failed(_)), "{out:?} {err:?}");
        }
        assert!(matches!(
            classify_spine_output("spine-replay refused\t`M` is already in the spine\n", "", &slice),
            SpineOutcome::Refused(r) if r == "`M` is already in the spine"
        ));
    }

    /// Compiled fixture project `Sp` (lean v4.36.0): `Base <- Mid <- Top`, an unrelated `Extra`
    /// declaring `Sp.secret`, `Leak` (compiled against a `Base` that also declared `Sp.secret`, so
    /// its `.olean` imports `Base` but refers to `Sp.secret`), `Dup` (redeclares `Sp.secret`
    /// without importing `Extra`) and `Bad` (`False` by `True.intro`, compiled with
    /// `debug.skipKernelTC`). Returns `None` (skip) without a usable toolchain.
    struct SpFixture {
        tmp: PathBuf,
        cfg: crate::module_builder::ProjectConfig,
        lean_path_env: String,
        store_root: PathBuf,
    }

    impl Drop for SpFixture {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.tmp);
        }
    }

    fn sp_fixture(tag: &str) -> Option<SpFixture> {
        use std::fs;
        let tmp = std::env::temp_dir().join(format!("tl_spine_{tag}_{}_{}", std::process::id(), crate::pack::next_tmp_id()));
        let proj = tmp.join("proj");
        fs::create_dir_all(proj.join("Sp")).unwrap();
        fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        fs::write(
            proj.join("lakefile.toml"),
            "name = \"sp_pkg\"\ndefaultTargets = [\"Sp\"]\n[[lean_lib]]\nname = \"Sp\"\nroots = [\"Sp.Base\"]\n",
        )
        .unwrap();
        let base = "def baseVal : Nat := 1\ntheorem sp_base : baseVal = 1 := rfl\n";
        let sources = [
            ("Base", base.to_string()),
            ("Mid", "import Sp.Base\ntheorem sp_mid : baseVal + 1 = 2 := rfl\n".into()),
            ("Top", "import Sp.Mid\ntheorem sp_top : baseVal = 1 := sp_base\n".into()),
            ("Extra", "def Sp.secret : Nat := 5\n".into()),
            ("Dup", "def Sp.secret : Nat := 5\n".into()),
            ("Leak", "import Sp.Base\ntheorem sp_leak : Sp.secret = 5 := rfl\n".into()),
            (
                "Bad",
                include_str!("../../tests/fixtures/weakening-options/Bad.lean")
                    .replace("import Lean\n", "import Lean\nimport Sp.Base\nset_option debug.skipKernelTC true\n"),
            ),
        ];
        for (m, src) in &sources {
            fs::write(proj.join(format!("Sp/{m}.lean")), src).unwrap();
        }
        let Ok(cfg) = crate::module_builder::resolve_project_config(&proj) else {
            eprintln!("skipped: no usable Lean toolchain for the fixture project");
            let _ = fs::remove_dir_all(&tmp);
            return None;
        };
        let tc = cfg.toolchain_lib_lean.to_string_lossy().to_string();
        let olean_dir = proj.join(".lake/build/lib/lean/Sp");
        // The `Base` that `Leak` is compiled against also declares `Sp.secret`.
        let fat = tmp.join("fat");
        fs::create_dir_all(fat.join("Sp")).unwrap();
        fs::write(fat.join("Sp/Base.lean"), format!("{base}def Sp.secret : Nat := 5\n")).unwrap();
        let fat_out = tmp.join("fat_out");
        super::super::tests::compile_fixture_olean(&cfg, &fat, "Sp/Base.lean", &fat_out.join("Sp/Base.olean"), &tc);
        super::super::tests::compile_fixture_olean(
            &cfg,
            &proj,
            "Sp/Leak.lean",
            &olean_dir.join("Leak.olean"),
            &format!("{}:{tc}", fat_out.display()),
        );
        let (lean_path_env, _) = crate::module_builder::build_lean_search_path(&cfg, true);
        for m in ["Base", "Extra", "Dup", "Mid", "Top", "Bad"] {
            super::super::tests::compile_fixture_olean(
                &cfg,
                &proj,
                &format!("Sp/{m}.lean"),
                &olean_dir.join(format!("{m}.olean")),
                &lean_path_env,
            );
        }
        let store_root = tmp.join("store");
        fs::create_dir_all(&store_root).unwrap();
        Some(SpFixture { tmp, cfg, lean_path_env, store_root })
    }

    fn names(ms: &[&str]) -> Vec<String> {
        ms.iter().map(|m| m.to_string()).collect()
    }

    fn start(fx: &SpFixture, roots: &[&str]) -> SpineServer {
        SpineServer::start(&fx.store_root, &fx.cfg, &fx.lean_path_env, &names(roots), None, None, Duration::from_secs(300))
            .expect("spine server starts")
    }

    fn ask(server: &mut SpineServer, slice: &[&str]) -> SpineOutcome {
        let slice = names(slice);
        let (out, err) = server.submit(&slice).unwrap().finish(Duration::from_secs(300)).unwrap();
        classify_spine_output(&out, &err, &slice)
    }

    fn failed_with(o: SpineOutcome, needle: &str) {
        match o {
            SpineOutcome::Failed(e) => assert!(e.contains(needle), "missing {needle:?} in: {e}"),
            other => panic!("expected a failure containing {needle:?}, got {other:?}"),
        }
    }

    fn refused_with(o: SpineOutcome, needle: &str) {
        match o {
            SpineOutcome::Refused(r) => assert!(r.contains(needle), "missing {needle:?} in: {r}"),
            other => panic!("expected a refusal containing {needle:?}, got {other:?}"),
        }
    }

    /// The worker's spine server end to end: valid chains pass (one server, concurrent forks,
    /// also after failed children); (a) an import outside the spine and (c) a module already in
    /// the spine are refused; (b) a reference outside the module's own import closure (`Leak`
    /// replayed against a spine that also holds `Extra`) and a redeclaration of a constant owned
    /// by a spine module outside the closure (`Dup`) fail; the forged `Bad` fails in the kernel.
    #[test]
    fn spine_server_soundness_checks_end_to_end() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let Some(fx) = sp_fixture("server") else { return };

        let mut server = start(&fx, &["Sp.Base"]);
        assert!(matches!(ask(&mut server, &["Sp.Mid"]), SpineOutcome::Passed));
        assert!(matches!(ask(&mut server, &["Sp.Mid", "Sp.Top"]), SpineOutcome::Passed));
        refused_with(ask(&mut server, &["Sp.Base"]), "`Sp.Base` is already in the spine");
        refused_with(ask(&mut server, &["Sp.Mid", "Sp.Base"]), "`Sp.Base` is already in the spine");
        refused_with(ask(&mut server, &["Sp.Top"]), "`Sp.Top` imports `Sp.Mid`, which is outside the spine");
        let reqs: Vec<_> = (0..3).map(|_| server.submit(&names(&["Sp.Mid", "Sp.Top"])).unwrap()).collect();
        for req in reqs {
            let (out, err) = req.finish(Duration::from_secs(300)).unwrap();
            assert!(matches!(classify_spine_output(&out, &err, &names(&["Sp.Mid"])), SpineOutcome::Passed), "{out:?} {err:?}");
        }
        drop(server);

        let mut server = start(&fx, &["Sp.Base", "Sp.Extra"]);
        failed_with(
            ask(&mut server, &["Sp.Leak"]),
            "`sp_leak` in `Sp.Leak` refers to `Sp.secret`, which is outside the import closure of `Sp.Leak`",
        );
        failed_with(
            ask(&mut server, &["Sp.Dup"]),
            "`Sp.Dup` declares `Sp.secret`, which a spine module outside the import closure of `Sp.Dup` also declares",
        );
        assert!(matches!(ask(&mut server, &["Sp.Mid"]), SpineOutcome::Passed), "a server survives failed children");
        drop(server);
        // Without check (b) `Leak` would pass against that spine; its own closure rejects it.
        let classic = super::super::kernel_replay_modules_exec_pinned(
            &fx.store_root, &fx.cfg, &names(&["Sp.Leak"]), &fx.lean_path_env, &[], false, None, None,
        );
        assert!(format!("{:#}", classic.expect_err("classic replay rejects Leak")).contains("Sp.secret"));

        let mut server = start(&fx, &["Sp.Base", "Lean"]);
        failed_with(ask(&mut server, &["Sp.Bad"]), "(kernel) declaration type mismatch");
        assert!(matches!(ask(&mut server, &["Sp.Mid"]), SpineOutcome::Passed));
    }

    /// `kernel_replay_modules_exec_pinned` with `TURBO_LEAN_REPLAY_SPINE=1`: the routed slice
    /// replays in a fork (no classic child for it) and is recorded like a classic one; a forged
    /// routed slice falls back to the classic child, whose diagnostics fail the run; a spine
    /// server that does not start leaves everything to classic children.
    #[test]
    fn spine_routing_and_classic_fallback_end_to_end() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let _bwrap_guard = crate::module_builder::BWRAP_TEST_ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let Some(fx) = sp_fixture("route") else { return };
        let keys = [
            "TURBO_LEAN_REPLAY_SPINE",
            "TURBO_LEAN_MAX_MEMORY_MB",
            "TURBO_LEAN_REPLAY_CLOSURE_BATCH_SIZE",
            "TURBO_LEAN_REPLAY_JOBS",
        ];
        struct Restore(Vec<(&'static str, Option<std::ffi::OsString>)>);
        impl Drop for Restore {
            fn drop(&mut self) {
                for (k, v) in &self.0 {
                    match v {
                        Some(v) => std::env::set_var(k, v),
                        None => std::env::remove_var(k),
                    }
                }
            }
        }
        let _restore = Restore(keys.iter().map(|k| (*k, std::env::var_os(k))).collect());
        for (k, v) in keys.iter().zip(["1", "8192", "1", "4"]) {
            std::env::set_var(k, v);
        }
        // An argv log in front of the worker; while `no_spine` exists the spine server exits.
        let worker = super::super::ensure_zygote_binary_at(
            &fx.store_root,
            &fx.cfg.lean_bin,
            &super::super::build_auditor_bootstrap_env(&fx.cfg),
        )
        .unwrap();
        assert_eq!(worker.parent(), Some(fx.store_root.join("fastcheck_bins").as_path()));
        let (log, no_spine, real) = (fx.tmp.join("argv.log"), fx.tmp.join("no_spine"), worker.with_extension("real"));
        std::fs::rename(&worker, &real).unwrap();
        super::super::install_test_worker(
            &worker,
            &format!(
                "#!/bin/sh\nprintf '%s\\n' \"$*\" >> '{log}'\nif [ \"$1\" = --kernel-replay-spine-server ] && [ -e '{ns}' ]; then exit 3; fi\nexec '{real}' \"$@\"\n",
                log = log.display(),
                ns = no_spine.display(),
                real = real.display()
            ),
        );
        let run = |mods: &[&str]| -> (Result<()>, Vec<String>, Vec<String>) {
            std::fs::write(&log, "").unwrap();
            let mut recorded = Vec::new();
            let res = super::super::kernel_replay_modules_exec_pinned(
                &fx.store_root,
                &fx.cfg,
                &names(mods),
                &fx.lean_path_env,
                &[],
                false,
                None,
                Some(&mut |s: &[String]| {
                    recorded.extend(s.iter().cloned());
                    Ok(())
                }),
            );
            let mut argv: Vec<String> = std::fs::read_to_string(&log).unwrap().lines().map(str::to_string).collect();
            argv.sort();
            recorded.sort();
            (res, argv, recorded)
        };

        // `Top` is routed over the spine `Mid` (closure `Base`, `Init`); `Base` and `Mid` are in
        // that spine and replay classically. Every slice is recorded.
        let (res, argv, recorded) = run(&["Sp.Base", "Sp.Mid", "Sp.Top"]);
        res.expect("a sound closure replays");
        assert_eq!(
            argv,
            [
                "--kernel-replay-module Sp.Base",
                "--kernel-replay-module Sp.Mid",
                "--kernel-replay-spine-server Sp.Mid",
            ]
        );
        assert_eq!(recorded, names(&["Sp.Base", "Sp.Mid", "Sp.Top"]));

        // The forged `Bad` is routed (its closure `Base`, `Lean` joins the spine), fails in the
        // fork, and its classic child then fails the run with the classic diagnostics.
        let (res, argv, recorded) = run(&["Sp.Base", "Sp.Mid", "Sp.Top", "Sp.Bad"]);
        let err = format!("{:#}", res.expect_err("a forged module fails the replay"));
        for needle in ["independent kernel re-check of `Sp.Bad`", "(kernel) declaration type mismatch"] {
            assert!(err.contains(needle), "missing {needle:?} in: {err}");
        }
        assert!(argv.contains(&"--kernel-replay-spine-server Lean Sp.Mid".to_string()), "{argv:?}");
        assert!(argv.contains(&"--kernel-replay-module Sp.Bad".to_string()), "{argv:?}");
        assert!(!argv.contains(&"--kernel-replay-module Sp.Top".to_string()), "{argv:?}");
        assert!(!recorded.contains(&"Sp.Bad".to_string()), "{recorded:?}");

        // No spine server: every slice replays in a classic child.
        std::fs::write(&no_spine, "").unwrap();
        let (res, argv, recorded) = run(&["Sp.Base", "Sp.Mid", "Sp.Top"]);
        res.expect("classic replay without a spine");
        assert!(argv.contains(&"--kernel-replay-module Sp.Top".to_string()), "{argv:?}");
        assert_eq!(recorded, names(&["Sp.Base", "Sp.Mid", "Sp.Top"]));
    }
}
