//! EXP-C04 H-C4c: CoW-forked spine replay (opt-in `TURBO_LEAN_REPLAY_SPINE=1`, Linux only).
//!
//! Classic independent replay starts one `--kernel-replay-closure` child per slice, and each child
//! deserializes its whole frontier closure privately. Here one `--kernel-replay-spine-server`
//! imports a spine (an import-closed module set below the routed slices) once, and every routed
//! slice is replayed in a `fork()` of it that shares the spine copy-on-write. The worker enforces
//! the soundness checks (`replaySliceAgainstSpine` in `ZygoteWorker.lean`); this side only ever
//! accepts the exact verdict `spine-replay ok` with completely read clean diagnostics from a child
//! the server reaped with wait status 0. Anything else (refusal, kernel error, crash, abnormal
//! exit, read error, timeout, dead server) falls back to the classic child for that slice, so
//! authority is never recorded without a passing replay. Every request is bounded by one deadline;
//! a child is only ever killed through the server that has not yet reaped it.

use super::audit::{check_module_diagnostics, kernel_reader_command, replay_slice_rss_estimate_mb, ModuleCost};
use anyhow::Result;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{BufRead, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

const VERDICT_OK: &str = "spine-replay ok";
const VERDICT_REFUSED: &str = "spine-replay refused\t";
/// Bound on one control exchange with the server and on a forked child connecting its channels
/// (right after `fork()`); only a lost child or a stuck server reaches it.
const CONTROL_TIMEOUT: Duration = Duration::from_secs(60);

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


fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// A counting semaphore that records its peak (C04-09): at most `cap` permits are held at once.
pub(super) struct Permits {
    cap: usize,
    /// (held, peak held)
    state: Mutex<(usize, usize)>,
    cv: Condvar,
}

pub(super) struct Permit<'a>(&'a Permits);

impl Permits {
    pub(super) fn new(cap: usize) -> Self {
        Self { cap: cap.max(1), state: Mutex::new((0, 0)), cv: Condvar::new() }
    }

    pub(super) fn acquire(&self) -> Permit<'_> {
        let mut g = lock(&self.state);
        while g.0 >= self.cap {
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
        g.0 += 1;
        g.1 = g.1.max(g.0);
        Permit(self)
    }

    pub(super) fn peak(&self) -> usize {
        lock(&self.state).1
    }
}

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        lock(&self.0.state).0 -= 1;
        self.0.cv.notify_one();
    }
}

/// `poll(2)` until one of `fds` is ready (`Ok(true)`) or `limit` passes (`Ok(false)`).
fn poll_until(fds: &mut [libc::pollfd], limit: Instant) -> Result<bool> {
    loop {
        let left = limit.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Ok(false);
        }
        let ms = left.as_millis().clamp(1, 1000) as libc::c_int;
        match unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, ms) } {
            r if r > 0 => return Ok(true),
            0 => {}
            _ => {
                let e = std::io::Error::last_os_error();
                if e.kind() != ErrorKind::Interrupted {
                    return Err(e.into());
                }
            }
        }
    }
}

fn set_nonblocking(fd: std::os::fd::RawFd) -> Result<()> {
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    anyhow::ensure!(
        flags >= 0 && unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } >= 0,
        "cannot make fd {fd} non-blocking: {}",
        std::io::Error::last_os_error()
    );
    Ok(())
}

/// `true` once `pid` (our child) has exited, without reaping it: its zombie keeps the
/// process-group id reserved until the group has been signalled.
fn exited_unreaped(pid: i32) -> bool {
    let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
    let r = unsafe {
        libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, libc::WEXITED | libc::WNOHANG | libc::WNOWAIT)
    };
    r != 0 || unsafe { info.si_pid() } != 0
}

/// One running `--kernel-replay-spine-server`. Every control exchange (one request line, one reply
/// line) is bounded by a deadline; a server that misses one is stopped, never reused.
pub(super) struct SpineServer {
    child: std::process::Child,
    stdin: Option<std::process::ChildStdin>,
    lines: std::sync::mpsc::Receiver<String>,
    poisoned: Arc<AtomicBool>,
    stderr_tail: Arc<Mutex<String>>,
    dir: PathBuf,
    next: u64,
    /// Bound on one control exchange and on a forked child connecting its channels.
    control_timeout: Duration,
    stopped: bool,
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
            .env("LEAN_ABORT_ON_PANIC", "1");
        Self::spawn(cmd, pinned, ready_timeout, CONTROL_TIMEOUT)
    }

    /// Spawn `cmd` as a spine server (its own process group) and wait for `spine-ready`.
    fn spawn(
        mut cmd: std::process::Command,
        pinned: Option<std::os::fd::OwnedFd>,
        ready_timeout: Duration,
        control_timeout: Duration,
    ) -> Result<Self> {
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::DirBuilderExt;
        use std::os::unix::process::CommandExt;
        cmd.process_group(0)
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
                let mut t = lock(&tail);
                if t.len() < 64 * 1024 {
                    t.push_str(&line);
                    t.push('\n');
                }
            }
        });
        let stdin = child.stdin.take();
        let mut server = Self {
            child,
            stdin,
            lines,
            poisoned,
            stderr_tail,
            dir,
            next: 0,
            control_timeout,
            stopped: false,
            _pinned: pinned,
        };
        // A server that stops reading its commands must not block a request past its deadline.
        let nonblocking = server.stdin.as_ref().map_or(Ok(()), |s| set_nonblocking(s.as_raw_fd()));
        match (nonblocking, server.lines.recv_timeout(ready_timeout)) {
            (Ok(()), Ok(l)) if l.starts_with("spine-ready ") && !server.poisoned.load(Ordering::SeqCst) => Ok(server),
            (nb, other) => {
                server.shutdown();
                let tail = lock(&server.stderr_tail).clone();
                anyhow::bail!("replay spine server did not start ({nb:?}, {other:?}): {}", tail.trim())
            }
        }
    }

    /// One control exchange: write `line` and read its one reply line, both by `deadline` (at most
    /// `control_timeout` from now). Fails once the server has panicked.
    fn command(&mut self, line: &str, deadline: Instant) -> Result<String> {
        use std::os::fd::AsRawFd;
        // D04-02: an exchange never starts after its request's deadline.
        anyhow::ensure!(
            Instant::now() < deadline,
            "replay spine request deadline expired before `{}`",
            line.split('\t').next().unwrap_or(line)
        );
        let deadline = deadline.min(Instant::now() + self.control_timeout);
        let stdin = self.stdin.as_mut().ok_or_else(|| anyhow::anyhow!("replay spine server stopped"))?;
        let mut buf = format!("{line}\n").into_bytes();
        while !buf.is_empty() {
            match stdin.write(&buf) {
                Ok(0) => anyhow::bail!("replay spine server closed its control pipe"),
                Ok(n) => drop(buf.drain(..n)),
                Err(e) if e.kind() == ErrorKind::Interrupted => {}
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    let mut pfd = [libc::pollfd { fd: stdin.as_raw_fd(), events: libc::POLLOUT, revents: 0 }];
                    anyhow::ensure!(poll_until(&mut pfd, deadline)?, "replay spine server stopped reading commands");
                }
                Err(e) => anyhow::bail!("replay spine server control pipe: {e}"),
            }
        }
        let op = line.split('\t').next().unwrap_or_default();
        let reply = self
            .lines
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|e| anyhow::anyhow!("replay spine server did not answer `{op}`: {e}"))?;
        anyhow::ensure!(!self.poisoned.load(Ordering::SeqCst), "replay spine server panicked");
        Ok(reply)
    }

    /// Ask the server to fork a child for `slice`; the returned request owns the child's channels.
    fn submit(&mut self, slice: &[String], deadline: Instant) -> Result<SpineRequest> {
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
        let mut req = SpineRequest {
            pid: 0,
            out,
            err,
            paths: [out_path, err_path],
            connect_by: Instant::now() + self.control_timeout,
        };
        let reply = self.command(&format!("replay\t{}\t{}", req.paths[0].display(), slice.join("\t")), deadline)?;
        req.pid = reply
            .strip_prefix("forked ")
            .and_then(|p| p.trim().parse::<i32>().ok())
            .filter(|&p| p > 0)
            .ok_or_else(|| anyhow::anyhow!("replay spine server answered {reply:?}"))?;
        Ok(req)
    }

    /// The raw wait status of forked child `pid` once the server has reaped it (`None` while it
    /// runs); `kill` first has the server `SIGKILL` it (the server only signals children it has not
    /// reaped, so never a reused PID).
    fn child_status(&mut self, pid: i32, kill: bool, deadline: Instant) -> Result<Option<i32>> {
        let op = if kill { "kill" } else { "status" };
        let reply = self.command(&format!("{op}\t{pid}"), deadline)?;
        let w: Vec<&str> = reply.split(' ').collect();
        match w.as_slice() {
            ["running", p] if p.parse() == Ok(pid) => Ok(None),
            ["exited", p, st] if p.parse() == Ok(pid) => Ok(Some(st.parse::<u32>()? as i32)),
            _ => anyhow::bail!("replay spine server answered {reply:?} to `{op} {pid}`"),
        }
    }

    /// Idempotent: close the control pipe, give the server 2 s to exit, then `SIGKILL` its process
    /// group (every fork) before reaping it, so the group id cannot have been reused.
    fn shutdown(&mut self) {
        if std::mem::replace(&mut self.stopped, true) {
            return;
        }
        self.stdin.take();
        let pid = self.child.id() as i32;
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline && !exited_unreaped(pid) {
            std::thread::sleep(Duration::from_millis(10));
        }
        unsafe {
            libc::kill(-pid, libc::SIGKILL);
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
    /// The child must have connected both channels by then.
    connect_by: Instant,
}

impl Drop for SpineRequest {
    fn drop(&mut self) {
        for p in &self.paths {
            let _ = std::fs::remove_file(p);
        }
    }
}

/// Cap on one captured channel of a forked child.
const MAX_CHANNEL_BYTES: usize = 16 << 20;

impl SpineRequest {
    /// Accept and read the child's stdout and stderr until both reach EOF, all by `deadline`, on
    /// this thread (nothing to join). Any accept or read error, a missing connection or an
    /// unfinished channel is an error, never a short capture.
    fn collect(&self, deadline: Instant) -> Result<[Vec<u8>; 2]> {
        use std::os::fd::AsRawFd;
        let listeners = [&self.out, &self.err];
        let mut streams: [Option<std::os::unix::net::UnixStream>; 2] = [None, None];
        let mut bufs = [Vec::new(), Vec::new()];
        let mut done = [false; 2];
        let mut chunk = vec![0u8; 64 * 1024];
        while !(done[0] && done[1]) {
            let connected = streams.iter().all(Option::is_some);
            let limit = if connected { deadline } else { deadline.min(self.connect_by) };
            let mut fds: Vec<(usize, libc::pollfd)> = (0..2)
                .filter(|&i| !done[i])
                .map(|i| {
                    let fd = streams[i].as_ref().map_or_else(|| listeners[i].as_raw_fd(), |s| s.as_raw_fd());
                    (i, libc::pollfd { fd, events: libc::POLLIN, revents: 0 })
                })
                .collect();
            let mut pfds: Vec<libc::pollfd> = fds.iter().map(|f| f.1).collect();
            if !poll_until(&mut pfds, limit)? {
                anyhow::ensure!(
                    connected,
                    "replay spine child {} did not connect its {} channel(s)",
                    self.pid,
                    if streams[0].is_none() { "stdout" } else { "stderr" }
                );
                anyhow::bail!("replay spine child {} timed out", self.pid);
            }
            for (f, p) in fds.iter_mut().zip(&pfds) {
                f.1.revents = p.revents;
            }
            for (i, pfd) in fds {
                if pfd.revents == 0 {
                    continue;
                }
                let Some(stream) = streams[i].as_mut() else {
                    match listeners[i].accept() {
                        Ok((s, _)) => {
                            s.set_nonblocking(true)?;
                            streams[i] = Some(s);
                        }
                        Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
                        Err(e) => anyhow::bail!("replay spine child {}: accept failed: {e}", self.pid),
                    }
                    continue;
                };
                loop {
                    match stream.read(&mut chunk) {
                        Ok(0) => {
                            done[i] = true;
                            break;
                        }
                        Ok(n) => {
                            bufs[i].extend_from_slice(&chunk[..n]);
                            anyhow::ensure!(
                                bufs[i].len() <= MAX_CHANNEL_BYTES,
                                "replay spine child {} wrote more than {MAX_CHANNEL_BYTES} bytes",
                                self.pid
                            );
                        }
                        Err(e) if e.kind() == ErrorKind::WouldBlock => break,
                        Err(e) if e.kind() == ErrorKind::Interrupted => {}
                        Err(e) => anyhow::bail!("replay spine child {}: reading its output failed: {e}", self.pid),
                    }
                }
            }
        }
        Ok(bufs)
    }
}

/// Bound on reaping a child after the server was told to kill it.
const REAP_GRACE: Duration = Duration::from_secs(10);

/// A spine server and the permits of its live forks. A slice passes only when (C04-04) both
/// channels were read completely, the output is the exact clean verdict, and the server reaped
/// the child with wait status 0; and (C04-09) at most `jobs` forks are alive at once: a permit is
/// held from the fork request until the server reported the child reaped, or was stopped.
pub(super) struct SpineForks {
    server: Mutex<Option<SpineServer>>,
    pub(super) permits: Permits,
}

impl SpineForks {
    pub(super) fn new(server: SpineServer, jobs: usize) -> Self {
        Self { server: Mutex::new(Some(server)), permits: Permits::new(jobs) }
    }

    /// Run `f` on the running server; a server whose exchange fails is stopped (the rest replays
    /// classically).
    fn with_server<T>(&self, f: impl FnOnce(&mut SpineServer) -> Result<T>) -> Result<T> {
        let mut guard = lock(&self.server);
        let server = guard.as_mut().ok_or_else(|| anyhow::anyhow!("replay spine server is not running"))?;
        let res = f(server);
        if res.is_err() {
            *guard = None;
        }
        res
    }

    /// Stop the server (and every fork); `true` when it was running.
    pub(super) fn stop(&self) -> bool {
        lock(&self.server).take().is_some()
    }

    /// Replay one slice in a fork of the spine, everything bounded by `timeout`.
    pub(super) fn replay(&self, slice: &[String], timeout: Duration) -> SpineOutcome {
        // D04-02: the request deadline starts before the permit wait, so waiting counts too.
        let deadline = Instant::now() + timeout;
        let _permit = self.permits.acquire();
        let req = match self.with_server(|s| s.submit(slice, deadline)) {
            Ok(req) => req,
            Err(e) => return SpineOutcome::Failed(format!("replay spine server failed: {e:#}")),
        };
        match self.confirm(&req, slice, deadline) {
            Ok(outcome) => outcome,
            Err(e) => {
                self.abort(req.pid);
                SpineOutcome::Failed(format!("{e:#}"))
            }
        }
    }

    fn confirm(&self, req: &SpineRequest, slice: &[String], deadline: Instant) -> Result<SpineOutcome> {
        let [out, err] = req.collect(deadline)?;
        let status = self.wait_exit(req.pid, deadline)?;
        let (stdout, stderr) = (String::from_utf8_lossy(&out), String::from_utf8_lossy(&err));
        Ok(match classify_spine_output(&stdout, &stderr, slice) {
            SpineOutcome::Passed if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == 0) => {
                SpineOutcome::Failed(format!(
                    "replay spine child {} printed `{VERDICT_OK}` but ended with wait status {status:#x}: {}",
                    req.pid,
                    stderr.trim()
                ))
            }
            other => other,
        })
    }

    /// Poll the server until it has reaped `pid`; the raw wait status.
    fn wait_exit(&self, pid: i32, deadline: Instant) -> Result<i32> {
        let mut nap = Duration::from_millis(1);
        loop {
            if let Some(status) = self.with_server(|s| s.child_status(pid, false, deadline))? {
                return Ok(status);
            }
            anyhow::ensure!(Instant::now() + nap < deadline, "replay spine child {pid} did not exit in time");
            std::thread::sleep(nap);
            nap = (nap * 2).min(Duration::from_millis(50));
        }
    }

    /// Have the server kill and reap an unconfirmed child; a server that cannot within
    /// `REAP_GRACE` is stopped, which kills its whole process group.
    fn abort(&self, pid: i32) {
        let grace = Instant::now() + REAP_GRACE;
        let mut kill = true;
        loop {
            match self.with_server(|s| s.child_status(pid, kill, grace)) {
                Ok(Some(_)) => return,
                Ok(None) if Instant::now() < grace => {
                    kill = false;
                    std::thread::sleep(Duration::from_millis(5));
                }
                _ => {
                    self.stop();
                    return;
                }
            }
        }
    }
}

/// `TURBO_LEAN_REPLAY_SPINE_JOBS` (default: available parallelism): the most spine forks alive at
/// once, never more than the routed slices.
pub(super) fn spine_fork_jobs(routed: usize) -> usize {
    std::env::var("TURBO_LEAN_REPLAY_SPINE_JOBS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(4, |n| n.get()))
        .min(routed)
        .max(1)
}

/// A started spine and the routing state of one `kernel_replay_modules_exec_pinned` run.
pub(super) struct SpineRouting {
    forks: SpineForks,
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
        server_rlimit_mb: Option<u64>,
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
        let jobs = spine_fork_jobs(routed);
        let started = Instant::now();
        let server = match SpineServer::start(
            store_root,
            cfg,
            lean_path_env,
            &plan.roots,
            pinned_dir_raw_fd,
            server_rlimit_mb,
            ready_timeout,
        ) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("[turbo-lean] kernel replay spine unavailable, replaying classically: {e:#}");
                return None;
            }
        };
        eprintln!(
            "[turbo-lean] kernel replay spine: {} root(s), {} MiB of .olean (estimate {spine_est_mb} MiB), ready in {:.1}s; {routed} of {} slice(s) routed, at most {jobs} live fork(s)",
            plan.roots.len(),
            plan.bytes / (1024 * 1024),
            started.elapsed().as_secs_f64(),
            batches.len()
        );
        Some(Self {
            forks: SpineForks::new(server, jobs),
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
        self.forks.replay(slice, timeout)
    }

    /// Account one finished routed slice; `true` when it was the last.
    pub(super) fn finish_one(&self) -> bool {
        self.remaining.fetch_sub(1, Ordering::SeqCst) == 1
    }

    /// Stop the spine server (later routed slices replay classically); `true` for the call that
    /// stopped it, which reports the peak fork concurrency.
    pub(super) fn retire(&self, why: &str) -> bool {
        let stopped = self.forks.stop();
        if stopped {
            eprintln!(
                "[turbo-lean] kernel replay spine stopped ({why}); peak {} of at most {} live fork(s)",
                self.forks.permits.peak(),
                self.jobs
            );
        }
        stopped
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

    /// A stand-in spine server speaking the worker's protocol, whose children act out the first
    /// module name: `ok`, `sleep` (`ok` after 300 ms), `ok-exit3` / `ok-abort` (`ok`, then exit 3 /
    /// `SIGABRT`), `noconnect`, `stdout-only`, `hang` (connects both channels, never ends);
    /// `die-server` ends the server. It records the peak of forked-but-unreported children in
    /// `argv[1]` and every killed PID in `argv[2]`.
    const FAKE_SPINE_SERVER: &str = r#"
import os, sys, socket, time, signal
peak_file, kill_file = sys.argv[1], sys.argv[2]
def out(line):
    sys.stdout.write(line + "\n"); sys.stdout.flush()
def connect(path, fd):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); s.connect(path); os.dup2(s.fileno(), fd); s.close()
def child(path, mode):
    if mode == "noconnect": time.sleep(3600)
    connect(path, 1)
    if mode == "stdout-only": time.sleep(3600)
    connect(path + ".err", 2)
    if mode == "hang": time.sleep(3600)
    if mode == "sleep": time.sleep(0.3)
    os.write(1, b"spine-replay ok\n")
    if mode == "ok-abort": os.kill(os.getpid(), signal.SIGABRT)
    os._exit(3 if mode == "ok-exit3" else 0)
clones, peak = set(), 0
out("spine-ready 1")
while True:
    line = sys.stdin.readline()
    if not line: break
    parts = line.rstrip("\n").split("\t")
    if parts[0] == "replay" and len(parts) >= 3:
        if parts[2] == "die-server": os._exit(7)
        pid = os.fork()
        if pid == 0:
            try: child(parts[1], parts[2])
            finally: os._exit(1)
        clones.add(pid); peak = max(peak, len(clones))
        open(peak_file, "w").write(str(peak))
        out("forked %d" % pid)
    elif len(parts) == 2 and parts[0] in ("status", "kill") and parts[1].isdigit() and int(parts[1]) in clones:
        pid = int(parts[1])
        if parts[0] == "kill":
            os.kill(pid, signal.SIGKILL); open(kill_file, "a").write("%d\n" % pid)
        r, st = os.waitpid(pid, os.WNOHANG)
        if r == 0: out("running %d" % pid)
        else: clones.discard(pid); out("exited %d %d" % (pid, st))
    else:
        out("unknown " + parts[-1])
"#;

    struct FakeSpine {
        tmp: PathBuf,
        forks: SpineForks,
    }

    impl Drop for FakeSpine {
        fn drop(&mut self) {
            self.forks.stop();
            let _ = std::fs::remove_dir_all(&self.tmp);
        }
    }

    impl FakeSpine {
        /// `None` (skip) without `python3`.
        fn start(jobs: usize) -> Option<Self> {
            let path = std::env::var_os("PATH").unwrap_or_default();
            let Some(python) = std::env::split_paths(&path).map(|d| d.join("python3")).find(|p| p.is_file()) else {
                eprintln!("skipped: no python3 for the fake spine server");
                return None;
            };
            let tmp = std::env::temp_dir().join(format!("tl_fake_spine_{}_{}", std::process::id(), crate::pack::next_tmp_id()));
            std::fs::create_dir_all(&tmp).unwrap();
            std::fs::write(tmp.join("server.py"), FAKE_SPINE_SERVER).unwrap();
            let mut cmd = std::process::Command::new(python);
            cmd.arg("-I").arg(tmp.join("server.py")).arg(tmp.join("peak")).arg(tmp.join("killed"));
            let server = SpineServer::spawn(cmd, None, Duration::from_secs(30), Duration::from_secs(5)).expect("fake server");
            Some(Self { tmp, forks: SpineForks::new(server, jobs) })
        }

        fn ask(&self, mode: &str, timeout: Duration) -> SpineOutcome {
            self.forks.replay(&[mode.to_string()], timeout)
        }

        fn read(&self, name: &str) -> String {
            std::fs::read_to_string(self.tmp.join(name)).unwrap_or_default()
        }
    }

    /// C04-04/C04-06: `spine-replay ok` passes only with a clean, server-confirmed exit; a child
    /// that never connects, connects only stdout, or hangs fails within its bound, is killed and
    /// reaped by the server, and the server keeps serving.
    #[test]
    fn spine_fault_injection_requires_clean_exit_and_bounds_every_request() {
        let Some(fake) = FakeSpine::start(4) else { return };
        let long = Duration::from_secs(60);
        assert!(matches!(fake.ask("ok", long), SpineOutcome::Passed));
        failed_with(fake.ask("ok-exit3", long), "printed `spine-replay ok` but ended with wait status 0x300");
        failed_with(fake.ask("ok-abort", long), "printed `spine-replay ok` but ended with wait status");
        assert!(fake.read("killed").is_empty(), "nothing was killed so far");
        for (mode, timeout, needle, bound) in [
            ("noconnect", long, "did not connect its stdout channel", 5),
            ("stdout-only", long, "did not connect its stderr channel", 5),
            ("hang", Duration::from_secs(1), "timed out", 1),
        ] {
            let t = Instant::now();
            failed_with(fake.ask(mode, timeout), needle);
            let took = t.elapsed();
            assert!(took >= Duration::from_secs(bound) && took < Duration::from_secs(bound + 10), "{mode}: {took:?}");
        }
        assert_eq!(fake.read("killed").lines().count(), 3, "each stuck child is killed through the server");
        assert!(matches!(fake.ask("ok", long), SpineOutcome::Passed), "the server stays healthy");
        assert!(fake.forks.stop(), "still running");
        failed_with(fake.ask("ok", long), "not running");
    }

    /// C04-09: `TURBO_LEAN_REPLAY_SPINE_JOBS` bounds the live forks (forked, not yet reaped).
    #[test]
    fn spine_jobs_bound_live_forks() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let prev = std::env::var_os("TURBO_LEAN_REPLAY_SPINE_JOBS");
        std::env::set_var("TURBO_LEAN_REPLAY_SPINE_JOBS", "2");
        let (two, capped) = (spine_fork_jobs(10), spine_fork_jobs(1));
        std::env::set_var("TURBO_LEAN_REPLAY_SPINE_JOBS", "0");
        let fallback = spine_fork_jobs(1);
        match prev {
            Some(v) => std::env::set_var("TURBO_LEAN_REPLAY_SPINE_JOBS", v),
            None => std::env::remove_var("TURBO_LEAN_REPLAY_SPINE_JOBS"),
        }
        assert_eq!((two, capped, fallback), (2, 1, 1));
        let Some(fake) = FakeSpine::start(two) else { return };
        std::thread::scope(|s| {
            let hs: Vec<_> = (0..6).map(|_| s.spawn(|| fake.ask("sleep", Duration::from_secs(60)))).collect();
            for h in hs {
                let o = h.join().unwrap();
                assert!(matches!(o, SpineOutcome::Passed), "{o:?}");
            }
        });
        assert_eq!(fake.read("peak"), "2", "live forks seen by the server");
        assert_eq!(fake.forks.permits.peak(), 2);
    }

    /// C04-06: a server that dies with requests pending fails all of them promptly (its process
    /// group, with every fork, is killed), and later requests fail without it.
    #[test]
    fn spine_server_death_fails_every_pending_request() {
        let Some(fake) = FakeSpine::start(4) else { return };
        let t = Instant::now();
        std::thread::scope(|s| {
            let hangs: Vec<_> = (0..2).map(|_| s.spawn(|| fake.ask("hang", Duration::from_secs(120)))).collect();
            while fake.read("peak") != "2" {
                std::thread::sleep(Duration::from_millis(10));
            }
            failed_with(fake.ask("die-server", Duration::from_secs(120)), "replay spine server failed");
            for h in hangs {
                failed_with(h.join().unwrap(), "");
            }
        });
        assert!(t.elapsed() < Duration::from_secs(30), "{:?}", t.elapsed());
        failed_with(fake.ask("ok", Duration::from_secs(60)), "not running");
        assert!(!fake.forks.stop());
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
            ("DupDiff", "def Sp.secret : Nat := 6\n".into()),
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
        for m in ["Base", "Extra", "Dup", "DupDiff", "Mid", "Top", "Bad"] {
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

    fn start(fx: &SpFixture, roots: &[&str]) -> SpineForks {
        let server =
            SpineServer::start(&fx.store_root, &fx.cfg, &fx.lean_path_env, &names(roots), None, None, Duration::from_secs(300))
                .expect("spine server starts");
        SpineForks::new(server, 3)
    }

    fn ask(server: &SpineForks, slice: &[&str]) -> SpineOutcome {
        server.replay(&names(slice), Duration::from_secs(300))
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
    /// replayed against a spine that also holds `Extra`) fails, an identical copy of a constant
    /// owned by a spine module outside the closure (`Dup`) passes and a different one (`DupDiff`)
    /// is refused; the forged `Bad` fails in the kernel.
    #[test]
    fn spine_server_soundness_checks_end_to_end() {
        let _env_guard = crate::pack::tests::env_test_lock().lock().unwrap_or_else(|e| e.into_inner());
        let Some(fx) = sp_fixture("server") else { return };

        let server = start(&fx, &["Sp.Base"]);
        assert!(matches!(ask(&server, &["Sp.Mid"]), SpineOutcome::Passed));
        assert!(matches!(ask(&server, &["Sp.Mid", "Sp.Top"]), SpineOutcome::Passed));
        refused_with(ask(&server, &["Sp.Base"]), "`Sp.Base` is already in the spine");
        refused_with(ask(&server, &["Sp.Mid", "Sp.Base"]), "`Sp.Base` is already in the spine");
        refused_with(ask(&server, &["Sp.Top"]), "`Sp.Top` imports `Sp.Mid`, which is outside the spine");
        std::thread::scope(|s| {
            let hs: Vec<_> = (0..3).map(|_| s.spawn(|| ask(&server, &["Sp.Mid", "Sp.Top"]))).collect();
            for h in hs {
                let o = h.join().unwrap();
                assert!(matches!(o, SpineOutcome::Passed), "{o:?}");
            }
        });
        // C04-06: the server kills only children it has not reaped; a killed child is reaped
        // (whatever it had reached) and the server keeps serving.
        let deadline = Instant::now() + Duration::from_secs(300);
        let req = server.with_server(|s| s.submit(&names(&["Sp.Mid", "Sp.Top"]), deadline)).unwrap();
        let mut kill = true;
        let status = loop {
            match server.with_server(|s| s.child_status(req.pid, kill, deadline)).unwrap() {
                Some(st) => break st,
                None => kill = false,
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        assert!(status == 0 || (libc::WIFSIGNALED(status) && libc::WTERMSIG(status) == libc::SIGKILL), "{status:#x}");
        let reaped = req.pid;
        drop(req);
        {
            // Not through `with_server`, which would stop the server on these errors.
            let mut g = lock(&server.server);
            let s = g.as_mut().unwrap();
            for (pid, kill) in [(1, true), (std::process::id() as i32, true), (reaped, true), (reaped, false)] {
                let e = s.child_status(pid, kill, deadline).expect_err("not an unreaped child of the server");
                assert!(format!("{e:#}").contains(&format!("unknown {pid}")), "{e:#}");
            }
        }
        assert!(matches!(ask(&server, &["Sp.Mid"]), SpineOutcome::Passed), "the server stays healthy");
        assert_eq!(server.permits.peak(), 3);
        drop(server);

        let server = start(&fx, &["Sp.Base", "Sp.Extra"]);
        failed_with(
            ask(&server, &["Sp.Leak"]),
            "`sp_leak` in `Sp.Leak` refers to `Sp.secret`, which is outside the import closure of `Sp.Leak`",
        );
        // D04-03: an identical copy of a spine constant owned outside the closure is admitted (Lean
        // realizes such copies in modules not importing each other); a different one is refused.
        assert!(matches!(ask(&server, &["Sp.Dup"]), SpineOutcome::Passed));
        refused_with(
            ask(&server, &["Sp.DupDiff"]),
            "`Sp.DupDiff` declares `Sp.secret`, which a spine module outside the import closure of `Sp.DupDiff` also declares differently",
        );
        assert!(matches!(ask(&server, &["Sp.Mid"]), SpineOutcome::Passed), "a server survives failed children");
        drop(server);
        // Without check (b) `Leak` would pass against that spine; its own closure rejects it.
        let classic = super::super::kernel_replay_modules_exec_pinned(
            &fx.store_root, &fx.cfg, &names(&["Sp.Leak"]), &fx.lean_path_env, &[], false, None, None,
        );
        assert!(format!("{:#}", classic.expect_err("classic replay rejects Leak")).contains("Sp.secret"));

        let server = start(&fx, &["Sp.Base", "Lean"]);
        failed_with(ask(&server, &["Sp.Bad"]), "(kernel) declaration type mismatch");
        assert!(matches!(ask(&server, &["Sp.Mid"]), SpineOutcome::Passed));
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
