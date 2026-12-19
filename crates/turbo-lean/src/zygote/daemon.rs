use crate::db::TurboStore;
use crate::pack::{next_tmp_id, CheckShardHttpRequest};
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::fs;
use std::io::BufRead;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::{
    clear_zygote_pool, invocation_timeout_ms, request_policy, MCP_RUNTIME_POLICY_KEYS,
    REQUEST_POLICY_KEYS,
};

/// One-shot staging is private even when another invocation uses the same CAS.
pub(crate) struct OneShotGuard;
pub(super) static ONE_SHOT_DIR: std::sync::OnceLock<(PathBuf, PathBuf)> = std::sync::OnceLock::new();

pub(super) extern "C" fn cleanup_one_shot() {
    clear_zygote_pool();
    if let Some((dir, _)) = ONE_SHOT_DIR.get() {
        let _ = fs::remove_dir_all(dir);
    }
}

#[cfg(unix)]
pub(super) extern "C" fn cleanup_zygote_processes() {
    clear_zygote_pool();
}

#[cfg(test)]
thread_local! {
    /// Per-test-thread `TURBO_LEAN_NO_DAEMON` (the env var is process-global).
    pub(super) static TEST_NO_DAEMON: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(crate) fn daemon_disabled() -> bool {
    #[cfg(test)]
    if TEST_NO_DAEMON.with(|c| c.get()) {
        return true;
    }
    std::env::var("TURBO_LEAN_NO_DAEMON")
        .ok()
        .and_then(|value| crate::shm_cache::parse_relaxed_bool(&value))
        .unwrap_or(false)
}

impl OneShotGuard {
    /// Persistent metrics retain their namespace while workers use disposable sibling staging.
    pub(crate) fn persistent_staging_dir() -> PathBuf {
        ONE_SHOT_DIR
            .get()
            .map(|(_, base)| base.clone())
            .unwrap_or_else(crate::shm_cache::staging_shm_dir)
    }

    pub(crate) fn new(flag: bool) -> Result<Self> {
        let enabled = flag || daemon_disabled();
        if !enabled {
            return Ok(Self);
        }
        std::env::set_var("TURBO_LEAN_NO_DAEMON", "1");
        let base = crate::shm_cache::staging_shm_dir();
        // A sibling survives cleanup of an idle daemon's shared staging directory.
        let dir = base.with_file_name(format!(
            "{}-oneshot-{}-{}",
            base.file_name()
                .context("Staging directory needs a name")?
                .to_string_lossy(),
            std::process::id(),
            next_tmp_id()
        ));
        crate::shm_cache::ensure_private_dir_all(&dir)?;
        std::env::set_var("TURBO_LEAN_STAGING_DIR", &dir);
        let _ = ONE_SHOT_DIR.set((dir, base));
        // `eval` also exits with explicit status codes, bypassing Rust Drop.
        #[cfg(unix)]
        unsafe {
            libc::atexit(cleanup_one_shot);
        }
        Ok(Self)
    }
}

impl Drop for OneShotGuard {
    fn drop(&mut self) {
        cleanup_one_shot();
    }
}

pub(super) fn is_serve_command(cmdline: &[u8]) -> bool {
    let mut args = cmdline.split(|b| *b == 0).filter(|a| !a.is_empty()).skip(1);
    while let Some(arg) = args.next() {
        match arg {
            b"--cache-dir" | b"--max-memory-mb" | b"--telemetry" => {
                args.next();
            }
            flag if flag.starts_with(b"-") => {}
            command => return command == b"serve",
        }
    }
    false
}

#[cfg(target_os = "linux")]
pub(super) fn owned_lifecycle_process(pid: u32, staging: Option<&Path>, parent: Option<u32>) -> bool {
    use std::os::unix::fs::MetadataExt;
    if pid <= 1 || pid == std::process::id() {
        return false;
    }
    let proc = PathBuf::from(format!("/proc/{pid}"));
    if fs::metadata(&proc).map(|m| m.uid()).ok() != Some(unsafe { libc::geteuid() }) {
        return false;
    }
    let exe = fs::read_link(proc.join("exe")).unwrap_or_default();
    let name = exe.file_name().and_then(|s| s.to_str()).unwrap_or("");
    let args = fs::read(proc.join("cmdline")).unwrap_or_default();
    let env = fs::read(proc.join("environ")).unwrap_or_default();
    let worker = (name.starts_with("turbo_zygote_") || name == "turbo-zygote")
        && !args.is_empty()
        && !env.is_empty()
        && !args.split(|b| *b == 0).any(|arg| {
            arg == b"--audit-modules" || arg == b"--decl-identity" || arg == b"--public-sig"
        });
    let server = name.trim_end_matches(" (deleted)") == "turbo-lean"
        && is_serve_command(&args)
        && env.split(|b| *b == 0).any(|v| v == b"TURBO_LEAN_DAEMON=1");
    if !worker && !server {
        return false;
    }
    if let Some(parent) = parent {
        let status = fs::read_to_string(proc.join("status")).unwrap_or_default();
        return status.lines().any(|l| {
            l.strip_prefix("PPid:")
                .and_then(|p| p.trim().parse::<u32>().ok())
                == Some(parent)
        });
    }
    if let Some(staging) = staging {
        let expected = format!("TURBO_LEAN_STAGING_DIR={}", staging.display());
        return env.split(|b| *b == 0).any(|v| v == expected.as_bytes());
    }
    true
}

/// Only the effective user's processes are eligible. An explicit staging directory limits
/// shutdown to that namespace, so integration tests and isolated callers cannot kill peers.
#[cfg(target_os = "linux")]
pub(super) fn lifecycle_pids(staging: Option<&Path>, parent: Option<u32>) -> Vec<u32> {
    fs::read_dir("/proc")
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| e.file_name().to_str()?.parse::<u32>().ok())
        .filter(|pid| owned_lifecycle_process(*pid, staging, parent))
        .collect()
}

#[cfg(not(target_os = "linux"))]
pub(super) fn lifecycle_pids(_: Option<&Path>, _: Option<u32>) -> Vec<u32> {
    Vec::new()
}

fn lifecycle_lock_path() -> PathBuf {
    #[cfg(unix)]
    let uid = unsafe { libc::geteuid() };
    #[cfg(not(unix))]
    let uid = 0u32;
    PathBuf::from(format!("/tmp/turbo-lean-lifecycle-{uid}.lock"))
}

/// `daemon stop` waits for every running turbo-lean command of this user: each holds the
/// lifecycle lock shared for its whole run (a `check` of any project, a daemon request, a
/// worker build). Name them instead of blocking silently.
fn stop_lifecycle_lock() -> Result<ExclusiveLifecycleLock> {
    let path = lifecycle_lock_path();
    if let Some(guard) = crate::shm_cache::acquire_flock(&path, true, true)? {
        return Ok(ExclusiveLifecycleLock { _guard: guard });
    }
    #[cfg(target_os = "linux")]
    let holders = {
        use std::os::unix::fs::MetadataExt;
        let inode = fs::metadata(&path).map_or(0, |m| m.ino());
        let pids: std::collections::BTreeSet<String> = fs::read_to_string("/proc/locks")
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.contains("->") && l.contains(&format!(":{inode} ")))
            .filter_map(|l| l.split_whitespace().nth(4).map(str::to_string))
            .collect();
        pids.iter()
            .map(|pid| {
                let cmd = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
                let cmd = String::from_utf8_lossy(&cmd).replace('\0', " ");
                format!(
                    "\n  pid {pid}: {}",
                    cmd.trim().chars().take(120).collect::<String>()
                )
            })
            .collect::<String>()
    };
    #[cfg(not(target_os = "linux"))]
    let holders = String::new();
    eprintln!(
        "turbo-lean: daemon stop is waiting for running turbo-lean commands to finish{holders}"
    );
    lifecycle_exclusive_lock()
}

/// One user-wide lock coordinates every staging namespace, including user-wide stop.
/// Keep the inode outside staging: deleting staging must never replace the lock itself.
pub(crate) fn lifecycle_lock(exclusive: bool) -> Result<crate::shm_cache::FlockGuard> {
    let guard = crate::shm_cache::acquire_flock(&lifecycle_lock_path(), exclusive, false)?
        .context("Could not acquire daemon lifecycle lock")?;
    if !exclusive {
        prepare_caller_staging_dir()?;
    }
    Ok(guard)
}

pub(crate) fn ensure_staging_namespace_dir(create_if_missing: bool) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
        let path = if create_if_missing {
            Some(crate::shm_cache::staging_shm_dir())
        } else {
            std::env::var("TURBO_LEAN_STAGING_DIR")
                .ok()
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        };
        if let Some(path) = path {
            let sym = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    if create_if_missing {
                        crate::shm_cache::ensure_private_dir_all(&path)?;
                    }
                    return Ok(());
                }
                Err(e) => return Err(e.into()),
            };
            anyhow::ensure!(
                !sym.file_type().is_symlink() && sym.file_type().is_dir(),
                "Staging path must be a plain directory: {}",
                path.display()
            );
            let dir = fs::OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
                .open(&path)?;
            let meta = dir.metadata()?;
            anyhow::ensure!(
                meta.dev() == sym.dev()
                    && meta.ino() == sym.ino()
                    && meta.uid() == unsafe { libc::geteuid() }
                    && meta.mode() & 0o022 == 0,
                "Staging directory must be owned by the caller and not writable by others: {}",
                path.display()
            );
        }
    }
    #[cfg(not(unix))]
    if create_if_missing {
        fs::create_dir_all(crate::shm_cache::staging_shm_dir())?;
    }
    Ok(())
}

pub(super) fn prepare_caller_staging_dir() -> Result<()> {
    ensure_staging_namespace_dir(false)
}

/// Possession proves that staging teardown holds the user-wide flock exclusively.
pub(crate) struct ExclusiveLifecycleLock {
    pub(super) _guard: crate::shm_cache::FlockGuard,
}

pub(crate) fn lifecycle_exclusive_lock() -> Result<ExclusiveLifecycleLock> {
    Ok(ExclusiveLifecycleLock {
        _guard: lifecycle_lock(true)?,
    })
}

pub(super) fn remove_owned_staging(path: &Path) -> Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let meta = match fs::symlink_metadata(path) {
            Ok(meta) => meta,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e.into()),
        };
        anyhow::ensure!(
            meta.is_dir() && meta.uid() == unsafe { libc::geteuid() },
            "Refusing to remove staging not owned by this user: {}",
            path.display()
        );
        let canonical = path.canonicalize()?;
        anyhow::ensure!(
            canonical.parent().is_some()
                && canonical != Path::new("/dev/shm")
                && canonical != std::env::temp_dir().canonicalize()?
                && std::env::var_os("HOME")
                    .map(PathBuf::from)
                    .and_then(|p| p.canonicalize().ok())
                    .as_ref()
                    != Some(&canonical),
            "Refusing unsafe staging directory: {}",
            path.display()
        );
    }
    fs::remove_dir_all(path).with_context(|| format!("Removing staging {}", path.display()))
}

/// Hold the kernel process identity across /proc validation and both shutdown signals.
#[cfg(target_os = "linux")]
pub(super) struct LifecycleProcess {
    pub(super) pid: u32,
    pub(super) pidfd: std::os::fd::OwnedFd,
    pub(super) start_time: u64,
    pub(super) identity: (PathBuf, Vec<u8>, Vec<u8>),
    pub(super) staging: Option<PathBuf>,
    pub(super) parent: Option<u32>,
}

#[cfg(target_os = "linux")]
pub(super) fn process_start_time(pid: u32) -> Option<u64> {
    // comm (field 2) can contain spaces and parentheses; field 22 is index 19 after it.
    fs::read_to_string(format!("/proc/{pid}/stat"))
        .ok()?
        .rsplit_once(") ")?
        .1
        .split_whitespace()
        .nth(19)?
        .parse()
        .ok()
}

#[cfg(target_os = "linux")]
impl LifecycleProcess {
    pub(super) fn open(pid: u32, staging: Option<&Path>, parent: Option<u32>) -> Option<Self> {
        use std::os::fd::FromRawFd;
        let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) };
        if fd < 0 {
            return None; // Fail closed if pidfds are unavailable.
        }
        let pidfd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd as i32) };
        let start_time = process_start_time(pid)?;
        if !owned_lifecycle_process(pid, staging, parent) {
            return None;
        }
        let proc = PathBuf::from(format!("/proc/{pid}"));
        let cmdline = fs::read(proc.join("cmdline")).ok()?;
        let environ = fs::read(proc.join("environ")).ok()?;
        if cmdline.is_empty() || environ.is_empty() {
            return None;
        }
        let process = Self {
            pid,
            pidfd,
            start_time,
            identity: (fs::read_link(proc.join("exe")).ok()?, cmdline, environ),
            staging: staging.map(Path::to_path_buf),
            parent,
        };
        process.valid_identity().then_some(process)
    }

    pub(super) fn alive(&self) -> bool {
        use std::os::fd::AsRawFd;
        let mut fd = libc::pollfd {
            fd: self.pidfd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        unsafe { libc::poll(&mut fd, 1, 0) == 0 }
    }

    pub(super) fn valid_identity(&self) -> bool {
        let proc = PathBuf::from(format!("/proc/{}", self.pid));
        self.alive()
            && process_start_time(self.pid) == Some(self.start_time)
            && owned_lifecycle_process(self.pid, self.staging.as_deref(), self.parent)
            && fs::read_link(proc.join("exe")).ok().as_ref() == Some(&self.identity.0)
            && fs::read(proc.join("cmdline")).ok().as_ref() == Some(&self.identity.1)
            && fs::read(proc.join("environ")).ok().as_ref() == Some(&self.identity.2)
            && process_start_time(self.pid) == Some(self.start_time)
    }

    pub(super) fn signal(&self, signal: i32) -> bool {
        use std::os::fd::AsRawFd;
        if !self.valid_identity() {
            return false;
        }
        // Even reuse after the last /proc read cannot redirect this signal to a new PID.
        unsafe {
            libc::syscall(
                libc::SYS_pidfd_send_signal,
                self.pidfd.as_raw_fd(),
                signal,
                std::ptr::null::<libc::siginfo_t>(),
                0,
            ) == 0
        }
    }

    /// Send `signal` directly via the already-verified kernel `pidfd` without re-reading
    /// `/proc/<pid>/{cmdline,environ}` (which the kernel empties as soon as a multi-threaded
    /// thread-group leader enters `'Z'` while non-leader worker threads remain parked in `'S'`).
    /// Because `open` already verified identity and `pidfd` is pinned to the original thread
    /// group by the kernel (immune to PID reuse), this cannot signal an unrelated process.
    pub(super) fn signal_verified_pidfd(&self, signal: i32) -> bool {
        use std::os::fd::AsRawFd;
        unsafe {
            libc::syscall(
                libc::SYS_pidfd_send_signal,
                self.pidfd.as_raw_fd(),
                signal,
                std::ptr::null::<libc::siginfo_t>(),
                0,
            ) == 0
        }
    }

    /// Block up to `timeout` waiting for `POLLIN` on `self.pidfd`, which Linux raises only once
    /// the ENTIRE thread group (`thread_group_empty`) has exited and is ready for `waitpid`.
    pub(super) fn wait_exited(&self, timeout: std::time::Duration) -> bool {
        use std::os::fd::AsRawFd;
        let deadline = std::time::Instant::now() + timeout;
        loop {
            let remaining_ms = deadline
                .saturating_duration_since(std::time::Instant::now())
                .as_millis()
                .min(i32::MAX as u128) as i32;
            let mut fd = libc::pollfd {
                fd: self.pidfd.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            let rc = unsafe { libc::poll(&mut fd, 1, remaining_ms) };
            if rc > 0 {
                return true;
            }
            if rc == 0 {
                return false;
            }
            if std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR) {
                continue;
            }
            return false;
        }
    }
}

#[derive(Default)]
pub(super) struct LifecycleCleanup {
    pub(super) count: usize,
    pub(super) staging: std::collections::HashSet<PathBuf>,
    pub(super) state_files: std::collections::HashSet<PathBuf>,
}

#[cfg(target_os = "linux")]
pub(super) fn env_path(env: &[u8], key: &str) -> Option<PathBuf> {
    use std::os::unix::ffi::OsStrExt;
    env.split(|b| *b == 0)
        .find_map(|entry| entry.strip_prefix(key.as_bytes()))
        .map(|value| PathBuf::from(std::ffi::OsStr::from_bytes(value)))
}

pub(super) fn terminate_lifecycle_processes(staging: Option<&Path>, parent: Option<u32>) -> LifecycleCleanup {
    #[cfg(target_os = "linux")]
    {
        let processes: Vec<_> = lifecycle_pids(staging, parent)
            .into_iter()
            .filter_map(|pid| LifecycleProcess::open(pid, staging, parent))
            .collect();
        terminate_linux_processes(processes)
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (staging, parent);
        LifecycleCleanup::default()
    }
}

#[cfg(target_os = "linux")]
pub(super) fn terminate_linux_processes(processes: Vec<LifecycleProcess>) -> LifecycleCleanup {
    let mut cleanup = LifecycleCleanup::default();
    for process in &processes {
        if process.signal(libc::SIGTERM) {
            cleanup.count += 1;
            if let Some(path) = env_path(&process.identity.2, "TURBO_LEAN_STAGING_DIR=") {
                cleanup.staging.insert(path);
            }
            for key in [
                "TURBO_LEAN_DAEMON_STATE_FILE=",
                "TURBO_LEAN_DAEMON_PARENT_STATE_FILE=",
            ] {
                if let Some(path) = env_path(&process.identity.2, key) {
                    cleanup.state_files.insert(path);
                }
            }
        }
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
    while processes.iter().any(LifecycleProcess::alive) && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    for process in &processes {
        process.signal(libc::SIGKILL);
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(1);
    while processes.iter().any(LifecycleProcess::alive) && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    cleanup
}

pub(super) fn owned_process_alive(pid: u32) -> bool {
    #[cfg(target_os = "linux")]
    {
        // Liveness is only a postcondition, never authority to signal. If pidfd_open
        // fails, stop must report a live process rather than silently claim success.
        fs::read_to_string(format!("/proc/{pid}/stat"))
            .ok()
            .and_then(|stat| {
                stat.rsplit_once(") ")
                    .map(|(_, rest)| !rest.starts_with('Z'))
            })
            .unwrap_or(false)
    }
    #[cfg(not(target_os = "linux"))]
    {
        portable_process_alive(pid)
    }
}

pub(super) fn staging_namespace_in_use(staging: &Path, _store_root: Option<&Path>) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::MetadataExt;
        let expected = format!("TURBO_LEAN_STAGING_DIR={}", staging.display());
        fs::read_dir("/proc")
            .into_iter()
            .flatten()
            .flatten()
            .any(|entry| {
                let Some(pid) = entry
                    .file_name()
                    .to_str()
                    .and_then(|s| s.parse::<u32>().ok())
                else {
                    return false;
                };
                pid != std::process::id()
                    && fs::metadata(entry.path()).map(|m| m.uid()).ok()
                        == Some(unsafe { libc::geteuid() })
                    && fs::read(entry.path().join("environ"))
                        .unwrap_or_default()
                        .split(|b| *b == 0)
                        .any(|v| v == expected.as_bytes())
            })
    }
    #[cfg(not(target_os = "linux"))]
    {
        // Without /proc, only the PID files and the caller's exclusive flock can
        // establish quiescence. Unknown/corrupt state conservatively retains staging.
        portable_staging_namespace_in_use(staging, _store_root)
    }
}

#[cfg(any(all(unix, not(target_os = "linux")), test))]
pub(super) fn portable_staging_namespace_in_use(staging: &Path, store_root: Option<&Path>) -> bool {
    portable_pidfile_paths(staging, store_root, true)
        .map(|paths| paths.iter().any(|path| portable_pidfile_alive(path)))
        .unwrap_or(true)
}

#[cfg(any(not(target_os = "linux"), test))]
pub(super) fn portable_process_alive(pid: u32) -> bool {
    if pid <= 1 {
        return true;
    }
    // kill(0) is a liveness check only, never authority to send a terminating signal.
    if unsafe { libc::kill(pid as i32, 0) } != 0
        && std::io::Error::last_os_error().raw_os_error() == Some(libc::ESRCH)
    {
        return false;
    }
    // A zombie cannot use staging. On any ps failure retain it conservatively.
    crate::trusted_tools::system_command("ps")
        .and_then(|mut command| {
            command
                .args(["-p", &pid.to_string(), "-o", "stat="])
                .output()
                .map_err(Into::into)
        })
        .map(|out| {
            !out.status.success()
                || out.stdout.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'Z')
        })
        .unwrap_or(true)
}

#[cfg(any(not(target_os = "linux"), test))]
pub(crate) fn portable_pidfile_alive(path: &Path) -> bool {
    match read_daemon_state_file_nofollow(None, path) {
        Ok(Some(text)) => serde_json::from_str::<LocalZygoteDaemonInfo>(&text)
            .map(|info| portable_process_alive(info.pid))
            .unwrap_or(true),
        Ok(None) => false,
        Err(_) => true,
    }
}

#[cfg(any(not(target_os = "linux"), test))]
#[derive(Debug, PartialEq, Eq)]
pub(super) struct PortableProcessIdentity {
    pub(super) start_time: String,
    pub(super) command: String,
}

#[cfg(any(not(target_os = "linux"), test))]
pub(super) fn portable_process_identity(pid: u32) -> Result<Option<PortableProcessIdentity>> {
    let output = crate::trusted_tools::system_command("ps")?
        .args([
            "eww",
            "-p",
            &pid.to_string(),
            "-o",
            "uid=",
            "-o",
            "lstart=",
            "-o",
            "command=",
        ])
        .env("LC_ALL", "C")
        .output()?;
    if !output.status.success() {
        return Ok(None);
    }
    let text = String::from_utf8_lossy(&output.stdout);
    let mut fields = text.split_whitespace();
    if fields.next().and_then(|s| s.parse::<u32>().ok()) != Some(unsafe { libc::geteuid() }) {
        return Ok(None);
    }
    let start_time = fields.by_ref().take(5).collect::<Vec<_>>().join(" ");
    let args: Vec<_> = fields.collect();
    let exe = args
        .first()
        .and_then(|s| Path::new(s).file_name())
        .and_then(|s| s.to_str());
    let command = args.join("\0");
    if start_time.split_whitespace().count() != 5
        || exe != Some("turbo-lean")
        || !is_serve_command(command.as_bytes())
        || !args.contains(&"TURBO_LEAN_DAEMON=1")
    {
        return Ok(None);
    }
    Ok(Some(PortableProcessIdentity {
        start_time,
        command,
    }))
}

#[cfg(any(not(target_os = "linux"), test))]
pub(super) fn signal_portable_process(
    pid: u32,
    identity: &PortableProcessIdentity,
    signal: i32,
) -> Result<bool> {
    let pid_i32 = pid as i32;
    let target = if unsafe { libc::getpgid(pid_i32) } == pid_i32 {
        -pid_i32
    } else {
        pid_i32
    };
    // Re-read UID, start time, and full command immediately before EVERY signal.
    // Portable Unix lacks pidfd_send_signal: exit/PID (or process-group) reuse can
    // still occur between this final ps snapshot and kill, and ps lstart has only
    // second resolution. This narrows, but cannot eliminate, that residual window.
    if portable_process_identity(pid)?.as_ref() != Some(identity) {
        return Ok(false);
    }
    Ok(unsafe { libc::kill(target, signal) } == 0)
}

// Compile the portable Unix fallback in Linux tests as well as on macOS.
#[cfg(any(all(unix, not(target_os = "linux")), test))]
pub(crate) fn stop_pidfile_daemon(state_file: &Path) -> Result<bool> {
    use std::os::unix::{fs::MetadataExt, io::AsRawFd};
    let Ok((dfd, leaf)) = open_daemon_state_parent_fd(None, state_file) else { return Ok(false); };
    let Ok((mut f, meta)) = crate::db::c_store_leaf(&leaf).and_then(|c| crate::db::open_regular_at_nofollow(dfd.as_raw_fd(), &c)) else { return Ok(false); };
    if !meta.is_file() || meta.uid() != unsafe { libc::geteuid() } { return Ok(false); }
    let mut raw = Vec::new();
    std::io::Read::read_to_end(&mut f, &mut raw)?;
    let Ok(info) = serde_json::from_slice::<LocalZygoteDaemonInfo>(&raw) else { return Ok(false); };
    if info.pid <= 1 || info.pid == std::process::id() {
        return Ok(false);
    }
    let Some(identity) = portable_process_identity(info.pid)? else {
        return Ok(false);
    };
    if !signal_portable_process(info.pid, &identity, libc::SIGTERM)? {
        return Ok(false);
    }
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
    while portable_process_alive(info.pid) {
        anyhow::ensure!(
            std::time::Instant::now() < deadline,
            "PID-file daemon {} is still shutting down",
            info.pid
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    Ok(true)
}

#[cfg(any(all(unix, not(target_os = "linux")), test))]
pub(super) fn portable_pidfile_paths(
    staging: &Path,
    store_root: Option<&Path>,
    include_legacy_root: bool,
) -> Result<std::collections::HashSet<PathBuf>> {
    let mut paths: std::collections::HashSet<PathBuf> = walkdir::WalkDir::new(staging)
        .max_depth(2)
        .into_iter()
        .filter(|e| {
            !e.as_ref().err().is_some_and(|e| {
                e.io_error()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound)
            })
        })
        .collect::<std::result::Result<Vec<_>, _>>()?
        .into_iter()
        .filter(|e| e.file_name() == "zygote_daemon.json")
        .map(|e| e.into_path())
        .collect();
    let root = store_root
        .map(Path::to_path_buf)
        .unwrap_or_else(crate::shm_cache::cache_root);
    // A legacy root entry may describe a different namespace. Explicitly scoped
    // signalling excludes it, but liveness must conservatively veto deletion
    // even when only that legacy PID file remains.
    if include_legacy_root
        || std::env::var_os("TURBO_LEAN_STAGING_DIR").is_none()
        || root.starts_with(staging)
    {
        paths.insert(root.join("zygote_daemon.json"));
    }
    Ok(paths)
}

#[cfg(any(all(unix, not(target_os = "linux")), test))]
pub(super) fn stop_pidfile_daemons(staging: &Path, store_root: Option<&Path>) -> Result<LifecycleCleanup> {
    let paths = portable_pidfile_paths(staging, store_root, false)?;
    let mut cleanup = LifecycleCleanup::default();
    for path in paths {
        if stop_pidfile_daemon(&path)? {
            cleanup.count += 1;
        }
        if !portable_pidfile_alive(&path) {
            cleanup.state_files.insert(path);
        }
    }
    cleanup.staging.insert(staging.to_path_buf());
    Ok(cleanup)
}

pub(super) fn private_staging_child(name: &str) -> Result<PathBuf> {
    ensure_staging_namespace_dir(true)?;
    let dir = crate::shm_cache::staging_shm_dir().join(name);
    crate::shm_cache::ensure_private_dir_all(&dir)?;
    Ok(dir)
}

pub(crate) fn stop_daemons(store_root: Option<&Path>) -> Result<usize> {
    let lifecycle = stop_lifecycle_lock()?;
    let default_root = crate::shm_cache::cache_root();
    let store_root = Some(store_root.unwrap_or(&default_root));
    clear_zygote_pool();
    let dir = crate::shm_cache::staging_shm_dir();
    let scope = std::env::var_os("TURBO_LEAN_STAGING_DIR").map(|_| dir.as_path());
    #[cfg(target_os = "linux")]
    let mut cleanup = terminate_lifecycle_processes(scope, None);
    #[cfg(all(unix, not(target_os = "linux")))]
    let mut cleanup = stop_pidfile_daemons(&dir, store_root)?;
    #[cfg(not(unix))]
    let mut cleanup = LifecycleCleanup::default();
    anyhow::ensure!(
        lifecycle_pids(scope, None)
            .iter()
            .all(|p| !owned_process_alive(*p)),
        "Daemon processes are still shutting down"
    );
    if let Some(sr) = store_root { crate::shm_cache::register_store_root(sr); }
    let scan_cas = |cleanup: &mut LifecycleCleanup, base: &Path, dir_fd: fs::File| {
        if let Ok(entries) = crate::db::list_dir_entries_fd(&dir_fd) {
            for (name, dt) in entries {
                let Some(s) = name.to_str().filter(|s| s.starts_with("zygote_daemon_cas_")) else { continue };
                let is_dir = dt == libc::DT_DIR || (dt == libc::DT_UNKNOWN
                    && crate::db::c_store_leaf(s).and_then(|c| crate::db::stat_in_dir_nofollow(&dir_fd, &c))
                        .is_ok_and(|(m, _, _)| (m & libc::S_IFMT) == libc::S_IFDIR));
                if is_dir { cleanup.staging.insert(base.join(s)); }
            }
        }
    };
    if let Ok(fd) = crate::shm_cache::open_staging_dir_nofollow(&dir) { scan_cas(&mut cleanup, &dir, fd); }
    if let Some(sr) = store_root {
        if let Ok(fd) = crate::db::open_dir_fd(sr, false) { scan_cas(&mut cleanup, sr, fd); }
        if let Ok(fd) = crate::db::open_store_subdir_fd(sr, "staging", false) {
            scan_cas(&mut cleanup, &sr.join("staging"), fd);
        }
    }
    cleanup.staging.insert(dir);
    cleanup_lifecycle_staging(cleanup, store_root, &lifecycle)
}

pub(super) fn cleanup_lifecycle_staging(
    mut cleanup: LifecycleCleanup,
    store_root: Option<&Path>,
    _lifecycle: &ExclusiveLifecycleLock,
) -> Result<usize> {
    for path in cleanup.staging {
        if staging_namespace_in_use(&path, store_root) {
            eprintln!("Retained staging {}: still used by a foreground server or another process", path.display());
        } else if let Some(sr) = store_root.filter(|sr| path != **sr && crate::db::rel_inside_store(sr, &path).is_ok()) {
            if let (Some(parent), Some(leaf)) = (path.parent(), path.file_name().and_then(|s| s.to_str())) {
                if let Ok(pfd) = crate::db::open_store_dir_fd(sr, parent, false) {
                    let _ = crate::db::remove_dir_tree_at_nofollow(&pfd, leaf);
                }
            }
        } else {
            remove_owned_staging(&path)?;
        }
    }
    if let Some(root) = store_root {
        cleanup.state_files.insert(root.join("zygote_daemon.json"));
    }
    for path in cleanup.state_files {
        #[cfg(not(target_os = "linux"))]
        if portable_pidfile_alive(&path) { continue; }
        let _ = unlink_daemon_state_file_nofollow(store_root, &path);
    }
    Ok(cleanup.count)
}

pub fn reap_zygote_workers_and_daemons(store_root: Option<&Path>) -> usize {
    stop_daemons(store_root).unwrap_or(0)
}

/// Idle exit is local to this server, never a machine-wide reap.
pub(crate) fn shutdown_local_daemon(_lifecycle: &ExclusiveLifecycleLock) {
    clear_zygote_pool();
    terminate_lifecycle_processes(None, Some(std::process::id()));
    let staging = crate::shm_cache::staging_shm_dir();
    if !staging_namespace_in_use(&staging, None) {
        let _ = remove_owned_staging(&staging);
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct LocalZygoteDaemonInfo {
    pub(crate) addr: String,
    pub(crate) pid: u32,
    pub(crate) exe_mtime_sec: i64,
    pub(crate) exe_mtime_nsec: i64,
    #[serde(default)]
    pub(crate) auth_token: String,
    #[serde(default)]
    pub(crate) policy: Vec<String>,
    /// Build epoch of the daemon binary; reused only when equal to `TURBO_LEAN_BUILD_EPOCH`.
    #[serde(default)]
    pub(crate) build_epoch: String,
    /// Per-spawn generation nonce: `/health` proves it only to a holder of `auth_token`, and a
    /// daemon withdraws a record only while it still names this generation.
    #[serde(default)]
    pub(crate) generation: String,
}

pub(crate) fn daemon_policy() -> Vec<String> {
    Vec::new()
}

pub(super) fn scrub_worker_api_keys(cmd: &mut Command) {
    let keys: Vec<_> = cmd
        .get_envs()
        .map(|(key, _)| key.to_os_string())
        .chain(std::env::vars_os().map(|(key, _)| key))
        .filter(|key| key.as_encoded_bytes().ends_with(b"_API_KEY"))
        .collect();
    for key in keys {
        cmd.env_remove(key);
    }
}

pub(crate) fn unix_socket_path(path: &Path) -> Result<(PathBuf, Option<fs::File>)> {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::{ffi::OsStrExt, fs::OpenOptionsExt, io::AsRawFd};
        if path.as_os_str().as_bytes().len() >= 100 {
            let dir = fs::OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW)
                .open(path.parent().context("socket directory")?)?;
            let short = PathBuf::from(format!("/proc/self/fd/{}", dir.as_raw_fd()))
                .join(path.file_name().context("socket name")?);
            return Ok((short, Some(dir)));
        }
    }
    Ok((path.to_path_buf(), None))
}

pub(super) static LOCAL_DAEMON_SOCKETS: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<String, PathBuf>>,
> = std::sync::OnceLock::new();

pub(super) fn remember_daemon_socket(url: &str, state_file: &Path) {
    if let Some(parent) = state_file.parent() {
        if !parent
            .file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with("zygote_daemon_cas_"))
        {
            return;
        }
        LOCAL_DAEMON_SOCKETS
            .get_or_init(Default::default)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(url.to_string(), parent.join("daemon.sock"));
    }
}

pub(crate) struct LocalPayload(pub(super) PathBuf);

impl LocalPayload {
    pub(crate) fn create(bytes: &[u8]) -> Result<Self> {
        use std::os::unix::fs::OpenOptionsExt;
        let root = private_staging_child("transport")?;
        let path = root.join(format!("payload-{}-{}", std::process::id(), next_tmp_id()));
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)?;
        use std::io::Write;
        file.write_all(bytes)?;
        Ok(Self(path))
    }

    pub(crate) fn tag(&self) -> String {
        self.0.file_name().unwrap().to_string_lossy().into_owned()
    }

    pub(crate) fn read(tag: &str) -> Result<Vec<u8>> {
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
        anyhow::ensure!(
            tag.starts_with("payload-")
                && tag
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_'),
            "Invalid local payload tag"
        );
        let path = crate::shm_cache::staging_shm_dir()
            .join("transport")
            .join(tag);
        let file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&path)?;
        let meta = file.metadata()?;
        anyhow::ensure!(
            meta.is_file()
                && meta.uid() == unsafe { libc::geteuid() }
                && meta.mode() & 0o077 == 0
                && meta.len() <= 64 * 1024 * 1024,
            "Invalid local payload file"
        );
        use std::io::Read;
        let mut bytes = Vec::with_capacity(meta.len() as usize);
        file.take(64 * 1024 * 1024 + 1).read_to_end(&mut bytes)?;
        anyhow::ensure!(bytes.len() as u64 == meta.len(), "Local payload changed");
        Ok(bytes)
    }
}

impl Drop for LocalPayload {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Maximum accepted bytes per HTTP wire line (request/response head) on the
/// daemon socket boundary: adversarial framing beyond this is rejected
/// fail-closed instead of buffered unboundedly.
pub(crate) const MAX_WIRE_LINE_BYTES: usize = 16 * 1024;

/// Outcome of one bounded wire-line read.
pub(crate) enum BoundedLine {
    /// A complete `'\n'`-terminated line was written into the target buffer.
    Line,
    /// The line exceeded `MAX_WIRE_LINE_BYTES` (the excess input is unconsumed).
    TooLong,
    /// EOF after at least one byte without a terminating `'\n'`.
    Truncated,
    /// EOF before any byte of the line.
    Eof,
}

/// Read one `'\n'`-terminated wire line into `out` (cleared first), bounded by
/// `MAX_WIRE_LINE_BYTES`. Never buffers unbounded input: the take-wrapped read
/// stops at the cap, so a peer streaming an unterminated line cannot grow the
/// daemon's memory.
pub(crate) fn read_bounded_line(
    reader: &mut impl std::io::BufRead,
    out: &mut String,
) -> std::io::Result<BoundedLine> {
    use std::io::Read;
    out.clear();
    let mut bytes = Vec::with_capacity(128);
    reader
        .take(MAX_WIRE_LINE_BYTES as u64 + 1)
        .read_until(b'\n', &mut bytes)?;
    if bytes.len() > MAX_WIRE_LINE_BYTES {
        return Ok(BoundedLine::TooLong);
    }
    if bytes.is_empty() {
        return Ok(BoundedLine::Eof);
    }
    match String::from_utf8(bytes) {
        Ok(line) => {
            *out = line;
            Ok(if out.ends_with('\n') {
                BoundedLine::Line
            } else {
                BoundedLine::Truncated
            })
        }
        Err(error) => Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            error.utf8_error(),
        )),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn http_request_with_timeout_and_token(
    method: &str,
    url: &str,
    content_type: &str,
    body: &[u8],
    timeout: Option<u64>,
    token: Option<&str>,
    on_inflight: impl FnOnce(),
) -> Result<Vec<u8>> {
    let socket = url
        .rsplit_once('/')
        .and_then(|(base, _)| LOCAL_DAEMON_SOCKETS.get()?.lock().ok()?.get(base).cloned());
    let Some(socket) = socket.filter(|p| p.exists()) else {
        return crate::pack::http_request_with_timeout_and_token(
            method,
            url,
            content_type,
            body,
            timeout,
            token,
            on_inflight,
        );
    };
    use std::io::{Read, Write};
    let (socket, _directory) = unix_socket_path(&socket)?;
    let mut stream = std::os::unix::net::UnixStream::connect(socket)?;
    let duration = Some(std::time::Duration::from_millis(timeout.unwrap_or(900_000)));
    stream.set_read_timeout(duration)?;
    stream.set_write_timeout(duration)?;
    let payload = (body.len() >= 64 * 1024)
        .then(|| LocalPayload::create(body))
        .transpose()?;
    let wire_body = if payload.is_some() { &[][..] } else { body };
    let path = url.rsplit_once('/').context("Invalid local URL")?.1;
    write!(
        stream,
        "{method} /{path} HTTP/1.1\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nX-Turbo-Token: {}\r\n",
        wire_body.len(),
        token.unwrap_or("")
    )?;
    if let Some(payload) = &payload {
        write!(stream, "X-Turbo-Shm: {}\r\n", payload.tag())?;
    }
    stream.write_all(b"\r\n")?;
    on_inflight();
    stream.write_all(wire_body)?;
    let mut reader = std::io::BufReader::new(stream);
    let mut line = String::new();
    match read_bounded_line(&mut reader, &mut line)? {
        BoundedLine::Line => {}
        BoundedLine::TooLong => anyhow::bail!("Local response line too large"),
        _ => anyhow::bail!("Truncated local response"),
    }
    let status: u16 = line
        .split_whitespace()
        .nth(1)
        .context("Missing local response status")?
        .parse()?;
    let mut len = 0usize;
    let mut shared = None;
    loop {
        match read_bounded_line(&mut reader, &mut line)? {
            BoundedLine::Line => {}
            BoundedLine::TooLong => anyhow::bail!("Local response line too large"),
            _ => anyhow::bail!("Truncated local response"),
        }
        if line.trim().is_empty() {
            break;
        }
        if let Some((key, value)) = line.split_once(':') {
            if key.eq_ignore_ascii_case("content-length") {
                len = value.trim().parse()?;
            }
            if key.eq_ignore_ascii_case("x-turbo-shm") {
                shared = Some(value.trim().to_string());
            }
        }
    }
    anyhow::ensure!(len <= 64 * 1024 * 1024, "Local response too large");
    let bytes = if let Some(tag) = shared {
        let bytes = LocalPayload::read(&tag)?;
        reader.get_mut().write_all(&[1])?;
        bytes
    } else {
        let mut bytes = vec![0; len];
        reader.read_exact(&mut bytes)?;
        bytes
    };
    anyhow::ensure!(
        status == 200,
        "HTTP request failed ({status}): {}",
        String::from_utf8_lossy(&bytes)
    );
    Ok(bytes)
}

pub(super) fn check_request_body(req: &CheckShardHttpRequest) -> Result<Vec<u8>> {
    let mut value = serde_json::to_value(req)?;
    value["timeout_ms"] = serde_json::to_value(invocation_timeout_ms())?;
    value["policy_tags"] = serde_json::to_value(request_policy(&Default::default()))?;
    Ok(serde_json::to_vec(&value)?)
}

pub(super) fn generate_daemon_auth_token(pid: u32, port: u16) -> String {
    let now_ns = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-daemon-token-v1:");
    h.update(&pid.to_le_bytes());
    h.update(&port.to_le_bytes());
    h.update(&now_ns.to_le_bytes());
    h.update(next_tmp_id().as_bytes());
    h.finalize().to_hex()[..32].to_string()
}

fn open_daemon_state_parent_fd(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<(fs::File, String)> {
    let leaf = path.file_name().and_then(|s| s.to_str())
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::InvalidInput, "invalid daemon state path"))?;
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
    if let Some(sr) = store_anchor { crate::shm_cache::register_store_root(sr); }
    let dir_fd = match store_anchor.filter(|sr| crate::db::rel_inside_store(sr, path).is_ok()) {
        Some(sr) if parent == sr => crate::db::open_dir_fd(sr, false)?,
        Some(sr) => crate::db::open_store_dir_fd(sr, parent, false)?,
        None => crate::shm_cache::open_staging_dir_nofollow(parent)?,
    };
    Ok((dir_fd, leaf.to_string()))
}

pub(crate) fn read_daemon_state_file_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<Option<String>> {
    use std::os::unix::io::AsRawFd;
    let (dfd, leaf) = match open_daemon_state_parent_fd(store_anchor, path) {
        Ok(p) => p,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    let c = crate::db::c_store_leaf(&leaf)?;
    match crate::db::stat_in_dir_nofollow(&dfd, &c) {
        Ok((m, _, _)) if (m & libc::S_IFMT) != libc::S_IFREG => return Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
        _ => {}
    }
    match crate::db::open_regular_at_nofollow(dfd.as_raw_fd(), &c) {
        Ok((mut f, _)) => { let mut s = String::new(); std::io::Read::read_to_string(&mut f, &mut s)?; Ok(Some(s)) }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

pub(crate) fn write_daemon_state_file_private(store_anchor: Option<&Path>, path: &Path, json_bytes: &[u8]) -> std::io::Result<()> {
    if let Some(sr) = store_anchor.filter(|sr| !sr.as_os_str().is_empty() && !sr.exists()) {
        if fs::symlink_metadata(sr).is_ok_and(|m| m.file_type().is_symlink()) { return Err(std::io::Error::from_raw_os_error(libc::ELOOP)); }
        fs::create_dir_all(sr)?;
    }
    let (dir_fd, leaf) = open_daemon_state_parent_fd(store_anchor, path)?;
    crate::db::write_in_dir_fd_nofollow(&dir_fd, None, &leaf, 0o600, false, |f| std::io::Write::write_all(f, json_bytes))
}

fn unlink_daemon_entry_nofollow(store_anchor: Option<&Path>, path: &Path, fmt: libc::mode_t) -> std::io::Result<bool> {
    let (dir_fd, leaf) = match open_daemon_state_parent_fd(store_anchor, path) {
        Ok(p) => p,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e),
    };
    let c = crate::db::c_store_leaf(&leaf)?;
    match crate::db::stat_in_dir_nofollow(&dir_fd, &c) {
        Ok((m, _, _)) if (m & libc::S_IFMT) == fmt => crate::db::unlinkat_in_dir(&dir_fd, &c).map(|_| true),
        Ok(_) => Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}
pub(crate) fn unlink_daemon_state_file_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<bool> { unlink_daemon_entry_nofollow(store_anchor, path, libc::S_IFREG) }
pub(crate) fn unlink_daemon_socket_nofollow(store_anchor: Option<&Path>, path: &Path) -> std::io::Result<bool> { unlink_daemon_entry_nofollow(store_anchor, path, libc::S_IFSOCK) }

/// `(dev, ino, size, mtime, mtime_nsec, ctime, ctime_nsec)` of an opened executable.
type ExeFileIdentity = (u64, u64, u64, i64, i64, i64, i64);

pub(super) static EXE_BLAKE3_MEMO: std::sync::OnceLock<
    std::sync::Mutex<std::collections::HashMap<(PathBuf, ExeFileIdentity), [u8; 32]>>,
> = std::sync::OnceLock::new();

/// BLAKE3 of the executable at `exe`, memoized on the identity of the file actually opened
/// (device, inode, size, mtime and ctime), so a replacement that keeps size and mtime is still
/// a new generation; a file that changes while being hashed has no identity (H-C3c-04).
pub(crate) fn binary_blake3_digest(exe: &Path) -> Option<[u8; 32]> {
    use std::os::unix::fs::MetadataExt;
    let identity = |m: fs::Metadata| -> ExeFileIdentity {
        (m.dev(), m.ino(), m.len(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec())
    };
    let mut file = fs::File::open(exe).ok()?;
    let before = identity(file.metadata().ok()?);
    let key = (exe.to_path_buf(), before);
    let memo = EXE_BLAKE3_MEMO.get_or_init(Default::default);
    if let Some(&cached) = memo.lock().ok().as_ref().and_then(|guard| guard.get(&key)) {
        return Some(cached);
    }
    let mut hasher = blake3::Hasher::new();
    std::io::copy(&mut file, &mut hasher).ok()?;
    let digest = *hasher.finalize().as_bytes();
    (identity(file.metadata().ok()?) == before).then_some(())?;
    if let Ok(mut guard) = memo.lock() {
        if guard.len() >= 64 {
            guard.clear();
        }
        guard.insert(key, digest);
    }
    Some(digest)
}

pub(crate) fn binary_digest_stamp(digest: &[u8; 32]) -> (i64, i64) {
    let sec = i64::from_le_bytes(digest[0..8].try_into().expect("8 bytes"));
    let nsec = i64::from_le_bytes(digest[8..16].try_into().expect("8 bytes"));
    (sec, nsec)
}

pub(crate) fn current_exe_identity_stamp(exe: &Path) -> Option<(i64, i64)> {
    let digest = binary_blake3_digest(exe)?;
    Some(binary_digest_stamp(&digest))
}

pub(crate) fn resolved_toolchain_id() -> String {
    if let Ok(tc) = std::env::var("ELAN_TOOLCHAIN") {
        let trimmed = tc.trim();
        if !trimmed.is_empty() {
            return trimmed.to_string();
        }
    }
    if let Ok(proj) = std::env::var("TURBO_LEAN_PROJECT_DIR") {
        let trimmed = proj.trim();
        if !trimmed.is_empty() {
            return crate::lake_build::detect_toolchain(Path::new(trimmed));
        }
    }
    if let Ok(cwd) = std::env::current_dir() {
        return crate::lake_build::detect_toolchain(&cwd);
    }
    "leanprover/lean4:v4.36.0".to_string()
}

/// Deterministic daemon namespace tag `(exe_tag, stamp_sec, stamp_nsec)` keyed on
/// `(binary_blake3_digest, build_epoch, resolved_toolchain_id, optional_cache_root)` rather than
/// `(exe_path, size, mtime)`, so N worktrees invoking identical `turbo-lean` binaries against the
/// same cache root share ONE daemon socket & worker pool while isolated `--cache-dir` /
/// `TURBO_LEAN_HOME` tenants stay completely segregated.
pub fn daemon_paths_key_for_binary(
    exe: &Path,
    toolchain_id: &str,
) -> Option<(String, i64, i64)> {
    daemon_paths_key_for_binary_and_cache(exe, toolchain_id, None)
}

pub(crate) fn daemon_paths_key_for_binary_and_cache(
    exe: &Path,
    toolchain_id: &str,
    cache_root: Option<&Path>,
) -> Option<(String, i64, i64)> {
    let binary_digest = binary_blake3_digest(exe)?;
    let (stamp_sec, stamp_nsec) = binary_digest_stamp(&binary_digest);
    let mut exe_hasher = blake3::Hasher::new();
    exe_hasher.update(b"turbo-lean-daemon-cas:v3:");
    exe_hasher.update(&binary_digest);
    exe_hasher.update(b":");
    exe_hasher.update(crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    exe_hasher.update(b":");
    exe_hasher.update(toolchain_id.trim().as_bytes());
    if let Some(root) = cache_root {
        let norm_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        exe_hasher.update(b":");
        exe_hasher.update(norm_root.as_os_str().as_encoded_bytes());
    }
    let exe_tag = exe_hasher.finalize().to_hex()[..12].to_string();
    Some((exe_tag, stamp_sec, stamp_nsec))
}

pub(super) fn current_exe_daemon_paths_for_root(
    cache_root: &Path,
) -> Option<(PathBuf, i64, i64, PathBuf, PathBuf)> {
    crate::shm_cache::register_store_root(cache_root);
    let mut current_exe = std::env::current_exe().ok()?;
    if current_exe.file_name().is_some_and(|n| n != "turbo-lean") {
        current_exe = current_exe.ancestors().skip(1).find_map(|d| {
            let p = d.join("turbo-lean");
            p.is_file().then_some(p)
        })?;
    }
    let tc_id = resolved_toolchain_id();
    let (exe_tag, exe_stamp_sec, exe_stamp_nsec) =
        daemon_paths_key_for_binary_and_cache(&current_exe, &tc_id, Some(cache_root))?;
    let name = format!("zygote_daemon_cas_{}", exe_tag);
    let daemon_cache_dir = private_staging_child(&name)
        .or_else(|_| {
            let dir = cache_root.join("staging").join(&name);
            crate::shm_cache::ensure_private_dir_all(&dir)?;
            Ok::<_, anyhow::Error>(dir)
        })
        .ok()?;
    let state_file = daemon_cache_dir.join("zygote_daemon.json");
    Some((
        current_exe,
        exe_stamp_sec,
        exe_stamp_nsec,
        daemon_cache_dir,
        state_file,
    ))
}

pub(super) fn current_exe_daemon_paths(
    store: &TurboStore,
) -> Option<(PathBuf, i64, i64, PathBuf, PathBuf)> {
    current_exe_daemon_paths_for_root(&store.root)
}

pub(super) fn check_existing_daemon_state_anchored(
    store_anchor: Option<&Path>,
    path: &Path,
    exe_mtime_sec: i64,
    exe_mtime_nsec: i64,
) -> Option<(String, String)> {
    let content = read_daemon_state_file_nofollow(store_anchor, path).ok()??;
    let info: LocalZygoteDaemonInfo = serde_json::from_str(&content).ok()?;
    if !cfg!(test) && !path.parent()?.file_name()?.to_string_lossy().starts_with("zygote_daemon_cas_") {
        return None;
    }
    if info.policy != daemon_policy() {
        return None;
    }
    // Read-only: a stale record is retired only by `retire_daemon_record`, under leadership.
    if !record_matches_binary(&info, exe_mtime_sec, exe_mtime_nsec) {
        return None;
    }
    #[cfg(unix)]
    {
        let alive = if info.pid == 0 {
            false
        } else {
            #[cfg(all(target_os = "linux", not(test)))]
            {
                owned_process_alive(info.pid)
                    && ((info.pid == std::process::id() && std::env::var_os("TURBO_LEAN_DAEMON").is_some())
                        || owned_lifecycle_process(info.pid, None, None))
            }
            #[cfg(all(target_os = "linux", test))]
            {
                owned_process_alive(info.pid)
            }
            #[cfg(not(target_os = "linux"))]
            {
                portable_process_alive(info.pid)
            }
        };
        if alive {
            remember_daemon_socket(&format!("http://{}", info.addr), path);
            return Some((format!("http://{}", info.addr), info.auth_token));
        }
        None
    }
    #[cfg(not(unix))]
    {
        let sock_addr: std::net::SocketAddr = info.addr.parse().ok()?;
        if std::net::TcpStream::connect_timeout(&sock_addr, std::time::Duration::from_millis(10))
            .is_ok()
        {
            Some((format!("http://{}", info.addr), info.auth_token))
        } else {
            None
        }
    }
}

pub(super) fn check_store_daemon_json_ok(store_root: &Path) -> std::io::Result<()> {
    crate::shm_cache::register_store_root(store_root);
    let rfd = match crate::db::open_dir_fd(store_root, false) {
        Ok(fd) => fd,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    match crate::db::stat_in_dir_nofollow(&rfd, &crate::db::c_store_leaf("zygote_daemon.json")?) {
        Ok((m, _, _)) if (m & libc::S_IFMT) == libc::S_IFREG => Ok(()),
        Ok(_) => Err(std::io::Error::from_raw_os_error(libc::ELOOP)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e),
    }
}

fn record_matches_binary(info: &LocalZygoteDaemonInfo, exe_mtime_sec: i64, exe_mtime_nsec: i64) -> bool {
    info.exe_mtime_sec == exe_mtime_sec
        && info.exe_mtime_nsec == exe_mtime_nsec
        && info.build_epoch == crate::TURBO_LEAN_BUILD_EPOCH
}

pub(crate) fn has_active_local_zygote_daemon(store: &TurboStore) -> bool {
    if daemon_disabled() || check_store_daemon_json_ok(&store.root).is_err() { return false; }
    let Some((_, exe_mtime_sec, exe_mtime_nsec, _, state_file)) = current_exe_daemon_paths(store) else { return false; };
    check_existing_daemon_state_anchored(Some(&store.root), &state_file, exe_mtime_sec, exe_mtime_nsec)
        .or_else(|| check_existing_daemon_state_anchored(Some(&store.root), &store.root.join("zygote_daemon.json"), exe_mtime_sec, exe_mtime_nsec))
        .is_some()
}

/// What a probe of a record's leader lock proves.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LeaderProbe {
    /// A live daemon leads the record.
    Held,
    /// No daemon leads the record.
    Free,
    /// The lock cannot be inspected. Ownership is unknown, never proof that no leader exists:
    /// nothing is spawned, signalled or removed on its account (H-C3c-01).
    Unknown,
}

impl From<bool> for LeaderProbe {
    fn from(held: bool) -> Self {
        if held { Self::Held } else { Self::Free }
    }
}

/// A serving daemon's claim on its record. Only `Acquired` lets a daemon with a record or
/// socket serve: a lock that cannot be named, opened or taken is an error (H-C3c-01).
pub(crate) enum LeaderClaim {
    Acquired(crate::shm_cache::FlockGuard),
    /// Another live daemon leads the record: exit without touching its socket or records.
    Contended,
    /// No record or socket applies (a foreground `serve`).
    NotApplicable,
}

/// `path` with its longest existing prefix resolved by `fs::canonicalize` and the rest
/// appended, so relative, `.` and symlinked spellings of one record or store name one lock
/// (H-C3c-04). A `..` below the existing prefix is refused, not guessed.
pub(crate) fn canonical_record_path(path: &Path) -> std::io::Result<PathBuf> {
    let absolute = std::path::absolute(path)?;
    let (mut head, mut tail) = (absolute.as_path(), Vec::new());
    loop {
        match fs::canonicalize(head) {
            Ok(resolved) => return Ok(tail.iter().rev().fold(resolved, |p, leaf| p.join(leaf))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                tail.push(head.file_name().ok_or(e)?);
                head = head.parent().ok_or(std::io::ErrorKind::NotFound)?;
            }
            Err(e) => return Err(e),
        }
    }
}

#[cfg(test)]
thread_local! {
    /// Injected `flock(2)` errno for this test thread's leader-lock calls.
    pub(super) static LEADER_FLOCK_FAULT: std::cell::Cell<Option<i32>> = const { std::cell::Cell::new(None) };
}

/// The leadership of one daemon discovery record (`state_file`): the serving daemon holds
/// `LOCK_EX` on `<store>/locks/<namespace>-<record digest>.leader.lock` for its whole life, so a
/// second daemon for the same store and record refuses to start and no client replaces a live
/// one (D6/D8). The inode lives under the store, never in staging, which cleanup may delete.
pub(crate) struct DaemonLeaderLock {
    store_root: PathBuf,
    leaf: String,
}

impl DaemonLeaderLock {
    pub(crate) fn for_record(store_root: &Path, state_file: &Path) -> std::io::Result<Self> {
        let state_file = canonical_record_path(state_file)?;
        let namespace = state_file.parent().and_then(Path::file_name).and_then(|n| n.to_str())
            .ok_or(std::io::ErrorKind::InvalidInput)?;
        let digest = blake3::hash(state_file.as_os_str().as_encoded_bytes()).to_hex();
        let namespace = namespace.strip_prefix("zygote_daemon_cas_").unwrap_or(namespace);
        let leaf = format!("zygote_daemon_{namespace}-{}.leader.lock", &digest[..12]);
        crate::db::c_store_leaf(&leaf)?;
        // Client and daemon run in different directories: name the store canonically.
        Ok(Self { store_root: canonical_record_path(store_root)?, leaf })
    }

    pub(super) fn path(&self) -> PathBuf {
        self.store_root.join("locks").join(&self.leaf)
    }

    fn flock(file: &fs::File, op: libc::c_int) -> std::io::Result<bool> {
        use std::os::unix::io::AsRawFd;
        #[cfg(test)]
        if let Some(errno) = LEADER_FLOCK_FAULT.with(|f| f.get()) {
            return Err(std::io::Error::from_raw_os_error(errno));
        }
        loop {
            if unsafe { libc::flock(file.as_raw_fd(), op | libc::LOCK_NB) } == 0 {
                return Ok(true);
            }
            let error = std::io::Error::last_os_error();
            match error.kind() {
                std::io::ErrorKind::Interrupted => continue,
                std::io::ErrorKind::WouldBlock => return Ok(false),
                _ => return Err(error),
            }
        }
    }

    /// Take leadership for the caller's lifetime. Clients only probe with a momentary shared
    /// lock, so a free lock is retried for `patience`; `Ok(None)` means a live leader holds it.
    pub(crate) fn acquire(
        &self,
        patience: std::time::Duration,
    ) -> std::io::Result<Option<crate::shm_cache::FlockGuard>> {
        let file = crate::db::open_store_lock_file(&self.store_root, &self.leaf, true)?;
        let deadline = std::time::Instant::now() + patience;
        loop {
            if Self::flock(&file, libc::LOCK_EX)? {
                return Ok(Some(crate::shm_cache::FlockGuard(file)));
            }
            if std::time::Instant::now() >= deadline {
                return Ok(None);
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }

    /// Whether a live daemon (possibly this process) leads. Never blocks and never creates the
    /// lock; only a missing lock proves `Free`, any other failure is `Unknown`.
    pub(crate) fn probe(&self) -> LeaderProbe {
        match crate::db::open_store_lock_file(&self.store_root, &self.leaf, false) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => LeaderProbe::Free,
            Err(_) => LeaderProbe::Unknown,
            // The probe's shared lock is released when `file` drops.
            Ok(file) => match Self::flock(&file, libc::LOCK_SH) {
                Ok(true) => LeaderProbe::Free,
                Ok(false) => LeaderProbe::Held,
                Err(_) => LeaderProbe::Unknown,
            },
        }
    }

    pub(crate) fn held(&self) -> bool {
        self.probe() == LeaderProbe::Held
    }

    /// Serialize the startups and dead-record retirements of this record (blocking). It sits
    /// beside the leader lock, named by the same canonical record identity, so it is private and
    /// usable wherever the record lives (a non-private staging dir, the store's `staging/`
    /// fallback) and survives namespace purges. Failure is an error, never an unlocked start.
    pub(super) fn spawn_lock(&self) -> std::io::Result<crate::shm_cache::FlockGuard> {
        let stem = self.leaf.strip_suffix(".leader.lock").ok_or(std::io::ErrorKind::InvalidInput)?;
        let file = crate::db::open_store_lock_file(&self.store_root, &format!("{stem}.spawn.lock"), true)?;
        while !Self::flock(&file, libc::LOCK_EX)? {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        Ok(crate::shm_cache::FlockGuard(file))
    }

    /// Wait up to `wait` for the leader to release the record; `false` while ownership is held
    /// or cannot be established.
    fn await_free(&self, wait: std::time::Duration) -> bool {
        let deadline = std::time::Instant::now() + wait;
        loop {
            match self.probe() {
                LeaderProbe::Free => return true,
                LeaderProbe::Unknown => return false,
                LeaderProbe::Held if std::time::Instant::now() >= deadline => return false,
                LeaderProbe::Held => std::thread::sleep(std::time::Duration::from_millis(25)),
            }
        }
    }
}

/// The serving daemon's half of [`DaemonLeaderLock`], keyed on its record (or, without one, on
/// its socket). A foreground `serve` (`is_daemon` false, or neither) is `NotApplicable`.
pub(crate) fn claim_daemon_leadership(is_daemon: bool) -> Result<LeaderClaim> {
    let var = |key| std::env::var_os(key).filter(|s| !s.is_empty()).map(PathBuf::from);
    if !is_daemon {
        return Ok(LeaderClaim::NotApplicable);
    }
    let record = var("TURBO_LEAN_DAEMON_STATE_FILE").or_else(|| var("TURBO_LEAN_DAEMON_SOCKET"));
    anyhow::ensure!(
        record.is_some() || var("TURBO_LEAN_DAEMON_PARENT_STATE_FILE").is_none(),
        "daemon publishes a store record without a record of its own"
    );
    claim_daemon_leadership_for(
        var("TURBO_LEAN_HOME").as_deref(),
        record.as_deref(),
        std::time::Duration::from_secs(2),
    )
}

pub(super) fn claim_daemon_leadership_for(
    home: Option<&Path>,
    record: Option<&Path>,
    patience: std::time::Duration,
) -> Result<LeaderClaim> {
    let Some(record) = record else { return Ok(LeaderClaim::NotApplicable) };
    let home = home.context("daemon record without a TURBO_LEAN_HOME store identity")?;
    let lock = DaemonLeaderLock::for_record(home, record)
        .with_context(|| format!("daemon leadership identity of {}", record.display()))?;
    match lock.acquire(patience).with_context(|| format!("daemon leadership lock {}", lock.path().display()))? {
        Some(guard) => Ok(LeaderClaim::Acquired(guard)),
        None => Ok(LeaderClaim::Contended),
    }
}

/// What `/health` reports, to a caller holding the token only, about the responding daemon,
/// and what a spawner requires of its own child before trusting it (H-C3c-03).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct DaemonIdentity {
    pub(crate) pid: u32,
    pub(crate) generation: String,
    /// Canonical store (`TURBO_LEAN_HOME`) the daemon serves and publishes into.
    pub(crate) store: Option<PathBuf>,
    pub(crate) exe_stamp: (i64, i64),
    pub(crate) build_epoch: String,
}

/// Serialize every daemon's record publication and withdrawal in one store, so a generation
/// removes a record only while it still names that generation: binary upgrades overlap and
/// share `<store>/zygote_daemon.json` (H-C3c-04).
fn with_record_lock<R>(home: &Path, f: impl FnOnce() -> std::io::Result<R>) -> std::io::Result<R> {
    use std::os::unix::io::AsRawFd;
    let file = crate::db::open_store_lock_file(home, "zygote_daemon_records.lock", true)?;
    while unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX) } != 0 {
        let error = std::io::Error::last_os_error();
        if error.kind() != std::io::ErrorKind::Interrupted {
            return Err(error);
        }
    }
    let _guard = crate::shm_cache::FlockGuard(file);
    f()
}

/// Remove `path` (anchored at `anchor`) only while it names `generation`.
pub(crate) fn withdraw_daemon_record(home: &Path, anchor: Option<&Path>, path: &Path, generation: &str) -> std::io::Result<bool> {
    with_record_lock(home, || {
        let named = read_daemon_state_file_nofollow(anchor, path)?
            .and_then(|c| serde_json::from_str::<LocalZygoteDaemonInfo>(&c).ok())
            .is_some_and(|info| info.generation == generation);
        if named { unlink_daemon_state_file_nofollow(anchor, path) } else { Ok(false) }
    })
}

/// The serving daemon's discovery records. The leader is their only publisher: it writes them
/// once its sockets are bound, restores its own record when it stops naming this generation,
/// and at shutdown withdraws each only while it still names this generation (H-C3c-03/04).
pub(crate) struct DaemonPublication {
    pub(crate) identity: DaemonIdentity,
    home: Option<PathBuf>,
    anchor: Option<PathBuf>,
    own: Option<PathBuf>,
    shared: Option<PathBuf>,
    info: LocalZygoteDaemonInfo,
    bytes: Vec<u8>,
    checked: std::time::Instant,
}

impl DaemonPublication {
    /// From the launcher's environment. Refuses to be another binary than the one the spawner
    /// chose the namespace for (`TURBO_LEAN_DAEMON_EXE_STAMP`).
    pub(crate) fn from_env(listen_addr: &str, anchor: Option<&Path>) -> Result<Self> {
        let var = |key| std::env::var_os(key).filter(|s| !s.is_empty()).map(PathBuf::from);
        // The running image, even if its path was replaced since `exec`.
        #[cfg(target_os = "linux")]
        let exe = PathBuf::from("/proc/self/exe");
        #[cfg(not(target_os = "linux"))]
        let exe = std::env::current_exe()?;
        let exe_stamp = current_exe_identity_stamp(&exe).context("daemon binary identity")?;
        if let Ok(expected) = std::env::var("TURBO_LEAN_DAEMON_EXE_STAMP") {
            anyhow::ensure!(
                expected == format!("{}:{}", exe_stamp.0, exe_stamp.1),
                "daemon binary is not the generation its spawner selected ({expected})"
            );
        }
        let pid = std::process::id();
        let generation = std::env::var("TURBO_LEAN_DAEMON_GENERATION").ok().filter(|g| !g.is_empty())
            .unwrap_or_else(|| generate_daemon_auth_token(pid, 0));
        let home = var("TURBO_LEAN_HOME").map(|h| canonical_record_path(&h)).transpose()?;
        let (own, shared) = (var("TURBO_LEAN_DAEMON_STATE_FILE"), var("TURBO_LEAN_DAEMON_PARENT_STATE_FILE"));
        anyhow::ensure!(home.is_some() || own.is_none() && shared.is_none(), "daemon records need TURBO_LEAN_HOME");
        let info = LocalZygoteDaemonInfo {
            addr: listen_addr.to_string(),
            pid,
            exe_mtime_sec: exe_stamp.0,
            exe_mtime_nsec: exe_stamp.1,
            auth_token: std::env::var("TURBO_LEAN_DAEMON_TOKEN").unwrap_or_default(),
            policy: daemon_policy(),
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
            generation: generation.clone(),
        };
        Ok(Self {
            identity: DaemonIdentity { pid, generation, store: home.clone(), exe_stamp, build_epoch: info.build_epoch.clone() },
            bytes: serde_json::to_vec(&info)?,
            info,
            home,
            anchor: anchor.map(Path::to_path_buf),
            own,
            shared,
            checked: std::time::Instant::now(),
        })
    }

    fn records(&self) -> impl Iterator<Item = (Option<&Path>, &Path)> {
        let own = self.own.iter().map(|p| (self.anchor.as_deref(), p.as_path()));
        own.chain(self.shared.iter().map(|p| (self.home.as_deref(), p.as_path())))
    }

    /// Publish every record, or withdraw what was written and fail: a leader nobody can
    /// discover must not serve.
    pub(crate) fn publish(&self) -> Result<()> {
        let Some(home) = self.home.as_deref() else { return Ok(()) };
        for (anchor, path) in self.records() {
            if let Err(error) = with_record_lock(home, || write_daemon_state_file_private(anchor, path, &self.bytes)) {
                self.withdraw(&[]);
                return Err(error).with_context(|| format!("publishing daemon record {}", path.display()));
            }
        }
        Ok(())
    }

    /// Restore this leader's own record (never the store-wide one other generations share)
    /// once it stops routing to this generation (gone, damaged, or naming another address, pid,
    /// token or generation); checked at most once a second. A record that still routes here but
    /// claims another binary or epoch is not masked: clients replace this leader through its
    /// authenticated `/shutdown`.
    pub(crate) fn refresh(&mut self) {
        let (Some(home), Some(own)) = (self.home.as_deref(), self.own.as_deref()) else { return };
        if self.checked.elapsed() < std::time::Duration::from_secs(1) {
            return;
        }
        self.checked = std::time::Instant::now();
        let anchor = self.anchor.as_deref();
        let routes_here = |c: String| {
            serde_json::from_str::<LocalZygoteDaemonInfo>(&c).is_ok_and(|info| {
                (&info.addr, info.pid, &info.auth_token, &info.generation)
                    == (&self.info.addr, self.info.pid, &self.info.auth_token, &self.info.generation)
            })
        };
        if !read_daemon_state_file_nofollow(anchor, own).ok().flatten().is_some_and(routes_here) {
            let _ = with_record_lock(home, || write_daemon_state_file_private(anchor, own, &self.bytes));
        }
    }

    /// Withdraw every record (and `extra` ones) that still names this generation.
    pub(crate) fn withdraw(&self, extra: &[PathBuf]) {
        let Some(home) = self.home.as_deref() else { return };
        let extra = extra.iter().map(|p| (self.anchor.as_deref(), p.as_path()));
        for (anchor, path) in self.records().chain(extra) {
            let _ = withdraw_daemon_record(home, anchor, path, &self.identity.generation);
        }
    }
}

/// `(exe, exe stamp sec, exe stamp nsec, namespace dir, record)` of a client's shared daemon.
pub(super) type DaemonPaths = (PathBuf, i64, i64, PathBuf, PathBuf);

fn adopt_wait() -> std::time::Duration {
    std::time::Duration::from_millis(env_ms("TURBO_LEAN_DAEMON_ADOPT_WAIT_MS").unwrap_or(15_000))
}

/// Wait for a live leader's discovery record instead of replacing the leader: `None` once the
/// leader is gone, its ownership is unknown, or `wait` passes without a record.
fn await_leader_record(
    leader: &DaemonLeaderLock,
    wait: std::time::Duration,
    read_record: impl Fn() -> Option<(String, String)>,
) -> Option<(String, String)> {
    let deadline = std::time::Instant::now() + wait;
    loop {
        if let Some(hit) = read_record() {
            return Some(hit);
        }
        if !leader.held() || std::time::Instant::now() >= deadline {
            return None;
        }
        std::thread::sleep(std::time::Duration::from_millis(25));
    }
}

fn env_ms(key: &str) -> Option<u64> {
    std::env::var(key).ok().and_then(|v| v.trim().parse().ok())
}

/// Retire a record no daemon leads, with its socket (or, with `drop_namespace`, the whole
/// staging namespace another binary generation left). Holds the record's leader lock
/// exclusively throughout, so it refuses while a daemon leads (`Ok(false)`) or when ownership
/// cannot be established (`Err`), and removes the record only while it is still exactly
/// `observed` (`None`: absent), never a successor's publication. Never signals a process (H-C3c-02).
pub(super) fn retire_daemon_record(home: &Path, state_file: &Path, observed: Option<&str>, drop_namespace: bool) -> Result<bool> {
    let lock = DaemonLeaderLock::for_record(home, state_file)?;
    let Some(_ownership) = lock.acquire(std::time::Duration::ZERO)? else { return Ok(false) };
    if read_daemon_state_file_nofollow(Some(home), state_file)?.as_deref() != observed {
        return Ok(false);
    }
    let dir = state_file.parent().context("daemon record directory")?;
    let namespace = dir.file_name().and_then(|n| n.to_str()).filter(|n| n.starts_with("zygote_daemon_cas_"));
    match (namespace, dir.parent()) {
        (Some(leaf), Some(gp)) if drop_namespace => {
            if crate::db::rel_inside_store(home, dir).is_ok() {
                crate::db::remove_dir_tree_at_nofollow(&crate::db::open_store_dir_fd(home, gp, false)?, leaf)?;
            } else {
                remove_owned_staging(dir)?;
            }
            crate::shm_cache::ensure_private_dir_all(dir)?;
        }
        _ => {
            unlink_daemon_state_file_nofollow(Some(home), state_file)?;
            let _ = unlink_daemon_socket_nofollow(Some(home), &dir.join("daemon.sock"));
        }
    }
    Ok(true)
}

/// Retire the generation behind `token` after positive evidence of its death: under the
/// record's spawn lock (none, none retired), and only while the record still names that token.
pub(super) fn retire_dead_daemon_record(home: &Path, state_file: &Path, token: &str) -> bool {
    let Ok(leader) = DaemonLeaderLock::for_record(home, state_file) else { return false };
    let Ok(_spawn_lock) = leader.spawn_lock() else { return false };
    let Ok(Some(raw)) = read_daemon_state_file_nofollow(Some(home), state_file) else { return false };
    serde_json::from_str::<LocalZygoteDaemonInfo>(&raw).is_ok_and(|info| info.auth_token == token)
        && retire_daemon_record(home, state_file, Some(&raw), false).unwrap_or(false)
}

/// Ask the live leader that `info` names (a record of another binary or epoch) to stop serving:
/// over the record's private socket only, with the record's token and naming its generation, so
/// only a daemon that owns those credentials stops, and it stops itself, withdrawing its records
/// and releasing leadership. `true` only once that daemon confirms its pid, generation and
/// store. Nothing is ever signalled on the record's word (H-C3c-02).
fn request_leader_retirement(home: &Path, state_file: &Path, info: &LocalZygoteDaemonInfo) -> bool {
    use std::os::unix::fs::FileTypeExt;
    let Some(socket) = state_file.parent().map(|d| d.join("daemon.sock")) else { return false };
    if info.auth_token.is_empty()
        || info.generation.is_empty()
        || !fs::symlink_metadata(&socket).is_ok_and(|m| m.file_type().is_socket())
    {
        return false;
    }
    let url = format!("http://{}", info.addr);
    remember_daemon_socket(&url, state_file);
    let body = serde_json::json!({ "generation": info.generation }).to_string();
    let Ok(reply) = http_request_with_timeout_and_token(
        "POST",
        &format!("{url}/shutdown"),
        "application/json",
        body.as_bytes(),
        Some(2_000),
        Some(&info.auth_token),
        || {},
    ) else {
        return false;
    };
    serde_json::from_slice::<serde_json::Value>(&reply)
        .ok()
        .and_then(|v| serde_json::from_value::<DaemonIdentity>(v.get("daemon")?.clone()).ok())
        .is_some_and(|id| {
            id.pid == info.pid && id.generation == info.generation && id.store == canonical_record_path(home).ok()
        })
}

pub(crate) fn ensure_local_zygote_daemon_with_token(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
) -> Option<(String, String)> {
    if daemon_disabled() || check_store_daemon_json_ok(&store.root).is_err() { return None; }
    let _lifecycle = lifecycle_lock(false).ok()?;
    let paths = current_exe_daemon_paths(store)?;
    ensure_daemon_for_record(&store.root, &paths, env_vars, adopt_wait())
}

/// Discover, adopt or (only when no daemon leads the record) start the shared daemon of
/// `paths` in store `home`. Discovery is read-only; an unknown leader is never replaced, and a
/// live one only when its record names another binary or epoch and it proves, with that
/// record's credentials, that it owns the record by stopping itself.
pub(super) fn ensure_daemon_for_record(
    home: &Path,
    paths: &DaemonPaths,
    env_vars: &std::collections::HashMap<String, String>,
    adopt_wait: std::time::Duration,
) -> Option<(String, String)> {
    let (current_exe, exe_mtime_sec, exe_mtime_nsec, daemon_cache_dir, state_file) = paths;
    let (exe_mtime_sec, exe_mtime_nsec) = (*exe_mtime_sec, *exe_mtime_nsec);
    // Without a leadership identity nothing is started or cleaned up (H-C3c-01).
    let leader = DaemonLeaderLock::for_record(home, state_file).ok()?;
    let read_record = || check_existing_daemon_state_anchored(Some(home), state_file, exe_mtime_sec, exe_mtime_nsec);
    if let Some(hit) = read_record().or_else(|| {
        (!env_vars.contains_key("TURBO_LEAN_REQUIRE_UNIX_DAEMON")).then(|| {
            check_existing_daemon_state_anchored(Some(home), &home.join("zygote_daemon.json"), exe_mtime_sec, exe_mtime_nsec)
        }).flatten()
    }) {
        return Some(hit);
    }

    // Startups of one record are serialized, and none happens without that lock: concurrent
    // unlocked startups would leave every losing client without the winner's record.
    let Ok(_spawn_lock) = leader.spawn_lock() else { return None };
    {
        check_store_daemon_json_ok(home).ok()?;
        if let Some(hit) = read_record() {
            return Some(hit);
        }
        let other_binary = |observed: Option<&str>| {
            observed
                .and_then(|c| serde_json::from_str::<LocalZygoteDaemonInfo>(c).ok())
                .filter(|info| !record_matches_binary(info, exe_mtime_sec, exe_mtime_nsec))
        };
        let mut replaced = false;
        match leader.probe() {
            // A live leader of another binary or epoch is replaced only once it proves, with
            // its record's credentials, that it owns the record, and then stops itself; one that
            // cannot is left alone (fail closed). Any other live leader without a usable
            // record is starting, publishing or restoring it: adopt it, never replace it.
            LeaderProbe::Held => {
                let observed = read_daemon_state_file_nofollow(Some(home), state_file).ok().flatten();
                let Some(info) = other_binary(observed.as_deref()) else {
                    return await_leader_record(&leader, adopt_wait, read_record);
                };
                if !request_leader_retirement(home, state_file, &info) || !leader.await_free(adopt_wait) {
                    return None;
                }
                replaced = true;
            }
            LeaderProbe::Unknown => return None,
            LeaderProbe::Free => {}
        }
        // Nobody leads: retire what a dead (or other-binary) generation left, under leadership.
        let observed = read_daemon_state_file_nofollow(Some(home), state_file).ok()?;
        let other_binary = replaced || other_binary(observed.as_deref()).is_some();
        if !retire_daemon_record(home, state_file, observed.as_deref(), other_binary).ok()? {
            return await_leader_record(&leader, adopt_wait, read_record);
        }
        let port = TcpListener::bind("127.0.0.1:0")
            .ok()?
            .local_addr()
            .ok()?
            .port();
        let addr = format!("127.0.0.1:{}", port);
        let auth_token = generate_daemon_auth_token(std::process::id(), port);
        let generation = generate_daemon_auth_token(std::process::id(), port);

        let mut cmd = Command::new(current_exe);
        cmd.current_dir(daemon_cache_dir)
            .arg("--cache-dir")
            .arg(daemon_cache_dir)
            .args(["serve", "--listen", &addr]);
        for (k, v) in env_vars {
            if !matches!(
                k.as_str(),
                "LEAN_PATH" | "TURBO_LEAN_PROJECT_DIR" | "TURBO_LEAN_CALLER_CWD"
            ) {
                cmd.env(k, v);
            }
        }
        cmd.env_remove("LEAN_PATH")
            .env_remove("TURBO_LEAN_PROJECT_DIR")
            .env_remove("TURBO_LEAN_CALLER_CWD")
            .env_remove("TURBO_LEAN_TIMEOUT_MS");
        // The daemon runs in `daemon_cache_dir`: a relative home would name another store.
        cmd.env("TURBO_LEAN_HOME", std::path::absolute(home).unwrap_or_else(|_| home.to_path_buf()))
            .env("TURBO_LEAN_DAEMON", "1")
            .env("TURBO_LEAN_DAEMON_TOKEN", &auth_token)
            .env("TURBO_LEAN_DAEMON_GENERATION", &generation)
            .env("TURBO_LEAN_DAEMON_EXE_STAMP", format!("{exe_mtime_sec}:{exe_mtime_nsec}"))
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null());
        for key in REQUEST_POLICY_KEYS
            .into_iter()
            .chain(MCP_RUNTIME_POLICY_KEYS)
        {
            cmd.env_remove(key);
            cmd.env_remove(format!("{key}_FROM_CONFIG"));
        }
        cmd.env(
            "TURBO_LEAN_DAEMON_SOCKET",
            daemon_cache_dir.join("daemon.sock"),
        );
        #[cfg(unix)]
        if std::env::var("TURBO_LEAN_KEEP_PROCESS_GROUP").is_err() {
            use std::os::unix::process::CommandExt;
            cmd.process_group(0);
        }
        // The child publishes both records itself, once it leads and listens.
        cmd.env(
            "TURBO_LEAN_DAEMON_PARENT_STATE_FILE",
            home.join("zygote_daemon.json"),
        );
        cmd.env("TURBO_LEAN_DAEMON_STATE_FILE", state_file).env(
            "TURBO_LEAN_STAGING_DIR",
            crate::shm_cache::staging_shm_dir(),
        );
        let mut child = cmd.spawn().ok()?;
        let url = format!("http://{}", addr);
        remember_daemon_socket(&url, state_file);
        let expected = DaemonIdentity {
            pid: child.id(),
            generation,
            store: canonical_record_path(home).ok(),
            exe_stamp: (exe_mtime_sec, exe_mtime_nsec),
            build_epoch: crate::TURBO_LEAN_BUILD_EPOCH.to_string(),
        };
        let ready = wait_for_mcp_transport_child(
            &url,
            &auth_token,
            &daemon_cache_dir.join("daemon.sock"),
            Some(&expected),
            Some(&mut child),
        )
        .is_ok();
        // Only this generation's own record is returned; a child that is not ready (it lost
        // leadership, or is not this binary) is stopped and the actual leader adopted.
        match read_record().filter(|hit| ready && hit.0 == url && hit.1 == auth_token) {
            Some(hit) => Some(hit),
            None => {
                let _ = child.kill();
                let _ = child.wait();
                await_leader_record(&leader, adopt_wait, read_record)
            }
        }
    }
}

pub(super) static LAST_LOCAL_DAEMON_TOKEN: std::sync::OnceLock<std::sync::Mutex<Option<String>>> =
    std::sync::OnceLock::new();

pub(super) fn wait_for_mcp_transport(url: &str, token: &str, socket: &Path) -> Result<()> {
    wait_for_mcp_transport_child(url, token, socket, None, None)
}

/// Wait until `/health` answers on `socket`. With `expected`, only the daemon proving that
/// identity with `token` counts: another leader answering the same socket cannot (H-C3c-03).
/// A `child` that exited is never ready, whoever answers.
pub(super) fn wait_for_mcp_transport_child(
    url: &str,
    token: &str,
    socket: &Path,
    expected: Option<&DaemonIdentity>,
    mut child: Option<&mut std::process::Child>,
) -> Result<()> {
    let started = std::time::Instant::now();
    loop {
        if let Some(c) = child.as_deref_mut() {
            if c.try_wait().ok().flatten().is_some() {
                anyhow::bail!("Shared daemon exited before ready");
            }
        }
        if socket.exists() {
            if let Ok(bytes) = http_request_with_timeout_and_token(
                "GET",
                &format!("{url}/health"),
                "application/json",
                &[],
                Some(250),
                Some(token),
                || {},
            ) {
                let health = serde_json::from_slice::<serde_json::Value>(&bytes).unwrap_or_default();
                let identity = health.get("daemon").cloned().and_then(|v| serde_json::from_value::<DaemonIdentity>(v).ok());
                if health.get("ok").and_then(|v| v.as_bool()) == Some(true)
                    && expected.is_none_or(|e| identity.as_ref() == Some(e))
                {
                    return Ok(());
                }
            }
        }
        anyhow::ensure!(
            started.elapsed() < std::time::Duration::from_secs(10),
            "Shared daemon HTTP startup timed out"
        );
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

/// Open `TurboStore` with bounded backoff retry on transient SQLite lock contention
/// (`SQLITE_BUSY` / `database is locked`) when N concurrent worktree clients initialize
/// a fresh shared cache directory simultaneously.
pub(crate) fn open_store_with_retry(cache_dir: Option<&Path>) -> Result<TurboStore> {
    let mut last_err = None;
    for attempt in 0..40u64 {
        match TurboStore::open(cache_dir) {
            Ok(store) => return Ok(store),
            Err(err) => {
                let msg = format!("{err:#}");
                let transient = msg.contains("database is locked")
                    || msg.contains("database is busy")
                    || msg.contains("Error code 5")
                    || msg.contains("Error code 6");
                if !transient || attempt == 39 {
                    return Err(err);
                }
                last_err = Some(err);
                let delay_ms = 10 + ((attempt * 7 + (std::process::id() as u64 % 13)) % 35);
                std::thread::sleep(std::time::Duration::from_millis(delay_ms));
            }
        }
    }
    Err(last_err.unwrap_or_else(|| anyhow::anyhow!("Failed to open TurboStore")))
}

/// The caller-env carry of a forwarded MCP request: ONE struct serialized by the client
/// (`forward_mcp_request`) and serde-flattened into the server handler's request shape,
/// so the wire names live in exactly one place. The forwarder is compiled out of tests
/// and the server deserializes with serde defaults, so a field renamed on either side
/// used to DROP the carry silently, with no error anywhere;
/// `mcp_caller_carry_round_trips_its_wire_names` pins the names instead.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct McpCallerCarry {
    /// REQUIRED on the wire, as the pre-carry handler's inline struct already required
    /// it (no serde default there either, so an absent cwd always answered 400): every
    /// consumer anchors on this path, and the handler's raw-request leniency covers only
    /// fields the old handler tolerated missing. The optional cwd at the eval fast path
    /// is a different surface (an env variable, not this wire).
    pub(crate) caller_cwd: PathBuf,
    #[serde(default)]
    pub(crate) lean_path: Option<String>,
    #[serde(default)]
    pub(crate) ld_library_path: Option<String>,
    #[serde(default)]
    pub(crate) lean_stack_size_kb: Option<String>,
}

/// The WHOLE wire body of a forwarded `/mcp` request: the carry plus the request's other
/// five fields, ONE struct the client serializes and the server handler deserializes, so
/// every wire name lives in exactly one place (before this, the five non-carry names were
/// string literals on the client side duplicated against field names on the server side —
/// the same silent-drift shape the carry struct closed for its four).
/// `mcp_caller_carry_round_trips_its_wire_names` round-trips a helper-built body through
/// this type, the server's own.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct McpForwardBody {
    #[serde(flatten)]
    pub(crate) carry: McpCallerCarry,
    pub(crate) request: serde_json::Value,
    #[serde(default)]
    pub(crate) project_dir: Option<PathBuf>,
    pub(crate) cache_dir: PathBuf,
    /// Lenient on the wire: the server's own raw-body peek reads an absent `policy_tags`
    /// as empty, and the handler serves raw requests from other clients, so a strict
    /// field here would 400 a body the old handler served. `default` alone covers only a
    /// MISSING key — `"policy_tags": null` or a wrong-typed value would still 400 — so
    /// any shape that is not the field's own deserializes to the default instead.
    #[serde(default, deserialize_with = "lenient_policy_tags")]
    pub(crate) policy_tags: std::collections::BTreeMap<String, String>,
    /// Same leniency: the raw peek tolerates `"timeout_ms": "5000"`, `-1` or `1.5` by
    /// reading its default, so the typed field does too.
    #[serde(default, deserialize_with = "lenient_timeout_ms")]
    pub(crate) timeout_ms: Option<u64>,
}

/// Any wire shape that is not a string-to-string map reads as the empty default — the
/// raw-request tolerance the handler promises. ALL-OR-NOTHING, exactly like the server's
/// raw-body peek (each runs ONE `from_value` over the whole map): a mixed map reads
/// empty, never its valid half, so the two reads cannot disagree on which tags arrived.
/// A non-null malformed value is NAMED once per process (`null` stays silent: the
/// tolerated nothing-to-send spelling, not a malformed map).
fn lenient_policy_tags<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> std::result::Result<std::collections::BTreeMap<String, String>, D::Error> {
    let v = <serde_json::Value as serde::Deserialize>::deserialize(d)?;
    let is_null = v.is_null();
    Ok(serde_json::from_value(v).unwrap_or_else(|_| {
        if !is_null {
            warn_malformed_policy_tags_once("the typed forward-body read");
        }
        Default::default()
    }))
}

/// The policy-tags leniency is DELIBERATE and fail-safe — an unreadable map reads as
/// EMPTY, which is the forced untrusted posture, never a widened one — but it was silent:
/// a trusted caller whose tags arrive wrong-typed got the untrusted treatment with no
/// word anywhere. One line per process names it (once, not per request: a client that
/// sends one malformed body tends to send thousands).
pub(crate) fn warn_malformed_policy_tags_once(read: &str) {
    static WARNED: std::sync::Once = std::sync::Once::new();
    WARNED.call_once(|| {
        eprintln!(
            "[turbo-lean] warning: a request carried a `policy_tags` value that is not a \
             string-to-string map; it reads as EMPTY (the untrusted posture) — first seen \
             at {read}"
        );
    });
}

/// Any wire shape that is not a non-negative integer reads as `None` (the env-derived
/// default applies), matching the raw peek.
fn lenient_timeout_ms<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> std::result::Result<Option<u64>, D::Error> {
    let v = <serde_json::Value as serde::Deserialize>::deserialize(d)?;
    Ok(serde_json::from_value(v).unwrap_or_default())
}

/// Assemble the forwarded body from its parts — ungated (the forwarder itself is compiled
/// out of tests) so the round-trip test exercises the exact construction the wire sees,
/// the policy and timeout derivations included.
pub(crate) fn mcp_forward_body(
    req: &serde_json::Value,
    project_dir: Option<PathBuf>,
    cache_dir: PathBuf,
    carry: McpCallerCarry,
) -> McpForwardBody {
    McpForwardBody {
        carry,
        request: req.clone(),
        project_dir,
        cache_dir,
        policy_tags: super::mcp_caller_policy(),
        timeout_ms: req
            .get("timeout_ms")
            .and_then(|v| v.as_u64())
            .or_else(invocation_timeout_ms),
    }
}

#[cfg(not(test))]
pub(crate) fn forward_mcp_request(
    req: &serde_json::Value,
    project_dir: Option<&Path>,
    cache_dir: Option<&Path>,
) -> Result<serde_json::Value> {
    let cache_root = cache_dir
        .map(Path::to_path_buf)
        .unwrap_or_else(crate::shm_cache::cache_root);
    let paths = current_exe_daemon_paths_for_root(&cache_root).context("daemon paths")?;
    let absolute = |path: &Path| -> Result<PathBuf> {
        Ok(if path.is_absolute() {
            path.to_path_buf()
        } else {
            std::env::current_dir()?.join(path)
        })
    };
    let caller_cwd = std::env::current_dir()?;
    let caller_lean_path = crate::module_builder::caller_lean_path_utf8()?;
    // The client's library path travels WITH the request, split-filtered HERE so the
    // per-entry drop warnings print on the terminal of the user who exported the value
    // (kept entries are absolute or `$ORIGIN` and separator-free, so the `:`-join is
    // JSON-safe and the serve-side re-split is a no-op). An all-dropped or empty value
    // travels as nothing. The stack override rides the same way; a non-UTF-8 value cannot
    // (the helper's `var` refuses it), which only loses an override no Lean child could
    // read anyway. Both values come from the same ONE-decision helpers the builders read,
    // so a daemon-spawned forwarder (no request scope, `TURBO_LEAN_DAEMON` set) carries
    // None for both — the way `caller_lean_path_utf8` above already drops `LEAN_PATH` —
    // instead of forwarding its spawning client's stale values.
    let caller_ld_library_path = crate::module_builder::inherited_ld_library_path()
        .map(|v| {
            crate::module_builder::split_inherited_utf8_env_entries(&v, "LD_LIBRARY_PATH")
                .join(":")
        })
        .filter(|s| !s.is_empty());
    // Validate the carried override in the FORWARDER, through the one chokepoint rule,
    // so the invalid-value warning prints on the CLIENT's stderr (the user who exported
    // it), not in a daemon log nobody reads; the carry then travels already valid. None
    // stays None: "the client had no value" must not become a carried default.
    let caller_lean_stack_size_kb = crate::module_builder::inherited_lean_stack_size_kb()
        .map(|_| crate::module_builder::resolved_lean_stack_size_kb());
    // The whole wire body goes through the ONE shared struct (its doc has the why).
    let forward = mcp_forward_body(
        req,
        project_dir.map(absolute).transpose()?,
        absolute(&cache_root)?,
        McpCallerCarry {
            caller_cwd,
            lean_path: caller_lean_path,
            ld_library_path: caller_ld_library_path,
            lean_stack_size_kb: caller_lean_stack_size_kb,
        },
    );
    let body = serde_json::to_vec(&forward)?;
    // The HTTP deadline is the BODY's own timeout field, one derivation: the old second
    // derivation here could drift from what the server was told.
    let timeout = forward.timeout_ms;
    let route = LocalDaemonRoute {
        home: cache_root,
        store_dir: cache_dir.map(Path::to_path_buf),
        paths,
        env: [("TURBO_LEAN_REQUIRE_UNIX_DAEMON".to_string(), "1".to_string())].into(),
        adopt_wait: adopt_wait(),
        body: &body,
        read_timeout: Some(daemon_read_timeout_ms(timeout)),
    };
    let bytes = request_with_daemon_recovery(&route)?;
    Ok(serde_json::from_slice(&bytes)?)
}

/// The production [`DaemonRoute`] of one forwarded MCP request: this binary's record in the
/// store `home`.
pub(crate) struct LocalDaemonRoute<'a> {
    pub(super) home: PathBuf,
    pub(super) store_dir: Option<PathBuf>,
    pub(super) paths: DaemonPaths,
    pub(super) env: std::collections::HashMap<String, String>,
    pub(super) adopt_wait: std::time::Duration,
    pub(super) body: &'a [u8],
    pub(super) read_timeout: Option<u64>,
}

impl LocalDaemonRoute<'_> {
    fn leader_lock(&self) -> Option<DaemonLeaderLock> {
        DaemonLeaderLock::for_record(&self.home, &self.paths.4).ok()
    }

    fn socket(&self) -> PathBuf {
        self.paths.3.join("daemon.sock")
    }
}

impl DaemonRoute for LocalDaemonRoute<'_> {
    fn send(&self, url: &str, token: &str) -> Result<Vec<u8>> {
        http_request_with_timeout_and_token(
            "POST",
            &format!("{url}/mcp"),
            "application/json",
            self.body,
            self.read_timeout,
            Some(token),
            || {},
        )
    }

    fn leader(&self) -> LeaderProbe {
        self.leader_lock().map_or(LeaderProbe::Unknown, |l| l.probe())
    }

    fn discover(&self) -> Option<(String, String)> {
        let (_, sec, nsec, _, state_file) = &self.paths;
        let read = || {
            check_existing_daemon_state_anchored(Some(&self.home), state_file, *sec, *nsec)
                .filter(|_| self.socket().exists())
        };
        read().or_else(|| await_leader_record(&self.leader_lock()?, self.adopt_wait, read))
    }

    fn retire(&self, token: &str) {
        retire_dead_daemon_record(&self.home, &self.paths.4, token);
    }

    fn start(&self) -> Result<(String, String)> {
        anyhow::ensure!(!daemon_disabled(), "the shared daemon is disabled");
        let store = open_store_with_retry(self.store_dir.as_deref())?;
        check_store_daemon_json_ok(&store.root)?;
        let _lifecycle = lifecycle_lock(false)?;
        let (url, token) = ensure_daemon_for_record(&store.root, &self.paths, &self.env, self.adopt_wait)
            .context("no shared daemon leads this store, and none could be started")?;
        wait_for_mcp_transport(&url, &token, &self.socket())?;
        Ok((url, token))
    }
}

/// Client read timeout for a forwarded `/mcp` request. A tool's `timeout_ms` may bound one
/// theorem of a request that runs for hours (`pool.attach`), and the daemon enforces it itself,
/// so it only lengthens `TURBO_LEAN_DAEMON_READ_TIMEOUT_MS` (default 6 h); a socket-level EAGAIN
/// before then would abandon a request the daemon is still working on (D6).
pub(crate) fn daemon_read_timeout_ms(request_timeout_ms: Option<u64>) -> u64 {
    let floor = env_ms("TURBO_LEAN_DAEMON_READ_TIMEOUT_MS")
        .filter(|ms| *ms > 0)
        .unwrap_or(6 * 3600 * 1000);
    request_timeout_ms.map_or(floor, |ms| floor.max(ms.saturating_add(60_000)))
}

/// What a failed daemon request says about the daemon.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DaemonFault {
    /// Timed out (EAGAIN/EWOULDBLOCK) while the leader lock is held: alive and still working.
    Busy,
    /// The request reached a route or token of another daemon generation (404/401), or the
    /// connection failed while the leader is live or unknown: re-read the record, never spawn.
    StaleRoute,
    /// The connection failed and no daemon leads the record: the daemon is gone.
    Dead,
    /// Any other answer, final.
    Other,
}

/// The HTTP status of a `... failed (<status>): ...` error from either daemon transport.
fn daemon_http_status(err: &anyhow::Error) -> Option<u16> {
    let s = err.to_string();
    let (_, rest) = s.split_once("failed (")?;
    let head = rest.split(')').next()?;
    head.split_whitespace().find_map(|t| (t.len() == 3).then(|| t.parse().ok()).flatten())
}

pub(crate) fn classify_daemon_transport_error(err: &anyhow::Error, leader: impl Into<LeaderProbe>) -> DaemonFault {
    let leader = leader.into();
    let timed_out = err.chain().any(|cause| {
        cause.downcast_ref::<std::io::Error>().is_some_and(|e| {
            matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut)
        })
    });
    if timed_out {
        // Without a known leader the timeout stays final, exactly as before: never a respawn reason.
        return if leader == LeaderProbe::Held { DaemonFault::Busy } else { DaemonFault::Other };
    }
    if matches!(daemon_http_status(err), Some(401 | 404)) {
        return DaemonFault::StaleRoute;
    }
    if is_expired_daemon_transport_error(err) {
        // Only a free leader lock proves death; unknown ownership is not evidence (H-C3c-01).
        return if leader == LeaderProbe::Free { DaemonFault::Dead } else { DaemonFault::StaleRoute };
    }
    DaemonFault::Other
}

/// How [`request_with_daemon_recovery`] reaches the shared daemon. Only `start` can create a
/// process; a stale route is recovered with `discover` alone (D6/D8).
pub(crate) trait DaemonRoute {
    /// One request to the generation behind `(url, token)`.
    fn send(&self, url: &str, token: &str) -> Result<Vec<u8>>;
    fn leader(&self) -> LeaderProbe;
    /// Read-only: the published `(url, token)`, waiting boundedly while a live leader has not
    /// published one. Never spawns, signals or removes anything.
    fn discover(&self) -> Option<(String, String)>;
    /// Retire the dead generation behind `token` (exclusive leadership, unchanged record).
    fn retire(&self, token: &str);
    /// Adopt the leader or, when none leads, start one and wait until it is ready.
    fn start(&self) -> Result<(String, String)>;
}

/// Send to the published daemon (starting one only when none is published or leads). A stale
/// route re-reads the record and retries once against a different published generation, else
/// fails with the leader and its records untouched; a dead daemon is retired and replaced at
/// most twice within 10 s. A busy or otherwise failing daemon is never replaced.
pub(crate) fn request_with_daemon_recovery(route: &impl DaemonRoute) -> Result<Vec<u8>> {
    let mut target = match route.discover() {
        Some(target) => target,
        None => route.start().context("Shared daemon startup failed")?,
    };
    let started = std::time::Instant::now();
    let (mut rerouted, mut respawns) = (false, 0u8);
    loop {
        let error = match route.send(&target.0, &target.1) {
            Ok(bytes) => return Ok(bytes),
            Err(error) => error,
        };
        target = match classify_daemon_transport_error(&error, route.leader()) {
            DaemonFault::Busy => {
                return Err(error.context(
                    "Shared daemon is alive (leader lock held) and still working; not replacing it",
                ))
            }
            DaemonFault::Other => return Err(error),
            DaemonFault::StaleRoute => {
                let fresh = (!std::mem::replace(&mut rerouted, true))
                    .then(|| route.discover())
                    .flatten()
                    .filter(|fresh| *fresh != target);
                match fresh {
                    Some(fresh) => fresh,
                    None => {
                        return Err(error.context(
                            "Shared daemon rejected this route and publishes no other usable generation; its leader and records are left untouched",
                        ))
                    }
                }
            }
            DaemonFault::Dead => {
                respawns += 1;
                if respawns > 2 || started.elapsed() >= std::time::Duration::from_secs(10) {
                    return Err(error);
                }
                route.retire(&target.1);
                route.start().with_context(|| format!("Shared daemon recovery failed after: {error:#}"))?
            }
        };
    }
}

pub fn ensure_local_zygote_daemon(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
) -> Option<String> {
    ensure_local_zygote_daemon_with_token(store, env_vars).map(|(url, tok)| {
        if !tok.is_empty() {
            let m = LAST_LOCAL_DAEMON_TOKEN.get_or_init(|| std::sync::Mutex::new(None));
            if let Ok(mut g) = m.lock() {
                *g = Some(tok);
            }
        }
        url
    })
}

pub fn warm_local_zygote_daemon_nonblocking(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
) {
    if daemon_disabled() {
        return;
    }
    let root = store.root.clone();
    let env_vars = env_vars.clone();
    std::thread::spawn(move || {
        if let Ok(store) = TurboStore::open(Some(&root)) {
            let _ = ensure_local_zygote_daemon_with_token(&store, &env_vars);
        }
    });
}

pub(super) fn parse_check_shard_resp(resp_bytes: &[u8]) -> Result<Option<serde_json::Value>> {
    let resp_json: serde_json::Value = serde_json::from_slice(resp_bytes)?;
    let status = resp_json
        .get("status")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if status == "remote_theorem_verified" || status == "remote_theorem_cache_hit" {
        Ok(Some(resp_json))
    } else {
        Ok(None)
    }
}

pub(super) fn is_expired_daemon_transport_error(err: &anyhow::Error) -> bool {
    err.chain().any(|cause| {
        cause.downcast_ref::<std::io::Error>().is_some_and(|e| {
            matches!(
                e.kind(),
                std::io::ErrorKind::ConnectionRefused
                    | std::io::ErrorKind::ConnectionReset
                    | std::io::ErrorKind::ConnectionAborted
                    | std::io::ErrorKind::BrokenPipe
                    | std::io::ErrorKind::UnexpectedEof
                    | std::io::ErrorKind::NotConnected
            )
        })
    })
}

pub(super) fn extract_http_error_detail(err: anyhow::Error) -> anyhow::Error {
    let s = err.to_string();
    if let Some((_, json_part)) = s.split_once("): {") {
        let candidate = format!("{{{}", json_part);
        if let Ok(val) = serde_json::from_str::<serde_json::Value>(&candidate) {
            if let Some(msg) = val.get("error").and_then(|v| v.as_str()) {
                return anyhow::anyhow!("{}", msg);
            }
        }
    }
    err
}

/// `/check-shard` error `code` for a shard the zygote could not import: unavailable, not rejected.
pub(crate) const IMPORT_UNAVAILABLE_CODE: &str = "zygote_import_unavailable";

/// Daemon error `code` for a request whose store open failed (e.g. lock contention): the daemon
/// is alive, so the client runs the request locally instead of terminating it (C2-e).
pub(crate) const STORE_UNAVAILABLE_CODE: &str = "daemon_store_unavailable";

/// The JSON `code` of a daemon `HTTP request failed (<status>): {..}` error, if any.
fn daemon_http_error_code(err: &anyhow::Error) -> Option<String> {
    let s = err.to_string();
    let (_, body) = s.split_once("): {")?;
    let v = serde_json::from_str::<serde_json::Value>(&format!("{{{}", body)).ok()?;
    v.get("code").and_then(|c| c.as_str()).map(str::to_string)
}

/// The daemon answered that it could not open its store: a live daemon, never a reason to
/// SIGTERM it (only `is_expired_daemon_transport_error` is).
pub(crate) fn is_daemon_store_unavailable_error(err: &anyhow::Error) -> bool {
    daemon_http_error_code(err).as_deref() == Some(STORE_UNAVAILABLE_CODE)
}

/// The `/check-shard` error the daemon reports with `IMPORT_UNAVAILABLE_CODE`.
#[derive(Debug)]
pub(crate) struct ZygoteImportUnavailable(pub String);

impl std::fmt::Display for ZygoteImportUnavailable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Zygote import unavailable for `{}`", self.0)
    }
}

impl std::error::Error for ZygoteImportUnavailable {}

/// `/check-shard` outcome: an expired daemon (no answer) or the structured
/// `IMPORT_UNAVAILABLE_CODE` (never message text, which the shard's diagnostics can contain)
/// means the zygote is unavailable (`Ok(None)`), so only then may an audited fallback run; any
/// other error is a rejection, which is final.
pub(super) fn finish_check_shard_request(
    response: Result<Vec<u8>>,
) -> Result<Option<serde_json::Value>> {
    match response {
        Ok(bytes) => parse_check_shard_resp(&bytes),
        Err(err) if is_expired_daemon_transport_error(&err) => Ok(None),
        Err(err) => {
            let unavailable = daemon_http_error_code(&err)
                .is_some_and(|c| c == IMPORT_UNAVAILABLE_CODE || c == STORE_UNAVAILABLE_CODE);
            if unavailable {
                Ok(None)
            } else {
                Err(extract_http_error_detail(err))
            }
        }
    }
}

pub(crate) fn try_zygote_url_check_shard_inner_with_inflight_detailed(
    base_url: &str,
    req: &CheckShardHttpRequest,
    on_inflight: impl FnOnce(),
) -> Result<Option<serde_json::Value>> {
    if daemon_disabled() {
        return Ok(None);
    }
    let endpoint = format!("{}/check-shard", base_url.trim_end_matches('/'));
    let mut local_req = req.clone();
    local_req.skip_cas_lock = true;
    let body = check_request_body(&local_req)?;
    let cached_tok = LAST_LOCAL_DAEMON_TOKEN
        .get()
        .and_then(|m| m.lock().ok().and_then(|g| g.clone()));
    finish_check_shard_request(http_request_with_timeout_and_token(
        "POST",
        &endpoint,
        "application/json",
        &body,
        None,
        cached_tok.as_deref(),
        on_inflight,
    ))
}

pub fn try_local_zygote_check_shard_detailed(
    store: &TurboStore,
    env_vars: &std::collections::HashMap<String, String>,
    req: &CheckShardHttpRequest,
) -> Result<Option<serde_json::Value>> {
    crate::module_builder::validate_lean_args(&req.lean_args)?;
    crate::splitter::reject_checking_weakening(&req.shard_source)?;
    let Some((base_url, auth_token)) = ensure_local_zygote_daemon_with_token(store, env_vars)
    else {
        return Ok(None);
    };
    let endpoint = format!("{}/check-shard", base_url.trim_end_matches('/'));
    let mut local_req = req.clone();
    local_req.skip_cas_lock = true;
    let body = check_request_body(&local_req)?;
    match http_request_with_timeout_and_token(
        "POST",
        &endpoint,
        "application/json",
        &body,
        None,
        Some(&auth_token),
        || {},
    ) {
        Err(e) if is_expired_daemon_transport_error(&e) => {
            // A connection failure is not proof of death: a live leader is never signalled.
            if let Some((_, _, _, _, state_file)) = current_exe_daemon_paths(store) {
                retire_dead_daemon_record(&store.root, &state_file, &auth_token);
            }
            let Some((retry_url, retry_token)) =
                ensure_local_zygote_daemon_with_token(store, env_vars)
            else {
                return Ok(None);
            };
            let retry_endpoint = format!("{}/check-shard", retry_url.trim_end_matches('/'));
            finish_check_shard_request(http_request_with_timeout_and_token(
                "POST",
                &retry_endpoint,
                "application/json",
                &body,
                None,
                Some(&retry_token),
                || {},
            ))
        }
        response => finish_check_shard_request(response),
    }
}
