//! `turbo-lean setup` and `turbo-lean doctor`: register the MCP server with the coding agents on
//! this machine and diagnose the host. See `docs/AGENT_ONBOARDING.md`.

use anyhow::{bail, Context, Result};
use clap::ValueEnum;
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SERVER: &str = "turbo-lean";
/// Top-level key of Claude Code's MCP server table (`.mcp.json` and `~/.claude.json`).
const CLAUDE_SERVERS_KEY: &str = "mcpServers";

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub(crate) enum AgentChoice {
    Auto,
    Claude,
    Codex,
    Opencode,
    All,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, ValueEnum)]
pub(crate) enum Scope {
    User,
    Project,
}

/// `--scope` if given, else `project` when `--project-dir` is given, else `user`.
pub(crate) fn effective_scope(scope: Option<Scope>, project_dir: Option<&Path>) -> Scope {
    scope.unwrap_or(project_dir.map_or(Scope::User, |_| Scope::Project))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Agent {
    Claude,
    Codex,
    OpenCode,
}

const AGENTS: [Agent; 3] = [Agent::Claude, Agent::Codex, Agent::OpenCode];

fn env_path(key: &str) -> Option<PathBuf> {
    std::env::var_os(key)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

fn home() -> PathBuf {
    env_path("HOME").unwrap_or_else(|| PathBuf::from("."))
}

impl Agent {
    fn name(self) -> &'static str {
        match self {
            Agent::Claude => "claude",
            Agent::Codex => "codex",
            Agent::OpenCode => "opencode",
        }
    }

    fn config_dir(self) -> PathBuf {
        match self {
            Agent::Claude => {
                env_path("CLAUDE_CONFIG_DIR").unwrap_or_else(|| home().join(".claude"))
            }
            Agent::Codex => env_path("CODEX_HOME").unwrap_or_else(|| home().join(".codex")),
            Agent::OpenCode => env_path("XDG_CONFIG_HOME")
                .unwrap_or_else(|| home().join(".config"))
                .join("opencode"),
        }
    }

    /// Project-scope MCP config file of `self` under `root`.
    fn project_config(self, root: &Path) -> PathBuf {
        root.join(match self {
            Agent::Claude => ".mcp.json",
            Agent::Codex => ".codex/config.toml",
            Agent::OpenCode => "opencode.json",
        })
    }

    /// Top-level key of the JSON server table (OpenCode: `mcp`).
    fn servers_key(self) -> &'static str {
        if self == Agent::OpenCode {
            "mcp"
        } else {
            CLAUDE_SERVERS_KEY
        }
    }

    /// File holding the user-scope MCP registrations.
    fn user_config(self) -> Option<PathBuf> {
        match self {
            // Claude Code keeps user-scope servers in `~/.claude.json` (inside `CLAUDE_CONFIG_DIR` when set).
            Agent::Claude => Some(
                env_path("CLAUDE_CONFIG_DIR")
                    .map_or_else(|| home().join(".claude.json"), |d| d.join(".claude.json")),
            ),
            Agent::Codex => Some(self.config_dir().join("config.toml")),
            Agent::OpenCode => Some(self.config_dir().join("opencode.json")),
        }
    }

    fn detected(self) -> bool {
        let env_hint = match self {
            Agent::Claude => std::env::var("CLAUDECODE").is_ok_and(|v| v == "1"),
            Agent::Codex => {
                std::env::vars_os().any(|(k, _)| k.to_string_lossy().starts_with("CODEX_"))
            }
            Agent::OpenCode => false,
        };
        env_hint || find_on_path(self.name()).is_some() || self.config_dir().is_dir()
    }

    fn want_entry_with(self, exe: &str, env: Option<&Value>) -> Value {
        let (mut entry, env_key) = match self {
            Agent::Codex => (json!({"command": exe, "args": ["mcp"]}), "env"),
            Agent::Claude => (
                json!({"type": "stdio", "command": exe, "args": ["mcp"]}),
                "env",
            ),
            Agent::OpenCode => (
                json!({"type": "local", "command": [exe, "mcp"], "enabled": true}),
                "environment",
            ),
        };
        if let Some(env) = env {
            entry[env_key] = env.clone();
        }
        entry
    }

    /// `<agent> mcp add ...` arguments registering `entry`. Replacing an entry goes through
    /// `claude mcp add-json` so that fields such as `env` survive.
    fn cli_add(self, entry: &Value, replacing: bool) -> Result<Vec<String>> {
        let s = |v: &Value| {
            v.as_str()
                .map(String::from)
                .context("non-string MCP argument")
        };
        let command = s(&entry["command"])?;
        let mut args: Vec<String> = ["mcp", "add"].map(String::from).into();
        if self == Agent::Claude {
            if replacing {
                args[1] = "add-json".into();
                args.extend(["-s", "user", SERVER].map(String::from));
                args.push(entry.to_string());
                return Ok(args);
            }
            args.extend(["-s", "user"].map(String::from));
        }
        args.push(SERVER.into());
        for (k, v) in entry["env"].as_object().into_iter().flatten() {
            args.extend(["--env".into(), format!("{k}={}", s(v)?)]);
        }
        args.push("--".into());
        args.push(command);
        for a in entry["args"].as_array().into_iter().flatten() {
            args.push(s(a)?);
        }
        Ok(args)
    }

    fn cli_remove(self) -> Vec<String> {
        let mut args: Vec<&str> = vec!["mcp", "remove"];
        if self == Agent::Claude {
            args.extend(["-s", "user"]);
        }
        args.push(SERVER);
        args.into_iter().map(String::from).collect()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Entry {
    Absent,
    Current,
    Stale,
}

/// Every key of `want` is present with an equal value in `have` (agents add fields such as `env`).
fn json_subset(want: &Value, have: &Value) -> bool {
    match (want, have) {
        (Value::Object(w), Value::Object(h)) => w
            .iter()
            .all(|(k, v)| h.get(k).is_some_and(|hv| json_subset(v, hv))),
        _ => want == have,
    }
}

fn find_on_path(name: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join(name))
        .find(|path| {
            path.metadata()
                .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        })
}

fn trusted_git_env(project_root: &Path) -> Option<String> {
    let raw = std::env::var_os("TURBO_LEAN_GIT")?;
    let vetted =
        crate::trusted_tools::outside_checkout(Path::new(&raw), project_root).and_then(|path| {
            let git = crate::trusted_tools::git(project_root)?;
            anyhow::ensure!(
                git.get_program() == path,
                "Git override differs from trusted executable"
            );
            Ok(path)
        });
    match vetted {
        Ok(path) => path.to_str().map(String::from),
        Err(e) => {
            eprintln!("turbo-lean: not passing TURBO_LEAN_GIT to the MCP server: {e:#}");
            None
        }
    }
}

/// Variables the MCP server inherits from `setup`: a vetted `TURBO_LEAN_GIT` and an absolute `TURBO_LEAN_HOME`.
fn server_env(project_root: &Path) -> Option<Value> {
    server_env_from(trusted_git_env(project_root), env_path("TURBO_LEAN_HOME"))
}

fn server_env_from(git: Option<String>, home: Option<PathBuf>) -> Option<Value> {
    let mut env = serde_json::Map::new();
    if let Some(git) = git {
        env.insert("TURBO_LEAN_GIT".into(), git.into());
    }
    let home = home.filter(|p| p.is_absolute());
    if let Some(home) = home.as_deref().and_then(Path::to_str) {
        env.insert("TURBO_LEAN_HOME".into(), home.into());
    }
    (!env.is_empty()).then_some(Value::Object(env))
}

/// `old` (what the agent stores) updated with `want`; `env` / `environment` are merged key by
/// key so the user's other variables survive.
fn merge_entry(old: &Value, want: &Value) -> Value {
    let mut merged = old.clone();
    if let Some(m) = merged.as_object_mut() {
        for (k, v) in want.as_object().into_iter().flatten() {
            let mut value = v.clone();
            if let (Some(have), Some(new)) = (old[k].as_object(), v.as_object()) {
                let mut env = have.clone();
                env.extend(new.clone());
                value = Value::Object(env);
            }
            m.insert(k.clone(), value);
        }
    }
    merged
}

fn entry_state(existing: Option<&Value>, want: &Value) -> Entry {
    match existing {
        None => Entry::Absent,
        Some(have) if json_subset(want, have) => Entry::Current,
        Some(_) => Entry::Stale,
    }
}

/// Text and mode of `path`. Only the agents' own user config files may be symlinks; project
/// files live in possibly untrusted checkouts.
fn read_text(path: &Path) -> Result<Option<(String, u32)>> {
    let mut options = std::fs::File::options();
    options.read(true);
    if AGENTS
        .iter()
        .all(|a| a.user_config().as_deref() != Some(path))
    {
        options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = match options.open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e).with_context(|| format!("cannot open {}", path.display())),
    };
    let meta = file.metadata()?;
    anyhow::ensure!(meta.is_file(), "{} is not a regular file", path.display());
    let text = std::io::read_to_string(file)?;
    Ok(Some((text, meta.permissions().mode() & 0o777)))
}

fn read_json_config(path: &Path) -> Result<Option<(Value, u32)>> {
    let Some((text, mode)) = read_text(path)? else {
        return Ok(None);
    };
    let value = if text.trim().is_empty() {
        json!({})
    } else {
        serde_json::from_str(&text)
            .with_context(|| format!("{} is not strict JSON", path.display()))?
    };
    Ok(Some((value, mode)))
}

fn read_json(path: &Path) -> Result<Option<Value>> {
    Ok(read_json_config(path)?.map(|(doc, _)| doc))
}

/// The stored `turbo-lean` server entry of `agent` in its config file `path`, if any.
fn read_entry(agent: Agent, path: &Path) -> Result<Option<Value>> {
    if agent == Agent::Codex {
        let Some((text, _)) = read_text(path)? else {
            return Ok(None);
        };
        let doc: toml::Table = text
            .parse()
            .with_context(|| format!("{} is not valid TOML", path.display()))?;
        let server = doc.get("mcp_servers").and_then(|m| m.get(SERVER));
        return Ok(server.map(serde_json::to_value).transpose()?);
    }
    let doc = read_json(path)?;
    Ok(doc.and_then(|d| d.get(agent.servers_key())?.get(SERVER).cloned()))
}

/// Insert or replace the `turbo-lean` entry under `key`, keeping every other value. serde_json sorts the
/// keys of an existing file (no `preserve_order`), so the file is rewritten only when it changes.
fn write_json_entry(path: &Path, key: &str, entry: &Value) -> Result<()> {
    let fresh = match key {
        "mcp" => json!({"$schema": "https://opencode.ai/config.json"}),
        _ => json!({}),
    };
    let (mut doc, mode) = read_json_config(path)?.unwrap_or((fresh, 0o600));
    let obj = doc
        .as_object_mut()
        .with_context(|| format!("{} is not a JSON object", path.display()))?;
    let servers = obj.entry(key).or_insert_with(|| json!({}));
    servers
        .as_object_mut()
        .with_context(|| format!("`{key}` in {} is not an object", path.display()))?
        .insert(SERVER.to_string(), entry.clone());
    let text = serde_json::to_string_pretty(&doc)? + "\n";
    write_file(path, &text, mode)
}

/// Append a `[mcp_servers.turbo-lean]` table to a Codex `config.toml`, leaving its existing text
/// (comments included) untouched; a `.codex` symlink is refused.
fn append_toml_entry(path: &Path, entry: &Value) -> Result<()> {
    let dir = path.parent().context("config path has no parent")?;
    anyhow::ensure!(!dir.is_symlink(), "{} is a symlink", dir.display());
    std::fs::create_dir_all(dir)?;
    let (mut text, mode) = read_text(path)?.unwrap_or((String::new(), 0o600));
    if !text.is_empty() {
        text.push_str(if text.ends_with('\n') { "\n" } else { "\n\n" });
    }
    text.push_str(&toml::to_string(&json!({"mcp_servers": {SERVER: entry}}))?);
    text.parse::<toml::Table>()
        .with_context(|| format!("{} would not stay valid TOML", path.display()))?;
    write_file(path, &text, mode)
}

/// Atomically replace `path` with `text` (mode `mode`) through a private temp file.
fn write_file(path: &Path, text: &str, mode: u32) -> Result<()> {
    anyhow::ensure!(!path.is_symlink(), "{} is a symlink", path.display());
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let tmp = path.with_file_name(format!(
        ".{name}.{}.{}",
        std::process::id(),
        crate::pack::next_tmp_id()
    ));
    let mut file = std::fs::File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp)?;
    let result = (|| -> Result<()> {
        file.write_all(text.as_bytes())?;
        file.set_permissions(std::fs::Permissions::from_mode(mode))?;
        std::fs::rename(&tmp, path)?;
        Ok(())
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(tmp);
    }
    result.with_context(|| format!("cannot write {}", path.display()))
}

fn manual_hint(agent: Agent, exe: &str, env: Option<&Value>) -> String {
    let entry = agent.want_entry_with(exe, env);
    if agent == Agent::OpenCode {
        return format!("add `\"{SERVER}\": {entry}` to the `mcp` object of opencode.json (see https://opencode.ai/docs/mcp-servers/)");
    }
    let args = agent.cli_add(&entry, false);
    format!(
        "run `{} {}`",
        agent.name(),
        args.unwrap_or_default().join(" ")
    )
}

/// Outcome of configuring one agent: `(status, detail)`. Statuses: `configured`, `unchanged`,
/// `updated`, `manual` (a step left to the user), `error` (a selected agent failed to configure).
type Outcome = (&'static str, String);

fn run_cli(cli: &Path, args: &[String]) -> Result<()> {
    let out = Command::new(cli)
        .args(args)
        .stdin(Stdio::null())
        .output()
        .with_context(|| format!("cannot run {}", cli.display()))?;
    if !out.status.success() {
        // Both the argv and the agent's diagnostics can contain the entire MCP environment.
        bail!("{} mcp command failed ({})", cli.display(), out.status);
    }
    Ok(())
}

/// Register through the agent's own CLI. A stale entry is removed and re-added with its extra
/// fields kept; if the re-add fails the previous entry is restored.
fn configure_via_cli(
    agent: Agent,
    exe: &str,
    dry_run: bool,
    env: Option<&Value>,
) -> Result<Outcome> {
    let path = agent
        .user_config()
        .context("agent has no readable config")?;
    let existing = read_entry(agent, &path)?;
    let want = agent.want_entry_with(exe, env);
    let state = entry_state(existing.as_ref(), &want);
    let detail = path.display().to_string();
    if state == Entry::Current {
        return Ok(("unchanged", detail));
    }
    let Some(cli) = find_on_path(agent.name()) else {
        return Ok((
            "manual",
            format!(
                "`{}` CLI not on PATH; {}",
                agent.name(),
                manual_hint(agent, exe, env)
            ),
        ));
    };
    let mut desired = want;
    if let Some(old) = &existing {
        anyhow::ensure!(old.is_object(), "existing entry is not a table");
        let merged = merge_entry(old, &desired);
        // `codex mcp add` can carry only command, args and env; never drop other fields silently.
        let extra: Vec<&String> = merged
            .as_object()
            .into_iter()
            .flat_map(|m| m.keys())
            .filter(|k| agent == Agent::Codex && !["command", "args", "env"].contains(&k.as_str()))
            .collect();
        if !extra.is_empty() {
            return Ok((
                "manual",
                format!("existing entry has custom fields {extra:?} that `codex mcp add` cannot keep; edit `command` and `args` in {detail} by hand"),
            ));
        }
        desired = merged;
    }
    let add = agent.cli_add(&desired, existing.is_some())?;
    if dry_run {
        return Ok((
            if existing.is_some() {
                "updated"
            } else {
                "configured"
            },
            detail,
        ));
    }
    let Some(old) = existing else {
        run_cli(&cli, &add)?;
        return Ok(("configured", detail));
    };
    run_cli(&cli, &agent.cli_remove())?;
    if let Err(e) = run_cli(&cli, &add) {
        let restored = agent
            .cli_add(&old, true)
            .and_then(|restore| run_cli(&cli, &restore));
        match restored {
            Ok(()) => bail!("{e:#}; the previous entry was restored"),
            Err(r) => {
                bail!("{e:#}; restoring the previous entry also failed ({r:#}): re-add it by hand")
            }
        }
    }
    Ok(("updated", detail))
}

fn configure(
    agent: Agent,
    scope: Scope,
    project_root: &Path,
    exe: &str,
    dry_run: bool,
) -> Result<Outcome> {
    let env = server_env(project_root);
    let path = match (agent, scope) {
        (Agent::Claude | Agent::Codex, Scope::User) => {
            return configure_via_cli(agent, exe, dry_run, env.as_ref())
        }
        (_, Scope::Project) => agent.project_config(project_root),
        (Agent::OpenCode, Scope::User) => agent.user_config().context("no OpenCode config path")?,
    };
    let detail = path.display().to_string();
    let jsonc = path.with_extension("jsonc");
    if agent == Agent::OpenCode && jsonc.exists() {
        let hint = manual_hint(agent, exe, env.as_ref());
        return Ok(("manual", format!("{} exists; {hint}", jsonc.display())));
    }
    let want = agent.want_entry_with(exe, env.as_ref());
    let existing = read_entry(agent, &path)?;
    let status = match entry_state(existing.as_ref(), &want) {
        Entry::Current => return Ok(("unchanged", detail)),
        Entry::Stale if agent == Agent::Codex => {
            return Ok((
                "manual",
                format!("edit `[mcp_servers.{SERVER}]` in {detail}"),
            ))
        }
        Entry::Absent => "configured",
        Entry::Stale => "updated",
    };
    if !dry_run && agent == Agent::Codex {
        append_toml_entry(&path, &want)?;
    } else if !dry_run {
        std::fs::create_dir_all(path.parent().context("config path has no parent")?)?;
        let entry = existing.map_or(want.clone(), |old| merge_entry(&old, &want));
        write_json_entry(&path, agent.servers_key(), &entry)?;
    }
    Ok((status, detail))
}

/// Lines for `.git/info/exclude` covering the project-scope files that `reports` registered in.
fn git_exclude_lines(scope: Scope, reports: &[(Agent, &str, String)]) -> Vec<String> {
    let registered = |s: &str| ["configured", "updated", "unchanged"].contains(&s);
    reports
        .iter()
        .filter(|(_, s, _)| scope == Scope::Project && registered(s))
        .map(|(a, ..)| a.project_config(Path::new("")).display().to_string())
        .collect()
}

/// The project root `--project-dir` resolves to; the directory must exist.
fn resolve_project_dir(project_dir: &Path) -> Result<PathBuf> {
    anyhow::ensure!(
        project_dir.is_dir(),
        "--project-dir `{}` is not an existing directory",
        project_dir.display()
    );
    Ok(crate::lake_build::find_project_root(project_dir))
}

pub(crate) fn run_setup(
    choice: AgentChoice,
    scope: Scope,
    project_dir: &Path,
    dry_run: bool,
    json_out: bool,
) -> Result<()> {
    let project_root = resolve_project_dir(project_dir)?;
    let exe = std::env::current_exe()?
        .to_str()
        .context("turbo-lean binary path is not valid UTF-8")?
        .to_string();
    let mut reports = Vec::new();
    for agent in AGENTS {
        let wanted = match choice {
            AgentChoice::Auto => agent.detected(),
            AgentChoice::All => true,
            AgentChoice::Claude => agent == Agent::Claude,
            AgentChoice::Codex => agent == Agent::Codex,
            AgentChoice::Opencode => agent == Agent::OpenCode,
        };
        let (status, detail) = if wanted {
            configure(agent, scope, &project_root, &exe, dry_run).unwrap_or_else(|e| {
                (
                    "error",
                    format!(
                        "{e:#}; to do it by hand: {}",
                        manual_hint(agent, &exe, server_env(&project_root).as_ref())
                    ),
                )
            })
        } else {
            (
                "not_found",
                "no CLI, config directory or environment hint".to_string(),
            )
        };
        reports.push((agent, status, detail));
    }
    let failed = reports.iter().any(|(_, s, _)| *s == "error");
    let next = "restart your agent session, then call the `turbo_check_decl` MCP tool (run `turbo-lean doctor` to verify)";
    let exclude = git_exclude_lines(scope, &reports);
    if json_out {
        let agents: Vec<Value> = reports
            .iter()
            .map(|(a, s, d)| json!({"agent": a.name(), "status": s, "detail": d}))
            .collect();
        let doc = json!({"ok": !failed, "dry_run": dry_run, "binary": exe, "agents": agents, "git_exclude": exclude, "next": next});
        println!("{}", serde_json::to_string_pretty(&doc)?);
    } else {
        if dry_run {
            println!("Dry run: nothing was written.");
        }
        for (agent, status, detail) in &reports {
            println!("{:<9} {status}: {detail}", agent.name());
        }
        if reports.iter().all(|(_, s, _)| *s == "not_found") {
            println!("No coding agent detected. Register the MCP server manually:");
            for agent in AGENTS {
                println!(
                    "  {:<9} {}",
                    agent.name(),
                    manual_hint(agent, &exe, server_env(&project_root).as_ref())
                );
            }
        }
        if !exclude.is_empty() {
            println!(
                "Keep them out of git (or commit them to share): printf '%s\\n' {} >> {}",
                exclude.join(" "),
                project_root.join(".git/info/exclude").display()
            );
        }
        println!("Next: {next}.");
    }
    if failed {
        std::process::exit(1);
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    Ok,
    Warn,
    Fail,
    Skip,
}

struct Check {
    name: String,
    status: Status,
    detail: String,
    fix: Option<String>,
}

impl Check {
    fn new(
        name: impl Into<String>,
        status: Status,
        detail: impl Into<String>,
        fix: Option<&str>,
    ) -> Self {
        Check {
            name: name.into(),
            status,
            detail: detail.into(),
            fix: fix.map(String::from),
        }
    }
}

fn mcp_handshake(exe: &Path) -> Result<(String, usize)> {
    // Outside any Lean project, so the server does not start a proof worker build.
    let mut child = Command::new(exe)
        .arg("mcp")
        .current_dir("/")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .with_context(|| format!("cannot spawn {} mcp", exe.display()))?;
    let result = (|| -> Result<(String, usize)> {
        let mut stdin = child.stdin.take().context("no stdin")?;
        let stdout = child.stdout.take().context("no stdout")?;
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(|l| l.ok()) {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        for msg in [
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"turbo-lean-doctor","version":"0"}}}),
            json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/list"}),
        ] {
            writeln!(stdin, "{msg}")?;
        }
        let deadline = Instant::now() + Duration::from_secs(15);
        let (mut server, mut tools) = (None, None);
        while server.is_none() || tools.is_none() {
            let left = deadline.saturating_duration_since(Instant::now());
            let line = rx
                .recv_timeout(left)
                .map_err(|_| anyhow::anyhow!("no complete reply within 15 s"))?;
            let Ok(resp) = serde_json::from_str::<Value>(&line) else {
                continue;
            };
            match resp["id"].as_i64() {
                Some(1) => {
                    let info = &resp["result"]["serverInfo"];
                    server = Some(format!(
                        "{} {}",
                        info["name"].as_str().unwrap_or("?"),
                        info["version"].as_str().unwrap_or("?")
                    ));
                }
                Some(2) => {
                    tools = Some(
                        resp["result"]["tools"]
                            .as_array()
                            .context("tools/list returned no tools array")?
                            .len(),
                    )
                }
                _ => {}
            }
        }
        Ok((server.unwrap_or_default(), tools.unwrap_or_default()))
    })();
    let _ = child.kill();
    let _ = child.wait();
    result
}

/// Claude Code's local-scope entry (`~/.claude.json` `projects[<dir>].mcpServers`) for one of
/// `dirs`; it takes precedence over the user-scope entry.
fn claude_local_entry(dirs: &[&Path]) -> Option<(PathBuf, Value)> {
    let doc = read_json(&Agent::Claude.user_config()?).ok()??;
    dirs.iter().find_map(|dir| {
        let entry = doc["projects"][dir.to_str()?][CLAUDE_SERVERS_KEY][SERVER].clone();
        (!entry.is_null()).then(|| (dir.to_path_buf(), entry))
    })
}

/// The static Lake config gate `check` and `build` run first (#815), and `turbo-lean.toml`
/// tables nothing reads (#798 item 3).
fn project_config_checks(root: &Path) -> Vec<Check> {
    let mut checks = Vec::new();
    if ["lakefile.lean", "lakefile.toml"]
        .iter()
        .any(|n| root.join(n).is_file())
    {
        checks.push(match crate::module_builder::resolve_project_config(root) {
            Ok(_) => Check::new("project_config", Status::Ok, "Lake config passes the static gate", None),
            Err(e) => Check::new(
                "project_config",
                Status::Fail,
                format!("`check` and `build` refuse this project's Lake config: {e:#}"),
                Some("rewrite the construct the error names in the lakefile, then rerun `turbo-lean doctor`"),
            ),
        });
    }
    let toml = crate::shm_cache::find_nearest_project_toml(Some(root));
    if let Some((path, text)) =
        toml.and_then(|p| Some((p.clone(), std::fs::read_to_string(p).ok()?)))
    {
        if let Some(warning) = crate::shm_cache::unknown_project_toml_warning(&text) {
            checks.push(Check::new(
                "turbo_lean_toml",
                Status::Warn,
                format!("{}: {warning}", path.display()),
                None,
            ));
        }
    }
    checks
}

/// A store on FUSE or a network filesystem turns each SQLite page read into a round trip (#814).
fn store_fs_check(home: &Path, fs_kind: Option<&str>) -> Option<Check> {
    let kind = fs_kind?;
    Some(Check::new(
        "store_filesystem",
        Status::Warn,
        format!(
            "the turbo-lean store {} is on {kind}; SQLite runs without mmap and with a 256 MiB page cache there, but a cold check can still be many times slower than on a local disk",
            home.display()
        ),
        Some("export TURBO_LEAN_HOME=/tmp/turbo-lean-cache (or another directory on a local disk)"),
    ))
}

fn doctor_checks(root: &Path) -> Vec<Check> {
    let mut checks = Vec::new();
    let exe = std::env::current_exe().unwrap_or_default();
    checks.push(Check::new(
        "binary",
        Status::Ok,
        format!(
            "turbo-lean {} (build {}) at {}",
            env!("TURBO_LEAN_VERSION"),
            crate::build_epoch_short(),
            exe.display()
        ),
        None,
    ));

    let root = root.to_path_buf();
    checks.push(if root.join("lean-toolchain").is_file() {
        let tc = crate::lake_build::detect_toolchain(&root);
        match crate::module_builder::resolve_toolchain_compiler(&root, &tc) {
            Ok((lean, ..)) => Check::new(
                "toolchain",
                Status::Ok,
                format!("{tc}: {}", lean.display()),
                None,
            ),
            Err(e) => Check::new(
                "toolchain",
                Status::Fail,
                format!("{tc} is not usable: {e:#}"),
                Some(if find_on_path("elan").is_some() {
                    format!("elan toolchain install {tc}")
                } else {
                    "curl https://elan.lean-lang.org/elan-init.sh -sSf | sh".to_string()
                })
                .as_deref(),
            ),
        }
    } else {
        Check::new(
            "toolchain",
            Status::Skip,
            format!(
                "no lean-toolchain at or above {} (not inside a Lean project)",
                root.display()
            ),
            None,
        )
    });
    checks.extend(project_config_checks(&root));
    let home = crate::shm_cache::cache_root();
    let fs_kind = home.ancestors().find(|p| p.exists()).and_then(crate::db::remote_fs_kind);
    checks.extend(store_fs_check(&home, fs_kind));

    checks.push(match crate::trusted_tools::git(&root) {
        Ok(git) => Check::new("git", Status::Ok, format!("trusted git at {} (>= 2.46, or >= 2.39 on this provable full clone)", Path::new(git.get_program()).display()), None),
        Err(e) => Check::new(
            "git",
            Status::Warn,
            format!(
                "{e:#}. turbo-lean fails closed without git >= 2.46: it cannot prove Mathlib-style dependencies \
                 clean git-pinned, so `[host_effects] trust` cannot apply and those projects are refused"
            ),
            Some(
                "Ubuntu: sudo add-apt-repository ppa:git-core/ppa && sudo apt install git; macOS: brew install git, then mkdir -p ~/.local/libexec && cp -L \"$(brew --prefix)/bin/git\" ~/.local/libexec/git and export \
                 TURBO_LEAN_GIT=~/.local/libexec/git, then run `turbo-lean setup` (Homebrew's own tree is a git checkout and is refused; copy again after `brew upgrade git`); \
                 without sudo, build git into $HOME (docs/AGENT_ONBOARDING.md#git-requirement) and export TURBO_LEAN_GIT; \
                 or export TURBO_LEAN_GIT=/abs/path/to/git (outside any checkout), then rerun `turbo-lean setup`",
            ),
        ),
    });

    checks.push(match crate::module_builder::probe_bwrap_sandbox(&root) {
        Some(bwrap) => Check::new("bwrap", Status::Ok, format!("usable at {}", bwrap.display()), None),
        None => Check::new(
            "bwrap",
            Status::Warn,
            "bubblewrap not found or sandbox unusable; needed only for `pr-verify` / `ci-verify` (not for `check` or MCP)",
            Some("Linux: sudo apt install bubblewrap"),
        ),
    });

    checks.push(match mcp_handshake(&exe) {
        Ok((server, tools)) => Check::new(
            "mcp_handshake",
            Status::Ok,
            format!("initialize + tools/list OK: {server}, {tools} tools"),
            None,
        ),
        Err(e) => Check::new(
            "mcp_handshake",
            Status::Fail,
            format!("`{} mcp` did not answer: {e:#}", exe.display()),
            Some("reinstall turbo-lean (see docs/AGENT_ONBOARDING.md#install)"),
        ),
    });

    let exe_str = exe.to_string_lossy();
    let cwd = std::env::current_dir().unwrap_or_default();
    let detected: Vec<Agent> = AGENTS.into_iter().filter(|a| a.detected()).collect();
    let env = server_env(&root);
    for agent in &detected {
        let project_path = agent.project_config(&root);
        let project = read_entry(*agent, &project_path).unwrap_or_else(|e| {
            let detail = format!("{e:#}");
            checks.push(Check::new("project_mcp_config", Status::Fail, detail, None));
            None
        });
        let project = project.as_ref();
        let want = agent.want_entry_with(&exe_str, env.as_ref());
        let read = |path: Option<PathBuf>| path.map(|p| read_entry(*agent, &p));
        let user = read(agent.user_config()).unwrap_or(Ok(None));
        let local = (*agent == Agent::Claude)
            .then(|| claude_local_entry(&[&root, &cwd]))
            .flatten();
        let setup = format!("turbo-lean setup --agent {}", agent.name());
        let (status, detail, fix) = match (&user, project, &local) {
            (_, _, Some((dir, have))) if !json_subset(&want, have) => (
                Status::Warn,
                format!("a local-scope entry for {} shadows the user-scope one and points elsewhere", dir.display()),
                Some("claude mcp remove -s local turbo-lean (run in that project), then `turbo-lean setup`"),
            ),
            (Ok(Some(have)), ..) if json_subset(&want, have) => {
                (Status::Ok, "registered (user scope)".to_string(), None)
            }
            (_, Some(have), _) if json_subset(&want, have) => {
                (Status::Ok, format!("registered (project {})", project_path.display()), None)
            }
            (Ok(Some(_)), ..) => (
                Status::Warn,
                "registered with a different binary or arguments".to_string(),
                Some(setup.as_str()),
            ),
            (Ok(None), ..) => (
                Status::Warn,
                format!("not registered (only needed if you use {} here)", agent.name()),
                Some(setup.as_str()),
            ),
            (Err(e), ..) => (Status::Warn, format!("cannot read config: {e:#}"), Some(setup.as_str())),
        };
        checks.push(Check::new(
            format!("mcp_registration:{}", agent.name()),
            status,
            detail,
            fix,
        ));
    }
    if detected.is_empty() {
        checks.push(Check::new(
            "mcp_registration",
            Status::Skip,
            "no coding agent (claude, codex, opencode) detected",
            Some("install one, then run `turbo-lean setup`"),
        ));
    }
    checks
}

pub(crate) fn run_doctor(project_dir: &Path, json_out: bool) -> Result<()> {
    let checks = doctor_checks(&resolve_project_dir(project_dir)?);
    let blocking = checks.iter().any(|c| c.status == Status::Fail);
    let label = |s: Status| match s {
        Status::Ok => "ok",
        Status::Warn => "warn",
        Status::Fail => "fail",
        Status::Skip => "skip",
    };
    if json_out {
        let items: Vec<Value> = checks
            .iter()
            .map(|c| json!({"name": c.name, "status": label(c.status), "detail": c.detail, "fix": c.fix}))
            .collect();
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({"ok": !blocking, "checks": items}))?
        );
    } else {
        for c in &checks {
            println!("[{:<4}] {}: {}", label(c.status), c.name, c.detail);
            if let (Some(fix), true) = (&c.fix, c.status != Status::Ok) {
                println!("       fix: {fix}");
            }
        }
        println!(
            "{}",
            if blocking {
                "Blocking problems found."
            } else {
                "No blocking problems."
            }
        );
    }
    if blocking {
        std::process::exit(1);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "turbo_lean_onboarding_{tag}_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn doctor_warns_when_store_is_on_fuse_or_nfs() {
        let home = Path::new("/home/u/.cache/turbo-lean");
        assert!(store_fs_check(home, None).is_none());
        for kind in ["FUSE", "NFS"] {
            let c = store_fs_check(home, Some(kind)).expect("warning");
            assert!(c.name == "store_filesystem" && c.status == Status::Warn);
            assert!(c.detail.contains(kind) && c.detail.contains("/home/u/.cache/turbo-lean"));
            assert!(c.fix.unwrap().contains("TURBO_LEAN_HOME=/tmp/turbo-lean-cache"));
        }
        // procfs is never a FUSE / network filesystem.
        assert_eq!(crate::db::remote_fs_kind(Path::new("/proc")), None);
    }

    fn claude_entry(exe: &str) -> Value {
        Agent::Claude.want_entry_with(exe, None)
    }

    fn state(path: &Path, want: &Value) -> Entry {
        entry_state(read_entry(Agent::Claude, path).unwrap().as_ref(), want)
    }

    #[test]
    fn json_merge_is_idempotent_and_preserves_other_keys() {
        let dir = temp_dir("merge");
        let path = dir.join(".mcp.json");
        let want = claude_entry("/bin/tl");
        std::fs::write(
            &path,
            r#"{"mcpServers":{"other":{"command":"x"}},"keep":1}"#,
        )
        .unwrap();
        assert_eq!(state(&path, &want), Entry::Absent);
        write_json_entry(&path, CLAUDE_SERVERS_KEY, &want).unwrap();
        let first = std::fs::read(&path).unwrap();
        assert_eq!(state(&path, &want), Entry::Current);
        write_json_entry(&path, CLAUDE_SERVERS_KEY, &want).unwrap();
        assert_eq!(first, std::fs::read(&path).unwrap());
        let doc: Value = serde_json::from_slice(&first).unwrap();
        assert_eq!(doc["keep"], 1);
        assert_eq!(doc["mcpServers"]["other"]["command"], "x");
        assert_eq!(doc["mcpServers"][SERVER], want);
    }

    #[test]
    fn json_state_detects_stale_and_tolerates_extra_fields() {
        let dir = temp_dir("stale");
        let path = dir.join("c.json");
        let want = claude_entry("/bin/tl");
        let extra = json!({"mcpServers": {SERVER: {"type":"stdio","command":"/bin/tl","args":["mcp"],"env":{}}}});
        std::fs::write(&path, extra.to_string()).unwrap();
        assert_eq!(state(&path, &want), Entry::Current);
        let moved = claude_entry("/other/tl");
        assert_eq!(state(&path, &moved), Entry::Stale);
        write_json_entry(&path, CLAUDE_SERVERS_KEY, &moved).unwrap();
        assert_eq!(state(&path, &moved), Entry::Current);
    }

    #[test]
    fn invalid_json_is_an_error_not_overwritten() {
        let dir = temp_dir("jsonc");
        let path = dir.join(".mcp.json");
        std::fs::write(&path, "{ // comment\n}").unwrap();
        assert!(read_entry(Agent::Claude, &path).is_err());
        assert!(write_json_entry(&path, CLAUDE_SERVERS_KEY, &claude_entry("/bin/tl")).is_err());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "{ // comment\n}");
    }

    #[test]
    fn dry_run_writes_nothing_and_project_scope_creates_files() {
        let dir = temp_dir("dry");
        let run = |exe: &str, dry: bool| {
            configure(Agent::Claude, Scope::Project, &dir, exe, dry)
                .unwrap()
                .0
        };
        assert_eq!(run("/bin/tl", true), "configured");
        assert!(!dir.join(".mcp.json").exists());
        assert_eq!(run("/bin/tl", false), "configured");
        assert_eq!(run("/bin/tl", false), "unchanged");
        assert_eq!(run("/new/tl", false), "updated");
        let doc: Value =
            serde_json::from_str(&std::fs::read_to_string(dir.join(".mcp.json")).unwrap()).unwrap();
        assert_eq!(
            doc,
            json!({"mcpServers": {SERVER: Agent::Claude.want_entry_with("/new/tl", server_env(&dir).as_ref())}})
        );
        let hint = manual_hint(Agent::OpenCode, "/bin/tl", None);
        assert!(hint.contains("opencode.ai/docs/mcp-servers"), "{hint}");
    }

    /// An executable named `git` in a fresh temp dir that reports `version`.
    fn fake_git(tag: &str, version: &str) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;
        let path = temp_dir(tag).join("git");
        std::fs::write(&path, format!("#!/bin/sh\necho 'git version {version}'\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    #[test]
    fn git_override_respects_selected_project() {
        // Isolate both the environment and the runtime Git resolver's process cache.
        if let Some(dir) = std::env::var_os("TL_TEST_GIT_ROOT") {
            let dir = Path::new(&dir);
            assert!(trusted_git_env(&temp_dir("outside")).is_some());
            assert!(trusted_git_env(dir).is_none());
            return;
        }
        let git = fake_git("git_ok", "2.50.1");
        assert!(Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "onboarding::tests::git_override_respects_selected_project"
            ])
            .env("TL_TEST_GIT_ROOT", git.parent().unwrap())
            .env("TURBO_LEAN_GIT", &git)
            .status()
            .unwrap()
            .success());
    }

    #[test]
    fn project_config_rejects_symlinks_and_preserves_mode() {
        let dir = temp_dir("private");
        let path = dir.join(".mcp.json");
        let target = dir.join("secret");
        std::fs::write(&target, "{}").unwrap();
        std::os::unix::fs::symlink(&target, &path).unwrap();
        let setup = |exe| configure(Agent::Claude, Scope::Project, &dir, exe, false);
        assert!(read_entry(Agent::Claude, &path).is_err());
        assert!(setup("/bin/tl").is_err());
        assert!(path.is_symlink());
        std::fs::remove_file(&path).unwrap();
        setup("/bin/tl").unwrap();
        let mode = || path.metadata().unwrap().permissions().mode() & 0o777;
        assert_eq!(mode(), 0o600);
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o640)).unwrap();
        setup("/new/tl").unwrap();
        assert_eq!(mode(), 0o640);
    }

    #[test]
    fn cli_failures_hide_environment_and_agent_output() {
        let cli = temp_dir("failure").join("agent");
        std::fs::write(&cli, "#!/bin/sh\necho \"$@\" >&2\nexit 1\n").unwrap();
        std::fs::set_permissions(&cli, std::fs::Permissions::from_mode(0o700)).unwrap();
        let entry = json!({"command": "tl", "args": [], "env": {"TOKEN": "sensitive"}});
        for agent in [Agent::Claude, Agent::Codex] {
            let args = agent.cli_add(&entry, true).unwrap();
            let err = run_cli(&cli, &args).unwrap_err();
            assert!(!format!("{err:#}").contains("sensitive"));
        }
    }

    #[test]
    fn git_env_is_registered_merged_with_user_env_and_idempotent() {
        let git = "/opt/g/git";
        let env = json!({"TURBO_LEAN_GIT": git});
        let want = Agent::Claude.want_entry_with("/bin/tl", Some(&env));
        assert_eq!(want["env"], json!({"TURBO_LEAN_GIT": git}));
        assert!(Agent::Claude
            .want_entry_with("/bin/tl", None)
            .get("env")
            .is_none());
        // A stored entry without the variable is stale; the update keeps the user's other variables.
        let old = json!({"type": "stdio", "command": "/bin/tl", "args": ["mcp"], "env": {"MINE": "1", "TURBO_LEAN_GIT": "/old/git"}, "timeout": 5});
        assert_eq!(entry_state(Some(&old), &want), Entry::Stale);
        let merged = merge_entry(&old, &want);
        assert_eq!(merged["env"], json!({"MINE": "1", "TURBO_LEAN_GIT": git}));
        assert_eq!(merged["timeout"], 5);
        assert_eq!(entry_state(Some(&merged), &want), Entry::Current);
        assert_eq!(merge_entry(&merged, &want), merged);
        // Without a git to pass, the user's env is untouched.
        let plain = Agent::Claude.want_entry_with("/new/tl", None);
        assert_eq!(merge_entry(&old, &plain)["env"], old["env"]);
        // The flags the agent CLIs get.
        let codex = Agent::Codex.want_entry_with("/bin/tl", Some(&env));
        assert_eq!(
            Agent::Codex.cli_add(&codex, false).unwrap().join(" "),
            format!("mcp add turbo-lean --env TURBO_LEAN_GIT={git} -- /bin/tl mcp")
        );
        assert!(manual_hint(Agent::OpenCode, "/bin/tl", Some(&env))
            .contains("\"environment\":{\"TURBO_LEAN_GIT\":\"/opt/g/git\"}"));
        assert!(!manual_hint(Agent::OpenCode, "/bin/tl", None).contains("environment"));
    }

    #[test]
    fn codex_toml_state() {
        let dir = temp_dir("codex");
        let path = dir.join("config.toml");
        let want = Agent::Codex.want_entry_with("/bin/tl", None);
        let st =
            |p: &Path, w: &Value| entry_state(read_entry(Agent::Codex, p).unwrap().as_ref(), w);
        assert_eq!(st(&path, &want), Entry::Absent);
        std::fs::write(
            &path,
            "model = \"x\"\n[mcp_servers.other]\ncommand = \"y\"\n",
        )
        .unwrap();
        assert_eq!(st(&path, &want), Entry::Absent);
        std::fs::write(
            &path,
            "[mcp_servers.turbo-lean]\ncommand = \"/bin/tl\"\nargs = [\"mcp\"]\nstartup_timeout_sec = 30\n",
        )
        .unwrap();
        assert_eq!(st(&path, &want), Entry::Current);
        assert_eq!(
            st(&path, &Agent::Codex.want_entry_with("/elsewhere/tl", None)),
            Entry::Stale
        );
    }

    #[test]
    fn cli_commands_match_agent_syntax() {
        let add = |a: Agent, e: &Value, replacing| a.cli_add(e, replacing).unwrap().join(" ");
        let claude = Agent::Claude.want_entry_with("/bin/tl", None);
        assert_eq!(
            add(Agent::Claude, &claude, false),
            "mcp add -s user turbo-lean -- /bin/tl mcp"
        );
        let codex = Agent::Codex.want_entry_with("/bin/tl", None);
        assert_eq!(
            add(Agent::Codex, &codex, false),
            "mcp add turbo-lean -- /bin/tl mcp"
        );
        assert_eq!(Agent::Codex.cli_remove().join(" "), "mcp remove turbo-lean");
        // Replacing keeps env: Claude via add-json, Codex via --env.
        let old = json!({"type":"stdio","command":"/old","args":["mcp"],"env":{"K":"V"}});
        assert!(add(Agent::Claude, &old, true).starts_with("mcp add-json -s user turbo-lean {"));
        let old = json!({"command":"/old","args":["mcp"],"env":{"K":"V"}});
        assert_eq!(
            add(Agent::Codex, &old, true),
            "mcp add turbo-lean --env K=V -- /old mcp"
        );
    }

    #[test]
    fn setup_rejects_missing_project_dir_and_finds_the_lake_root() {
        let dir = temp_dir("root");
        assert!(resolve_project_dir(&dir.join("nope")).is_err());
        std::fs::write(dir.join("lean-toolchain"), "x\n").unwrap();
        std::fs::create_dir_all(dir.join("sub/deeper")).unwrap();
        assert_eq!(
            resolve_project_dir(&dir.join("sub/deeper")).unwrap(),
            std::fs::canonicalize(&dir).unwrap()
        );
    }

    #[test]
    fn claude_local_scope_entry_is_found_by_project_dir() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let home = temp_dir("local");
        let saved = std::env::var_os("HOME");
        let saved_cfg = std::env::var_os("CLAUDE_CONFIG_DIR");
        std::env::set_var("HOME", &home);
        std::env::remove_var("CLAUDE_CONFIG_DIR");
        let proj = home.join("proj");
        let doc = json!({"projects": {proj.to_str().unwrap(): {"mcpServers": {SERVER: {"command": "/old/tl"}}}}});
        std::fs::write(home.join(".claude.json"), doc.to_string()).unwrap();
        let found = claude_local_entry(&[Path::new("/elsewhere"), &proj]);
        for (key, val) in [("HOME", saved), ("CLAUDE_CONFIG_DIR", saved_cfg)] {
            match val {
                Some(v) => std::env::set_var(key, v),
                None => std::env::remove_var(key),
            }
        }
        assert_eq!(found.unwrap().1["command"], "/old/tl");
    }

    #[test]
    fn project_scope_registers_every_agent_and_keeps_existing_config() {
        let dir = temp_dir("project_all");
        let codex = dir.join(".codex/config.toml");
        std::fs::create_dir_all(codex.parent().unwrap()).unwrap();
        let codex_text = "# keep me\nmodel = \"x\"";
        std::fs::write(&codex, codex_text).unwrap();
        let opencode = dir.join("opencode.json");
        std::fs::write(
            &opencode,
            r#"{"model":"m","mcp":{"other":{"type":"remote","url":"u"}}}"#,
        )
        .unwrap();
        let run = |agent, exe, dry| configure(agent, Scope::Project, &dir, exe, dry).unwrap().0;
        for agent in AGENTS {
            assert_eq!(run(agent, "/bin/tl", true), "configured", "{agent:?}");
        }
        assert!(!dir.join(".mcp.json").exists());
        assert_eq!(std::fs::read_to_string(&codex).unwrap(), codex_text);
        let mut reports = Vec::new();
        for agent in AGENTS {
            assert_eq!(run(agent, "/bin/tl", false), "configured", "{agent:?}");
            reports.push((agent, run(agent, "/bin/tl", false), String::new()));
        }
        assert!(reports.iter().all(|r| r.1 == "unchanged"));
        let env = server_env(&dir);
        let doc: Value = serde_json::from_slice(&std::fs::read(&opencode).unwrap()).unwrap();
        assert_eq!(doc["model"], "m");
        assert_eq!(doc["mcp"]["other"]["url"], "u");
        let want = Agent::OpenCode.want_entry_with("/bin/tl", env.as_ref());
        assert_eq!(doc["mcp"][SERVER], want);
        let text = std::fs::read_to_string(&codex).unwrap();
        assert!(text.starts_with(codex_text), "{text}");
        // A moved binary: JSON entries are updated in place, a Codex table is left to the user.
        assert_eq!(run(Agent::OpenCode, "/new/tl", false), "updated");
        let doc: Value = serde_json::from_slice(&std::fs::read(&opencode).unwrap()).unwrap();
        assert_eq!(doc["mcp"][SERVER]["command"][0], "/new/tl");
        assert_eq!(doc["model"], "m");
        assert_eq!(run(Agent::Codex, "/new/tl", false), "manual");
        assert_eq!(std::fs::read_to_string(&codex).unwrap(), text);
        reports[1].1 = "manual";
        let lines = git_exclude_lines(Scope::Project, &reports);
        assert_eq!(lines, [".mcp.json", "opencode.json"]);
        assert!(git_exclude_lines(Scope::User, &reports).is_empty());
    }

    #[test]
    fn fresh_opencode_config_is_valid_and_symlinks_are_refused() {
        let dir = temp_dir("opencode_new");
        configure(Agent::OpenCode, Scope::Project, &dir, "/bin/tl", false).unwrap();
        let doc: Value =
            serde_json::from_slice(&std::fs::read(dir.join("opencode.json")).unwrap()).unwrap();
        assert_eq!(doc["$schema"], "https://opencode.ai/config.json");
        assert_eq!(doc["mcp"][SERVER]["type"], "local");
        configure(Agent::Codex, Scope::Project, &dir, "/bin/tl", false).unwrap();
        let codex = std::fs::read_to_string(dir.join(".codex/config.toml")).unwrap();
        assert!(codex.starts_with("[mcp_servers.turbo-lean]\n"), "{codex}");
        std::fs::remove_dir_all(dir.join(".codex")).unwrap();
        // A project-scope `.codex` symlink could point at the user's own config.
        let elsewhere = temp_dir("codex_target");
        std::os::unix::fs::symlink(&elsewhere, dir.join(".codex")).unwrap();
        assert!(configure(Agent::Codex, Scope::Project, &dir, "/bin/tl", false).is_err());
        assert!(!elsewhere.join("config.toml").exists());
        let jsonc = temp_dir("opencode_jsonc");
        std::fs::write(jsonc.join("opencode.jsonc"), "{}").unwrap();
        let (status, _) =
            configure(Agent::OpenCode, Scope::Project, &jsonc, "/bin/tl", false).unwrap();
        assert_eq!(status, "manual");
        assert!(!jsonc.join("opencode.json").exists());
    }

    #[test]
    fn opencode_user_scope_writes_xdg_config_and_keeps_symlinked_files() {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let xdg = temp_dir("xdg");
        let saved = std::env::var_os("XDG_CONFIG_HOME");
        std::env::set_var("XDG_CONFIG_HOME", &xdg);
        let project = temp_dir("xdg_project");
        let first = configure(Agent::OpenCode, Scope::User, &project, "/bin/tl", false);
        let path = xdg.join("opencode/opencode.json");
        let entry = read_entry(Agent::OpenCode, &path);
        std::fs::rename(&path, xdg.join("real.json")).unwrap();
        std::os::unix::fs::symlink(xdg.join("real.json"), &path).unwrap();
        let linked = configure(Agent::OpenCode, Scope::User, &project, "/new/tl", false);
        match saved {
            Some(v) => std::env::set_var("XDG_CONFIG_HOME", v),
            None => std::env::remove_var("XDG_CONFIG_HOME"),
        }
        assert_eq!(first.unwrap().0, "configured");
        assert_eq!(entry.unwrap().unwrap()["command"][0], "/bin/tl");
        assert!(linked.is_err());
        assert!(path.is_symlink());
    }

    #[test]
    fn server_env_forwards_git_and_absolute_home_into_each_agent_shape() {
        assert_eq!(server_env_from(None, None), None);
        assert_eq!(server_env_from(None, Some("rel/home".into())), None);
        let env = server_env_from(Some("/g/git".into()), Some("/h".into())).unwrap();
        assert_eq!(env["TURBO_LEAN_HOME"], "/h");
        let oc = Agent::OpenCode.want_entry_with("/bin/tl", Some(&env));
        assert_eq!((&oc["environment"], oc.get("env")), (&env, None));
        let old = json!({"command": ["/old"], "environment": {"MINE": "1"}, "timeout": 9});
        let merged = merge_entry(&old, &oc);
        assert_eq!(merged["environment"]["MINE"], "1");
        assert_eq!(merged["timeout"], 9);
        assert_eq!(entry_state(Some(&merged), &oc), Entry::Current);
    }

    #[test]
    fn doctor_probes_lake_config_and_unknown_toml_tables() {
        let dir = temp_dir("doctor_cfg");
        assert!(project_config_checks(&dir).is_empty());
        std::fs::write(dir.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n").unwrap();
        std::fs::write(
            dir.join("lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage p\nmeta if get_config? env = some \"dev\" then\n  require foo from git \"https://example.invalid/foo\"\nlean_lib P\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("turbo-lean.toml"),
            "[prebuilt]\ntrust_deps = true\n[host_effects]\ntrust = []\n",
        )
        .unwrap();
        let checks = project_config_checks(&dir);
        let names: Vec<_> = checks
            .iter()
            .map(|c| (c.name.as_str(), c.status == Status::Fail))
            .collect();
        assert_eq!(
            names,
            [("project_config", true), ("turbo_lean_toml", false)]
        );
        assert!(
            checks[1].detail.contains("table(s) `prebuilt`")
                && !checks[1].detail.contains("`host_effects`")
        );
        assert!(crate::shm_cache::unknown_project_toml_warning("[cache]\n[zygote]\n").is_none());
        let _ = std::fs::remove_dir_all(&dir);
    }
}
