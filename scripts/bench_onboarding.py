#!/usr/bin/env python3
"""Fresh-user onboarding benchmark: install -> setup -> first verified proof -> MCP.

Simulates a coding agent that was handed only the TurboLean repository URL, on a
Lean project that is already compiled. Each trial gets a new TURBO_LEAN_HOME,
cache dir, TMPDIR, staging dir, install prefix and project materialization,
TURBO_LEAN_NO_AUTO_PULL=1 and no cargo; the user's ~/.elan is kept. Timed steps
(wall ms, exit status, stderr tail on failure):

  install          install the binary, then `turbo-lean --version`
  setup            `turbo-lean setup --scope project --agent claude` when that
                   command exists, else write <proj>/.mcp.json (a ~0 ms file write)
  first_check_cli  `turbo-lean --json check <file> --decl <decl>` must verify
  mcp_handshake    spawn `turbo-lean mcp`, `initialize` + `tools/list`
  first_mcp_call   `tools/call turbo_check_decl` on the same decl must verify
  warm_recheck     the same call again
  edit_recheck     apply --edit, call again, restore the file

--worker cold gives each trial an empty TMPDIR (so the shared zygote worker dir
`$TMPDIR/turbo_lean_shared_zygote_bins_<uid>` is empty); --worker warm shares one
TMPDIR whose worker was built by an untimed pre-run. --daemon on (default, the
real-user path) lets turbo-lean start its shared daemon, stopped after each trial.

Every child runs with an allowlisted environment (PATH, LANG/LC_*, TERM, a
throwaway HOME, the user's ELAN_HOME and this trial's isolated TURBO_LEAN_* and
TMPDIR; install.sh alone also sees TURBO_LEAN_REPO / TURBO_LEAN_RELEASE_TAG), so the
real HOME, XDG dirs and agent configs are never read or written.
Each trial gets a fresh materialization of the project: --project-mode copy
(`cp -a`), or worktree (`git worktree add --detach`, the root package's .lake
copied, .lake/packages symlinked to the original, which is fingerprinted before
and after and must not change). The receipt holds no absolute path.

    python3 scripts/bench_onboarding.py --turbo-lean-bin target/release/turbo-lean \\
        --fixture generated --worker cold --out onboarding.json

Exit codes: 0 pass, 1 step failed or over budget, 2 usage, 4 environment.
Python standard library only; `python3 scripts/bench_onboarding.py --self-test`.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
SCHEMA_VERSION = 1
STEPS = ("install", "setup", "first_check_cli", "mcp_handshake", "first_mcp_call",
         "warm_recheck", "edit_recheck")
STEP_TIMEOUT_S = 900
KILL_DRAIN_S = 5
FIXTURE_MODULES, FIXTURE_THEOREMS = 2, 3
FIXTURE_FILE, FIXTURE_DECL = "BenchFixture/M0.lean", "bf_m0_t0"
FIXTURE_EDIT = ("n + 1 = 1 + n := by omega=>n + 1 = 1 + n := by\n"
                "  have h := Nat.add_comm n 1\n  omega")
VERIFIED_STATUSES = ("theorem_verified", "remote_theorem_verified")
SETUP_NOTE = ("`setup` is a manual .mcp.json write (~0 ms) when `turbo-lean setup` does not exist "
              "and a real process otherwise: compare setup_ms only between receipts with the same setup_path")
ABS_PATH = re.compile(r"/(?:home|tmp|root|Users|private|var/folders)/")


def _load(stem: str):
    """scripts/<stem>.py by path under a private name (works under `python3 -I`)."""
    spec = importlib.util.spec_from_file_location(f"_{stem}_shared", SCRIPT_DIR / f"{stem}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


bbl = _load("bench_build_loop")      # fixture, host block, path scrubbing, daemon stop
bcl = bbl.bcl                        # median / mad
bem = _load("bench_mcp_eval")        # _McpStdioClient
BenchEnvError = bcl.BenchEnvError


# ----------------------------------------------------------------- helpers

def parse_edit(spec: str) -> tuple[str, str]:
    old, sep, new = spec.partition("=>")
    if not sep or not old:
        raise ValueError("--edit must look like 'OLD=>NEW' with a non-empty OLD")
    return old, new


@contextlib.contextmanager
def applied_edit(path: Path, old: str, new: str):
    """Replace the single occurrence of `old` in `path`; always restore bytes and mtime."""
    original, st = path.read_bytes(), path.stat()
    text = original.decode()
    if text.count(old) != 1:
        raise BenchEnvError(f"--edit: {old!r} occurs {text.count(old)} times in {path.name}, need exactly 1")
    path.write_text(text.replace(old, new))
    try:
        yield
    finally:
        path.write_bytes(original)
        os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))


def step_stats(runs: list, ok: bool) -> dict:
    return {"runs_ms": [round(r, 1) for r in runs],
            "median_ms": round(bcl.median(runs), 1) if runs else None,
            "mad_ms": round(bcl.mad(runs), 1) if runs else None, "ok": ok}


def decl_matches(got, want: str) -> bool:
    return isinstance(got, str) and (got == want or got.endswith("." + want) or want.endswith("." + got))


def is_verified(res, decl: str) -> bool:
    """CLI JSON reports `status: theorem_verified`; MCP results report `ok: true`. Both name the decl."""
    if not isinstance(res, dict) or res.get("ok") is False or res.get("verified") is False:
        return False
    good = res["status"] in VERIFIED_STATUSES if "status" in res else res.get("ok") is True
    return good and decl_matches(res.get("decl"), decl)


def clean_env(home: Path, extra: dict) -> dict:
    """Allowlisted child environment: nothing else of the caller's (TURBO_LEAN_*, XDG_*, CLAUDE_*, ...)."""
    env = {k: v for k, v in os.environ.items() if k in ("PATH", "LANG", "TERM") or k.startswith("LC_")}
    env["HOME"] = str(home)
    env["ELAN_HOME"] = os.environ.get("ELAN_HOME") or str(Path.home() / ".elan")
    env.update(extra)
    return env


def run_cmd(argv, env, cwd=None, timeout=STEP_TIMEOUT_S, shell=False) -> dict:
    """Run one command in its own session; {ms, rc, out, err}. A timeout kills the group."""
    t0 = time.perf_counter()
    try:
        proc = subprocess.Popen(argv, env=env, cwd=cwd, shell=shell, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                start_new_session=True)
    except OSError as e:
        return {"ms": 0.0, "rc": 127, "out": "", "err": str(e)}
    try:
        out, err = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        with contextlib.suppress(OSError):
            os.killpg(proc.pid, signal.SIGKILL)
        try:  # a descendant that escaped the group may hold the pipes open
            out, err = proc.communicate(timeout=KILL_DRAIN_S)
        except subprocess.TimeoutExpired:
            out, err = "", ""
        err += f"\ntimed out after {timeout}s"
        proc.returncode = 124
    return {"ms": (time.perf_counter() - t0) * 1000.0, "rc": proc.returncode, "out": out, "err": err}


def copy_tree(src: Path, dest: Path) -> None:
    for flags in (["--reflink=auto"], []):  # the flag is GNU-only
        if subprocess.run(["cp", "-a", *flags, str(src), str(dest)], capture_output=True).returncode == 0:
            return
    raise BenchEnvError(f"could not copy {src.name}")


def packages_fingerprint(pkgs: Path) -> str:
    """Digest of every trace/olean's relative path, size and mtime under a packages dir."""
    h = hashlib.sha256()
    for root, dirs, files in os.walk(pkgs):
        dirs.sort()
        for f in sorted(files):
            if f.endswith((".trace", ".olean")):
                p = os.path.join(root, f)
                st = os.lstat(p)
                h.update(f"{os.path.relpath(p, pkgs)}\0{st.st_size}\0{st.st_mtime_ns}\n".encode())
    return h.hexdigest()


def validate_receipt(r: dict) -> None:
    need = {"schema_version", "kind", "turbo_lean_version", "binary_sha256", "toolchain", "host",
            "project", "worker_mode", "trials", "steps", "total_ms", "budget_ms", "verdict"}
    missing = need - set(r)
    if missing or r["kind"] != "onboarding_results" or r["schema_version"] != SCHEMA_VERSION:
        raise ValueError(f"bad receipt header, missing {sorted(missing)}")
    if set(r["project"]) < {"name", "digest"}:
        raise ValueError("project needs name and digest")
    for name, s in r["steps"].items():
        if name not in STEPS or set(s) != {"runs_ms", "median_ms", "mad_ms", "ok"}:
            raise ValueError(f"bad step {name}")
    if ABS_PATH.search(json.dumps(r)):
        raise ValueError("receipt contains an absolute path")


# ------------------------------------------------------------------ project

class Project:
    """The compiled Lean project, never modified: each trial gets a fresh materialization."""

    def __init__(self, args, scratch: Path):
        self.args, self.scratch, self.verified, self.fp_before = args, scratch, False, None
        self.env = clean_env(scratch / "lake-home", {})
        (scratch / "lake-home").mkdir()
        self.worktree = args.project_mode == "worktree"

    def prepare(self) -> dict:
        a = self.args
        if a.project:
            self.src = Path(a.project).resolve()
            if not (self.src / "lean-toolchain").is_file():
                raise BenchEnvError("--project is not a Lean project (no lean-toolchain)")
            name = self.src.name
        else:
            self.src, name = self.scratch / "master", "generated-fixture"
            bbl.write_fixture(self.src, bbl.fixture_files(
                FIXTURE_MODULES, FIXTURE_THEOREMS, bbl.repo_lean_toolchain()))
            r = run_cmd(["lake", "build"], self.env, self.src)
            if r["rc"] != 0:
                raise BenchEnvError("`lake build` of the fixture failed: " + r["err"][-300:])
        h = hashlib.sha256()
        if self.worktree:
            dirty = self.git("status", "--porcelain")
            if dirty["rc"] != 0 or dirty["out"].strip():
                raise BenchEnvError("--project-mode worktree needs a clean git tree (commit or stash first)")
            h.update(self.git("rev-parse", "HEAD")["out"].encode())
            pkgs = self.src / ".lake" / "packages"
            self.fp_before = packages_fingerprint(pkgs) if pkgs.is_dir() else None
        for rel in (a.file, "lean-toolchain", "lake-manifest.json"):
            p = self.src / rel
            h.update(rel.encode() + b"\0" + (p.read_bytes() if p.is_file() else b"") + b"\0")
        return {"name": name, "digest": h.hexdigest()}

    def git(self, *argv) -> dict:
        return run_cmd(["git", "-C", str(self.src), *argv], self.env, timeout=120)

    def materialize(self, dest: Path) -> Path:
        if self.worktree:
            r = self.git("worktree", "add", "--detach", str(dest), "HEAD")
            if r["rc"] != 0:
                raise BenchEnvError("git worktree add failed: " + r["err"][-300:])
            lake = self.src / ".lake"
            (dest / ".lake").mkdir(exist_ok=True)
            for e in (lake.iterdir() if lake.is_dir() else []):
                if e.name == "packages":
                    os.symlink(e, dest / ".lake" / "packages")
                else:
                    copy_tree(e, dest / ".lake" / e.name)
        else:
            copy_tree(self.src, dest)
        if not self.verified:
            r = run_cmd(["lake", "build", "--no-build"], self.env, dest)
            if r["rc"] != 0:
                raise BenchEnvError("project is not fully built (`lake build --no-build` fails): "
                                    + r["err"][-300:])
            self.verified = True
        return dest

    def release(self, dest: Path) -> None:
        if self.worktree:
            self.git("worktree", "remove", "--force", str(dest))
        bbl.remove_tree(dest)

    def finish(self) -> None:
        """Prune stale worktree records; fail if the original's packages changed."""
        if self.worktree:
            self.git("worktree", "prune")
            pkgs = self.src / ".lake" / "packages"
            if self.fp_before != (packages_fingerprint(pkgs) if pkgs.is_dir() else None):
                raise BenchEnvError("the original .lake/packages changed during the run")


# ------------------------------------------------------------------ a trial

class TrialClient(bem._McpStdioClient):
    """Reuse the framed RPC protocol with the trial's isolated environment and daemon policy."""

    def __init__(self, binary, project, env):
        self._stderr_file = tempfile.TemporaryFile(mode="w+b")
        try:
            self._proc = subprocess.Popen(
                [binary, "mcp", "--project-dir", str(project)], env=env,
                stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self._stderr_file)
            self._next_id = 1
        except Exception:
            self.close()
            raise


class Trial:
    def __init__(self, args, scratch: Path, idx: int, project: Project, shared_tmp):
        self.args, self.project = args, project
        self.dir = scratch / f"trial{idx}"
        for sub in ("prefix", "home", "cache", "staging", "tmp", "user-home"):
            (self.dir / sub).mkdir(parents=True, mode=0o700)
        (self.dir / "staging").chmod(0o700)
        self.tmp = shared_tmp or self.dir / "tmp"
        self.tmp.mkdir(exist_ok=True, mode=0o700)
        self.bin = self.dir / "prefix" / "turbo-lean"
        extra = {"TURBO_LEAN_HOME": str(self.dir / "home"), "TURBO_LEAN_CACHE_DIR": str(self.dir / "cache"),
                 "TURBO_LEAN_STAGING_DIR": str(self.dir / "staging"), "TMPDIR": str(self.tmp),
                 "TURBO_LEAN_NO_AUTO_PULL": "1", "TURBO_LEAN_TELEMETRY": "off",
                 "TURBO_LEAN_NO_REMOTE_TELEMETRY": "1"}
        if args.daemon == "off":
            extra["TURBO_LEAN_NO_DAEMON"] = "1"
        self.env = clean_env(self.dir / "user-home", extra)
        self.steps: dict = {}
        self.version, self.leaked = "", 0

    def record(self, name, ms, ok, err="") -> bool:
        self.steps[name] = {"ms": ms, "ok": ok, "err": err[-600:] if not ok else ""}
        return ok

    def cmd_step(self, name, argv, *, cwd=None, verify=False) -> bool:
        r = run_cmd(argv, self.env, cwd)
        ok, err = r["rc"] == 0, r["err"]
        if ok and verify:
            try:
                ok = is_verified(json.loads(r["out"]), self.args.decl)
            except ValueError:
                ok = False
            err = err or "check did not report the declaration verified: " + r["out"][:300]
        return self.record(name, r["ms"], ok, err)

    def install(self) -> bool:
        a, t0 = self.args, time.perf_counter()
        if a.turbo_lean_bin:
            shutil.copy2(a.turbo_lean_bin, self.bin)
            r = {"rc": 0, "err": ""}
        else:
            src = shlex.quote(a.install_script)
            sh = f"curl -fsSL {src} | sh" if "://" in a.install_script else f"sh {src}"
            # Only the installer's own release selectors pass through (e.g. a fork test release).
            sel = {k: os.environ[k] for k in ("TURBO_LEAN_REPO", "TURBO_LEAN_RELEASE_TAG") if k in os.environ}
            r = run_cmd(["bash", "-o", "pipefail", "-c", sh],
                        dict(self.env, TURBO_LEAN_INSTALL_DIR=str(self.bin.parent), **sel))
        ver = run_cmd([str(self.bin), "--version"], self.env) if r["rc"] == 0 else r
        self.version = ver.get("out", "").strip()
        return self.record("install", (time.perf_counter() - t0) * 1000.0,
                           r["rc"] == 0 and ver["rc"] == 0, r["err"] + ver["err"])

    def setup(self) -> bool:
        if run_cmd([str(self.bin), "setup", "--help"], self.env)["rc"] == 0:
            self.setup_path = "turbo-lean setup"
            return self.cmd_step("setup", [str(self.bin), "setup", "--scope", "project", "--agent",
                                           "claude", "--project-dir", str(self.proj)])
        self.setup_path, t0 = "manual .mcp.json", time.perf_counter()
        cfg = {"mcpServers": {"turbo-lean": {"command": str(self.bin),
                                             "args": ["mcp", "--project-dir", str(self.proj)]}}}
        with open(self.proj / ".mcp.json", "x", opener=lambda path, flags: os.open(path, flags, 0o600)) as f:
            json.dump(cfg, f, indent=2)
        return self.record("setup", (time.perf_counter() - t0) * 1000.0, True)

    def mcp_steps(self) -> None:
        args = {"file": str(self.file), "decl": self.args.decl, "project_dir": str(self.proj)}
        t0 = time.perf_counter()
        client = watchdog = None
        current = "mcp_handshake"
        try:
            client = TrialClient(str(self.bin), self.proj, self.env)
            # The client has no deadline of its own; a hung server must not hang the bench.
            watchdog = threading.Timer(STEP_TIMEOUT_S * 3, client._proc.kill)
            watchdog.daemon = True
            watchdog.start()
            init = client.request("initialize", {})
            if "error" in init:
                raise bem.CorpusError(f"MCP initialize failed: {init['error']}")
            client._send({"jsonrpc": "2.0", "method": "notifications/initialized", "params": {}})
            tools = client.request("tools/list", {}).get("result", {}).get("tools", [])
            self.tool_count = len(tools)
            if not self.record(current, (time.perf_counter() - t0) * 1000.0, bool(tools),
                               "tools/list returned no tools"):
                return
            for current, edit in (("first_mcp_call", None), ("warm_recheck", None),
                                  ("edit_recheck", self.args.edit)):
                if current == "edit_recheck" and not edit:
                    return
                with (applied_edit(self.file, *parse_edit(edit)) if edit else contextlib.nullcontext()):
                    t0 = time.perf_counter()
                    res, raw = client.call_tool("turbo_check_decl", args)
                    ms = (time.perf_counter() - t0) * 1000.0
                if not self.record(current, ms, is_verified(res, self.args.decl), raw[:400]):
                    return
        except (bem.CorpusError, OSError, ValueError) as e:
            self.record(current, 0.0, False, str(e))
        finally:
            if watchdog is not None:
                watchdog.cancel()
            if client is not None:
                client.close()

    def run(self) -> None:
        try:
            self.proj = self.project.materialize(self.dir / "project")
            self.file = self.proj / self.args.file
            if self.install() and self.setup() and self.cmd_step(
                    "first_check_cli", [str(self.bin), "--json", "check", str(self.file), "--decl",
                                        self.args.decl], cwd=self.proj, verify=True) and not self.args.cli_only:
                self.mcp_steps()
        finally:  # the daemon (and its workers) must not outlive the trial
            procs = bbl.scoped_daemon_processes(self.dir / "staging", self.bin)
            self.leaked = len(bbl.terminate_scanned(procs)[1]) if procs else 0
            if hasattr(self, "proj"):
                self.project.release(self.proj)


# ------------------------------------------------------------------ the run

def build_receipt(args, trials, project, toolchain, sha, roots) -> dict:
    steps, failures = {}, []
    for name in STEPS:
        rows = [t.steps[name] for t in trials if name in t.steps]
        if not rows:
            continue
        ok = len(rows) == len(trials) and all(r["ok"] for r in rows)
        steps[name] = step_stats([r["ms"] for r in rows if r["ok"]], ok)
        failures += [f"{name}: " + bbl.scrub_host_paths(r["err"], roots) for r in rows if not r["ok"]]
    failures += [f"{sum(t.leaked for t in trials)} daemon/worker process(es) survived the trial stop"
                 for _ in [0] if any(t.leaked for t in trials)]

    def per_trial(names):
        return [sum(t.steps[n]["ms"] for n in names) for t in trials
                if all(n in t.steps and t.steps[n]["ok"] for n in names)]
    totals = per_trial(("install", "setup", "first_check_cli"))
    mcp_totals = per_trial(("install", "setup", "mcp_handshake", "first_mcp_call"))
    total = bcl.median(totals) if totals else None
    ok = bool(totals) and all(s["ok"] for s in steps.values()) and not failures
    verdict = "failed" if not ok else "over_budget" if total > args.budget_ms else "pass"
    return {"schema_version": SCHEMA_VERSION, "kind": "onboarding_results",
            "created_utc": bcl.utc_now_iso(), "turbo_lean_version": trials[0].version if trials else "",
            "binary_sha256": sha, "toolchain": toolchain, "host": bbl.host_block(args.machine_label),
            "project": project, "project_mode": args.project_mode, "worker_mode": args.worker,
            "daemon": args.daemon, "trials": args.trials, "steps": steps,
            "setup_path": getattr(trials[0], "setup_path", None) if trials else None,
            "setup_note": SETUP_NOTE,
            "mcp_tool_count": getattr(trials[0], "tool_count", None) if trials else None,
            "total_ms": round(total, 1) if total is not None else None,
            "time_to_first_mcp_proof_ms": round(bcl.median(mcp_totals), 1) if mcp_totals else None,
            "budget_ms": args.budget_ms, "verdict": verdict, "failures": failures}


def print_table(r: dict) -> None:
    print(f"\nonboarding: {r['project']['name']}  worker={r['worker_mode']}  daemon={r['daemon']}  "
          f"trials={r['trials']}  setup via {r['setup_path']}  tools={r['mcp_tool_count']}")
    print(f"{'step':<17}{'median ms':>11}{'MAD ms':>9}  ok   runs")
    for name, s in r["steps"].items():
        med = "-" if s["median_ms"] is None else f"{s['median_ms']:.0f}"
        mad = "-" if s["mad_ms"] is None else f"{s['mad_ms']:.0f}"
        print(f"{name:<17}{med:>11}{mad:>9}  {'yes' if s['ok'] else 'NO ':<4} {s['runs_ms']}")
    print(f"total (install+setup+first check): {r['total_ms']} ms (budget {r['budget_ms']} ms); "
          f"first MCP proof: {r['time_to_first_mcp_proof_ms']} ms; verdict: {r['verdict']}")
    for f in r["failures"]:
        print(f"  FAILURE {f}")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--turbo-lean-bin")
    ap.add_argument("--install-script", help="path or URL of install.sh")
    ap.add_argument("--project", help="already-compiled Lean project (never modified)")
    ap.add_argument("--project-mode", choices=["copy", "worktree"], default="copy")
    ap.add_argument("--fixture", choices=["generated"])
    ap.add_argument("--file", help="Lean file relative to the project")
    ap.add_argument("--decl", help="fully qualified declaration")
    ap.add_argument("--edit", help="'OLD=>NEW' exact substring replacement for edit_recheck")
    ap.add_argument("--trials", type=int, default=3)
    ap.add_argument("--budget-ms", type=int, default=10000)
    ap.add_argument("--worker", choices=["cold", "warm"], default="cold")
    ap.add_argument("--cli-only", action="store_true", help="skip the MCP steps (slow on Mathlib)")
    ap.add_argument("--daemon", choices=["on", "off"], default="on")
    ap.add_argument("--machine-label", default="unlabeled", help="recorded instead of the hostname")
    ap.add_argument("--out")
    ap.add_argument("--keep-scratch", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    if bool(args.turbo_lean_bin) == bool(args.install_script) or bool(args.project) == bool(args.fixture):
        ap.error("give exactly one of --turbo-lean-bin/--install-script and one of --project/--fixture")
    if args.project_mode == "worktree" and not args.project:
        ap.error("--project-mode worktree needs --project")
    if args.fixture:
        args.file, args.decl, args.edit = (args.file or FIXTURE_FILE, args.decl or FIXTURE_DECL,
                                           args.edit or FIXTURE_EDIT)
    if not (args.file and args.decl) or args.trials < 1:
        ap.error("--file and --decl are required with --project; --trials must be >= 1")
    if args.edit:
        parse_edit(args.edit)
    elan = os.environ.get("ELAN_HOME") or str(Path.home() / ".elan")
    os.environ["PATH"] = f"{elan}/bin:{os.environ['PATH']}"
    scratch = Path(tempfile.mkdtemp(prefix="onboarding-")).resolve()
    binary = Path(args.turbo_lean_bin).resolve() if args.turbo_lean_bin else None
    roots = bbl.host_path_roots(scratch, binary or scratch, None)
    project = None
    try:
        if binary and not os.access(binary, os.X_OK):
            raise BenchEnvError(f"--turbo-lean-bin is not executable: {binary.name}")
        if args.install_script and "://" not in args.install_script and not Path(args.install_script).is_file():
            raise BenchEnvError("--install-script is neither a file nor a URL")
        project = Project(args, scratch)
        record = project.prepare()
        shared_tmp = scratch / "worker-tmp" if args.worker == "warm" else None
        if shared_tmp:
            print("warm worker: untimed pre-run ...", flush=True)
            pre = Trial(args, scratch, -1, project, shared_tmp)
            pre.run()
            if not pre.steps.get("first_check_cli", {}).get("ok"):
                raise BenchEnvError("warm pre-run did not verify: " + str(pre.steps))
        trials = []
        for i in range(args.trials):
            print(f"trial {i + 1}/{args.trials} ...", flush=True)
            t = Trial(args, scratch, i, project, shared_tmp)
            t.run()
            trials.append(t)
        project.finish()
        toolchain = {"lean_toolchain": (project.src / "lean-toolchain").read_text().strip(),
                     "lean_version": bbl.lean_version(project.src)}
        built = binary or trials[0].bin
        sha = hashlib.sha256(built.read_bytes() if built.exists() else b"").hexdigest()
        receipt = build_receipt(args, trials, record, toolchain, sha, roots)
        validate_receipt(receipt)
        if args.out:
            Path(args.out).write_text(json.dumps(receipt, indent=2) + "\n")
        print_table(receipt)
        return 0 if receipt["verdict"] == "pass" else 1
    except (BenchEnvError, ValueError) as e:
        print(f"ENVIRONMENT ERROR (exit 4): {bbl.scrub_host_paths(str(e), roots)}", file=sys.stderr)
        return 4
    finally:
        if not args.keep_scratch:
            bbl.remove_tree(scratch)
        if project is not None and project.worktree:
            project.git("worktree", "prune")


# ---------------------------------------------------------------- self-test

def self_test() -> int:
    assert parse_edit("a=>b=>c") == ("a", "b=>c")
    for bad in ("nope", "=>x"):
        try:
            parse_edit(bad)
            raise AssertionError("bad edit accepted")
        except ValueError:
            pass
    s = step_stats([10.0, 12.0, 100.0], True)
    assert (s["median_ms"], s["mad_ms"]) == (12.0, 2.0) and step_stats([], False)["median_ms"] is None
    cli = {"status": "theorem_verified", "decl": "t1"}
    assert is_verified(cli, "t1") and is_verified(dict(cli, decl="N.t1"), "t1")
    assert is_verified({"status": "remote_theorem_verified", "decl": "t1"}, "t1")
    assert is_verified({"ok": True, "stage": "cas_hit", "decl": "t1"}, "t1")
    assert not is_verified(cli, "other") and not is_verified({"ok": True}, "t1")
    assert not is_verified({"status": "unverified", "decl": "t1"}, "t1")
    assert not is_verified(dict(cli, verified=False), "t1") and not is_verified("x", "t1")
    assert not is_verified({"ok": False, "kind": "cex", "decl": "t1"}, "t1")
    saved = dict(os.environ)
    os.environ.update(TURBO_LEAN_USER_CONFIG="/x", XDG_CONFIG_HOME="/x", CLAUDE_CONFIG_DIR="/x",
                      CODEX_HOME="/x", LC_ALL="C", HOME="/real")
    env = clean_env(Path("/throwaway"), {"TURBO_LEAN_HOME": "/h"})
    os.environ.clear()
    os.environ.update(saved)
    assert env["HOME"] == "/throwaway" and env["LC_ALL"] == "C" and env["TURBO_LEAN_HOME"] == "/h"
    assert not {k for k in env if k.startswith(("XDG_", "CLAUDE", "CODEX"))} and "TURBO_LEAN_USER_CONFIG" not in env
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        p = d / "F.lean"
        p.write_text("theorem a : 1 = 1 := by rfl\ntheorem b : 2 = 2 := by rfl\n")
        os.utime(p, ns=(10**18, 10**18))
        before = p.read_bytes()
        with applied_edit(p, "a : 1 = 1 := by rfl", "a : 1 = 1 := by simp"):
            assert b"by simp" in p.read_bytes()
        assert p.read_bytes() == before and p.stat().st_mtime_ns == 10**18
        try:
            with applied_edit(p, "by rfl", "x"):
                raise AssertionError("ambiguous edit accepted")
        except BenchEnvError:
            pass
        assert p.read_bytes() == before
        old, _ = parse_edit(FIXTURE_EDIT)
        files = bbl.fixture_files(FIXTURE_MODULES, FIXTURE_THEOREMS, "leanprover/lean4:v4.36.0")
        assert files[FIXTURE_FILE].count(old) == 1 and FIXTURE_DECL in files[FIXTURE_FILE]
        out = run_cmd(["sh", "-c", "echo hi; echo oops >&2; exit 3"], dict(os.environ))
        assert (out["rc"], out["out"].strip(), out["err"].strip()) == (3, "hi", "oops")
        assert run_cmd(["sleep", "5"], dict(os.environ), timeout=1)["rc"] == 124
        # worktree materialization: clean-tree refusal, symlinked packages, copied build, fingerprint
        repo = d / "repo"
        (repo / ".lake/packages/dep").mkdir(parents=True)
        (repo / ".lake/build").mkdir()
        (repo / ".lake/packages/dep/X.olean").write_text("x")
        (repo / ".lake/build/Y.olean").write_text("y")
        (repo / "lean-toolchain").write_text("t\n")
        (repo / "A.lean").write_text("-- a\n")
        (repo / ".gitignore").write_text(".lake/\n")
        g = ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t"]
        for cmd in (["init", "-q"], ["add", "lean-toolchain", "A.lean", ".gitignore"], ["commit", "-qm", "i"]):
            subprocess.run(g + cmd, check=True, capture_output=True)
        a = argparse.Namespace(project=str(repo), project_mode="worktree", file="A.lean", fixture=None)
        (d / "scratch").mkdir()
        proj = Project(a, d / "scratch")
        proj.verified = True
        record = proj.prepare()
        wt = proj.materialize(d / "wt")
        assert (wt / ".lake/packages").is_symlink() and (wt / ".lake/build/Y.olean").read_text() == "y"
        assert not (wt / ".lake/build").is_symlink() and (wt / "A.lean").is_file() and len(record["digest"]) == 64
        proj.release(wt)
        proj.finish()
        assert not wt.exists()
        fp = packages_fingerprint(repo / ".lake/packages")
        (repo / ".lake/packages/dep/X.olean").write_text("xx")
        assert packages_fingerprint(repo / ".lake/packages") != fp
        try:
            proj.finish()
            raise AssertionError("changed packages accepted")
        except BenchEnvError:
            pass
        (repo / "A.lean").write_text("dirty\n")
        try:
            proj.prepare()
            raise AssertionError("dirty tree accepted")
        except BenchEnvError:
            pass
    ns = argparse.Namespace(budget_ms=100, worker="cold", trials=1, machine_label="lab", daemon="on",
                            project_mode="copy")

    class FakeTrial:
        version, setup_path, tool_count, leaked = "turbo-lean 0.0", "manual .mcp.json", 13, 0
        steps = {n: {"ms": 10.0 * (i + 1), "ok": True, "err": ""} for i, n in enumerate(STEPS)}
    r = build_receipt(ns, [FakeTrial()], {"name": "p", "digest": "0" * 64}, {"lean_version": "4"},
                      "ab" * 32, [("/home/u", "<home>")])
    validate_receipt(r)
    assert r["total_ms"] == 60.0 and r["time_to_first_mcp_proof_ms"] == 120.0 and r["verdict"] == "pass"
    assert r["daemon"] == "on" and "setup_path" in r["setup_note"]
    FakeTrial.steps = dict(FakeTrial.steps, first_check_cli={"ms": 5.0, "ok": False, "err": "boom /home/u/x"})
    r = build_receipt(ns, [FakeTrial()], {"name": "p", "digest": "0" * 64}, {}, "00", [("/home/u", "<home>")])
    assert r["verdict"] == "failed" and r["failures"] == ["first_check_cli: boom <home>/x"], r["failures"]
    for bad in (dict(r, kind="other"), dict(r, failures=["/var/folders/ab/T/x"]),
                dict(r, failures=["/Users/me/x"])):
        try:
            validate_receipt(bad)
            raise AssertionError("bad receipt accepted")
        except ValueError:
            pass
    print("bench_onboarding self-test: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
