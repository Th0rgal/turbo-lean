#!/usr/bin/env python3
"""CLI regression: cached outputs must not invent sandbox provenance.

Run with a turbo-lean binary and a working Lean toolchain in the environment.
Uses a private project/cache; never writes the machine's shared cache.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent


def check_action_yml_invariants() -> None:
    action_yml = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
    # I1/I2 cache security invariants:
    # 1. Never use bare combined `actions/cache@` (which writes on PRs); always split restore/save.
    assert re.search(r"uses:\s*actions/cache@", action_yml) is None, (
        "action.yml must use split actions/cache/restore and actions/cache/save"
    )
    assert "actions/cache/restore@" in action_yml
    assert "actions/cache/save@" in action_yml

    # 2. Every actions/cache/save step must be strictly gated on success() and trusted_cache_write == 'true'.
    steps = re.split(r"\n\s*-\s+name:\s*", action_yml)[1:]
    save_steps = [s for s in steps if "actions/cache/save@" in s]
    assert len(save_steps) >= 2, f"Expected >=2 save steps, found {len(save_steps)}"
    for step in save_steps:
        m_if = re.search(r"^\s*if:\s*(.+)$", step, flags=re.M)
        assert m_if is not None, f"Save step missing if-gate:\n{step}"
        cond = m_if.group(1)
        assert "success()" in cond, f"Save step missing success() gate: {cond}"
        assert "steps.cache-trust.outputs.trusted_cache_write == 'true'" in cond, (
            f"Save step missing trusted_cache_write gate: {cond}"
        )

    # 3. trusted_cache_write predicate must reject forks, require default branch ref, and exclude pull_request.
    assert 'GH_REPO_FORK" = "false"' in action_yml
    assert 'GH_REF" = "refs/heads/${GH_DEFAULT_BRANCH}"' in action_yml
    trust_step = next(s for s in steps if "trusted_cache_write=" in s)
    assert "pull_request" not in trust_step, "trusted_cache_write must never allow pull_request"

    # 4. Untrusted imports never promote to trusted; trusted import requires TRUSTED_CACHE_WRITE == true.
    import_step = next(s for s in steps if "Import .tlpack CAS bundle" in s)
    assert '--trust-domain untrusted' in import_step
    assert '[ "$IMPORT_MODE" = "trusted" ] && [ "$TRUSTED_CACHE_WRITE" = "true" ]' in import_step

    # 5. Automatic hydrate-traces invocation after .tlpack import / execution when .lake/build exists,
    #    guarded against TURBO_LEAN_NO_WORKTREE_LINK / worktree opt-out.
    assert "turbo-lean --json hydrate-traces --project-dir" in import_step, (
        "action.yml must invoke hydrate-traces after .tlpack import when .lake/build exists"
    )
    assert "TURBO_LEAN_NO_WORKTREE_LINK" in import_step, (
        "action.yml import step must respect TURBO_LEAN_NO_WORKTREE_LINK before hydrate-traces"
    )
    assert any(
        "Hydrate Lake .trace sidecars" in s
        and "hydrate-traces --project-dir" in s
        and "TURBO_LEAN_NO_WORKTREE_LINK" in s
        for s in steps
    ), "action.yml must invoke post-execution hydrate-traces guarded by TURBO_LEAN_NO_WORKTREE_LINK"


check_action_yml_invariants()

binary = str(Path(sys.argv[1]).resolve())
env = dict(os.environ, TURBO_LEAN_NO_DAEMON="1", TURBO_LEAN_NO_REMOTE_TELEMETRY="1")
with tempfile.TemporaryDirectory(prefix="turbo-ci-provenance-") as tmp:
    root = Path(tmp)
    project = root / "project"
    project.mkdir()
    (project / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (project / "lakefile.toml").write_text(
        'name = "demo"\ndefaultTargets = ["Demo"]\n[[lean_lib]]\nname = "Demo"\n'
    )
    (project / "Demo.lean").write_text("theorem sample (n : Nat) : n + 0 = n := by simp\n")
    cache_dir = root / "cache"
    command = [binary, "--cache-dir", str(cache_dir), "--json", "ci-verify",
               "--project-dir", str(project), "--mode", "trusted"]
    first = json.loads(subprocess.check_output(command, env=env, text=True))
    cached = json.loads(subprocess.check_output(command, env=env, text=True))
    assert first["build_status"] == "built_and_verified", first
    assert first["bwrap_sandbox_used"] is False, first
    assert cached["build_status"].startswith("cache_hit"), cached
    assert cached["bwrap_sandbox_used"] is None, cached
    assert cached["bwrap_net_isolated"] is None, cached
    assert cached["receipt_blake3"] == first["receipt_blake3"]
    hydrate_env = dict(env, TURBO_LEAN_HOME=str(cache_dir), TURBO_LEAN_CACHE_DIR=str(cache_dir))
    hydrated = json.loads(
        subprocess.check_output(
            [binary, "--json", "hydrate-traces", "--project-dir", str(project)],
            env=hydrate_env,
            text=True,
        )
    )
    assert hydrated["status"] == "hydrated", hydrated
    assert hydrated["entries_written"] >= 1, hydrated
    print("PASS: observed trusted build=false; cached provenance=unknown; receipt preserved; action.yml invariants & hydrate-traces verified")
