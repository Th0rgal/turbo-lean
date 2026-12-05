#!/usr/bin/env python3
"""Shared host-clang resolution for the scripts that compile the core binary's emitted LLVM IR.

Used by `run_heapobj_abi_sanitizers.py` and `fuzz_lcnf_conformance.py`, and referenced as the
selection pattern by `run_llvm_lli_diff.py`'s engine qualification. One decider instead of three
divergent pickers:

  * The FUNCTIONAL PROBE is the only accept path: a candidate clang is selected only when it
    compiles the probe module to an object. A readable `clang version N` banner below
    `MIN_SYSTEM_CLANG_MAJOR` is a fast REJECT; a banner at or above the floor never
    short-circuits the probe, so a >=16-bannered wrapper that cannot compile the emitted IR
    is skipped instead of selected.
  * The probe module is the core binary's OWN emission (`lean-native-core compile-llvm
    --canonical-benchmark`) when that binary is built, so new emitter syntax re-arms the
    probe automatically; the pinned one-function `memory(none)` snippet is the fallback.
  * A `CLANG` environment override is used as given; an unusable override fails closed
    (returns None) instead of falling through to other candidates.
  * The pinned Lean toolchain's bundled clang is the last candidate group; its paths are
    DERIVED from `lean/lean-toolchain` (elan's `--`/`---` directory encoding), never a
    hardcoded toolchain version literal.

Self-tests: `python3 scripts/clang_probe.py --self-test` (stub-clang based, host-independent;
no real clang or Lean toolchain required).
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Sequence

import host_arch

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CORE_BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "lean-native-core"

# The core binary's LLVM backend emits a `memory(none)` attribute group (LLVM 16+
# syntax). clang 15 cannot parse it ("error: unterminated attribute group"), so a
# system clang can compile that IR only from LLVM 16 on; measured on stock distro
# clang 15 the failure is the same on x86_64 and aarch64 hosts, backends present
# or not — the floor is the version, not a missing backend.
MIN_SYSTEM_CLANG_MAJOR = 16

# Fallback probe: the pinned one-function module carrying the `memory(none)`
# attribute group the emitter is known to produce. Used when the core binary is
# not built, so probe strength never drops below this floor.
FALLBACK_CLANG_IR_PROBE = (
    "define void @turbo_lean_clang_probe() #0 {\n"
    "entry:\n"
    "  ret void\n"
    "}\n"
    "attributes #0 = { memory(none) }\n"
)

_emitted_probe_cache: dict[str, str] = {}
_clang_ir_probe_cache: dict[tuple[str, int], bool] = {}


def pinned_toolchain_channel(root: Path | None = None) -> str | None:
    """Contents of `lean/lean-toolchain` (e.g. `leanprover/lean4:v4.35.0`), or None when
    unreadable. The single source for which elan toolchain directory the bundled tools
    live in — candidate paths derive from this instead of a hardcoded version literal."""
    base = Path(root) if root is not None else ROOT
    try:
        text = (base / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        return None
    return text or None


def elan_toolchain_dir_name(channel: str) -> str:
    """elan's on-disk directory name for a toolchain channel: `/` becomes `--` and `:`
    becomes `---` (`leanprover/lean4:v4.35.0` -> `leanprover--lean4---v4.35.0`)."""
    return channel.replace("/", "--").replace(":", "---")


def toolchain_bin_candidates(tool: str, root: Path | None = None) -> list[str]:
    """Candidate absolute paths for the pinned Lean toolchain's bundled `tool` across
    the elan layouts the suites run under (user home, root, sandboxed-node caches)."""
    channel = pinned_toolchain_channel(root)
    if channel is None:
        return []
    name = elan_toolchain_dir_name(channel)
    bases = (
        Path.home() / ".elan" / "toolchains",
        Path("/root/.elan/toolchains"),
        Path("/var/lib/sandboxed-node/.elan/toolchains"),
        Path("/var/lib/sandboxed-node/caches/elan/toolchains"),
    )
    return [str(base / name / "bin" / tool) for base in bases]


def clang_version_major(clang_bin: str) -> int | None:
    """Major number of a `clang version N` banner, or None when it cannot be read."""
    try:
        out = subprocess.run(
            [clang_bin, "--version"], check=True, capture_output=True, text=True, timeout=30
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return None
    m = re.search(r"clang version (\d+)", out)
    return int(m.group(1)) if m else None


def emitted_ir_probe_text(core_bin: str | os.PathLike[str] | None = None) -> str:
    """The IR module candidate clangs are probed with: the core binary's own
    `compile-llvm --canonical-benchmark` emission when that binary is present (the
    probe then always carries the emitter's CURRENT syntax, so new emitter syntax
    re-arms the probe), else `FALLBACK_CLANG_IR_PROBE`. Cached per core-binary path
    in-process."""
    core = Path(core_bin) if core_bin is not None else DEFAULT_CORE_BIN
    key = str(core)
    cached = _emitted_probe_cache.get(key)
    if cached is not None:
        return cached
    text = FALLBACK_CLANG_IR_PROBE
    if core.is_file() and os.access(core, os.X_OK):
        try:
            arch = host_arch.host_target_arch()
            with tempfile.TemporaryDirectory(prefix="turbo_clang_probe_emit_") as tmp:
                ll = Path(tmp) / "canonical_probe.ll"
                res = subprocess.run(
                    [str(core), "compile-llvm", "--canonical-benchmark", "--arch", arch, "-o", str(ll)],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                if res.returncode == 0 and ll.is_file():
                    emitted = ll.read_text(encoding="utf-8")
                    if "define " in emitted:
                        text = emitted
        except (OSError, subprocess.SubprocessError, RuntimeError):
            # Unsupported host arch or a wedged core binary: the pinned snippet
            # still enforces the measured syntax floor.
            text = FALLBACK_CLANG_IR_PROBE
    _emitted_probe_cache[key] = text
    return text


def clang_can_compile_emitted_ir(
    clang_bin: str,
    probe_text: str | None = None,
    core_bin: str | os.PathLike[str] | None = None,
) -> bool:
    """Functional decider: compile the probe module (see `emitted_ir_probe_text`) to an
    object, the way the suites compile the core binary's emitted IR. Covers Apple clang,
    whose banner major is not the LLVM major, and wrappers whose banner the version
    parse cannot read. Cached per (clang path, probe) in-process."""
    text = probe_text if probe_text is not None else emitted_ir_probe_text(core_bin)
    key = (clang_bin, hash(text))
    cached = _clang_ir_probe_cache.get(key)
    if cached is not None:
        return cached
    ok = False
    try:
        with tempfile.TemporaryDirectory(prefix="turbo_clang_ir_probe_") as tmp:
            ll = Path(tmp) / "probe.ll"
            ll.write_text(text, encoding="utf-8")
            res = subprocess.run(
                [clang_bin, "-Wno-override-module", "-c", str(ll), "-o", os.devnull],
                capture_output=True,
                text=True,
                # A wrapper (ccache, a site shim) that blocks on a lock would
                # otherwise hang the whole gate.
                timeout=30,
            )
            ok = res.returncode == 0
    except (OSError, subprocess.SubprocessError):
        ok = False
    _clang_ir_probe_cache[key] = ok
    return ok


_SYSTEM_CLANG_CANDIDATES = (
    "/usr/bin/clang",
    "/usr/bin/clang-16",
    "/usr/bin/clang-17",
    "/usr/bin/clang-18",
    "/usr/bin/clang-19",
    "/usr/bin/clang-20",
)


def _is_elan_path(cand: str) -> bool:
    return ".elan" in cand or "caches/elan" in cand


def find_host_clang(
    extra_toolchain_candidates: Sequence[str] = (),
    *,
    system_candidates: Sequence[str | None] | None = None,
    include_derived_toolchain: bool = True,
    probe_text: str | None = None,
    core_bin: str | os.PathLike[str] | None = None,
) -> str | None:
    """Resolve the clang that compiles the core binary's emitted LLVM IR.

    Precedence: a `CLANG` override (used as given; an unusable override fails closed
    instead of falling through), then the system candidates (elan-bundled paths are
    excluded there — the toolchain group below is the deliberate last resort), then
    the pinned toolchain's bundled clang (`extra_toolchain_candidates` first, then
    the paths derived from `lean/lean-toolchain`).

    Every candidate passes the same gate: a readable banner major below
    `MIN_SYSTEM_CLANG_MAJOR` is skipped without probing (fast reject), and the
    functional probe is the ONLY accept — a banner at or above the floor does not
    short-circuit it. The keyword arguments are seams for the self-tests."""
    override = os.environ.get("CLANG")
    if override:
        p = Path(override)
        if p.is_file() and os.access(p, os.X_OK):
            return str(p)
        return None
    system: list[str | None] = (
        list(system_candidates)
        if system_candidates is not None
        else [*_SYSTEM_CLANG_CANDIDATES, shutil.which("clang"), shutil.which("clang-18")]
    )
    toolchain: list[str | None] = list(extra_toolchain_candidates)
    if include_derived_toolchain:
        toolchain += toolchain_bin_candidates("clang")
    seen: set[str] = set()
    for group, cands in (("system", system), ("toolchain", toolchain)):
        for cand in cands:
            if not cand or cand in seen:
                continue
            if group == "system" and _is_elan_path(cand):
                # Deliberately NOT added to `seen`: the toolchain pass below is the
                # last resort for exactly this path when PATH happened to find it.
                continue
            seen.add(cand)
            p = Path(cand)
            if not (p.is_file() and os.access(p, os.X_OK)):
                continue
            major = clang_version_major(cand)
            if major is not None and major < MIN_SYSTEM_CLANG_MAJOR:
                continue
            if clang_can_compile_emitted_ir(cand, probe_text=probe_text, core_bin=core_bin):
                return cand
    return None


def _write_stub_clang(
    dir_path: Path,
    name: str,
    banner_major: str,
    compile_rc: int,
    log_path: Path | None = None,
) -> str:
    """A stub clang for the self-tests: prints `clang version <banner_major>.0.0` for
    `--version`, otherwise 'compiles' with exit `compile_rc` (touching the `-o` target
    on success) and appends one line to `log_path` so a test can prove whether the
    probe ran at all."""
    stub = dir_path / name
    log_line = f'echo "compile invoked: $*" >> "{log_path}"\n' if log_path is not None else ""
    ok_body = (
        'out=""\n'
        "want=0\n"
        'for a in "$@"; do\n'
        '  if [ "$want" = "1" ]; then out="$a"; want=0; continue; fi\n'
        '  if [ "$a" = "-o" ]; then want=1; fi\n'
        "done\n"
        'if [ -n "$out" ] && [ "$out" != "/dev/null" ]; then : > "$out"; fi\n'
    )
    stub.write_text(
        "#!/bin/sh\n"
        'for a in "$@"; do\n'
        '  if [ "$a" = "--version" ]; then\n'
        f'    echo "clang version {banner_major}.0.0 (clang-probe self-test stub)"\n'
        "    exit 0\n"
        "  fi\n"
        "done\n"
        + log_line
        + (ok_body if compile_rc == 0 else 'echo "stub refuses compile" >&2\n')
        + f"exit {compile_rc}\n",
        encoding="utf-8",
    )
    stub.chmod(0o755)
    return str(stub)


class ClangProbeSelfTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="clang_probe_selftest_")
        self.tmp = Path(self._tmp.name)
        self.addCleanup(self._tmp.cleanup)
        old_clang = os.environ.pop("CLANG", None)

        def _restore() -> None:
            if old_clang is not None:
                os.environ["CLANG"] = old_clang
            else:
                os.environ.pop("CLANG", None)

        self.addCleanup(_restore)

    def test_elan_dir_name_derivation(self) -> None:
        self.assertEqual(
            elan_toolchain_dir_name("leanprover/lean4:v4.35.0"),
            "leanprover--lean4---v4.35.0",
        )
        channel = pinned_toolchain_channel()
        if channel is not None:
            cands = toolchain_bin_candidates("clang")
            self.assertTrue(cands, "a readable lean-toolchain must yield candidates")
            for cand in cands:
                self.assertIn(elan_toolchain_dir_name(channel), cand)
                self.assertTrue(cand.endswith("/bin/clang"))

    def test_banner_below_floor_is_fast_rejected_without_probing(self) -> None:
        log = self.tmp / "ok15-invocations.log"
        ok15 = _write_stub_clang(self.tmp, "clang-ok15", "15", 0, log_path=log)
        picked = find_host_clang(
            system_candidates=[ok15],
            include_derived_toolchain=False,
            probe_text=FALLBACK_CLANG_IR_PROBE,
        )
        self.assertIsNone(picked)
        self.assertFalse(
            log.exists(),
            "a below-floor banner must be rejected before any probe compile runs",
        )

    def test_banner_at_or_above_floor_never_short_circuits_the_probe(self) -> None:
        bad99 = _write_stub_clang(self.tmp, "clang-bad99", "99", 1)
        ok16 = _write_stub_clang(self.tmp, "clang-ok16", "16", 0)
        picked = find_host_clang(
            system_candidates=[bad99, ok16],
            include_derived_toolchain=False,
            probe_text=FALLBACK_CLANG_IR_PROBE,
        )
        self.assertEqual(
            picked,
            ok16,
            "a >=16-bannered clang whose compile fails must be skipped, not selected",
        )

    def test_unreadable_banner_is_probed_and_path_order_does_not_beat_the_probe(self) -> None:
        # The old PATH-order defect: first-existing wins with no probe. Now an earlier
        # candidate that cannot compile the IR (banner unreadable, so no fast path
        # either way) is passed over for a later working one.
        broken_first = _write_stub_clang(self.tmp, "clang-broken", "", 1)
        working_later = _write_stub_clang(self.tmp, "clang-working", "17", 0)
        picked = find_host_clang(
            system_candidates=[broken_first, working_later],
            include_derived_toolchain=False,
            probe_text=FALLBACK_CLANG_IR_PROBE,
        )
        self.assertEqual(picked, working_later)

    def test_toolchain_candidate_is_probed_when_path_also_found_it(self) -> None:
        # The system pass must not poison `seen` for an elan path that PATH happened
        # to find first: the toolchain pass is the deliberate last resort and still
        # probes the identical string.
        elan_bin = self.tmp / ".elan" / "toolchains" / "t" / "bin"
        elan_bin.mkdir(parents=True)
        bundled = _write_stub_clang(elan_bin, "clang", "17", 0)
        picked = find_host_clang(
            system_candidates=[bundled],
            extra_toolchain_candidates=[bundled],
            include_derived_toolchain=False,
            probe_text=FALLBACK_CLANG_IR_PROBE,
        )
        self.assertEqual(
            picked,
            bundled,
            "an elan-bundled clang listed in both groups must be probed via the toolchain pass",
        )

    def test_clang_override_fails_closed(self) -> None:
        good = _write_stub_clang(self.tmp, "clang-good", "18", 0)
        os.environ["CLANG"] = str(self.tmp / "missing-clang")
        self.assertIsNone(
            find_host_clang(
                system_candidates=[good],
                include_derived_toolchain=False,
                probe_text=FALLBACK_CLANG_IR_PROBE,
            ),
            "an unusable CLANG override must fail closed, not fall through",
        )
        os.environ["CLANG"] = good
        self.assertEqual(
            find_host_clang(
                system_candidates=[],
                include_derived_toolchain=False,
                probe_text=FALLBACK_CLANG_IR_PROBE,
            ),
            good,
        )

    def test_emitted_probe_falls_back_without_core_binary(self) -> None:
        missing = self.tmp / "no-such-core"
        self.assertEqual(emitted_ir_probe_text(missing), FALLBACK_CLANG_IR_PROBE)

    def test_emitted_probe_prefers_the_core_binarys_own_emission(self) -> None:
        mock_core = self.tmp / "mock-core"
        mock_core.write_text(
            "#!/usr/bin/env python3\n"
            "import sys\n"
            "from pathlib import Path\n"
            "args = sys.argv[1:]\n"
            "assert args[0] == 'compile-llvm' and '--canonical-benchmark' in args, args\n"
            "assert '--arch' in args, 'probe emission must pass --arch explicitly'\n"
            "out = Path(args[args.index('-o') + 1])\n"
            "out.write_text('define void @clang_probe_selftest_marker() {\\nentry:\\n  ret void\\n}\\n', encoding='utf-8')\n",
            encoding="utf-8",
        )
        mock_core.chmod(0o755)
        text = emitted_ir_probe_text(mock_core)
        self.assertIn("clang_probe_selftest_marker", text)
        self.assertIs(emitted_ir_probe_text(mock_core), text, "emission is cached per path")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="Run the stub-clang unit tests")
    args = ap.parse_args()
    if args.self_test:
        res = unittest.TextTestRunner(verbosity=2).run(
            unittest.defaultTestLoader.loadTestsFromTestCase(ClangProbeSelfTests)
        )
        return 0 if res.wasSuccessful() else 1
    picked = find_host_clang()
    probe_source = (
        "core-binary emission"
        if emitted_ir_probe_text() != FALLBACK_CLANG_IR_PROBE
        else "pinned fallback snippet"
    )
    print(f"[clang-probe] resolved: {picked} (probe source: {probe_source})")
    return 0 if picked else 1


if __name__ == "__main__":
    raise SystemExit(main())
