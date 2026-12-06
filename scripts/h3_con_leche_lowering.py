#!/usr/bin/env python3
"""H3.4: real lowering of the pinned con-leche `exe_closure` (docs/H3_RUNTIME_OBJECTS.md §3.6).

Every non-auxiliary impure LCNF declaration of the 124 modules in the `Main` import closure of
the pinned con-leche commit is passed to `LeanNative.IR.ingestLCNFImpureDecl` by
`scripts/h3_con_leche_lowering.lean`: the entry, local-callee table and
`allowRcAdt := true` used by `scripts/lcnf_coverage.py`. Each declaration ends in exactly one of:

  proved            lowered, no call to another con-leche declaration (H3.1 rule of
                    `lcnf_coverage.py`: `lowerRealLCNFDecl_sound_rt` + `recRefinement`)
  proved_nat        lowered, no call to another con-leche declaration, but calls an admitted
                    `Nat` operation/conversion (H3.2-N1 shim): `lowerRealLCNFDecl_sound_nat`
                    under the `Nat` reference table, not `lowerRealLCNFDecl_sound`
  proved_arr        lowered, no call to another con-leche declaration, but calls an admitted
                    `Array` operation (H3.2-A1 shim, erased arguments dropped), possibly with
                    `Nat` ones: `lowerRealLCNFDecl_sound_nat_arr` under the `Nat` + `Array` tables
  proved_closure    lowered, no call to another con-leche declaration, but applies a closure
                    (H3.2-C1a `lean_apply_n` shim, erased arguments boxed), possibly with `Nat` and
                    `Array` calls: `lowerRealLCNFDecl_sound_nat_arr_closure` under the three tables
  proved_str        lowered, no call to another con-leche declaration, but calls an admitted
                    `String` operation (H3.2-X 10a′), `mixHash` (10b) or the fused `ptrAddrUnsafe`
                    comparison (H3.2-P1, trusted `PtrEqFusion` pre-pass), possibly with the families
                    above: `lowerRealLCNFDecl_sound_rt_all` under every runtime shim table
                    (`lowerRealLCNFDecl_sound_rt_ptrEq` when the fused `ptrEq` is called)
  proved_lib        lowered, no call to another con-leche declaration, but calls library constants
                    copied with their whole `leanBody` closure under private `_lean_native_lib_*`
                    symbols (H3.2-X 10a), possibly with runtime shims: `lowerRealLCNFDecl_sound_lib_rt`
  lowered_unproved  lowered, but calls another con-leche declaration (vacuous conclusion)
  rejected          the bridge refused it; the reason is bucketed by `REASON_BUCKETS`
  mutual_cycle      in a mutual cycle of the con-leche call graph (not lowered)
  timeout           the lowering did not return within `--decl-timeout` seconds; the
                    watchdog kills the driver and restarts after that declaration

The LCNF declarations are then attributed to the source-level computational declarations of
`benchmarks/h3_con_leche_census.json` (the 1,875 census decls): a source declaration is
`fully_lowered` when every LCNF declaration attributed to it lowered.

Usage:
  python3 scripts/h3_con_leche_lowering.py --check                       # offline schema check
  python3 scripts/h3_con_leche_lowering.py --con-leche-dir DIR           # regenerate (DIR: lake build con-leche)
  python3 scripts/h3_con_leche_lowering.py --check --con-leche-dir DIR   # schema + exact recompute
  python3 scripts/h3_con_leche_lowering.py --self-test
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import unittest
from collections import Counter
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
OUTPUT_PATH = ROOT_DIR / "benchmarks" / "h3_con_leche_lowering.json"
CENSUS_PATH = ROOT_DIR / "benchmarks" / "h3_con_leche_census.json"
GENERATOR = ROOT_DIR / "scripts" / "h3_con_leche_lowering.lean"
RECEIPT_PATH = ROOT_DIR / "benchmarks" / "h3_con_leche_native_receipt.json"

SCHEMA_VERSION = 1
HORIZON_STEP = "H3.4"
METHOD = "real-bridge-v1"
PINNED_CON_LECHE_REV = "525bff7f8fc2eb65e0a5ea909cba43bdebb540a0"
PINNED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXE_ROOT_MODULE = "Main"
CENSUS_COMPUTATIONAL = 2164
PINNED_CENSUS_OWNER_NAMES_SHA256 = "d9857c20d8921929a9176728413f10e8f71573e39a30e1ddfdbbf9d17088cf13"
PINNED_LOWERING_ROWS_SHA256 = "578ef0e05d630f0a42efe8186a4e00876d8eac3109e1cedf555aa09869a6308a"
PINNED_NATIVE_DECLARATIONS_SHA256 = "dc1953698656d76b5d03be467ffcd4819232c330a568f97e03d20683121e8e0a"
DEFAULT_DECL_TIMEOUT = 20.0
# Generated certificate-pin tables (thousands of `_closed_N` ground constants), excluded from the
# headline view exactly as `scripts/lcnf_coverage.py` excludes them from CON_LECHE_MODULE_PREFIXES.
PIN_TABLE_MODULES = ("ConLeche.Kernel.NatOpPins",)
STATUSES = ("proved", "proved_nat", "proved_arr", "proved_closure", "proved_str", "proved_lib", "lowered_unproved",
            "rejected", "mutual_cycle", "timeout")
PROVED = ("proved", "proved_nat", "proved_arr", "proved_closure", "proved_str", "proved_lib")
LOWERED = PROVED + ("lowered_unproved",)
NON_LOWERED = ("rejected", "mutual_cycle", "timeout")
SHIM_FAMILIES = ("arr", "ba", "closure", "int", "lib", "nat", "str")
SHIM_FAMILIES_SET = frozenset(SHIM_FAMILIES)
NATIVE_RECEIPT_PA_RULE = (
    "Strict #608 proof accounting for linked con-leche-native -O3 binary: distinguishes compiled "
    "native_symbols from single-decl fully_proved_closure (zero calls_self, zero local_callees, "
    "zero uses_trusted_prepass, zero shim_families), single-decl fully_proved_closure_with_shims, "
    "native_proved_self_rec, native_proved_with_trusted_prepass, closure_ready_for_whole_module_funcsrel, "
    "and H3.6 whole_module_funcsrel tiers (whole_module_pure, whole_module_rt_no_closures, "
    "whole_module_rt_modulo_closure_table; strictly disjoint, never double-counted)."
)
WHOLE_MODULE_THEOREMS = {
    "pure": "LeanNative.Proofs.H3.WholeModuleClosure.wholeModuleHet_pure_sound",
    "rt_no_closures": "LeanNative.Proofs.H3.WholeModuleClosure.wholeModuleHet_rt_no_closures_sound",
    "rt_modulo_closure_table": "LeanNative.Proofs.H3.WholeModuleClosure.wholeModuleHet_rt_modulo_closure_table_sound",
}
WHOLE_MODULE_ELIGIBILITY_PREDICATE = (
    "Let Reach*(d) be the reflexive-transitive local_callees closure of lowered declaration d "
    "(including self-calls and pap _boxed aliases). Eligible iff every u in Reach*(d) is in "
    "lowered_declarations with u.uses_trusted_prepass == false (transitive pre-pass exclusion). "
    "whole_module_pure additionally requires u.shim_families == [] for all u in Reach*(d); "
    "whole_module_rt_no_closures requires 'closure' not in u.shim_families for all u in Reach*(d) "
    "(strict superset of whole_module_pure; disjoint increment = whole_module_rt_only_no_closures); "
    "whole_module_rt_modulo_closure_table is the disjoint complement where some u in Reach*(d) "
    "uses 'closure'. Never add whole_module_pure and whole_module_rt_total."
)

# First-line bridge errors -> blocker bucket (first match wins); ordered most specific first.
REASON_BUCKETS = (
    ("string", re.compile(r"string literal|type `String`|`String\.")),
    ("signed_int", re.compile(r"signed integer")),
    ("big_nat", re.compile(r"runtime Nat|type `Nat`|`Nat\.")),
    ("closure_pap", re.compile(r"partial application|higher-order|function/closure|closure")),
    ("erased_arg", re.compile(r"erased runtime argument")),
    ("non_scalar_object", re.compile(r"non-scalar (parameter|argument|return)|cases scrutinee|"
                                     r"payload-carrying constructor|Unsupported constructor|"
                                     r"scalar projection|Non-borrowed slice|"
                                     # H3.2-BA-SIG (Slice 27): an owned or escaping boxed `ByteArray`.
                                     r"Stage 1D `ByteArray`")),
    ("external_call", re.compile(r"external or non-scalar call|extern|implemented_by|foreign")),
    ("reset_reuse", re.compile(r"isShared|reset|reuse")),
)
BUCKETS = tuple(b for b, _ in REASON_BUCKETS) + ("other",)


# H3.2-M1: the bridge's signature-type rejection names its cause; that cause wins over a type that
# merely mentions `Nat` or `String` (a closure parameter `Nat -> Expr -> M Expr` is `closure_pap`).
CAUSE_BUCKETS = (
    ("closure_pap", re.compile(r"\(function/closure type\)$")),
    ("big_nat", re.compile(r"\(runtime Nat( or tagged object)?\)$")),
)


def bucket(reason: str) -> str:
    for name, pat in CAUSE_BUCKETS + REASON_BUCKETS:
        if pat.search(reason):
            return name
    return "other"


def normalize_reason(reason: str) -> str:
    return re.sub(r"`[^`]*`", "`_`", reason).strip()


# ----------------------------------------------------------------------------------------------
# Attribution of LCNF names to source-level declarations
# ----------------------------------------------------------------------------------------------

_PRIVATE = re.compile(r"^_private\.(?:[^.]+\.)*?0\.")


def source_owner(name: str) -> str:
    """The source declaration an LCNF declaration was generated from.

    `_private.<Mod>.0.X` -> `X`; `f._at_.g.spec_3` -> `g` (specialisations belong to the
    caller); then the name is cut at its first compiler component (`_closed_0`, `_redArg`,
    `_lam_2`, `_override`, `match_1`, `spec_0`, `_unsafe_rec`, ...).
    """
    n = _PRIVATE.sub("", name)
    parts = n.split(".")
    if "_at_" in parts:
        parts = parts[len(parts) - 1 - parts[::-1].index("_at_") + 1:]
        n = _PRIVATE.sub("", ".".join(parts))
        parts = n.split(".")
    out = []
    for p in parts:
        if p.startswith("_") or re.fullmatch(r"(match|spec|proof|eq)_\d+", p):
            break
        out.append(p)
    return ".".join(out) if out else n


def census_computational(con_leche_dir: Path) -> list[str]:
    """`<module>:<qual>` of the census' computational declarations (anonymous ones as `<module>:`)."""
    sys.path.insert(0, str(ROOT_DIR / "scripts"))
    import h3_con_leche_census as census  # noqa: E402

    out = []
    for mod, path in sorted(census.closure_files(con_leche_dir, EXE_ROOT_MODULE).items()):
        stripped, _, _ = census.strip_lean(path.read_text(encoding="utf-8"))
        for d in census.parse_decls(stripped):
            if d["kind"] not in census.FUNCTION_KINDS or re.search(r"\bnoncomputable\b", d["mods"]):
                continue
            if census.is_type_valued(d):
                continue
            out.append(f"{mod.replace('/', '.')}:{d['qual'] or ''}")
    return out


# ----------------------------------------------------------------------------------------------
# Driver with watchdog
# ----------------------------------------------------------------------------------------------

def run_driver(lib: Path, modules: list[str], decl_timeout: float, log=print) -> tuple[list[dict], int]:
    rows: dict[str, dict] = {}
    group_size = 0
    with tempfile.TemporaryDirectory(prefix="h34-") as tmp:
        skip_path = Path(tmp) / "skip.txt"
        while True:
            skip_path.write_text("".join(n + "\n" for n in rows), encoding="utf-8")
            out_path, err_path = Path(tmp) / "out.txt", Path(tmp) / "err.txt"
            with open(out_path, "w") as out, open(err_path, "w") as err:
                proc = subprocess.Popen(
                    ["lake", "env", "lean", "--run", str(GENERATOR), str(lib), str(skip_path), *modules],
                    cwd=ROOT_DIR / "lean", stdout=out, stderr=err,
                    env={**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}, start_new_session=True)
                current, since, done = None, time.monotonic(), False
                setup_deadline = time.monotonic() + 900
                while proc.poll() is None:
                    time.sleep(0.5)
                    lines = err_path.read_text(encoding="utf-8", errors="replace").splitlines()
                    last = next((l for l in reversed(lines) if l.startswith(("L\t", "DONE"))), None)
                    if last != current:
                        current, since = last, time.monotonic()
                    stuck = current is not None and current.startswith("L\t") and \
                        time.monotonic() - since > decl_timeout
                    if stuck or (current is None and time.monotonic() > setup_deadline):
                        os.killpg(proc.pid, 9)
                        proc.wait()
                        break
                rc = proc.returncode
            lines = err_path.read_text(encoding="utf-8", errors="replace").splitlines()
            for l in lines:
                if l.startswith("G\t"):
                    group_size = int(l[2:])
            for l in out_path.read_text(encoding="utf-8", errors="replace").splitlines():
                if not l.startswith("D\t"):
                    continue
                parts = l.split("\t")
                _, mod, name, status, reason = (parts + [""] * 5)[:5]
                calls_self = (parts[5] == "true") if len(parts) > 5 else False
                local_callees = sorted({c for c in parts[6].split(",") if c}) if len(parts) > 6 and parts[6] else []
                uses_prepass = (parts[7] == "true") if len(parts) > 7 else False
                shim_families = sorted({s for s in parts[8].split(",") if s}) if len(parts) > 8 and parts[8] else []
                rows[name] = {
                    "name": name, "module": mod, "status": status, "reason": reason,
                    "calls_self": calls_self, "local_callees": local_callees,
                    "uses_trusted_prepass": uses_prepass, "shim_families": shim_families,
                }
            if lines and lines[-1] == "DONE" and rc == 0:
                done = True
            if done:
                break
            last_l = next((l for l in reversed(lines) if l.startswith("L\t")), None)
            hung_mod, hung = last_l.split("\t")[1:3] if last_l else ("", None)
            if hung is None or hung in rows:
                raise SystemExit(f"driver exited {rc} without progress:\n" + "\n".join(lines[-20:]))
            log(f"[h3.4] timeout after {decl_timeout:.0f}s lowering {hung}; restarting")
            rows[hung] = {"name": hung, "module": hung_mod, "status": "timeout",
                          "reason": f"lowering did not return within {decl_timeout:.0f} s",
                          "calls_self": False, "local_callees": [],
                          "uses_trusted_prepass": False, "shim_families": []}
    return sorted(rows.values(), key=lambda r: r["name"]), group_size


def generate(con_leche_dir: Path, decl_timeout: float = DEFAULT_DECL_TIMEOUT) -> dict:
    lib = con_leche_dir / ".lake" / "build" / "lib" / "lean"
    if not (lib / "Main.olean").is_file():
        raise SystemExit(f"{lib}/Main.olean missing: run `lake build con-leche` in {con_leche_dir}")
    head = subprocess.run(["git", "-C", str(con_leche_dir), "rev-parse", "HEAD"],
                          capture_output=True, text=True, check=True).stdout.strip()
    if head != PINNED_CON_LECHE_REV:
        raise SystemExit(f"con-leche checkout at {head}, expected {PINNED_CON_LECHE_REV}")
    sys.path.insert(0, str(ROOT_DIR / "scripts"))
    import h3_con_leche_census as census  # noqa: E402
    modules = sorted(m.replace("/", ".") for m in census.closure_files(con_leche_dir, EXE_ROOT_MODULE))
    rows, group_size = run_driver(lib, modules, decl_timeout, log=lambda s: print(s, file=sys.stderr))
    rows_out = os.environ.get("H34_ROWS_OUT")
    if rows_out:
        Path(rows_out).write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows), encoding="utf-8")
    if group_size != len(rows):
        raise SystemExit(f"driver group has {group_size} declarations, recorded {len(rows)}")
    return assemble(rows, modules, census_computational(con_leche_dir), decl_timeout)


def compute_rows_sha256(rows: list[dict]) -> str:
    """Cryptographic digest of all declaration rows including full classification & #608 provenance flags."""
    lines: list[str] = []
    for r in rows:
        if r["status"] in LOWERED:
            lines.append(
                f"{r['name']}\t{r['module']}\t{r['status']}\t{int(bool(r['calls_self']))}\t"
                f"{','.join(r['local_callees'])}\t{int(bool(r['uses_trusted_prepass']))}\t"
                f"{','.join(r['shim_families'])}"
            )
        else:
            lines.append(f"{r['name']}\t{r['module']}\t{r['status']}")
    lines.sort()
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


def owner_names_sha256(owners: list[str]) -> str:
    return hashlib.sha256("\n".join(owners).encode("utf-8")).hexdigest()


def summarize(rows: list[dict]) -> dict:
    counts = Counter({s: 0 for s in STATUSES})
    buckets = Counter({b: 0 for b in BUCKETS})
    reasons = Counter()
    for r in rows:
        counts[r["status"]] += 1
        if r["status"] == "rejected":
            buckets[bucket(r["reason"])] += 1
            reasons[normalize_reason(r["reason"])] += 1
    return {
        "total_declarations": len(rows),
        "counts": {s: counts[s] for s in STATUSES},
        "lowered": sum(counts[s] for s in LOWERED),
        "rejected_buckets": {b: buckets[b] for b in BUCKETS},
        "top_reasons": [{"reason": k, "declarations": v}
                        for k, v in sorted(reasons.items(), key=lambda kv: (-kv[1], kv[0]))[:15]],
        "names_sha256": hashlib.sha256("\n".join(r["name"] for r in rows).encode()).hexdigest(),
        "rows_sha256": compute_rows_sha256(rows),
    }


def _is_strict_fully_proved(r: dict) -> bool:
    return (
        r["status"] == "proved"
        and not r["calls_self"]
        and not r["local_callees"]
        and not r["uses_trusted_prepass"]
        and not r["shim_families"]
    )


def _is_shims_fully_proved(r: dict) -> bool:
    return (
        r["status"] in PROVED
        and not r["calls_self"]
        and not r["local_callees"]
        and not r["uses_trusted_prepass"]
    )


def compute_closure_readiness(lowered_rows: list[dict]) -> tuple[set[str], set[str]]:
    """Compute which `lowered_unproved` declarations are ready for whole-module `FuncsRel`.

    - `ready_pure`: `lowered_unproved`, has `local_callees`, and every transitively reachable
      callee (including self) is lowered, acyclic, non-self-recursive, has `uses_trusted_prepass=False`,
      and `shim_families=[]`.
    - `ready_shims`: `lowered_unproved`, has `local_callees`, and every transitively reachable
      callee is lowered with `uses_trusted_prepass=False` (shims/recursion allowed once whole-module
      `FuncsRel` + SCC refinement lands).
    """
    by_name = {r["name"]: r for r in lowered_rows}
    pure_cache: dict[str, bool] = {}
    shims_cache: dict[str, bool] = {}

    def check_pure(start: str) -> bool:
        if start in pure_cache:
            return pure_cache[start]
        # Iterative DFS detecting cycles or any impure/missing node in Reachable*(start).
        visited: set[str] = set()
        on_stack: set[str] = set()
        stack: list[tuple[str, int]] = [(start, 0)]
        on_stack.add(start)
        while stack:
            cur, idx = stack[-1]
            node = by_name.get(cur)
            if node is None or node["uses_trusted_prepass"] or node["calls_self"] or node["shim_families"]:
                pure_cache[start] = False
                return False
            callees = node["local_callees"]
            if idx < len(callees):
                stack[-1] = (cur, idx + 1)
                nxt = callees[idx]
                if nxt in on_stack:
                    pure_cache[start] = False
                    return False
                if nxt in pure_cache:
                    if not pure_cache[nxt]:
                        pure_cache[start] = False
                        return False
                    continue
                if nxt not in visited:
                    on_stack.add(nxt)
                    stack.append((nxt, 0))
            else:
                stack.pop()
                on_stack.remove(cur)
                visited.add(cur)
        pure_cache[start] = True
        return True

    def check_shims(start: str) -> bool:
        if start in shims_cache:
            return shims_cache[start]
        visited: set[str] = set()
        frontier = [start]
        while frontier:
            cur = frontier.pop()
            if cur in visited:
                continue
            visited.add(cur)
            node = by_name.get(cur)
            if node is None or node["uses_trusted_prepass"]:
                shims_cache[start] = False
                return False
            for nxt in node["local_callees"]:
                if nxt in shims_cache:
                    if not shims_cache[nxt]:
                        shims_cache[start] = False
                        return False
                elif nxt not in visited:
                    frontier.append(nxt)
        shims_cache[start] = True
        return True

    ready_pure: set[str] = set()
    ready_shims: set[str] = set()
    for r in lowered_rows:
        if r["status"] == "lowered_unproved" and r["local_callees"]:
            if check_shims(r["name"]):
                ready_shims.add(r["name"])
                if check_pure(r["name"]):
                    ready_pure.add(r["name"])
    return ready_pure, ready_shims


def compute_whole_module_closure_sets(lowered_rows: list[dict]) -> tuple[set[str], set[str], set[str]]:
    """Compute H3.6 whole-module `FuncsRel` proved-closure tiers over `lowered_rows`.

    Returns `(wm_pure, wm_rt_no_closures, wm_rt_modulo_closure_table)` where:
    - Transitive pre-pass & completeness exclusion: every `u` in `Reach*(d)` must be present in
      `lowered_rows` and satisfy `u["uses_trusted_prepass"] == False`.
    - `wm_pure` (`wholeModuleHet_pure_sound`): additionally `u["shim_families"] == []` for all
      `u` in `Reach*(d)` (covers acyclic, self-recursive, and mutually recursive pure closures).
    - `wm_rt_no_closures` (`wholeModuleHet_rt_no_closures_sound`): `"closure" not in u["shim_families"]`
      for all `u` in `Reach*(d)` (`wm_pure <= wm_rt_no_closures`).
    - `wm_rt_modulo_closure_table` (`wholeModuleHet_rt_modulo_closure_table_sound`): disjoint
      complement where at least one `u` in `Reach*(d)` uses `"closure"`.
    """
    by_name = {r["name"]: r for r in lowered_rows}
    wm_pure: set[str] = set()
    wm_rt_no_closures: set[str] = set()
    wm_rt_modulo_closure_table: set[str] = set()

    for r in lowered_rows:
        start = r["name"]
        visited: set[str] = set()
        stack = [start]
        ok = True
        has_any_shim = False
        has_closure = False
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            node = by_name.get(cur)
            if node is None or node["uses_trusted_prepass"]:
                ok = False
                break
            fams = node["shim_families"]
            if fams:
                has_any_shim = True
                if "closure" in fams:
                    has_closure = True
            for nxt in node["local_callees"]:
                if nxt not in visited:
                    stack.append(nxt)
        if not ok:
            continue
        if has_closure:
            wm_rt_modulo_closure_table.add(start)
        else:
            wm_rt_no_closures.add(start)
            if not has_any_shim:
                wm_pure.add(start)
    return wm_pure, wm_rt_no_closures, wm_rt_modulo_closure_table


def summarize_proof_accounting_scope(
    scope_lowered: list[dict],
    total_declarations: int,
    ready_pure: set[str],
    ready_shims: set[str],
    wm_pure: set[str] | None = None,
    wm_rt_no_closures: set[str] | None = None,
    wm_rt_modulo_closure_table: set[str] | None = None,
) -> dict:
    if wm_pure is None or wm_rt_no_closures is None or wm_rt_modulo_closure_table is None:
        wm_pure, wm_rt_no_closures, wm_rt_modulo_closure_table = compute_whole_module_closure_sets(scope_lowered)
    compiled = len(scope_lowered)
    strict_fp = sum(1 for r in scope_lowered if _is_strict_fully_proved(r))
    shims_fp = sum(1 for r in scope_lowered if _is_shims_fully_proved(r))
    proved_prepass = sum(1 for r in scope_lowered if r["status"] in PROVED and r["uses_trusted_prepass"])
    proved_self_rec = sum(
        1 for r in scope_lowered
        if r["status"] in PROVED and not r["uses_trusted_prepass"] and r["calls_self"]
    )
    lowered_unproved = sum(1 for r in scope_lowered if r["status"] == "lowered_unproved")
    cr_pure = sum(1 for r in scope_lowered if r["name"] in ready_pure)
    cr_shims = sum(1 for r in scope_lowered if r["name"] in ready_shims)
    wm_p = sum(1 for r in scope_lowered if r["name"] in wm_pure)
    wm_rn = sum(1 for r in scope_lowered if r["name"] in wm_rt_no_closures)
    wm_mc = sum(1 for r in scope_lowered if r["name"] in wm_rt_modulo_closure_table)
    wm_tot = wm_rn + wm_mc
    pure_proved_self_rec = sum(
        1 for r in scope_lowered
        if r["status"] == "proved" and r["calls_self"] and not r["uses_trusted_prepass"] and not r["shim_families"]
    )
    pure_lu_reaching_self = sum(
        1 for r in scope_lowered
        if r["status"] == "lowered_unproved" and r["name"] in wm_pure and r["name"] not in ready_pure
    )
    return {
        "total_declarations": total_declarations,
        "compiled": compiled,
        "fully_proved_closure": strict_fp,
        "fully_proved_closure_with_shims": shims_fp,
        "proved_self_rec": proved_self_rec,
        "proved_with_trusted_prepass": proved_prepass,
        "lowered_unproved": lowered_unproved,
        "closure_ready_for_whole_module_funcsrel": cr_pure,
        "closure_ready_for_whole_module_funcsrel_with_shims": cr_shims,
        "compiled_share": round(compiled / total_declarations, 6) if total_declarations else 0.0,
        "fully_proved_closure_share": round(strict_fp / total_declarations, 6) if total_declarations else 0.0,
        "fully_proved_closure_with_shims_share": round(shims_fp / total_declarations, 6) if total_declarations else 0.0,
        "whole_module_funcsrel": {
            "theorems": dict(WHOLE_MODULE_THEOREMS),
            "eligibility_predicate": WHOLE_MODULE_ELIGIBILITY_PREDICATE,
            "whole_module_pure": wm_p,
            "whole_module_rt_only_no_closures": wm_rn - wm_p,
            "whole_module_rt_no_closures": wm_rn,
            "whole_module_rt_modulo_closure_table": wm_mc,
            "whole_module_rt_total": wm_tot,
            "pure_reconciliation": {
                "single_decl_pure_leaf": strict_fp,
                "pure_proved_self_rec": pure_proved_self_rec,
                "pure_lowered_unproved_acyclic": cr_pure,
                "pure_lowered_unproved_reaching_self_rec": pure_lu_reaching_self,
            },
            "whole_module_pure_share": round(wm_p / total_declarations, 6) if total_declarations else 0.0,
            "whole_module_rt_no_closures_share": round(wm_rn / total_declarations, 6) if total_declarations else 0.0,
            "whole_module_rt_modulo_closure_table_share": round(wm_mc / total_declarations, 6) if total_declarations else 0.0,
            "whole_module_rt_total_share": round(wm_tot / total_declarations, 6) if total_declarations else 0.0,
        },
    }


def _is_init_or_closed_c_sym(sym: str) -> bool:
    return (
        sym.startswith("initialize_")
        or sym.startswith("runtime_initialize_")
        or sym.startswith("meta_initialize_")
        or sym.startswith("_init_l_")
        or sym.startswith("_init_lp_")
        or "_closed_" in sym
        or "___init_" in sym
    )


def native_declarations_sha256(native_decls: list[dict]) -> str:
    payload = "\n".join(
        f"{r['name']}\t{r['module']}\t{r['c_sym']}\t{r['classification']}"
        for r in native_decls
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def compute_native_receipt_proof_accounting(
    native_decls: list[dict],
    lowered_by_name: dict[str, dict],
    ready_pure: set[str],
    ready_shims: set[str],
    wm_pure: set[str] | None = None,
    wm_rt_no_closures: set[str] | None = None,
    wm_rt_modulo_closure_table: set[str] | None = None,
) -> dict:
    """Recompute the entire receipt `proof_accounting` block from the ground-truth native decl witness."""
    if wm_pure is None or wm_rt_no_closures is None or wm_rt_modulo_closure_table is None:
        wm_pure, wm_rt_no_closures, wm_rt_modulo_closure_table = compute_whole_module_closure_sets(
            list(lowered_by_name.values())
        )
    native_proved_names = [r["name"] for r in native_decls if r["classification"] == "native_proved"]
    native_lowered_names = [r["name"] for r in native_decls if r["classification"] == "native_lowered"]
    fp_strict = 0
    fp_shims = 0
    self_rec = 0
    prepass = 0
    for n in native_proved_names:
        lr = lowered_by_name[n]
        if lr["uses_trusted_prepass"]:
            prepass += 1
        elif lr["calls_self"]:
            self_rec += 1
        else:
            fp_shims += 1
            if _is_strict_fully_proved(lr):
                fp_strict += 1
    cr_pure = sum(1 for n in native_lowered_names if n in ready_pure)
    cr_shims = sum(1 for n in native_lowered_names if n in ready_shims)
    all_nat_names = native_proved_names + native_lowered_names
    wm_p = sum(1 for n in all_nat_names if n in wm_pure)
    wm_rn = sum(1 for n in all_nat_names if n in wm_rt_no_closures)
    wm_mc = sum(1 for n in all_nat_names if n in wm_rt_modulo_closure_table)
    wm_tot = wm_rn + wm_mc
    total_native = len(native_proved_names) + len(native_lowered_names)
    return {
        "rule": NATIVE_RECEIPT_PA_RULE,
        "compiled_native_symbols": total_native,
        "native_proved_single_decl": len(native_proved_names),
        "native_lowered_unproved": len(native_lowered_names),
        "fully_proved_closure": fp_strict,
        "fully_proved_closure_with_shims": fp_shims,
        "native_proved_self_rec": self_rec,
        "native_proved_with_trusted_prepass": prepass,
        "closure_ready_for_whole_module_funcsrel": cr_pure,
        "closure_ready_for_whole_module_funcsrel_with_shims": cr_shims,
        "fully_proved_closure_share_of_native": round(fp_strict / total_native, 6) if total_native else 0.0,
        "fully_proved_closure_with_shims_share_of_native": round(fp_shims / total_native, 6) if total_native else 0.0,
        "whole_module_funcsrel": {
            "theorems": dict(WHOLE_MODULE_THEOREMS),
            "eligibility_predicate": WHOLE_MODULE_ELIGIBILITY_PREDICATE,
            "whole_module_pure": wm_p,
            "whole_module_rt_only_no_closures": wm_rn - wm_p,
            "whole_module_rt_no_closures": wm_rn,
            "whole_module_rt_modulo_closure_table": wm_mc,
            "whole_module_rt_total": wm_tot,
            "whole_module_pure_share_of_native": round(wm_p / total_native, 6) if total_native else 0.0,
            "whole_module_rt_no_closures_share_of_native": round(wm_rn / total_native, 6) if total_native else 0.0,
            "whole_module_rt_modulo_closure_table_share_of_native": round(wm_mc / total_native, 6) if total_native else 0.0,
            "whole_module_rt_total_share_of_native": round(wm_tot / total_native, 6) if total_native else 0.0,
        },
    }


def compute_source_attribution(
    all_rows: list[dict],
    named_owners: list[str],
    ready_pure: set[str],
    ready_shims: set[str],
    census_computational_count: int = CENSUS_COMPUTATIONAL,
    wm_pure: set[str] | None = None,
    wm_rt_no_closures: set[str] | None = None,
    wm_rt_modulo_closure_table: set[str] | None = None,
) -> tuple[dict, dict]:
    """Deterministically recompute `(source, proof_accounting.source)` from ground-truth LCNF rows + census owners."""
    if wm_pure is None or wm_rt_no_closures is None or wm_rt_modulo_closure_table is None:
        lowered_only = [r for r in all_rows if r["status"] in LOWERED]
        wm_pure, wm_rt_no_closures, wm_rt_modulo_closure_table = compute_whole_module_closure_sets(lowered_only)
    wm_rt_all = wm_rt_no_closures | wm_rt_modulo_closure_table
    named = set(named_owners)
    by_owner: dict[str, list[dict]] = {}
    unattributed = 0
    for r in all_rows:
        o = source_owner(r["name"])
        while o and o not in named and "." in o:
            o = o.rsplit(".", 1)[0]
        if o in named:
            by_owner.setdefault(o, []).append(r)
        else:
            unattributed += 1
    fully = sum(1 for rs in by_owner.values() if all(r["status"] in LOWERED for r in rs))
    fully_proved = sum(1 for rs in by_owner.values() if all(r["status"] == "proved" for r in rs))
    fully_proved_nat = sum(1 for rs in by_owner.values() if all(r["status"] in ("proved", "proved_nat") for r in rs))
    fully_proved_rt = sum(1 for rs in by_owner.values()
                          if all(r["status"] in ("proved", "proved_nat", "proved_arr") for r in rs))
    fully_proved_cl = sum(1 for rs in by_owner.values()
                          if all(r["status"] in ("proved", "proved_nat", "proved_arr", "proved_closure") for r in rs))
    fully_proved_str = sum(1 for rs in by_owner.values()
                           if all(r["status"] in PROVED[:5] for r in rs))
    fully_proved_all = sum(1 for rs in by_owner.values() if all(r["status"] in PROVED for r in rs))
    partly = sum(1 for rs in by_owner.values() if any(r["status"] in LOWERED for r in rs)) - fully

    def _row_strict_fp(r: dict) -> bool:
        return r["status"] in LOWERED and _is_strict_fully_proved(r)

    def _row_shims_fp(r: dict) -> bool:
        return r["status"] in LOWERED and _is_shims_fully_proved(r)

    src_fp_closure = sum(1 for rs in by_owner.values() if all(_row_strict_fp(r) for r in rs))
    src_fp_shims = sum(1 for rs in by_owner.values() if all(_row_shims_fp(r) for r in rs))
    src_ready_pure = sum(
        1 for rs in by_owner.values()
        if not all(_row_strict_fp(r) for r in rs)
        and all(_row_strict_fp(r) or r["name"] in ready_pure for r in rs)
    )
    src_ready_shims = sum(
        1 for rs in by_owner.values()
        if not all(_row_shims_fp(r) for r in rs)
        and all(_row_shims_fp(r) or r["name"] in ready_shims for r in rs)
    )
    src_wm_pure = sum(
        1 for rs in by_owner.values()
        if all(r["status"] in LOWERED and r["name"] in wm_pure for r in rs)
    )
    src_wm_rt_no_closures = sum(
        1 for rs in by_owner.values()
        if all(r["status"] in LOWERED and r["name"] in wm_rt_no_closures for r in rs)
    )
    src_wm_rt_all = sum(
        1 for rs in by_owner.values()
        if all(r["status"] in LOWERED and r["name"] in wm_rt_all for r in rs)
    )
    src_wm_rt_modulo_closure = src_wm_rt_all - src_wm_rt_no_closures
    src_proved_self_only = sum(
        1 for rs in by_owner.values()
        if all(r["status"] in PROVED for r in rs)
        and not all(_row_shims_fp(r) for r in rs)
        and not any(r["uses_trusted_prepass"] for r in rs)
    )
    src_mixed_self_and_ready = src_wm_rt_all - (src_fp_shims + src_ready_shims + src_proved_self_only)
    src_dict = {
        "census_computational": census_computational_count,
        "named_computational": len(named),
        "attributed": len(by_owner),
        "fully_lowered": fully,
        "fully_proved": fully_proved,
        "fully_proved_with_nat": fully_proved_nat,
        "fully_proved_with_nat_arr": fully_proved_rt,
        "fully_proved_with_nat_arr_closure": fully_proved_cl,
        "fully_proved_with_runtime_shims": fully_proved_str,
        "fully_proved_with_lib": fully_proved_all,
        "partly_lowered": partly,
        "unattributed_lcnf_declarations": unattributed,
    }
    pa_src_dict = {
        "census_computational": census_computational_count,
        "compiled": fully,
        "fully_proved_closure": src_fp_closure,
        "fully_proved_closure_with_shims": src_fp_shims,
        "proved_with_self_rec_or_prepass": fully_proved_all - src_fp_shims,
        "closure_ready_for_whole_module_funcsrel": src_ready_pure,
        "closure_ready_for_whole_module_funcsrel_with_shims": src_ready_shims,
        "compiled_share": round(fully / census_computational_count, 6) if census_computational_count else 0.0,
        "fully_proved_closure_share": round(src_fp_closure / census_computational_count, 6) if census_computational_count else 0.0,
        "fully_proved_closure_with_shims_share": round(src_fp_shims / census_computational_count, 6) if census_computational_count else 0.0,
        "whole_module_funcsrel": {
            "theorems": dict(WHOLE_MODULE_THEOREMS),
            "eligibility_predicate": WHOLE_MODULE_ELIGIBILITY_PREDICATE,
            "whole_module_pure": src_wm_pure,
            "whole_module_rt_only_no_closures": src_wm_rt_no_closures - src_wm_pure,
            "whole_module_rt_no_closures": src_wm_rt_no_closures,
            "whole_module_rt_modulo_closure_table": src_wm_rt_modulo_closure,
            "whole_module_rt_total": src_wm_rt_all,
            "rt_total_reconciliation": {
                "single_decl_shims_leaf": src_fp_shims,
                "v3_ready_shims_without_self_rec": src_ready_shims,
                "proved_self_rec_only": src_proved_self_only,
                "mixed_self_rec_and_ready_owners": src_mixed_self_and_ready,
            },
            "whole_module_pure_share": round(src_wm_pure / census_computational_count, 6) if census_computational_count else 0.0,
            "whole_module_rt_no_closures_share": round(src_wm_rt_no_closures / census_computational_count, 6) if census_computational_count else 0.0,
            "whole_module_rt_modulo_closure_table_share": round(src_wm_rt_modulo_closure / census_computational_count, 6) if census_computational_count else 0.0,
            "whole_module_rt_total_share": round(src_wm_rt_all / census_computational_count, 6) if census_computational_count else 0.0,
        },
    }
    return src_dict, pa_src_dict


def assemble(rows: list[dict], modules: list[str], source: list[str], decl_timeout: float) -> dict:
    named_owners = sorted({s.split(":", 1)[1] for s in source if s.split(":", 1)[1]})
    lowered_rows = [
        {
            "name": r["name"],
            "module": r["module"],
            "status": r["status"],
            "calls_self": r["calls_self"],
            "local_callees": r["local_callees"],
            "uses_trusted_prepass": r["uses_trusted_prepass"],
            "shim_families": r["shim_families"],
        }
        for r in rows if r["status"] in LOWERED
    ]
    non_lowered_rows = [
        {"name": r["name"], "module": r["module"], "status": r["status"]}
        for r in rows if r["status"] in NON_LOWERED
    ]
    ready_pure, ready_shims = compute_closure_readiness(lowered_rows)
    wm_pure, wm_rt_no_closures, wm_rt_modulo_closure = compute_whole_module_closure_sets(lowered_rows)
    lcnf_sum = summarize(rows)
    ex_rows = [r for r in rows if r["module"] not in PIN_TABLE_MODULES]
    ex_sum = summarize(ex_rows)
    ex_lowered = [r for r in lowered_rows if r["module"] not in PIN_TABLE_MODULES]
    src_dict, pa_src_dict = compute_source_attribution(
        lowered_rows + non_lowered_rows, named_owners, ready_pure, ready_shims, len(source),
        wm_pure, wm_rt_no_closures, wm_rt_modulo_closure,
    )

    per_module = {}
    for m in modules:
        c = Counter(r["status"] for r in rows if r["module"] == m)
        per_module[m] = {s: c[s] for s in STATUSES}
    return {
        "schema_version": SCHEMA_VERSION,
        "horizon_step": HORIZON_STEP,
        "method": METHOD,
        "bridge": "LeanNative.IR.ingestLCNFImpureDecl (lean/LeanNative/IR/Bridge.lean), "
                  "arch x86_64, allowRcAdt true, local callees = in-closure con-leche callees",
        "proved_rule": "lowered and calls no other con-leche declaration "
                       "(lowerRealLCNFDecl_sound_rt + recRefinement, as scripts/lcnf_coverage.py); "
                       "proved_nat: the same, but calling admitted Nat operations/conversions "
                       "(lowerRealLCNFDecl_sound_nat under natRuntimeCalleeSem?/natBridgeFuncTable); "
                       "proved_arr: the same, but calling admitted Array operations, possibly with Nat ones "
                       "(lowerRealLCNFDecl_sound_nat_arr under natArrCalleeSem?/natArrBridgeFuncTable); "
                       "proved_closure: the same, but applying closures, possibly with Nat and Array calls "
                       "(lowerRealLCNFDecl_sound_nat_arr_closure under "
                       "natArrClosureCalleeSem?/natArrClosureBridgeFuncTable); "
                       "proved_str: the same, but calling admitted String operations, mixHash or the "
                       "fused ptrAddrUnsafe comparison (lowerRealLCNFDecl_sound_rt_all under "
                       "rtCalleeSem?/rtBridgeFuncTable, lowerRealLCNFDecl_sound_rt_ptrEq under "
                       "rtPtrCalleeSem?/rtPtrBridgeFuncTable; the PtrEqFusion pre-pass is trusted); "
                       "proved_lib: the same, but calling library constants copied with their whole "
                       "leanBody closure under private symbols "
                       "(lowerRealLCNFDecl_sound_lib_rt under libRecEnv/libRecTable, "
                       "lowerRealLCNFDecl_sound_lib_rt_ptrEq with the fused ptrEq)",
        "con_leche": {"rev": PINNED_CON_LECHE_REV, "toolchain": PINNED_TOOLCHAIN, "scope": "exe_closure",
                      "exe_root_module": EXE_ROOT_MODULE, "modules": len(modules)},
        "decl_timeout_seconds": decl_timeout,
        "pin_table_modules": list(PIN_TABLE_MODULES),
        "proof_accounting": {
            "rule": "Strict #608 proof accounting: compiled (= lowered) is reported alongside "
                    "fully_proved_closure (status=proved, calls_self=false, local_callees=[], "
                    "uses_trusted_prepass=false, shim_families=[]), fully_proved_closure_with_shims "
                    "(status in PROVED, calls_self=false, local_callees=[], uses_trusted_prepass=false), "
                    "and closure_ready_for_whole_module_funcsrel (lowered_unproved decls whose entire "
                    "transitive local call closure is lowered without trusted pre-passes).",
            "lcnf": summarize_proof_accounting_scope(
                lowered_rows, lcnf_sum["total_declarations"], ready_pure, ready_shims,
                wm_pure, wm_rt_no_closures, wm_rt_modulo_closure,
            ),
            "lcnf_excluding_pin_tables": summarize_proof_accounting_scope(
                ex_lowered, ex_sum["total_declarations"], ready_pure, ready_shims,
                wm_pure, wm_rt_no_closures, wm_rt_modulo_closure,
            ),
            "source": pa_src_dict,
        },
        "lcnf": lcnf_sum,
        "lcnf_excluding_pin_tables": ex_sum,
        "source": src_dict,
        "named_computational_owners": named_owners,
        "per_module": per_module,
        "lowered_declarations": lowered_rows,
        "non_lowered_declarations": non_lowered_rows,
        "non_rejected_blockers": [{"name": r["name"], "module": r["module"], "status": r["status"]}
                                  for r in rows if r["status"] in ("mutual_cycle", "timeout")],
    }


# ----------------------------------------------------------------------------------------------
# Schema check
# ----------------------------------------------------------------------------------------------

def _nat(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def check_doc(doc: Any, check_pins: bool = True) -> list[str]:
    if not isinstance(doc, dict):
        return ["top level must be an object"]
    errors: list[str] = []
    for k, v in {"schema_version": SCHEMA_VERSION, "horizon_step": HORIZON_STEP, "method": METHOD}.items():
        if doc.get(k) != v:
            errors.append(f"`{k}` is {doc.get(k)!r}, expected {v!r}")
    cl = doc.get("con_leche")
    if not isinstance(cl, dict) or cl.get("rev") != PINNED_CON_LECHE_REV or \
            cl.get("toolchain") != PINNED_TOOLCHAIN or cl.get("scope") != "exe_closure":
        errors.append("`con_leche` must pin rev, toolchain and scope=exe_closure")
    lc = doc.get("lcnf")
    if not isinstance(lc, dict):
        return errors + ["`lcnf` missing"]
    counts = lc.get("counts")
    if not isinstance(counts, dict) or set(counts) != set(STATUSES) or not all(_nat(v) for v in counts.values()):
        return errors + [f"`lcnf.counts` must have exactly {STATUSES} as naturals"]
    total = lc.get("total_declarations")
    if not _nat(total) or total <= 0 or sum(counts.values()) != total:
        errors.append(f"`lcnf.counts` sum {sum(counts.values())} != total_declarations {total!r}")
    if lc.get("lowered") != sum(counts[s] for s in LOWERED):
        errors.append("`lcnf.lowered` != sum of the proved_* statuses + lowered_unproved")
    rb = lc.get("rejected_buckets")
    if not isinstance(rb, dict) or set(rb) != set(BUCKETS) or sum(rb.values()) != counts["rejected"]:
        errors.append("`lcnf.rejected_buckets` must cover BUCKETS and sum to the rejected count")
    ex = doc.get("lcnf_excluding_pin_tables")
    if not isinstance(ex, dict) or not isinstance(ex.get("counts"), dict) or \
            set(ex["counts"]) != set(STATUSES) or sum(ex["counts"].values()) != ex.get("total_declarations"):
        errors.append("`lcnf_excluding_pin_tables` must be a consistent summary")
    elif isinstance(doc.get("per_module"), dict):
        for st in STATUSES:
            want = sum(r.get(st, 0) for m, r in doc["per_module"].items() if m not in PIN_TABLE_MODULES)
            if ex["counts"][st] != want:
                errors.append(f"`lcnf_excluding_pin_tables.counts.{st}` != per_module sum without pin tables")
    if doc.get("pin_table_modules") != list(PIN_TABLE_MODULES):
        errors.append(f"`pin_table_modules` must be {list(PIN_TABLE_MODULES)}")
    low = doc.get("lowered_declarations")
    low_valid = False
    if not isinstance(low, list) or len(low) != lc.get("lowered"):
        errors.append("`lowered_declarations` length != lcnf.lowered")
    else:
        names = [r.get("name") for r in low if isinstance(r, dict)]
        if names != sorted(names) or len(set(names)) != len(names):
            errors.append("`lowered_declarations` must be sorted and unique")
        c = Counter(r.get("status") for r in low if isinstance(r, dict))
        if any(c[s] != counts[s] for s in LOWERED):
            errors.append("`lowered_declarations` statuses disagree with `lcnf.counts`")
        low_row_err = False
        for r in low:
            if not isinstance(r, dict):
                low_row_err = True
                break
            cs = r.get("calls_self")
            utp = r.get("uses_trusted_prepass")
            lcal = r.get("local_callees")
            sfam = r.get("shim_families")
            st = r.get("status")
            if not isinstance(cs, bool) or not isinstance(utp, bool):
                errors.append(f"lowered row `{r.get('name')}` missing boolean calls_self/uses_trusted_prepass")
                low_row_err = True
                break
            if (not isinstance(lcal, list) or not all(isinstance(x, str) and x for x in lcal)
                    or lcal != sorted(set(lcal))):
                errors.append(f"lowered row `{r.get('name')}` has malformed local_callees")
                low_row_err = True
                break
            if (not isinstance(sfam, list) or not all(isinstance(x, str) and x in SHIM_FAMILIES_SET for x in sfam)
                    or sfam != sorted(set(sfam))):
                errors.append(f"lowered row `{r.get('name')}` has malformed shim_families")
                low_row_err = True
                break
            if st in PROVED and lcal:
                errors.append(f"proved row `{r.get('name')}` cannot have non-empty local_callees")
                low_row_err = True
                break
            if st == "proved" and (sfam or utp):
                errors.append(f"pure proved row `{r.get('name')}` cannot have shim_families or uses_trusted_prepass")
                low_row_err = True
                break
        low_valid = not low_row_err
    nb = doc.get("non_rejected_blockers")
    if not isinstance(nb, list) or len(nb) != counts["mutual_cycle"] + counts["timeout"]:
        errors.append("`non_rejected_blockers` length != mutual_cycle + timeout")
    non_low = doc.get("non_lowered_declarations")
    non_low_valid = False
    expected_non_low = sum(counts[s] for s in NON_LOWERED)
    if not isinstance(non_low, list) or len(non_low) != expected_non_low:
        errors.append("`non_lowered_declarations` missing or length != rejected + mutual_cycle + timeout")
    else:
        nl_names = [r.get("name") for r in non_low if isinstance(r, dict)]
        if (len(nl_names) != len(non_low)
                or any(not isinstance(n, str) or not n for n in nl_names)
                or nl_names != sorted(set(nl_names))):
            errors.append("`non_lowered_declarations` must be sorted and unique")
        elif any(r.get("status") not in NON_LOWERED or not isinstance(r.get("module"), str) or not r.get("module")
                 for r in non_low):
            errors.append("`non_lowered_declarations` contains invalid status or module")
        else:
            nl_c = Counter(r["status"] for r in non_low)
            if any(nl_c[s] != counts[s] for s in NON_LOWERED):
                errors.append("`non_lowered_declarations` statuses disagree with `lcnf.counts`")
            else:
                non_low_valid = True
    if low_valid and non_low_valid and _nat(total):
        all_rows = low + non_low
        all_names = sorted(r["name"] for r in all_rows)
        if len(all_names) != len(set(all_names)) or len(all_names) != total:
            errors.append("`lowered_declarations` + `non_lowered_declarations` must partition all LCNF names")
        else:
            got_sha = hashlib.sha256("\n".join(all_names).encode("utf-8")).hexdigest()
            if got_sha != lc.get("names_sha256"):
                errors.append("`lowered_declarations` + `non_lowered_declarations` SHA-256 disagrees with `lcnf.names_sha256`")
            got_rows_sha = compute_rows_sha256(all_rows)
            if got_rows_sha != lc.get("rows_sha256"):
                errors.append("full row hash disagrees with `lcnf.rows_sha256`")
            elif check_pins and got_rows_sha != PINNED_LOWERING_ROWS_SHA256:
                errors.append("`lcnf.rows_sha256` disagrees with pinned `PINNED_LOWERING_ROWS_SHA256`")
            if isinstance(ex, dict):
                ex_all = [r for r in all_rows if r["module"] not in PIN_TABLE_MODULES]
                if compute_rows_sha256(ex_all) != ex.get("rows_sha256"):
                    errors.append("full row hash disagrees with `lcnf_excluding_pin_tables.rows_sha256`")
    named_owners = doc.get("named_computational_owners")
    named_owners_valid = (
        isinstance(named_owners, list)
        and all(isinstance(x, str) and x for x in named_owners)
        and named_owners == sorted(set(named_owners))
    )
    if not named_owners_valid:
        errors.append("`named_computational_owners` must be a sorted unique list of non-empty strings")
    elif check_pins and owner_names_sha256(named_owners) != PINNED_CENSUS_OWNER_NAMES_SHA256:
        errors.append("`named_computational_owners` SHA-256 disagrees with pinned `PINNED_CENSUS_OWNER_NAMES_SHA256`")
    pm = doc.get("per_module")
    if not isinstance(pm, dict) or len(pm) != (cl or {}).get("modules"):
        errors.append("`per_module` must have one row per closure module")
    else:
        for s in STATUSES:
            if sum(r.get(s, 0) for r in pm.values()) != counts[s]:
                errors.append(f"`per_module` {s} sum != lcnf.counts.{s}")
        if low_valid and non_low_valid:
            re_pm: dict[str, Counter] = {m: Counter() for m in pm}
            for r in low + non_low:
                if r["module"] not in re_pm:
                    errors.append(f"declaration `{r['name']}` references unknown module `{r['module']}`")
                    break
                re_pm[r["module"]][r["status"]] += 1
            else:
                for m, row_counts in pm.items():
                    if any(re_pm[m][s] != row_counts.get(s, 0) for s in STATUSES):
                        errors.append(f"`per_module.{m}` disagrees with `lowered_declarations` + `non_lowered_declarations`")
                        break
    src = doc.get("source")
    if not isinstance(src, dict) or src.get("census_computational") != CENSUS_COMPUTATIONAL:
        errors.append(f"`source.census_computational` must be {CENSUS_COMPUTATIONAL} (census exe_closure)")
    else:
        if not src.get("fully_proved", -1) <= src.get("fully_proved_with_nat", -1) \
                <= src.get("fully_proved_with_nat_arr", -1) \
                <= src.get("fully_proved_with_nat_arr_closure", -1) \
                <= src.get("fully_proved_with_runtime_shims", -1) <= src.get("fully_proved_with_lib", -1) \
                <= src.get("fully_lowered", -1) \
                <= src.get("attributed", -1) <= src.get("named_computational", -1) <= CENSUS_COMPUTATIONAL:
            errors.append("`source` must satisfy fully_proved <= fully_proved_with_nat <= "
                          "fully_proved_with_nat_arr <= fully_proved_with_nat_arr_closure <= "
                          "fully_proved_with_runtime_shims <= fully_proved_with_lib <= fully_lowered "
                          "<= attributed <= named <= census")
    pa = doc.get("proof_accounting")
    if not isinstance(pa, dict):
        errors.append("`proof_accounting` block missing")
    else:
        ready_pure: set[str] = set()
        ready_shims: set[str] = set()
        wm_pure: set[str] = set()
        wm_rt_no_closures: set[str] = set()
        wm_rt_modulo_closure: set[str] = set()
        if low_valid and isinstance(ex, dict) and _nat(total) and _nat(ex.get("total_declarations")):
            ready_pure, ready_shims = compute_closure_readiness(low)
            wm_pure, wm_rt_no_closures, wm_rt_modulo_closure = compute_whole_module_closure_sets(low)
            want_lcnf = summarize_proof_accounting_scope(
                low, total, ready_pure, ready_shims, wm_pure, wm_rt_no_closures, wm_rt_modulo_closure
            )
            ex_low = [r for r in low if r["module"] not in PIN_TABLE_MODULES]
            want_ex = summarize_proof_accounting_scope(
                ex_low, ex["total_declarations"], ready_pure, ready_shims,
                wm_pure, wm_rt_no_closures, wm_rt_modulo_closure,
            )
            if pa.get("lcnf") != want_lcnf:
                errors.append("`proof_accounting.lcnf` disagrees with recomputation from `lowered_declarations`")
            if pa.get("lcnf_excluding_pin_tables") != want_ex:
                errors.append("`proof_accounting.lcnf_excluding_pin_tables` disagrees with recomputation")
            for scope_name in ("lcnf", "lcnf_excluding_pin_tables"):
                sc = pa.get(scope_name)
                if not isinstance(sc, dict):
                    errors.append(f"`proof_accounting.{scope_name}` missing")
                    continue
                if not (0 <= sc.get("fully_proved_closure", -1)
                        <= sc.get("fully_proved_closure_with_shims", -1)
                        <= sc.get("compiled", -1)
                        <= sc.get("total_declarations", -1)):
                    errors.append(f"`proof_accounting.{scope_name}` violates monotonic bounds")
                proved_sum = sum((counts if scope_name == "lcnf" else ex["counts"])[s] for s in PROVED)
                if (sc.get("fully_proved_closure_with_shims", -1)
                        + sc.get("proved_self_rec", -1)
                        + sc.get("proved_with_trusted_prepass", -1) != proved_sum):
                    errors.append(f"`proof_accounting.{scope_name}` PROVED partition does not sum to proved*")
                if not (0 <= sc.get("closure_ready_for_whole_module_funcsrel", -1)
                        <= sc.get("closure_ready_for_whole_module_funcsrel_with_shims", -1)
                        <= sc.get("lowered_unproved", -1)):
                    errors.append(f"`proof_accounting.{scope_name}` closure_ready exceeds lowered_unproved")
                wm = sc.get("whole_module_funcsrel")
                if not isinstance(wm, dict):
                    errors.append(f"`proof_accounting.{scope_name}.whole_module_funcsrel` missing")
                else:
                    if not (0 <= wm.get("whole_module_pure", -1)
                            <= wm.get("whole_module_rt_no_closures", -1)
                            <= wm.get("whole_module_rt_total", -1)
                            <= sc.get("compiled", -1)):
                        errors.append(f"`proof_accounting.{scope_name}.whole_module_funcsrel` violates monotonic bounds")
                    if (wm.get("whole_module_pure", -1) + wm.get("whole_module_rt_only_no_closures", -1)
                            != wm.get("whole_module_rt_no_closures", -2)):
                        errors.append(f"`proof_accounting.{scope_name}.whole_module_funcsrel` pure + rt_only_no_closures != rt_no_closures")
                    if (wm.get("whole_module_rt_no_closures", -1) + wm.get("whole_module_rt_modulo_closure_table", -1)
                            != wm.get("whole_module_rt_total", -2)):
                        errors.append(f"`proof_accounting.{scope_name}.whole_module_funcsrel` disjoint closure split != rt_total")
                    pr = wm.get("pure_reconciliation")
                    if not isinstance(pr, dict) or (
                        pr.get("single_decl_pure_leaf", -1)
                        + pr.get("pure_proved_self_rec", -1)
                        + pr.get("pure_lowered_unproved_acyclic", -1)
                        + pr.get("pure_lowered_unproved_reaching_self_rec", -1)
                        != wm.get("whole_module_pure", -2)
                    ):
                        errors.append(f"`proof_accounting.{scope_name}.whole_module_funcsrel.pure_reconciliation` disagrees with whole_module_pure")
        pa_src = pa.get("source")
        if not isinstance(pa_src, dict) or not isinstance(src, dict):
            errors.append("`proof_accounting.source` missing")
        else:
            if low_valid and non_low_valid and named_owners_valid:
                want_src, want_pa_src = compute_source_attribution(
                    low + non_low, named_owners, ready_pure, ready_shims, CENSUS_COMPUTATIONAL,
                    wm_pure, wm_rt_no_closures, wm_rt_modulo_closure,
                )
                if src != want_src:
                    errors.append("`source` disagrees with ground-truth recomputation from `named_computational_owners` + LCNF declarations")
                if pa_src != want_pa_src:
                    errors.append("`proof_accounting.source` disagrees with ground-truth recomputation from per-owner LCNF data")
            req_nat = (
                "census_computational", "compiled", "fully_proved_closure",
                "fully_proved_closure_with_shims", "proved_with_self_rec_or_prepass",
                "closure_ready_for_whole_module_funcsrel",
                "closure_ready_for_whole_module_funcsrel_with_shims",
            )
            if not all(_nat(pa_src.get(k)) for k in req_nat):
                errors.append("`proof_accounting.source` must have natural counts")
            else:
                if pa_src["census_computational"] != CENSUS_COMPUTATIONAL or pa_src["compiled"] != src.get("fully_lowered"):
                    errors.append("`proof_accounting.source.compiled` disagrees with `source.fully_lowered`")
                if not (0 <= pa_src["fully_proved_closure"]
                        <= pa_src["fully_proved_closure_with_shims"]
                        <= src.get("fully_proved_with_lib", -1)
                        <= pa_src["compiled"]
                        <= CENSUS_COMPUTATIONAL):
                    errors.append("`proof_accounting.source` violates monotonic bounds")
                if pa_src["fully_proved_closure"] > src.get("fully_proved", -1):
                    errors.append("`proof_accounting.source.fully_proved_closure` exceeds `source.fully_proved`")
                if (pa_src["fully_proved_closure_with_shims"]
                        + pa_src["proved_with_self_rec_or_prepass"] != src.get("fully_proved_with_lib")):
                    errors.append("`proof_accounting.source` proved partition disagrees with `source.fully_proved_with_lib`")
                if not (0 <= pa_src["closure_ready_for_whole_module_funcsrel"]
                        <= pa_src["closure_ready_for_whole_module_funcsrel_with_shims"]
                        <= pa_src["compiled"] - pa_src["fully_proved_closure"]):
                    errors.append("`proof_accounting.source` closure_ready bounds violated")
    try:
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        c_exe = census["scopes"]["exe_closure"]
        c_decls = c_exe["declarations"]
        if c_decls["computational"] != CENSUS_COMPUTATIONAL or \
                c_exe["modules"] != (cl or {}).get("modules"):
            errors.append("census exe_closure disagrees with this receipt")
        c_owner_sha = c_decls.get("owner_names_sha256")
        if not isinstance(c_owner_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", c_owner_sha):
            errors.append("census exe_closure missing valid `owner_names_sha256`")
        elif named_owners_valid:
            if owner_names_sha256(named_owners) != c_owner_sha:
                errors.append("`named_computational_owners` SHA-256 disagrees with census `exe_closure.declarations.owner_names_sha256`")
            if len(named_owners) != c_decls.get("named_computational"):
                errors.append("`named_computational_owners` length disagrees with census `exe_closure.declarations.named_computational`")
    except (OSError, KeyError, ValueError) as e:
        errors.append(f"census unreadable: {e}")
    return errors


def check_receipt(rc: Any, lowering: dict | None = None, check_pins: bool = True) -> list[str]:
    """Schema of `benchmarks/h3_con_leche_native_receipt.json` (native build + second kernel)."""
    if not isinstance(rc, dict):
        return ["receipt top level must be an object"]
    errors: list[str] = []
    if rc.get("schema_version") != 1 or rc.get("horizon_step") != HORIZON_STEP:
        errors.append("receipt schema_version/horizon_step mismatch")
    cl = rc.get("con_leche") or {}
    if cl.get("rev") != PINNED_CON_LECHE_REV or cl.get("toolchain") != PINNED_TOOLCHAIN:
        errors.append("receipt `con_leche` must pin rev and toolchain")
    nb = rc.get("native_build") or {}
    if nb.get("status") not in ("built", "blocked"):
        errors.append("`native_build.status` must be built|blocked")
    elif nb["status"] == "blocked":
        if not nb.get("first_error") or not nb.get("reason") or nb.get("exit_code") in (None, 0):
            errors.append("a blocked native build needs first_error, reason and a non-zero exit_code")
        if lowering is not None and nb.get("blocking_buckets") != lowering["lcnf_excluding_pin_tables"]["rejected_buckets"]:
            errors.append("`native_build.blocking_buckets` disagrees with the lowering receipt")
        if "parity" in nb:
            errors.append("a blocked native build cannot report parity")
    else:
        # C7, C8, C10, C11: strict schema for a built hybrid `con-leche-native -O3` binary
        if nb.get("exit_code") != 0:
            errors.append("a built native binary must record exit_code == 0")
        bsha = nb.get("binary_sha256")
        if not isinstance(bsha, str) or not re.fullmatch(r"[0-9a-f]{64}", bsha):
            errors.append("a built native binary must record a 64-hex binary_sha256")
        if not nb.get("clang_version") or not isinstance(nb.get("wall_seconds"), (int, float)) or nb.get("wall_seconds", 0) <= 0:
            errors.append("a built native binary must record clang_version and positive wall_seconds")
        if nb.get("allow_multiple_definition") is not False:
            errors.append("a built native binary must link with allow_multiple_definition == false")
        tot_d = nb.get("total_declarations")
        n_prov = nb.get("native_proved")
        n_low = nb.get("native_lowered")
        n_sym = nb.get("native_symbols")
        n_stk = nb.get("stock_linked")
        if not all(_nat(v) for v in (tot_d, n_prov, n_low, n_sym, n_stk)) or n_sym == 0 or tot_d == 0:
            errors.append("a built native binary must report native_symbols > 0 and natural disjoint counts")
        else:
            if n_prov + n_low != n_sym:
                errors.append(f"native_proved ({n_prov}) + native_lowered ({n_low}) != native_symbols ({n_sym})")
            if n_sym + n_stk != tot_d:
                errors.append(f"native_symbols ({n_sym}) + stock_linked ({n_stk}) != total_declarations ({tot_d})")
            nf = nb.get("native_fraction")
            if not isinstance(nf, (int, float)) or abs(nf - (n_sym / tot_d)) > 1e-4:
                errors.append(f"native_fraction ({nf!r}) disagrees with native_symbols / total_declarations")
        if not isinstance(nb.get("stock_linked_top_reasons"), list) or not nb.get("stock_linked_top_reasons"):
            errors.append("a built native binary must record non-empty stock_linked_top_reasons")
        nmr = nb.get("nm_receipt")
        if not isinstance(nmr, dict):
            errors.append("a built native binary must include nm_receipt")
        else:
            if nmr.get("allow_multiple_definition_flag_used") is not False:
                errors.append("nm_receipt must confirm allow_multiple_definition_flag_used == false")
            if nmr.get("native_init_or_closed_symbols") != 0:
                errors.append("nm_receipt must confirm native_init_or_closed_symbols == 0")
            if not _nat(nmr.get("claimed_native_symbols")) or nmr.get("claimed_native_symbols") != n_sym:
                errors.append("nm_receipt.claimed_native_symbols must match native_symbols")
            if nmr.get("claimed_native_present_in_lnir_obj") != nmr.get("claimed_native_symbols") or \
                    nmr.get("claimed_native_present_in_final_bin") != nmr.get("claimed_native_symbols"):
                errors.append("nm_receipt must verify every claimed native symbol in LNIR .o and final binary")
        par = nb.get("parity") or {}
        if not _nat(par.get("cases")) or par.get("cases", 0) < 117 or par.get("mismatches") != 0:
            errors.append("a built native binary needs parity with cases >= 117 and 0 mismatches")
        if par.get("jobs") != 8:
            errors.append("a built native binary needs parity run at --jobs=8")
        if par.get("modules") != par.get("cases"):
            errors.append("parity.modules must equal parity.cases")
        p_nat = par.get("native") or {}
        p_stk = par.get("stock") or {}
        if p_nat.get("verdict") != "accept" or p_stk.get("verdict") != "accept" or \
                p_nat.get("exit_code") != 0 or p_stk.get("exit_code") != 0 or \
                not _nat(p_nat.get("declarations_checked")) or p_nat.get("declarations_checked", 0) == 0 or \
                p_nat.get("declarations_checked") != p_stk.get("declarations_checked"):
            errors.append("parity must record accepting native/stock runs with identical declarations_checked > 0")
        if not isinstance(p_nat.get("wall_seconds"), (int, float)) or p_nat.get("wall_seconds", 0) <= 0 or \
                not isinstance(p_nat.get("peak_rss_gib"), (int, float)) or p_nat.get("peak_rss_gib", 0) <= 0:
            errors.append("parity.native must record positive wall_seconds and peak_rss_gib")
        nat_decls = nb.get("native_declarations")
        nat_decls_valid = False
        if not isinstance(nat_decls, list) or len(nat_decls) != n_sym:
            errors.append("a built native binary must include `native_declarations` matching `native_symbols`")
        else:
            nd_names = [r.get("name") for r in nat_decls if isinstance(r, dict)]
            nd_syms = [r.get("c_sym") for r in nat_decls if isinstance(r, dict)]
            if (len(nd_names) != len(nat_decls)
                    or any(not isinstance(x, str) or not x for x in nd_names)
                    or nd_names != sorted(set(nd_names))):
                errors.append("`native_declarations` must be sorted and unique by `name`")
            elif (any(not isinstance(x, str) or not x for x in nd_syms)
                    or len(set(nd_syms)) != len(nat_decls)
                    or any(_is_init_or_closed_c_sym(x) for x in nd_syms)):
                errors.append("`native_declarations` has duplicate, empty, or forbidden init/closed `c_sym`")
            elif any(not isinstance(r.get("module"), str) or not r.get("module")
                     or r.get("classification") not in ("native_proved", "native_lowered")
                     for r in nat_decls):
                errors.append("`native_declarations` contains invalid `module` or `classification`")
            else:
                nd_prov = sum(1 for r in nat_decls if r["classification"] == "native_proved")
                nd_low = sum(1 for r in nat_decls if r["classification"] == "native_lowered")
                if nd_prov != n_prov or nd_low != n_low:
                    errors.append("`native_declarations` classification counts disagree with native_proved/native_lowered")
                elif nb.get("native_declarations_sha256") != native_declarations_sha256(nat_decls):
                    errors.append("`native_declarations_sha256` disagrees with `native_declarations`")
                elif isinstance(nmr, dict) and nmr.get("sample_native_symbols") != sorted(nd_syms)[:12]:
                    errors.append("`nm_receipt.sample_native_symbols` disagrees with `native_declarations`")
                else:
                    if check_pins and nb.get("native_declarations_sha256") != PINNED_NATIVE_DECLARATIONS_SHA256:
                        errors.append("`native_declarations_sha256` disagrees with pinned `PINNED_NATIVE_DECLARATIONS_SHA256`")
                    nat_decls_valid = True
        l_rows_sha = rc.get("lowering_rows_sha256")
        if not isinstance(l_rows_sha, str) or not re.fullmatch(r"[0-9a-f]{64}", l_rows_sha):
            errors.append("a built native receipt must record a 64-hex `lowering_rows_sha256`")
        else:
            if check_pins and l_rows_sha != PINNED_LOWERING_ROWS_SHA256:
                errors.append("receipt `lowering_rows_sha256` disagrees with pinned `PINNED_LOWERING_ROWS_SHA256`")
            if lowering is not None and isinstance(lowering.get("lcnf"), dict):
                if l_rows_sha != lowering["lcnf"].get("rows_sha256"):
                    errors.append("receipt `lowering_rows_sha256` disagrees with lowering `lcnf.rows_sha256`")
                if isinstance(lowering.get("lowered_declarations"), list) and isinstance(lowering.get("non_lowered_declarations"), list):
                    actual_rsha = compute_rows_sha256(lowering["lowered_declarations"] + lowering["non_lowered_declarations"])
                    if l_rows_sha != actual_rsha:
                        errors.append("receipt `lowering_rows_sha256` disagrees with recomputed lowering row hash")
        rpa = rc.get("proof_accounting")
        if not isinstance(rpa, dict):
            errors.append("a built native receipt must include top-level `proof_accounting`")
        else:
            req_rpa = (
                "compiled_native_symbols", "native_proved_single_decl", "native_lowered_unproved",
                "fully_proved_closure", "fully_proved_closure_with_shims",
                "native_proved_self_rec", "native_proved_with_trusted_prepass",
                "closure_ready_for_whole_module_funcsrel",
                "closure_ready_for_whole_module_funcsrel_with_shims",
            )
            if not all(_nat(rpa.get(k)) for k in req_rpa):
                errors.append("receipt `proof_accounting` must have natural counts")
            else:
                if (rpa["compiled_native_symbols"] != n_sym
                        or rpa["native_proved_single_decl"] != n_prov
                        or rpa["native_lowered_unproved"] != n_low):
                    errors.append("receipt `proof_accounting` disagrees with native_build symbol counts")
                if not (0 <= rpa["fully_proved_closure"]
                        <= rpa["fully_proved_closure_with_shims"]
                        <= rpa["native_proved_single_decl"]
                        <= rpa["compiled_native_symbols"]):
                    errors.append("receipt `proof_accounting` violates monotonic bounds")
                if (rpa["fully_proved_closure_with_shims"]
                        + rpa["native_proved_self_rec"]
                        + rpa["native_proved_with_trusted_prepass"] != rpa["native_proved_single_decl"]):
                    errors.append("receipt `proof_accounting` native_proved partition mismatch")
                if not (0 <= rpa["closure_ready_for_whole_module_funcsrel"]
                        <= rpa["closure_ready_for_whole_module_funcsrel_with_shims"]
                        <= rpa["native_lowered_unproved"]):
                    errors.append("receipt `proof_accounting` closure_ready exceeds native_lowered_unproved")
                exp_fp_share = round(rpa["fully_proved_closure"] / n_sym, 6) if n_sym else 0.0
                exp_fps_share = round(rpa["fully_proved_closure_with_shims"] / n_sym, 6) if n_sym else 0.0
                if (rpa.get("fully_proved_closure_share_of_native") != exp_fp_share
                        or rpa.get("fully_proved_closure_with_shims_share_of_native") != exp_fps_share):
                    errors.append("receipt `proof_accounting` share_of_native disagrees with counts / native_symbols")
                if lowering is not None and isinstance(lowering.get("lowered_declarations"), list):
                    low_rows = lowering["lowered_declarations"]
                    lpa = (lowering.get("proof_accounting") or {}).get("lcnf") or {}
                    if _nat(lpa.get("fully_proved_closure")) and rpa["fully_proved_closure"] > lpa["fully_proved_closure"]:
                        errors.append("receipt `proof_accounting.fully_proved_closure` exceeds lowering LCNF count")
                    if (_nat(lpa.get("fully_proved_closure_with_shims"))
                            and rpa["fully_proved_closure_with_shims"] > lpa["fully_proved_closure_with_shims"]):
                        errors.append("receipt `proof_accounting.fully_proved_closure_with_shims` exceeds lowering LCNF count")
                    if nat_decls_valid:
                        low_by_name = {r["name"]: r for r in low_rows if isinstance(r, dict) and "name" in r}
                        non_low_rows = lowering.get("non_lowered_declarations") or []
                        non_low_by_name = {r["name"]: r for r in non_low_rows if isinstance(r, dict) and "name" in r}
                        cross_ok = True
                        for nd in nat_decls:
                            lr = low_by_name.get(nd["name"])
                            if lr is None:
                                nlr = non_low_by_name.get(nd["name"])
                                if (
                                    nd["classification"] == "native_lowered"
                                    and nlr is not None
                                    and nlr.get("status") == "rejected"
                                    and nlr.get("module") == nd["module"]
                                ):
                                    # Hybrid native build may lower an individual declaration whose mutual SCC
                                    # was atomically rolled back to `rejected` in whole-SCC lowering; it stays
                                    # strictly `native_lowered` (never proved, closure_ready, or whole_module).
                                    continue
                                errors.append(f"`native_declarations` entry `{nd['name']}` missing from lowering receipt")
                                cross_ok = False
                                break
                            if lr.get("module") != nd["module"]:
                                errors.append(f"`native_declarations` entry `{nd['name']}` module disagrees with lowering receipt")
                                cross_ok = False
                                break
                            if nd["classification"] == "native_proved" and lr.get("status") not in PROVED:
                                errors.append(f"`native_declarations` entry `{nd['name']}` claims native_proved but lowering status is {lr.get('status')!r}")
                                cross_ok = False
                                break
                            if nd["classification"] == "native_lowered" and lr.get("status") != "lowered_unproved":
                                errors.append(f"`native_declarations` entry `{nd['name']}` claims native_lowered but lowering status is {lr.get('status')!r}")
                                cross_ok = False
                                break
                        if cross_ok:
                            rp_l, rs_l = compute_closure_readiness(low_rows)
                            wmp, wmrn, wmmc = compute_whole_module_closure_sets(low_rows)
                            want_rpa = compute_native_receipt_proof_accounting(
                                nat_decls, low_by_name, rp_l, rs_l, wmp, wmrn, wmmc
                            )
                            if rpa != want_rpa:
                                errors.append("receipt `proof_accounting` disagrees with ground-truth recomputation from `native_declarations` + lowering receipt")
                rwm = rpa.get("whole_module_funcsrel")
                if not isinstance(rwm, dict):
                    errors.append("receipt `proof_accounting.whole_module_funcsrel` missing")
                else:
                    if not (0 <= rwm.get("whole_module_pure", -1)
                            <= rwm.get("whole_module_rt_no_closures", -1)
                            <= rwm.get("whole_module_rt_total", -1)
                            <= rpa["compiled_native_symbols"]):
                        errors.append("receipt `proof_accounting.whole_module_funcsrel` violates monotonic bounds")
                    if (rwm.get("whole_module_pure", -1) + rwm.get("whole_module_rt_only_no_closures", -1)
                            != rwm.get("whole_module_rt_no_closures", -2)):
                        errors.append("receipt `proof_accounting.whole_module_funcsrel` pure + rt_only_no_closures != rt_no_closures")
                    if (rwm.get("whole_module_rt_no_closures", -1) + rwm.get("whole_module_rt_modulo_closure_table", -1)
                            != rwm.get("whole_module_rt_total", -2)):
                        errors.append("receipt `proof_accounting.whole_module_funcsrel` disjoint closure split != rt_total")
    sk = rc.get("second_kernel") or {}
    if sk.get("verdict") != "accept" or sk.get("exit_code") != 0 or not _nat(sk.get("modules")) or \
            sk.get("modules", 0) == 0 or not _nat(sk.get("declarations_checked")):
        errors.append("`second_kernel` must record an accepting run over > 0 modules")
    muts = rc.get("mutants")
    if not isinstance(muts, list) or len(muts) < 3:
        errors.append("receipt needs at least 3 mutants")
    else:
        for m in muts:
            if not isinstance(m, dict) or m.get("killed") is not True:
                errors.append(f"mutant {m.get('id') if isinstance(m, dict) else m!r} not killed")
            elif m.get("expected") == "non_accept" and m.get("con_leche") == "accept":
                errors.append(f"mutant {m['id']} marked killed but con-leche accepted it")
    bf = rc.get("byte_flip_differential") or {}
    rows = bf.get("rows")
    if not isinstance(rows, list) or len(rows) != bf.get("mutants"):
        errors.append("`byte_flip_differential.rows` length != mutants")
    else:
        agree = 0
        for r in rows:
            same = (r.get("con_leche") == "accept") == (r.get("leanchecker") == "accept")
            if r.get("agree") != same:
                errors.append(f"byte flip @{r.get('offset')}: `agree` is {r.get('agree')}, verdicts say {same}")
            agree += same
        if bf.get("agree") != agree:
            errors.append(f"`byte_flip_differential.agree` {bf.get('agree')} != {agree}")
    return errors


def dump(doc: dict) -> str:
    # Keep top-level sections pretty-printed and compact large declaration/owner arrays onto one line per item
    # so the JSON stays readable and diff-friendly.
    compact_keys = ("lowered_declarations", "non_lowered_declarations", "named_computational_owners")
    shallow = dict(doc)
    replacements: list[tuple[str, str]] = []
    for k in compact_keys:
        val = doc.get(k)
        if isinstance(val, list):
            sentinel = f"__COMPACT_ARRAY_{k.upper()}_SENTINEL__"
            shallow[k] = sentinel
            block = "[\n" + ",\n".join(
                "    " + json.dumps(item, ensure_ascii=False, separators=(", ", ": ")) for item in val
            ) + ("\n  ]" if val else "]")
            replacements.append((f'"{sentinel}"', block))
    rendered = json.dumps(shallow, indent=2, ensure_ascii=False, sort_keys=False)
    for marker, block in replacements:
        rendered = rendered.replace(marker, block, 1)
    return rendered + "\n"


class SelfTest(unittest.TestCase):
    def good(self) -> dict:
        return json.loads(OUTPUT_PATH.read_text(encoding="utf-8"))

    def test_committed_passes(self):
        self.assertEqual(check_doc(self.good()), [])

    def test_inflated_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_relabelled_proved_nat_as_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved_nat"] -= 1; d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_proved_nat_overclaim_in_source_fails(self):
        d = self.good(); d["source"]["fully_proved"] = d["source"]["fully_proved_with_nat"] + 1
        self.assertTrue(check_doc(d))

    def test_relabelled_proved_arr_as_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved_arr"] -= 1; d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_proved_arr_overclaim_in_source_fails(self):
        d = self.good(); d["source"]["fully_proved_with_nat"] = d["source"]["fully_proved_with_nat_arr"] + 1
        self.assertTrue(check_doc(d))

    def test_relabelled_proved_closure_as_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved_closure"] -= 1; d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_proved_closure_overclaim_in_source_fails(self):
        d = self.good()
        d["source"]["fully_proved_with_nat_arr"] = d["source"]["fully_proved_with_nat_arr_closure"] + 1
        self.assertTrue(check_doc(d))

    def test_relabelled_proved_str_as_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved_str"] -= 1; d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_relabelled_proved_lib_as_proved_fails(self):
        d = self.good(); d["lcnf"]["counts"]["proved_lib"] -= 1; d["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d))

    def test_proved_lib_overclaim_in_source_fails(self):
        d = self.good()
        d["source"]["fully_proved_with_runtime_shims"] = d["source"]["fully_proved_with_lib"] + 1
        self.assertTrue(check_doc(d))

    def test_moved_reject_to_lowered_fails(self):
        d = self.good(); d["lcnf"]["counts"]["rejected"] -= 1; d["lcnf"]["counts"]["lowered_unproved"] += 1
        self.assertTrue(check_doc(d))

    def test_dropped_timeout_fails(self):
        d = self.good(); d["non_rejected_blockers"] = []
        if d["lcnf"]["counts"]["timeout"] + d["lcnf"]["counts"]["mutual_cycle"]:
            self.assertTrue(check_doc(d))

    def test_wrong_pin_fails(self):
        d = self.good(); d["con_leche"]["rev"] = "0" * 40
        self.assertTrue(check_doc(d))

    def test_source_overclaim_fails(self):
        d = self.good(); d["source"]["fully_lowered"] = d["source"]["named_computational"] + 1
        self.assertTrue(check_doc(d))

    def test_calls_self_cannot_promote_to_fully_proved_closure(self):
        d = self.good()
        # Mutant 1: inflating fully_proved_closure by promoting a calls_self=True proved decl fails closed.
        d["proof_accounting"]["lcnf"]["fully_proved_closure"] += 1
        self.assertTrue(check_doc(d))
        # Mutant 2: clearing calls_self on a proved_self_rec row without updating partition fails closed.
        d2 = self.good()
        self_row = next((r for r in d2["lowered_declarations"] if r["status"] in PROVED and r["calls_self"]), None)
        if self_row is not None:
            self_row["calls_self"] = False
            self.assertTrue(check_doc(d2))

    def test_trusted_prepass_cannot_promote_to_fully_proved_closure(self):
        d = self.good()
        # Mutant 1: promoting a uses_trusted_prepass row into fully_proved_closure_with_shims fails closed.
        d["proof_accounting"]["lcnf"]["fully_proved_closure_with_shims"] += 1
        self.assertTrue(check_doc(d))
        # Mutant 2: marking a pure proved row as uses_trusted_prepass=True fails closed.
        d2 = self.good()
        pure_row = next(r for r in d2["lowered_declarations"] if r["status"] == "proved")
        pure_row["uses_trusted_prepass"] = True
        self.assertTrue(check_doc(d2))

    def test_lowered_unproved_cannot_promote_to_fully_proved_closure(self):
        d = self.good()
        # Mutant 1: giving a proved row non-empty local_callees fails closed.
        pure_row = next(r for r in d["lowered_declarations"] if r["status"] == "proved")
        pure_row["local_callees"] = ["ConLeche.SomeHelper"]
        self.assertTrue(check_doc(d))
        # Mutant 2: relabelling a lowered_unproved row as proved while keeping local_callees fails closed.
        d2 = self.good()
        unp = next(r for r in d2["lowered_declarations"] if r["status"] == "lowered_unproved" and r["local_callees"])
        unp["status"] = "proved"
        d2["lcnf"]["counts"]["lowered_unproved"] -= 1
        d2["lcnf"]["counts"]["proved"] += 1
        self.assertTrue(check_doc(d2))

    def test_shim_decl_cannot_promote_to_strict_fully_proved_closure(self):
        d = self.good()
        pure_row = next(r for r in d["lowered_declarations"] if r["status"] == "proved")
        pure_row["shim_families"] = ["nat"]
        self.assertTrue(check_doc(d))

    def test_source_proof_accounting_monotonic_violation_fails(self):
        d = self.good()
        d["proof_accounting"]["source"]["fully_proved_closure"] = (
            d["proof_accounting"]["source"]["fully_proved_closure_with_shims"] + 1
        )
        self.assertTrue(check_doc(d))

    def test_source_balanced_sum_promotion_mutants_fail(self):
        # Balanced-sum mutant 1: move +1 from proved_with_self_rec_or_prepass into fully_proved_closure_with_shims
        # (and fully_proved_closure) while keeping all sums and inequalities satisfied!
        d1 = self.good()
        ps1 = d1["proof_accounting"]["source"]
        ps1["fully_proved_closure"] += 1
        ps1["fully_proved_closure_with_shims"] += 1
        ps1["proved_with_self_rec_or_prepass"] -= 1
        ps1["fully_proved_closure_share"] = round(ps1["fully_proved_closure"] / CENSUS_COMPUTATIONAL, 6)
        ps1["fully_proved_closure_with_shims_share"] = round(ps1["fully_proved_closure_with_shims"] / CENSUS_COMPUTATIONAL, 6)
        self.assertTrue(any("proof_accounting.source" in e for e in check_doc(d1)))
        # Balanced-sum mutant 2: inflate fully_proved_closure alone while staying <= source.fully_proved & <= with_shims!
        d2 = self.good()
        ps2 = d2["proof_accounting"]["source"]
        ps2["fully_proved_closure"] += 1
        ps2["fully_proved_closure_share"] = round(ps2["fully_proved_closure"] / CENSUS_COMPUTATIONAL, 6)
        self.assertTrue(any("proof_accounting.source" in e for e in check_doc(d2)))
        # Balanced-sum mutant 3: inflate closure_ready_for_whole_module_funcsrel within bounds!
        d3 = self.good()
        d3["proof_accounting"]["source"]["closure_ready_for_whole_module_funcsrel"] += 1
        self.assertTrue(any("proof_accounting.source" in e for e in check_doc(d3)))
        # Balanced-sum mutant 4: tamper share_of_census alone!
        d4 = self.good()
        d4["proof_accounting"]["source"]["fully_proved_closure_share"] += 0.001
        self.assertTrue(any("proof_accounting.source" in e for e in check_doc(d4)))

    def test_receipt_proof_accounting_promotion_mutants_fail(self):
        # Mutant 1: unbalanced promotion of native_proved_self_rec into fully_proved_closure fails closed.
        r1 = self.receipt()
        r1["proof_accounting"]["fully_proved_closure"] += 1
        r1["proof_accounting"]["fully_proved_closure_with_shims"] += 1
        self.assertTrue(check_receipt(r1, self.good()))
        # Mutant 2: balanced-sum promotion moving +1 from native_proved_self_rec -> fully_proved_closure (+ with_shims)
        # AND updating both *_share_of_native consistently! Must still fail closed via native_declarations recomputation.
        r2 = self.receipt()
        rpa2 = r2["proof_accounting"]
        n_sym = rpa2["compiled_native_symbols"]
        rpa2["fully_proved_closure"] += 1
        rpa2["fully_proved_closure_with_shims"] += 1
        rpa2["native_proved_self_rec"] -= 1
        rpa2["fully_proved_closure_share_of_native"] = round(rpa2["fully_proved_closure"] / n_sym, 6)
        rpa2["fully_proved_closure_with_shims_share_of_native"] = round(rpa2["fully_proved_closure_with_shims"] / n_sym, 6)
        self.assertTrue(any("ground-truth recomputation" in e for e in check_receipt(r2, self.good())))
        # Mutant 3: balanced-sum promotion moving +1 into fully_proved_closure_with_shims ONLY (keeping fully_proved_closure unchanged)!
        r3 = self.receipt()
        rpa3 = r3["proof_accounting"]
        rpa3["fully_proved_closure_with_shims"] += 1
        if rpa3["native_proved_with_trusted_prepass"] > 0:
            rpa3["native_proved_with_trusted_prepass"] -= 1
        else:
            rpa3["native_proved_self_rec"] -= 1
        rpa3["fully_proved_closure_with_shims_share_of_native"] = round(rpa3["fully_proved_closure_with_shims"] / n_sym, 6)
        self.assertTrue(any("ground-truth recomputation" in e for e in check_receipt(r3, self.good())))
        # Mutant 4: tampering *_share_of_native alone fails closed even without lowering receipt.
        r4 = self.receipt()
        r4["proof_accounting"]["fully_proved_closure_share_of_native"] = 0.5
        self.assertTrue(check_receipt(r4, None))
        # Mutant 5: promoting a native_lowered entry in native_declarations to native_proved (with updated sha256 & sums)
        # fails closed against the lowering receipt!
        r5 = self.receipt()
        nl_idx = next(i for i, x in enumerate(r5["native_build"]["native_declarations"]) if x["classification"] == "native_lowered")
        r5["native_build"]["native_declarations"][nl_idx]["classification"] = "native_proved"
        r5["native_build"]["native_declarations_sha256"] = native_declarations_sha256(r5["native_build"]["native_declarations"])
        r5["native_build"]["native_proved"] += 1
        r5["native_build"]["native_lowered"] -= 1
        r5["proof_accounting"]["native_proved_single_decl"] += 1
        r5["proof_accounting"]["native_lowered_unproved"] -= 1
        r5["proof_accounting"]["native_proved_self_rec"] += 1
        errs_r5 = check_receipt(r5, self.good())
        self.assertTrue(any("PINNED_NATIVE_DECLARATIONS_SHA256" in e for e in errs_r5), errs_r5)
        self.assertTrue(any("claims native_proved" in e for e in errs_r5), errs_r5)
        self.assertTrue(any("claims native_proved" in e for e in check_receipt(r5, self.good(), check_pins=False)))
        # Mutant 6: inflating closure_ready_for_whole_module_funcsrel in receipt fails closed.
        r6 = self.receipt()
        r6["proof_accounting"]["closure_ready_for_whole_module_funcsrel"] += 1
        self.assertTrue(any("ground-truth recomputation" in e for e in check_receipt(r6, self.good())))

    def test_hole_a_invented_owners_consistent_forgery_fails(self):
        # Hole A consistent-forgery attack: invent 30 new owners matching unattributed pure-proved LCNF
        # declarations, consistently recompute `source` and `proof_accounting.source` (inflating
        # fully_proved_closure from 95 -> 125 while keeping every internal sum/bound valid!).
        d = self.good()
        existing = set(d["named_computational_owners"])
        invented = []
        for r in d["lowered_declarations"]:
            if _is_strict_fully_proved(r):
                cand = source_owner(r["name"])
                if cand and cand not in existing and cand not in invented:
                    invented.append(cand)
                    if len(invented) == 30:
                        break
        self.assertEqual(len(invented), 30)
        forged_owners = sorted(existing | set(invented))
        d["named_computational_owners"] = forged_owners
        rp, rs = compute_closure_readiness(d["lowered_declarations"])
        new_src, new_pa_src = compute_source_attribution(
            d["lowered_declarations"] + d["non_lowered_declarations"],
            forged_owners, rp, rs, CENSUS_COMPUTATIONAL,
        )
        self.assertGreater(new_pa_src["fully_proved_closure"], d["proof_accounting"]["source"]["fully_proved_closure"])
        d["source"] = new_src
        d["proof_accounting"]["source"] = new_pa_src
        errs = check_doc(d)
        self.assertTrue(any("owner_names_sha256" in e or "PINNED_CENSUS_OWNER_NAMES_SHA256" in e for e in errs), errs)
        # Even with check_pins=False, census `owner_names_sha256` still kills the forgery!
        errs_nopin = check_doc(d, check_pins=False)
        self.assertTrue(any("owner_names_sha256" in e for e in errs_nopin), errs_nopin)

    def test_hole_b_flipped_calls_self_consistent_forgery_fails(self):
        # Hole B consistent-forgery attack: flip `calls_self=False` on all pure `proved` self-recursive
        # rows, then consistently recompute EVERY proof_accounting block (LCNF, ex-pin, source, AND receipt)
        # inflating source fully_proved_closure (95 -> 112) and receipt fully_proved_closure (121 -> 149).
        d = self.good()
        rc = self.receipt()
        flipped = 0
        for r in d["lowered_declarations"]:
            if r["status"] == "proved" and r["calls_self"]:
                r["calls_self"] = False
                flipped += 1
        self.assertGreater(flipped, 0)
        rp, rs = compute_closure_readiness(d["lowered_declarations"])
        d["proof_accounting"]["lcnf"] = summarize_proof_accounting_scope(
            d["lowered_declarations"], d["lcnf"]["total_declarations"], rp, rs
        )
        ex_low = [r for r in d["lowered_declarations"] if r["module"] not in PIN_TABLE_MODULES]
        d["proof_accounting"]["lcnf_excluding_pin_tables"] = summarize_proof_accounting_scope(
            ex_low, d["lcnf_excluding_pin_tables"]["total_declarations"], rp, rs
        )
        new_src, new_pa_src = compute_source_attribution(
            d["lowered_declarations"] + d["non_lowered_declarations"],
            d["named_computational_owners"], rp, rs, CENSUS_COMPUTATIONAL,
        )
        d["source"] = new_src
        d["proof_accounting"]["source"] = new_pa_src
        low_by_name = {r["name"]: r for r in d["lowered_declarations"]}
        rc["proof_accounting"] = compute_native_receipt_proof_accounting(
            rc["native_build"]["native_declarations"], low_by_name, rp, rs
        )
        # Case 1: leaving `rows_sha256` untouched -> killed by row-hash check (even with check_pins=False).
        errs1 = check_doc(d, check_pins=False)
        self.assertTrue(any("rows_sha256" in e for e in errs1), errs1)
        rc_errs1 = check_receipt(rc, d, check_pins=False)
        self.assertTrue(any("lowering_rows_sha256" in e for e in rc_errs1), rc_errs1)
        # Case 2: attacker ALSO consistently rewrites `lcnf.rows_sha256` and `ex.rows_sha256` in lowering JSON
        # -> killed by BOTH pinned rows_sha256 in check_doc AND cross-file receipt.lowering_rows_sha256!
        all_rows = d["lowered_declarations"] + d["non_lowered_declarations"]
        forged_rsha = compute_rows_sha256(all_rows)
        d["lcnf"]["rows_sha256"] = forged_rsha
        d["lcnf_excluding_pin_tables"]["rows_sha256"] = compute_rows_sha256(
            [r for r in all_rows if r["module"] not in PIN_TABLE_MODULES]
        )
        self.assertTrue(any("PINNED_LOWERING_ROWS_SHA256" in e for e in check_doc(d)))
        self.assertTrue(any("lowering_rows_sha256" in e for e in check_receipt(rc, d, check_pins=False)))
        # Case 3: attacker ALSO rewrites `receipt.lowering_rows_sha256` to match -> STILL killed by pinned hash!
        rc["lowering_rows_sha256"] = forged_rsha
        self.assertTrue(any("PINNED_LOWERING_ROWS_SHA256" in e for e in check_receipt(rc, d)))

    def receipt(self) -> dict:
        return json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))

    def test_receipt_passes(self):
        self.assertEqual(check_receipt(self.receipt(), self.good()), [])

    def test_native_flipped_verdict_fails(self):
        r = self.receipt(); row = r["byte_flip_differential"]["rows"][0]
        row["con_leche"] = "reject" if row["con_leche"] == "accept" else "accept"
        self.assertTrue(any("verdicts say" in e for e in check_receipt(r, self.good())))

    def test_native_unkilled_mutant_fails(self):
        r = self.receipt(); r["mutants"][0]["con_leche"] = "accept"
        self.assertTrue(check_receipt(r, self.good()))

    def test_native_blocked_with_parity_fails(self):
        r = self.receipt()
        r["native_build"] = {
            "status": "blocked",
            "exit_code": 1,
            "first_error": "err",
            "reason": "blocked",
            "blocking_buckets": self.good()["lcnf_excluding_pin_tables"]["rejected_buckets"],
            "parity": {"cases": 1, "mismatches": 0},
        }
        self.assertTrue(check_receipt(r, self.good()))

    def test_built_stock_only_mutant_fails(self):
        r = self.receipt()
        self.assertEqual(r["native_build"]["status"], "built")
        r["native_build"]["native_symbols"] = 0
        r["native_build"]["native_proved"] = 0
        r["native_build"]["native_lowered"] = 0
        r["native_build"]["stock_linked"] = r["native_build"]["total_declarations"]
        self.assertTrue(check_receipt(r, self.good()))

    def test_built_allow_multidef_mutant_fails(self):
        r = self.receipt()
        r["native_build"]["allow_multiple_definition"] = True
        r["native_build"]["nm_receipt"]["allow_multiple_definition_flag_used"] = True
        self.assertTrue(check_receipt(r, self.good()))

    def test_built_native_init_symbol_mutant_fails(self):
        r = self.receipt()
        r["native_build"]["nm_receipt"]["native_init_or_closed_symbols"] = 1
        self.assertTrue(check_receipt(r, self.good()))

    def test_built_parity_mismatch_mutant_fails(self):
        r = self.receipt()
        r["native_build"]["parity"]["mismatches"] = 1
        self.assertTrue(check_receipt(r, self.good()))

    def test_built_disjoint_sum_tampering_fails(self):
        r = self.receipt()
        r["native_build"]["stock_linked"] += 1
        self.assertTrue(check_receipt(r, self.good()))

    def test_second_kernel_reject_fails(self):
        r = self.receipt(); r["second_kernel"]["verdict"] = "reject"
        self.assertTrue(check_receipt(r, self.good()))

    def test_bucket(self):
        self.assertEqual(bucket("[lean-native] unsupported string literal"), "string")
        self.assertEqual(bucket("[lean-native] Unsupported signed integer type (`Int*` / `ISize`) in `f`"),
                         "signed_int")
        self.assertEqual(bucket("[lean-native] Unsupported partial application (`pap f`) in Stage 1B"),
                         "closure_pap")
        self.assertEqual(bucket("something new"), "other")
        # Slice 27: the owned / escaping Stage 1D `ByteArray` gates are non-scalar object rejections.
        self.assertEqual(bucket("[lean-native] Unsupported owned Stage 1D `ByteArray` parameter `b` in "
                                "`ConLeche.Frontend.bytes` (requires borrow `@&`)"), "non_scalar_object")
        self.assertEqual(bucket("[lean-native] Unsupported owned or escaping Stage 1D `ByteArray` in "
                                "`ConLeche.windowsOf` (only a borrowed `@&` parameter passed to borrowed "
                                "slots is admitted)"), "non_scalar_object")

    def test_bucket_cause_m6(self):
        # M6: a closure parameter whose type mentions `Nat`/`String` is `closure_pap`, never `big_nat`.
        clo = ("[lean-native] Unsupported parameter `inf` of `f` type "
               "`Nat -> ConLeche.Expr -> (CheckCM ConLeche.Expr)` (function/closure type)")
        self.assertEqual(bucket(clo), "closure_pap")
        self.assertEqual(bucket(clo.replace("Nat -> ", "String -> ")), "closure_pap")
        # Types whose text matches the `big_nat`/`string` patterns: only the cause decides.
        self.assertEqual(bucket("[lean-native] Unsupported parameter `f` of `g` type "
                                "`Nat.Linear.Poly -> Bool` (function/closure type)"), "closure_pap")
        self.assertEqual(bucket("[lean-native] Unsupported parameter `f` of `g` type "
                                "`String.Pos -> Nat` (function/closure type)"), "closure_pap")
        self.assertEqual(bucket("[lean-native] Unsupported parameter `n` of `f` type `Nat` (runtime Nat)"), "big_nat")
        self.assertEqual(bucket("[lean-native] Unsupported let binding type `tobj` (runtime Nat or tagged object)"),
                         "big_nat")

    def test_source_owner(self):
        self.assertEqual(source_owner("ConLeche.Display.str._closed_0"), "ConLeche.Display.str")
        self.assertEqual(source_owner("List.foldl._at_.ConLeche.Name.render.spec_0._closed_0"),
                         "ConLeche.Name.render")
        self.assertEqual(source_owner("_private.ConLeche.Frontend.Scan.Equiv.Scalars.0.ConLeche.Frontend."
                                      "scanString.match_1.splitter"), "ConLeche.Frontend.scanString")
        self.assertEqual(source_owner("ConLeche.Frontend.keyAt"), "ConLeche.Frontend.keyAt")

    def test_whole_module_reconciliation_and_disjointness(self):
        d = self.good()
        lcnf_wm = d["proof_accounting"]["lcnf"]["whole_module_funcsrel"]
        ex_wm = d["proof_accounting"]["lcnf_excluding_pin_tables"]["whole_module_funcsrel"]
        src_wm = d["proof_accounting"]["source"]["whole_module_funcsrel"]
        rec_wm = self.receipt()["proof_accounting"]["whole_module_funcsrel"]
        # Exact 19-row LCNF pure gap reconciliation (1,182 acyclic + 19 reaching self-rec = 1,201)
        pr = lcnf_wm["pure_reconciliation"]
        self.assertEqual(pr["single_decl_pure_leaf"], 3842)
        self.assertEqual(pr["pure_proved_self_rec"], 38)
        self.assertEqual(pr["pure_lowered_unproved_acyclic"], 1182)
        self.assertEqual(pr["pure_lowered_unproved_reaching_self_rec"], 19)
        self.assertEqual(sum(pr.values()), lcnf_wm["whole_module_pure"])
        self.assertEqual(lcnf_wm["whole_module_pure"], 5081)
        # Disjoint closure-table split (no double-counting!)
        self.assertEqual(lcnf_wm["whole_module_pure"] + lcnf_wm["whole_module_rt_only_no_closures"],
                         lcnf_wm["whole_module_rt_no_closures"])
        self.assertEqual(lcnf_wm["whole_module_rt_no_closures"] + lcnf_wm["whole_module_rt_modulo_closure_table"],
                         lcnf_wm["whole_module_rt_total"])
        self.assertEqual(lcnf_wm["whole_module_rt_total"], 19127)
        self.assertEqual(ex_wm["whole_module_pure"], 4901)
        self.assertEqual(ex_wm["whole_module_rt_total"], 13865)
        # Exact 61-owner source gap reconciliation (233 + 509 + 67 + 61 = 870)
        sr = src_wm["rt_total_reconciliation"]
        self.assertEqual(sr["single_decl_shims_leaf"], 233)
        self.assertEqual(sr["v3_ready_shims_without_self_rec"], 509)
        self.assertEqual(sr["proved_self_rec_only"], 67)
        self.assertEqual(sr["mixed_self_rec_and_ready_owners"], 61)
        self.assertEqual(sum(sr.values()), src_wm["whole_module_rt_total"])
        self.assertEqual(src_wm["whole_module_pure"], 158)
        self.assertEqual(src_wm["whole_module_rt_no_closures"], 690)
        self.assertEqual(src_wm["whole_module_rt_modulo_closure_table"], 180)
        self.assertEqual(src_wm["whole_module_rt_total"], 870)
        # Linked native binary counts
        self.assertEqual(rec_wm["whole_module_pure"], 179)
        self.assertEqual(rec_wm["whole_module_rt_no_closures"], 273)
        self.assertEqual(rec_wm["whole_module_rt_modulo_closure_table"], 639)
        self.assertEqual(rec_wm["whole_module_rt_total"], 912)

    def test_whole_module_transitive_prepass_excluded(self):
        synth = [
            {"name": "A.prepassCallee", "module": "M", "status": "proved_str", "calls_self": False,
             "local_callees": [], "uses_trusted_prepass": True, "shim_families": ["str"]},
            {"name": "A.caller", "module": "M", "status": "lowered_unproved", "calls_self": False,
             "local_callees": ["A.prepassCallee"], "uses_trusted_prepass": False, "shim_families": []},
            {"name": "A.pureCallee", "module": "M", "status": "proved", "calls_self": True,
             "local_callees": [], "uses_trusted_prepass": False, "shim_families": []},
            {"name": "A.pureCaller", "module": "M", "status": "lowered_unproved", "calls_self": False,
             "local_callees": ["A.pureCallee"], "uses_trusted_prepass": False, "shim_families": []},
        ]
        wm_p, wm_rn, wm_mc = compute_whole_module_closure_sets(synth)
        # Transitive pre-pass callee disqualifies both itself and its caller from ALL tiers.
        self.assertNotIn("A.prepassCallee", wm_p | wm_rn | wm_mc)
        self.assertNotIn("A.caller", wm_p | wm_rn | wm_mc)
        # Pure self-recursive callee + pure caller graduate to whole_module_pure.
        self.assertEqual(wm_p, {"A.pureCallee", "A.pureCaller"})
        self.assertEqual(wm_rn, {"A.pureCallee", "A.pureCaller"})
        self.assertEqual(wm_mc, set())

    def test_whole_module_closure_table_separation(self):
        synth = [
            {"name": "C.hoCallee", "module": "M", "status": "proved_closure", "calls_self": False,
             "local_callees": [], "uses_trusted_prepass": False, "shim_families": ["closure"]},
            {"name": "C.wrapper", "module": "M", "status": "lowered_unproved", "calls_self": False,
             "local_callees": ["C.hoCallee"], "uses_trusted_prepass": False, "shim_families": []},
            {"name": "C.natCallee", "module": "M", "status": "proved_nat", "calls_self": False,
             "local_callees": [], "uses_trusted_prepass": False, "shim_families": ["nat"]},
            {"name": "C.natWrapper", "module": "M", "status": "lowered_unproved", "calls_self": False,
             "local_callees": ["C.natCallee"], "uses_trusted_prepass": False, "shim_families": []},
        ]
        wm_p, wm_rn, wm_mc = compute_whole_module_closure_sets(synth)
        self.assertEqual(wm_p, set())
        self.assertEqual(wm_rn, {"C.natCallee", "C.natWrapper"})
        self.assertEqual(wm_mc, {"C.hoCallee", "C.wrapper"})
        self.assertEqual(wm_rn & wm_mc, set())

    def test_whole_module_m6_doc_forgery_fails(self):
        # Mutant M6a: balanced-sum promotion from rt_modulo_closure_table into rt_no_closures
        d = self.good()
        wm = d["proof_accounting"]["lcnf"]["whole_module_funcsrel"]
        wm["whole_module_rt_only_no_closures"] += 10
        wm["whole_module_rt_no_closures"] += 10
        wm["whole_module_rt_modulo_closure_table"] -= 10
        self.assertTrue(check_doc(d))
        # Mutant M6b: inflating source whole_module_pure by 1
        d2 = self.good()
        swm = d2["proof_accounting"]["source"]["whole_module_funcsrel"]
        swm["whole_module_pure"] += 1
        swm["whole_module_rt_only_no_closures"] -= 1
        self.assertTrue(check_doc(d2))

    def test_whole_module_m6_receipt_forgery_fails(self):
        # Mutant M6c: balanced-sum promotion in native receipt whole_module_funcsrel
        r = self.receipt()
        rwm = r["proof_accounting"]["whole_module_funcsrel"]
        rwm["whole_module_rt_only_no_closures"] += 5
        rwm["whole_module_rt_no_closures"] += 5
        rwm["whole_module_rt_modulo_closure_table"] -= 5
        self.assertTrue(check_receipt(r, self.good()))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--con-leche-dir", type=Path)
    ap.add_argument("--decl-timeout", type=float, default=DEFAULT_DECL_TIMEOUT)
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)
    if a.self_test:
        r = unittest.TextTestRunner(verbosity=1).run(unittest.defaultTestLoader.loadTestsFromTestCase(SelfTest))
        if not r.wasSuccessful():
            return 1
        a.check = True
    if a.check:
        doc = json.loads(OUTPUT_PATH.read_text(encoding="utf-8"))
        errors = check_doc(doc)
        errors += check_receipt(json.loads(RECEIPT_PATH.read_text(encoding="utf-8")), doc)
        if a.con_leche_dir is not None and not errors:
            fresh = generate(a.con_leche_dir, doc.get("decl_timeout_seconds", a.decl_timeout))
            if any(fresh[k] != doc[k] for k in ("lcnf", "lcnf_excluding_pin_tables", "source", "per_module")):
                errors.append(f"{OUTPUT_PATH.relative_to(ROOT_DIR)} differs from a fresh recompute")
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        if errors:
            return 1
        lc, ex = doc["lcnf"], doc["lcnf_excluding_pin_tables"]
        pa_src = doc["proof_accounting"]["source"]
        pa_lcnf = doc["proof_accounting"]["lcnf"]
        print(f"[h3.4-lowering] OK: {lc['total_declarations']} LCNF decls, counts={lc['counts']}; "
              f"excluding pin tables {ex['total_declarations']} decls, counts={ex['counts']}; "
              f"source compiled={pa_src['compiled']}/{pa_src['census_computational']}, "
              f"fully_proved_closure={pa_src['fully_proved_closure']}/{pa_src['census_computational']} "
              f"(with_shims={pa_src['fully_proved_closure_with_shims']}, "
              f"lcnf_fully_proved_closure={pa_lcnf['fully_proved_closure']}/{pa_lcnf['total_declarations']})")
        return 0
    if a.con_leche_dir is None:
        ap.error("--con-leche-dir is required to generate")
    doc = generate(a.con_leche_dir, a.decl_timeout)
    OUTPUT_PATH.write_text(dump(doc), encoding="utf-8")
    errors = check_doc(doc, check_pins=False)
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    if errors:
        return 1
    print(f"[h3.4-lowering] wrote {OUTPUT_PATH.relative_to(ROOT_DIR)}: counts={doc['lcnf']['counts']} "
          f"rows_sha256={doc['lcnf']['rows_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
