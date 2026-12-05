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
PINNED_CON_LECHE_REV = "501589f5680d9599dee1bcef30a420bc8924c490"
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
EXE_ROOT_MODULE = "Main"
CENSUS_COMPUTATIONAL = 1875
DEFAULT_DECL_TIMEOUT = 20.0
# Generated certificate-pin tables (thousands of `_closed_N` ground constants), excluded from the
# headline view exactly as `scripts/lcnf_coverage.py` excludes them from CON_LECHE_MODULE_PREFIXES.
PIN_TABLE_MODULES = ("ConLeche.Kernel.NatOpPins",)
STATUSES = ("proved", "proved_nat", "proved_arr", "proved_closure", "proved_str", "proved_lib", "lowered_unproved",
            "rejected", "mutual_cycle", "timeout")
PROVED = ("proved", "proved_nat", "proved_arr", "proved_closure", "proved_str", "proved_lib")
LOWERED = PROVED + ("lowered_unproved",)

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
                _, mod, name, status, reason = (l.split("\t") + [""])[:5]
                rows[name] = {"name": name, "module": mod, "status": status, "reason": reason}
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
                          "reason": f"lowering did not return within {decl_timeout:.0f} s"}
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
    }


def assemble(rows: list[dict], modules: list[str], source: list[str], decl_timeout: float) -> dict:
    counts = Counter(r["status"] for r in rows)
    # Attribution.
    named = {s.split(":", 1)[1] for s in source if s.split(":", 1)[1]}
    by_owner: dict[str, list[str]] = {}
    unattributed = 0
    for r in rows:
        o = source_owner(r["name"])
        while o and o not in named and "." in o:
            o = o.rsplit(".", 1)[0]
        if o in named:
            by_owner.setdefault(o, []).append(r["status"])
        else:
            unattributed += 1
    fully = sum(1 for st in by_owner.values() if all(s in LOWERED for s in st))
    fully_proved = sum(1 for st in by_owner.values() if all(s == "proved" for s in st))
    fully_proved_nat = sum(1 for st in by_owner.values() if all(s in ("proved", "proved_nat") for s in st))
    fully_proved_rt = sum(1 for st in by_owner.values()
                          if all(s in ("proved", "proved_nat", "proved_arr") for s in st))
    fully_proved_cl = sum(1 for st in by_owner.values()
                          if all(s in ("proved", "proved_nat", "proved_arr", "proved_closure") for s in st))
    fully_proved_str = sum(1 for st in by_owner.values()
                           if all(s in PROVED[:5] for s in st))
    fully_proved_all = sum(1 for st in by_owner.values() if all(s in PROVED for s in st))
    partly = sum(1 for st in by_owner.values() if any(s in LOWERED for s in st)) - fully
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
        "lcnf": summarize(rows),
        "lcnf_excluding_pin_tables": summarize([r for r in rows if r["module"] not in PIN_TABLE_MODULES]),
        "source": {
            "census_computational": len(source),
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
        },
        "per_module": per_module,
        "lowered_declarations": [{"name": r["name"], "module": r["module"], "status": r["status"]}
                                 for r in rows if r["status"] in LOWERED],
        "non_rejected_blockers": [{"name": r["name"], "module": r["module"], "status": r["status"]}
                                  for r in rows if r["status"] in ("mutual_cycle", "timeout")],
    }


# ----------------------------------------------------------------------------------------------
# Schema check
# ----------------------------------------------------------------------------------------------

def _nat(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def check_doc(doc: Any) -> list[str]:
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
    if not isinstance(low, list) or len(low) != lc.get("lowered"):
        errors.append("`lowered_declarations` length != lcnf.lowered")
    else:
        names = [r.get("name") for r in low if isinstance(r, dict)]
        if names != sorted(names) or len(set(names)) != len(names):
            errors.append("`lowered_declarations` must be sorted and unique")
        c = Counter(r.get("status") for r in low if isinstance(r, dict))
        if any(c[s] != counts[s] for s in LOWERED):
            errors.append("`lowered_declarations` statuses disagree with `lcnf.counts`")
    nb = doc.get("non_rejected_blockers")
    if not isinstance(nb, list) or len(nb) != counts["mutual_cycle"] + counts["timeout"]:
        errors.append("`non_rejected_blockers` length != mutual_cycle + timeout")
    pm = doc.get("per_module")
    if not isinstance(pm, dict) or len(pm) != (cl or {}).get("modules"):
        errors.append("`per_module` must have one row per closure module")
    else:
        for s in STATUSES:
            if sum(r.get(s, 0) for r in pm.values()) != counts[s]:
                errors.append(f"`per_module` {s} sum != lcnf.counts.{s}")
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
    try:
        census = json.loads(CENSUS_PATH.read_text(encoding="utf-8"))
        if census["scopes"]["exe_closure"]["declarations"]["computational"] != CENSUS_COMPUTATIONAL or \
                census["scopes"]["exe_closure"]["modules"] != (cl or {}).get("modules"):
            errors.append("census exe_closure disagrees with this receipt")
    except (OSError, KeyError, ValueError) as e:
        errors.append(f"census unreadable: {e}")
    return errors


def check_receipt(rc: Any, lowering: dict | None = None) -> list[str]:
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
        par = nb.get("parity") or {}
        if not _nat(par.get("cases")) or par.get("cases", 0) == 0 or par.get("mismatches") != 0:
            errors.append("a built native binary needs parity with cases > 0 and 0 mismatches")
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
    return json.dumps(doc, indent=2, ensure_ascii=False, sort_keys=False) + "\n"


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
        if r["native_build"]["status"] == "blocked":
            r["native_build"]["parity"] = {"cases": 1, "mismatches": 0}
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
        print(f"[h3.4-lowering] OK: {lc['total_declarations']} LCNF decls, counts={lc['counts']}; "
              f"excluding pin tables {ex['total_declarations']} decls, counts={ex['counts']}; "
              f"source fully_lowered={doc['source']['fully_lowered']}/{doc['source']['census_computational']}")
        return 0
    if a.con_leche_dir is None:
        ap.error("--con-leche-dir is required to generate")
    doc = generate(a.con_leche_dir, a.decl_timeout)
    OUTPUT_PATH.write_text(dump(doc), encoding="utf-8")
    errors = check_doc(doc)
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    if errors:
        return 1
    print(f"[h3.4-lowering] wrote {OUTPUT_PATH.relative_to(ROOT_DIR)}: counts={doc['lcnf']['counts']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
