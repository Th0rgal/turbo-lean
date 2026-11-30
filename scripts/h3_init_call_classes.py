#!/usr/bin/env python3
"""H3.2-X Gate 2: `benchmarks/h3_init_call_classes.json` (docs/H3_RUNTIME_OBJECTS.md §3.4).

Every constant outside `con-leche` reachable from the `exe_closure` (the `Main` import closure of
the pinned `con-leche` commit) through the LCNF call graph, with its H3.2-X class and reason, as
computed by `LeanNative.Runtime.initReasonOf` (the classifier the bridge uses) in
`scripts/h3_init_call_classes.lean`.

Usage:
  python3 scripts/h3_init_call_classes.py --check                       # offline schema check
  python3 scripts/h3_init_call_classes.py --con-leche-dir DIR           # regenerate (DIR built: lake build +Main)
  python3 scripts/h3_init_call_classes.py --check --con-leche-dir DIR   # schema + exact recompute
  python3 scripts/h3_init_call_classes.py --self-test
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
OUTPUT_PATH = ROOT_DIR / "benchmarks" / "h3_init_call_classes.json"
GENERATOR = ROOT_DIR / "scripts" / "h3_init_call_classes.lean"

SCHEMA_VERSION = 1
HORIZON_STEP = "H3.2-X"
PINNED_CON_LECHE_REV = "501589f5680d9599dee1bcef30a420bc8924c490"
PINNED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
CLASSES = ("tableEntry", "leanBody", "unsupported")
# The reason grammar of `LeanNative.Runtime.InitReason.tag`, with the class each reason implies.
REASONS = (
    (re.compile(r"runtime_table:lean_[a-z0-9_]+"), "tableEntry"),
    (re.compile(r"lean_body"), "leanBody"),
    (re.compile(r"not_in_env"), "unsupported"),
    (re.compile(r"implemented_by:\S+"), "unsupported"),
    (re.compile(r"extern_not_in_table:\S+"), "unsupported"),
    (re.compile(r"extern_no_c_symbol"), "unsupported"),
    (re.compile(r"extern_sym_without_attr"), "unsupported"),
    (re.compile(r"no_lcnf"), "unsupported"),
)
# Ground truth at v4.35.0, checked against the environment by `Tests/H3InitClassTests.lean`.
EXPECTED_ROWS = {
    "Nat.add": ("tableEntry", "runtime_table:lean_nat_add"),
    "IO.println": ("leanBody", "lean_body"),
    "Array.push": ("tableEntry", "runtime_table:lean_array_push"),
}
# Census qualifiers (§1.1) that must each have at least one row.
QUALIFIERS = ("Std", "List", "IO", "Nat", "USize", "System", "Array", "Lean", "String", "ByteArray")


def reason_class(reason: str) -> str | None:
    for pat, cls in REASONS:
        if pat.fullmatch(reason):
            return cls
    return None


def check_doc(doc: Any) -> list[str]:
    if not isinstance(doc, dict):
        return [f"top level must be an object, got {type(doc).__name__}"]
    errors: list[str] = []
    expect = {"schema_version": SCHEMA_VERSION, "horizon_step": HORIZON_STEP}
    for k, v in expect.items():
        if doc.get(k) != v:
            errors.append(f"`{k}` is {doc.get(k)!r}, expected {v!r}")
    cl = doc.get("con_leche")
    if not isinstance(cl, dict) or cl.get("rev") != PINNED_CON_LECHE_REV or cl.get("toolchain") != PINNED_TOOLCHAIN \
            or cl.get("scope") != "exe_closure":
        errors.append(f"`con_leche` must pin rev={PINNED_CON_LECHE_REV}, toolchain={PINNED_TOOLCHAIN}, scope=exe_closure")
    for k in ("roots", "constructors_skipped"):
        v = doc.get(k)
        if isinstance(v, bool) or not isinstance(v, int) or v <= 0:
            errors.append(f"`{k}` must be a positive integer, got {v!r}")
    rows = doc.get("constants")
    if not isinstance(rows, list) or not rows:
        return errors + ["`constants` must be a non-empty list"]
    names: list[str] = []
    counts = {c: 0 for c in CLASSES}
    for i, r in enumerate(rows):
        if not isinstance(r, dict) or set(r) != {"c", "module", "class", "reason"} \
                or not all(isinstance(r[k], str) and r[k] for k in r):
            errors.append(f"constants[{i}] must be {{c, module, class, reason}} non-empty strings: {r!r}")
            continue
        if r["class"] not in CLASSES:
            errors.append(f"constants[{i}] `{r['c']}`: unknown class {r['class']!r}")
            continue
        rc = reason_class(r["reason"])
        if rc is None:
            errors.append(f"constants[{i}] `{r['c']}`: reason {r['reason']!r} is outside the InitReason grammar")
        elif rc != r["class"]:
            errors.append(f"constants[{i}] `{r['c']}`: reason {r['reason']!r} implies {rc}, row says {r['class']}")
        if r["module"] == "Main" or r["module"].startswith("ConLeche"):
            errors.append(f"constants[{i}] `{r['c']}` is a con-leche constant (module {r['module']})")
        names.append(r["c"])
        counts[r["class"]] += 1
    if names != sorted(names) or len(set(names)) != len(names):
        errors.append("`constants` must be sorted by `c` with no duplicates")
    by_name = {r["c"]: r for r in rows if isinstance(r, dict) and "c" in r}
    for c, (cls, reason) in EXPECTED_ROWS.items():
        r = by_name.get(c)
        if r is None or (r.get("class"), r.get("reason")) != (cls, reason):
            errors.append(f"`{c}` must be ({cls}, {reason}), got {r!r}")
    for q in QUALIFIERS:
        if not any(n.split(".")[0] == q for n in names):
            errors.append(f"no row for census qualifier `{q}`")
    if doc.get("counts") != counts:
        errors.append(f"`counts` is {doc.get('counts')!r}, rows give {counts!r}")
    return errors


def generate(con_leche_dir: Path) -> dict:
    lib = con_leche_dir / ".lake" / "build" / "lib" / "lean"
    if not (lib / "Main.olean").is_file():
        raise SystemExit(f"{lib}/Main.olean missing: run `lake build +Main` in {con_leche_dir}")
    res = subprocess.run(
        ["lake", "env", "sh", "-c", f'LEAN_PATH="{lib}:$LEAN_PATH" exec lean --run "{GENERATOR}"'],
        cwd=ROOT_DIR / "lean", capture_output=True, text=True, timeout=1800,
        env={**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"},
    )
    if res.returncode != 0:
        raise SystemExit(f"generator exited {res.returncode}: {res.stderr.strip()}")
    raw = json.loads(res.stdout)
    rows = raw["constants"]
    counts = {c: sum(1 for r in rows if r["class"] == c) for c in CLASSES}
    return {
        "schema_version": SCHEMA_VERSION,
        "horizon_step": HORIZON_STEP,
        "method": "lcnf-call-graph-v1: roots = con-leche decls with mono/base LCNF in the `Main` closure; "
                  "walk continues through leanBody callees; constructors are allocations, not calls",
        "classifier": "LeanNative.Runtime.initReasonOf (lean/LeanNative/Runtime/InitCalls.lean)",
        "con_leche": {"rev": PINNED_CON_LECHE_REV, "toolchain": PINNED_TOOLCHAIN, "scope": "exe_closure",
                      "exe_root_module": "Main"},
        "roots": raw["roots"],
        "constructors_skipped": raw["constructors_skipped"],
        "counts": counts,
        "constants": rows,
    }


def dump(doc: dict) -> str:
    head = {k: v for k, v in doc.items() if k != "constants"}
    body = ",\n".join("    " + json.dumps(r, ensure_ascii=False) for r in doc["constants"])
    text = json.dumps(head, indent=2, ensure_ascii=False)
    return text[:-2] + ',\n  "constants": [\n' + body + "\n  ]\n}\n"


class SelfTest(unittest.TestCase):
    def good(self) -> dict:
        return json.loads(OUTPUT_PATH.read_text(encoding="utf-8"))

    def test_committed_passes(self):
        self.assertEqual(check_doc(self.good()), [])

    def test_unknown_class_fails(self):
        d = self.good(); d["constants"][0]["class"] = "maybe"
        self.assertTrue(check_doc(d))

    def test_reason_class_mismatch_fails(self):
        d = self.good()
        r = next(r for r in d["constants"] if r["c"] == "IO.println")
        r["reason"] = "implemented_by:IO.printlnImpl"
        self.assertTrue(any("implies unsupported" in e for e in check_doc(d)))

    def test_implemented_by_as_lean_body_fails(self):
        # The §3.4 mutant, at the JSON level.
        d = self.good()
        r = d["constants"][0]; r["class"], r["reason"] = "leanBody", "implemented_by:X"
        self.assertTrue(check_doc(d))

    def test_counts_drift_fails(self):
        d = self.good(); d["counts"]["leanBody"] += 1
        self.assertTrue(any("counts" in e for e in check_doc(d)))

    def test_unsorted_fails(self):
        d = self.good(); d["constants"].reverse()
        self.assertTrue(any("sorted" in e for e in check_doc(d)))

    def test_missing_field_fails(self):
        d = self.good(); del d["constants"][0]["reason"]
        self.assertTrue(check_doc(d))

    def test_con_leche_row_fails(self):
        d = self.good(); d["constants"][0]["module"] = "ConLeche.Kernel"
        self.assertTrue(any("con-leche constant" in e for e in check_doc(d)))

    def test_wrong_pin_fails(self):
        d = self.good(); d["con_leche"]["rev"] = "0" * 40
        self.assertTrue(check_doc(d))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--con-leche-dir", type=Path)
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
        if a.con_leche_dir is not None and not errors:
            fresh = generate(a.con_leche_dir)
            if dump(fresh) != OUTPUT_PATH.read_text(encoding="utf-8"):
                errors.append(f"{OUTPUT_PATH.relative_to(ROOT_DIR)} differs from a fresh recompute")
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        if errors:
            return 1
        print(f"[h3-init-classes] OK: {len(doc['constants'])} constants, counts={doc['counts']}")
        return 0
    if a.con_leche_dir is None:
        ap.error("--con-leche-dir is required to generate")
    doc = generate(a.con_leche_dir)
    errors = check_doc(doc)
    for e in errors:
        print(f"FAIL: {e}", file=sys.stderr)
    if errors:
        return 1
    OUTPUT_PATH.write_text(dump(doc), encoding="utf-8")
    print(f"[h3-init-classes] wrote {OUTPUT_PATH.relative_to(ROOT_DIR)}: counts={doc['counts']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
