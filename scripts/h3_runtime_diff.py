#!/usr/bin/env python3
"""H3.2-S2 differential harness (docs/H3_RUNTIME_OBJECTS.md §3.2, G3-G5).

Compares the two legs of the §3.2 string-position entries on a pinned corpus:

1. Native leg: a generated C driver links `libleanshared` and calls the real
   `lean_string_utf8_{get,next,extract}` helpers through `lean_native_rt_*`
   forwarders with exactly the `PosSym.cDef` shape.
2. LNIR leg: a generated Lean driver evaluates the same vectors through
   `evalCodeRt` over `withStringPos`-style tables (`PosSym.sem`), i.e. the R1
   evaluation rule on the lowered `call` nodes (`lowerPosCall`).

Both legs print canonical JSON lines keyed by (op, string index, args); the
harness compares them. `--mutants` additionally plants the `mutantTable*`
tables from `LeanNative.Runtime.StringPos` on the LNIR leg and requires each
mutant to disagree with the native leg on at least one vector (killed).

`--self-test` flips one native result and requires the comparator to report
the mismatch.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
CFLAGS = ["-Wall", "-Wextra", "-Werror", "-std=c11"]

STRINGS = ["L\u2203\u2200N", "a\U0001f600", "abc", ""]

# (string index, position) -- native-safe: positions stay inside the object's
# `m_data` read window (byte `len` is the NUL terminator; model and native
# agree on the at-end semantics there).
GET_VECS = [
    (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8),
    (1, 0), (1, 1), (1, 2), (1, 3), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3),
    (3, 0),
]
NEXT_VECS = [
    (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8),
    (1, 0), (1, 1), (1, 2), (1, 5),
    (2, 0), (2, 1), (2, 2), (2, 3),
    (3, 0),
]
# (string index, begin, end) -- end is exclusive, clamped like `String.extract`.
EXTRACT_VECS = [
    (0, 0, 3), (0, 0, 4), (0, 1, 4), (0, 3, 0), (0, 3, 3), (0, 4, 100),
    (0, 2, 100), (0, 4, 5), (0, 4, 7), (0, 7, 8), (0, 0, 1), (0, 2, 6),
    (0, 0, 2),
    (1, 0, 1), (1, 1, 5), (1, 2, 3), (1, 3, 0), (1, 0, 5),
    (2, 0, 3), (2, 1, 2), (2, 2, 0), (2, 3, 3),
    (3, 0, 0), (3, 0, 1),
]

MUTANTS = {
    "next_plus_one": "mutantTableNextPlusOne",
    "get_byte_index": "mutantTableGetByte",
    "extract_swap_be": "mutantTableExtractSwapBE",
}


def lean_prefix() -> Path:
    out = subprocess.run(["lean", "--print-prefix"], cwd=LEAN_DIR, check=True,
                         capture_output=True, text=True)
    return Path(out.stdout.strip())


def c_escaped(s: str) -> str:
    return "".join(ch if ch.isascii() and ch.isprintable() and ch != '"' and ch != "\\"
                   else "".join(f"\\{b:03o}" for b in ch.encode())
                   for ch in s)


def lean_escaped(s: str) -> str:
    return '"' + "".join(ch if ch != '"' and ch != "\\" else "\\" + ch for ch in s) + '"'


NATIVE_C = r"""
#include <lean/lean.h>
#include <stdio.h>
#include <stdint.h>

LEAN_EXPORT uint32_t lean_native_rt_string_utf8_get(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_string_utf8_get(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_next(b_lean_obj_arg a0, b_lean_obj_arg a1) { return lean_string_utf8_next(a0, a1); }
LEAN_EXPORT lean_obj_res lean_native_rt_string_utf8_extract(b_lean_obj_arg a0, b_lean_obj_arg a1, b_lean_obj_arg a2) { return lean_string_utf8_extract(a0, a1, a2); }

void lean_initialize_runtime_module(void);

static const char *STRS[%(nstr)d] = {%(strs)s};

static const size_t GETS[%(nget)d][2] = {%(gets)s};
static const size_t NEXTS[%(nnext)d][2] = {%(nexts)s};
static const size_t EXTS[%(next)d][3] = {%(exts)s};

int main(void) {
  lean_initialize_runtime_module();
  for (size_t si = 0; si < %(nstr)d; si++) {
    lean_obj_res s = lean_mk_string(STRS[si]);
    for (size_t i = 0; i < %(nget)d; i++) {
      if (GETS[i][0] != si) continue;
      size_t p = GETS[i][1];
      uint32_t c = lean_native_rt_string_utf8_get(s, lean_box(p));
      printf("{\"op\":\"utf8_get\",\"si\":%%zu,\"args\":[%%zu],\"result\":%%u}\n", si, p, c);
    }
    for (size_t i = 0; i < %(nnext)d; i++) {
      if (NEXTS[i][0] != si) continue;
      size_t p = NEXTS[i][1];
      lean_obj_res r = lean_native_rt_string_utf8_next(s, lean_box(p));
      printf("{\"op\":\"utf8_next\",\"si\":%%zu,\"args\":[%%zu],\"result\":%%zu}\n",
             si, p, (size_t)r >> 1);
    }
    for (size_t i = 0; i < %(next)d; i++) {
      if (EXTS[i][0] != si) continue;
      size_t b = EXTS[i][1], e = EXTS[i][2];
      lean_obj_res r = lean_native_rt_string_utf8_extract(s, lean_box(b), lean_box(e));
      lean_string_object *so = (lean_string_object *)r;
      printf("{\"op\":\"utf8_extract\",\"si\":%%zu,\"args\":[%%zu,%%zu],\"result\":{\"bytes\":\"", si, b, e);
      for (size_t j = 0; j + 1 < so->m_size; j++)
        printf("%%02x", (unsigned char)so->m_data[j]);
      printf("\"}}\n");
    }
  }
  printf("NATIVE_OK\n");
  return 0;
}
"""


def run_native(td: Path, prefix: Path) -> dict:
    """Compile and run the native C driver; return the parsed results."""
    rows = {
        "gets": ", ".join(f"{{{si}, {p}}}" for si, p in GET_VECS),
        "nexts": ", ".join(f"{{{si}, {p}}}" for si, p in NEXT_VECS),
        "exts": ", ".join(f"{{{si}, {b}, {e}}}" for si, b, e in EXTRACT_VECS),
        "strs": ", ".join(f'"{c_escaped(s)}"' for s in STRINGS),
        "nstr": len(STRINGS), "nget": len(GET_VECS),
        "nnext": len(NEXT_VECS), "next": len(EXTRACT_VECS),
    }
    src = td / "driver.c"
    src.write_text(NATIVE_C % rows)
    exe = td / "driver"
    subprocess.run(["cc", *CFLAGS, f"-I{prefix / 'include'}", str(src),
                    f"-L{prefix / 'lib/lean'}", "-lleanshared",
                    f"-Wl,-rpath,{prefix / 'lib/lean'}", "-o", str(exe)], check=True)
    out = subprocess.run([str(exe)], capture_output=True, text=True, check=True)
    if "NATIVE_OK" not in out.stdout:
        raise RuntimeError("native driver did not complete")
    return parse_results(out.stdout)


LEAN_DRIVER = r"""
import LeanNative.Runtime.NatLowering
import LeanNative.Runtime.StringPos

open LeanNative.IR LeanNative.Runtime LeanNative.Semantics

private def strings : List String := [%(strs)s]

private def getVecs : List (Nat × Nat) := [%(gets)s]
private def nextVecs : List (Nat × Nat) := [%(nexts)s]
private def extVecs : List (Nat × Nat × Nat) := [%(exts)s]

private def bindPos (e : VarEnv) : Nat → List Nat → VarEnv
  | _, [] => e
  | i, p :: rest => bindPos (e.bind i (.u64 (tagSmallWord p))) (i + 1) rest

private def mkEnv (id : Nat) (ps : List Nat) : VarEnv :=
  bindPos (VarEnv.empty.bind 0 (.objPtr id)) 1 ps

private def runGet (tbl : RuntimeTable) (s : String) (p : Nat) : Nat :=
  let (id, h) := HeapState.empty.allocStr s
  match evalCodeRt tbl 8 (mkEnv id [p]) h
      (.letBind 2 .i32 (lowerPosCall .utf8Get [0, 1]) (.ret 2)) with
  | .ok (.u64 w, _) => w.toNat
  | _ => 4294967295

private def runNext (tbl : RuntimeTable) (s : String) (p : Nat) : Nat :=
  let (id, h) := HeapState.empty.allocStr s
  match evalCodeRt tbl 8 (mkEnv id [p]) h
      (.letBind 2 .taggedPtr (lowerPosCall .utf8Next [0, 1]) (.ret 2)) with
  | .ok (.u64 w, _) => untagSmallWord w
  | _ => maxSmallNat .x86_64 + 1

private def hexNibble (n : Nat) : String :=
  String.singleton (if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n))

private def hexByte (b : UInt8) : String :=
  hexNibble (b.toNat / 16) ++ hexNibble (b.toNat %% 16)

private def runExtract (tbl : RuntimeTable) (s : String) (b : Nat) (e : Nat) : String :=
  let (id, h) := HeapState.empty.allocStr s
  match evalCodeRt tbl 8 (mkEnv id [b, e]) h
      (.letBind 3 .objPtr (lowerPosCall .utf8Extract [0, 1, 2]) (.ret 3)) with
  | .ok (.objPtr rid, h') =>
    match h'.readStr rid with
    | .ok s' => (s'.toByteArray.data.foldr (fun x acc => hexByte x ++ acc) "")
    | _ => "<error>"
  | _ => "<error>"

private def strAt (si : Nat) : String := strings.getD si ""

private def lines (tbl : RuntimeTable) : List String :=
  getVecs.map (fun (si, p) =>
    "{\"op\":\"utf8_get\",\"si\":" ++ toString si ++ ",\"args\":[" ++ toString p ++
      "],\"result\":" ++ toString (runGet tbl (strAt si) p) ++ "}") ++
  nextVecs.map (fun (si, p) =>
    "{\"op\":\"utf8_next\",\"si\":" ++ toString si ++ ",\"args\":[" ++ toString p ++
      "],\"result\":" ++ toString (runNext tbl (strAt si) p) ++ "}") ++
  extVecs.map (fun (si, b, e) =>
    "{\"op\":\"utf8_extract\",\"si\":" ++ toString si ++ ",\"args\":[" ++ toString b ++
      "," ++ toString e ++ "],\"result\":{\"bytes\":\"" ++ runExtract tbl (strAt si) b e ++
      "\"}}")

def main : IO Unit := do
  IO.println (String.intercalate "\n" (lines (posRuntimeTable .x86_64)))
  IO.println "SECTION next_plus_one"
  IO.println (String.intercalate "\n" (lines (mutantTableNextPlusOne .x86_64)))
  IO.println "SECTION get_byte_index"
  IO.println (String.intercalate "\n" (lines (mutantTableGetByte .x86_64)))
  IO.println "SECTION extract_swap_be"
  IO.println (String.intercalate "\n" (lines (mutantTableExtractSwapBE .x86_64)))
"""


def run_lnir(td: Path) -> tuple[dict, dict]:
    """Run the generated Lean driver; split into pos-table and mutant results."""
    rows = {
        "strs": ", ".join(lean_escaped(s) for s in STRINGS),
        "gets": ", ".join(f"({si}, {p})" for si, p in GET_VECS),
        "nexts": ", ".join(f"({si}, {p})" for si, p in NEXT_VECS),
        "exts": ", ".join(f"({si}, {b}, {e})" for si, b, e in EXTRACT_VECS),
    }
    src = td / "Driver.lean"
    src.write_text(LEAN_DRIVER % rows)
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    out = subprocess.run(["lake", "env", "lean", "--run", str(src)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    sections: dict[str, list[str]] = {}
    cur = "pos"
    for ln in out.stdout.splitlines():
        if ln.startswith("SECTION "):
            cur = ln.split()[1]
            sections.setdefault(cur, [])
            continue
        sections.setdefault(cur, []).append(ln)
    if "pos" not in sections or set(sections) - {"pos"} != set(MUTANTS):
        raise RuntimeError(f"lnir driver sections wrong: {sorted(sections)}")
    return parse_results("\n".join(sections["pos"])), \
        {name: parse_results("\n".join(sections[name])) for name in MUTANTS}


def parse_results(stdout: str) -> dict:
    """(op, si, args) -> canonical result token."""
    res = {}
    for ln in stdout.splitlines():
        ln = ln.strip()
        if not ln.startswith("{"):
            continue
        rec = json.loads(ln)
        res[(rec["op"], rec["si"], tuple(rec["args"]))] = json.dumps(rec["result"],
                                                                     sort_keys=True)
    return res


def compare(native: dict, lnir: dict) -> list[str]:
    bad = []
    for k in native:
        if k not in lnir:
            bad.append(f"{k}: missing on lnir leg")
        elif native[k] != lnir[k]:
            bad.append(f"{k}: native={native[k]} lnir={lnir[k]}")
    for k in lnir:
        if k not in native:
            bad.append(f"{k}: missing on native leg")
    return bad


def fail(msg: str) -> None:
    print(f"[h3-runtime-diff] FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mutants", action="store_true",
                    help="also plant mutantTable* on the LNIR leg and require kills")
    ap.add_argument("--json", action="store_true", help="print a JSON receipt")
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    prefix = lean_prefix()
    with tempfile.TemporaryDirectory() as td_s:
        td = Path(td_s)
        native = run_native(td, prefix)
        lnir, mutants = run_lnir(td)

    done = []
    if args.self_test:
        flipped = dict(native)
        victim = next(k for k in flipped if k[0] == "utf8_get")
        flipped[victim] = json.dumps(0xDEAD)
        if not compare(flipped, lnir):
            fail("self-test: planted result flip not detected")
        done.append("self-test detected planted flip")

    bad = compare(native, lnir)
    compared = len(native)
    if bad:
        fail(f"{len(bad)} disagreements:\n  " + "\n  ".join(bad[:20]))
    done.append(f"{compared} vectors agree")

    killed, mutant_bad = 0, []
    if args.mutants:
        for name, mres in mutants.items():
            diff = [k for k in native if native[k] != mres.get(k)]
            if diff:
                killed += 1
            else:
                mutant_bad.append(f"{name}: agrees on all {len(native)} vectors")
        if mutant_bad:
            fail("; ".join(mutant_bad))
        done.append(f"mutants killed {killed}/{len(MUTANTS)}")

    receipt = {"leaf": "h3.2-s2", "compared_count": compared, "mismatch_count": 0,
               "mutants_total": len(MUTANTS) if args.mutants else 0,
               "mutants_killed": killed, "legs": {"native": compared, "lnir": compared}}
    print(json.dumps(receipt) if args.json else
          f"[h3-runtime-diff] OK: {compared} vectors agree" +
          (f", mutants killed {killed}/{len(MUTANTS)}" if args.mutants else "") +
          ("; " + ", ".join(done) if done else ""))


if __name__ == "__main__":
    main()
