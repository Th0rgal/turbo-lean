#!/usr/bin/env python3
"""H3.1 Slice 1 native differential for recursive / mutual heap ADTs.

Builds `verification/h31-recursive-corpus/H31Rec.lean` through
`lean-native emit-lnir --allow-rc-adt` + `compile-llvm --allow-rc-adt-llvm`, links the
LLVM module with a generated C driver under ASan/UBSan/LSan, and compares every result
against stock Lean (`lean --run`) on the same inputs. Each owned heap argument is also
passed shared (rc = 2) so both the in-place and the copy paths of `isShared` run.

Exit 0 iff every vector agrees and the sanitizers report nothing (leaks included).
"""
from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CORPUS = ROOT / "verification" / "h31-recursive-corpus" / "H31Rec.lean"

# Inputs: (type, Lean term, C expression).
def lst(xs):
    lean, c = "H31Rec.L.nil", "BOX(0)"
    for x in reversed(xs):
        lean, c = f"(H31Rec.L.cons {x} {lean})", f"Lcons({x}ULL, {c})"
    return lean, c

def tree(t):
    if t is None:
        return "H31Rec.T.leaf", "BOX(0)"
    l, v, r = t
    ll, lc = tree(l)
    rl, rc = tree(r)
    return f"(H31Rec.T.node {ll} {v} {rl})", f"Tnode({lc}, {v}ULL, {rc})"

def expr(e):
    k = e[0]
    if k in ("lit", "var"):
        return f"(H31Rec.E.{k} {e[1]})", f"E{k}({e[1]}ULL)"
    if k == "neg":
        a = expr(e[1])
        return f"(H31Rec.E.neg {a[0]})", f"Eneg({a[1]})"
    a, b = expr(e[1]), expr(e[2])
    return f"(H31Rec.E.{k} {a[0]} {b[0]})", f"E{k}({a[1]}, {b[1]})"

def ev(n):  # Ev of value n (n even) / Od (n odd), alternating
    lean, c = ("H31Rec.Ev.zero", "BOX(0)")
    for i in range(n):
        if i % 2 == 0:
            lean, c = f"(H31Rec.Od.succ {lean})", f"Succ({c})"
        else:
            lean, c = f"(H31Rec.Ev.succ {lean})", f"Succ({c})"
    return lean, c

def od1(n):  # Od starting at `one`
    lean, c = "H31Rec.Od.one", "BOX(0)"
    for i in range(n):
        if i % 2 == 0:
            lean, c = f"(H31Rec.Ev.succ {lean})", f"Succ({c})"
        else:
            lean, c = f"(H31Rec.Od.succ {lean})", f"Succ({c})"
    return lean, c

LISTS = [lst(x) for x in ([], [7], [1, 2, 3], [5, 0, 9, 18446744073709551615], list(range(1, 40)))]
TREES = [tree(t) for t in (None, (None, 4, None), ((None, 1, None), 2, ((None, 3, None), 5, None)),
                           (((None, 8, None), 6, None), 7, (None, 9, (None, 10, None))))]
EXPRS = [expr(e) for e in (("lit", 3), ("var", 0), ("add", ("lit", 0), ("var", 1)),
                           ("mul", ("lit", 1), ("add", ("var", 0), ("lit", 4))),
                           ("neg", ("mul", ("add", ("lit", 2), ("var", 0)), ("lit", 7))),
                           ("add", ("neg", ("lit", 1)), ("mul", ("lit", 1), ("lit", 0))))]
EVS = [ev(n) for n in (0, 2, 4, 6)]
ODS = [ev(n) for n in (1, 3, 5)] + [od1(n) for n in (0, 2)]

# (decl, param kinds, borrowed flags, result kind)
DECLS = [
    ("lSum", ["L"], [True], "u64"), ("lLen", ["L"], [True], "u64"), ("lInc", ["L"], [False], "L"),
    ("lBumpHead", ["L"], [False], "L"), ("lPush", ["u64", "L"], [False, False], "L"),
    ("lTail", ["L"], [True], "L"), ("lMax", ["L"], [True], "u64"), ("lDouble", ["L"], [False], "L"),
    ("tSum", ["T"], [True], "u64"), ("tSize", ["T"], [True], "u64"), ("tMirror", ["T"], [False], "T"),
    ("tIncr", ["T"], [False], "T"), ("tLeftmost", ["T"], [True], "u64"),
    ("eEval", ["u64", "E"], [False, True], "u64"), ("eSimp", ["E"], [False], "E"),
    ("eDepth", ["E"], [True], "u64"), ("eSwap", ["E"], [False], "E"),
    ("evVal", ["Ev"], [True], "u64"), ("odVal", ["Od"], [True], "u64"),
]
INPUTS = {"L": LISTS, "T": TREES, "E": EXPRS, "Ev": EVS, "Od": ODS,
          "u64": [("0", "0ULL"), ("5", "5ULL"), ("18446744073709551615", "18446744073709551615ULL")]}

LEAN_SER = r"""
partial def serL : H31Rec.L → String
  | .nil => "n" | .cons h t => s!"c{h} {serL t}"
partial def serT : H31Rec.T → String
  | .leaf => "l" | .node l v r => s!"({serT l} {v} {serT r})"
partial def serE : H31Rec.E → String
  | .lit n => s!"L{n}" | .var i => s!"V{i}" | .add a b => s!"(+ {serE a} {serE b})"
  | .mul a b => s!"(* {serE a} {serE b})" | .neg a => s!"(- {serE a})"
"""

C_PRELUDE = r"""
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u64;
void* lean_alloc_ctor(unsigned, unsigned, unsigned);
void lean_native_dec_obj(void*, u64);
#define BOX(n) ((void*)(uintptr_t)(((n) << 1) | 1))
#define ISBOX(p) (((uintptr_t)(p)) & 1)
static unsigned tagOf(void* o) { return ISBOX(o) ? (unsigned)((uintptr_t)o >> 1) : ((unsigned char*)o)[7]; }
static void** objs(void* o) { return (void**)((char*)o + 8); }
static u64* sc(void* o, unsigned nobj) { return (u64*)((char*)o + 8 + 8 * nobj); }
static void* mk(unsigned tag, unsigned nobj, unsigned ssz) { return lean_alloc_ctor(tag, nobj, ssz); }
static void* Lcons(u64 h, void* t) { void* o = mk(1, 1, 8); objs(o)[0] = t; *sc(o, 1) = h; return o; }
static void* Tnode(void* l, u64 v, void* r) { void* o = mk(1, 2, 8); objs(o)[0] = l; objs(o)[1] = r; *sc(o, 2) = v; return o; }
static void* Elit(u64 n) { void* o = mk(0, 0, 8); *sc(o, 0) = n; return o; }
static void* Evar(u64 n) { void* o = mk(1, 0, 8); *sc(o, 0) = n; return o; }
static void* E2(unsigned t, void* a, void* b) { void* o = mk(t, 2, 0); objs(o)[0] = a; objs(o)[1] = b; return o; }
static void* Eadd(void* a, void* b) { return E2(2, a, b); }
static void* Emul(void* a, void* b) { return E2(3, a, b); }
static void* Eneg(void* a) { void* o = mk(4, 1, 0); objs(o)[0] = a; return o; }
static void* Succ(void* a) { void* o = mk(1, 1, 0); objs(o)[0] = a; return o; }
static void share(void* o) { if (!ISBOX(o)) ++*(int*)o; }
static void rel(void* o) { lean_native_dec_obj(o, 1); }
static void serL(void* o) { while (tagOf(o) == 1) { printf("c%llu ", (unsigned long long)*sc(o, 1)); o = objs(o)[0]; } printf("n"); }
static void serT(void* o) { if (tagOf(o) == 0) { printf("l"); return; } printf("("); serT(objs(o)[0]); printf(" %llu ", (unsigned long long)*sc(o, 2)); serT(objs(o)[1]); printf(")"); }
static void serE(void* o) {
  switch (tagOf(o)) {
  case 0: printf("L%llu", (unsigned long long)*sc(o, 0)); break;
  case 1: printf("V%llu", (unsigned long long)*sc(o, 0)); break;
  case 2: printf("(+ "); serE(objs(o)[0]); printf(" "); serE(objs(o)[1]); printf(")"); break;
  case 3: printf("(* "); serE(objs(o)[0]); printf(" "); serE(objs(o)[1]); printf(")"); break;
  default: printf("(- "); serE(objs(o)[0]); printf(")");
  }
}
"""

def _drop_inc(t: str) -> str:
    return re.sub(r"(%rc_next_\d+ = add nsw i32 %rc_cur_\d+), \d+", r"\1, 0", t)

def _double_dec(t: str) -> str:
    return re.sub(r"^(  call void @lean_native_dec_obj\(.*\))$", r"\1\n\1", t, flags=re.M)

def _wrong_tag(t: str) -> str:
    return re.sub(r"@lean_alloc_ctor\(i32 [1-9]\d*,", "@lean_alloc_ctor(i32 0,", t)

# Seeded native faults: every RC increment dropped, every ctor-object release doubled
# (double free / use-after-free), every non-zero constructor tag written as 0.
MUTANTS = {"dropped-inc": _drop_inc, "double-dec": _double_dec, "wrong-ctor-tag": _wrong_tag}

def vectors():
    for name, kinds, borrowed, res in DECLS:
        combos = [[]]
        for k in kinds:
            combos = [c + [i] for c in combos for i in INPUTS[k]]
        for args in combos:
            heapOwned = [i for i, k in enumerate(kinds) if k != "u64" and not borrowed[i]]
            for shared in ([False, True] if heapOwned else [False]):
                yield name, kinds, borrowed, res, args, shared

_CLANG_PROBE_SRC = (
    "#include <stddef.h>\n"
    "#include <stdio.h>\n"
    "#include <stdint.h>\n"
    "int main(void){return 0;}\n"
)


def _clang_has_headers(clang_bin: str) -> bool:
    try:
        res = subprocess.run(
            [clang_bin, "-x", "c", "-fsyntax-only", "-"],
            input=_CLANG_PROBE_SRC,
            text=True,
            capture_output=True,
            check=False,
        )
        return res.returncode == 0
    except OSError:
        return False


def resolve_clang(requested: str) -> str:
    """Resolve a host clang with usable C standard headers (avoiding elan's bundled clang)."""
    if requested != "clang":
        return requested
    candidates: list[str] = []
    seen: set[str] = set()

    def add(path: str | None) -> None:
        if path and path not in seen:
            seen.add(path)
            candidates.append(path)

    for p in ("/usr/bin/clang", "/usr/bin/clang-19", "/usr/bin/clang-18", "/usr/bin/clang-17"):
        if os.path.isfile(p) and os.access(p, os.X_OK):
            add(p)
    path_dirs = [d for d in os.environ.get("PATH", "").split(os.pathsep) if d and "/.elan/toolchains/" not in d]
    host_path = os.pathsep.join(path_dirs)
    for name in ("clang", "clang-19", "clang-18", "clang-17"):
        add(shutil.which(name, path=host_path))
    add(shutil.which(requested))

    for cand in candidates:
        if _clang_has_headers(cand):
            return cand
    return candidates[0] if candidates else requested


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-native", default=str(ROOT / "lean/.lake/build/bin/lean-native"))
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    ap.add_argument("--workdir", default=None)
    ap.add_argument("--mutate", choices=sorted(MUTANTS), default=None,
                    help="rewrite the emitted LLVM with a seeded fault; the run must then fail")
    ap.add_argument("--self-test", action="store_true",
                    help="clean run must pass and every seeded mutant must be killed")
    a = ap.parse_args()
    clang_bin = resolve_clang(a.clang)
    if a.self_test:
        base = [sys.executable, __file__, "--lean-native", a.lean_native, "--lean", a.lean, "--clang", clang_bin]
        clean = subprocess.run(base).returncode
        survivors = [m for m in sorted(MUTANTS)
                     if subprocess.run(base + ["--mutate", m], stdout=subprocess.DEVNULL,
                                       stderr=subprocess.DEVNULL).returncode == 0]
        print(f"[h31-native] self-test clean_exit={clean} mutants={len(MUTANTS)} "
              f"killed={len(MUTANTS) - len(survivors)} survivors={survivors}")
        return 0 if clean == 0 and not survivors else 1
    wd = pathlib.Path(a.workdir or tempfile.mkdtemp(prefix="h31-native-"))
    wd.mkdir(parents=True, exist_ok=True)
    lnir, ll = wd / "H31Rec.lnir", wd / "H31Rec.ll"
    subprocess.run([a.lean_native, "emit-lnir", "--input", str(CORPUS), "--allow-rc-adt", "-o", str(lnir)], check=True)
    subprocess.run([a.lean_native, "compile-llvm", "--lnir", str(lnir), "--allow-rc-adt-llvm", "-o", str(ll)], check=True)
    if a.mutate:
        text = ll.read_text()
        mutated = MUTANTS[a.mutate](text)
        if mutated == text:
            print(f"[h31-native] mutant {a.mutate} found no site", file=sys.stderr)
            return 2
        ll.write_text(mutated)

    vecs = list(vectors())
    lean_lines, c_lines = [], []
    sym = lambda n: f"l_H31Rec_{n}"
    protos = set()
    for idx, (name, kinds, borrowed, res, args, shared) in enumerate(vecs):
        call = f"H31Rec.{name} " + " ".join(t for t, _ in args)
        ser = {"u64": "toString", "L": "serL", "T": "serT", "E": "serE"}[res]
        serOf = {"u64": "toString", "L": "serL", "T": "serT", "E": "serE", "Ev": "serEv", "Od": "serOd"}
        # A shared argument must be observably unchanged after the call (persistence).
        keep = [(i, k) for i, k in enumerate(kinds) if k in ("L", "T", "E") and shared and not borrowed[i]]
        tail = "".join(f" | {{{serOf[k]} {args[i][0]}}}" for i, k in keep)
        lean_lines.append(f'  IO.println s!"{idx} {{{ser} ({call})}}{tail}"')
        ctys = ["u64" if k == "u64" else "void*" for k in kinds]
        rty = "u64" if res == "u64" else "void*"
        protos.add(f"{rty} {sym(name)}({', '.join(ctys)});")
        body = [f"  {{ /* {name} shared={shared} */"]
        for i, (k, (_, cexpr)) in enumerate(zip(kinds, args)):
            body.append(f"    {'u64' if k == 'u64' else 'void*'} a{i} = {cexpr};")
            if k != "u64" and shared and not borrowed[i]:
                body.append(f"    share(a{i});")
        body.append(f"    {rty} r = {sym(name)}({', '.join(f'a{i}' for i in range(len(kinds)))});")
        if res == "u64":
            body.append(f'    printf("{idx} %llu", (unsigned long long)r);')
        else:
            body.append(f'    printf("{idx} "); ser{res}(r);')
        for i, k in keep:
            body.append(f'    printf(" | "); ser{k}(a{i});')
        body.append('    printf("\\n");')
        if res != "u64":
            body.append("    rel(r);")
        for i, k in enumerate(kinds):
            if k != "u64" and (borrowed[i] or shared):
                body.append(f"    rel(a{i});")
        body.append("  }")
        c_lines.append("\n".join(body))
    leanSrc = CORPUS.read_text() + LEAN_SER + "\ndef main : IO Unit := do\n" + "\n".join(lean_lines) + "\n"
    (wd / "Ref.lean").write_text(leanSrc)
    (wd / "driver.c").write_text(C_PRELUDE + "\n".join(sorted(protos)) + "\nint main(void) {\n" + "\n".join(c_lines) + "\n  return 0;\n}\n")
    ref = subprocess.run([a.lean, "--run", str(wd / "Ref.lean")], capture_output=True, text=True)
    if ref.returncode != 0:
        print(ref.stdout + ref.stderr, file=sys.stderr)
        return 2
    exe = wd / "driver"
    subprocess.run([clang_bin, "-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                    "-Wno-override-module", str(ll), str(wd / "driver.c"), "-o", str(exe)], check=True)
    env = dict(os.environ, ASAN_OPTIONS="detect_leaks=1:halt_on_error=1", UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    nat = subprocess.run([str(exe)], capture_output=True, text=True, env=env)
    refL, natL = ref.stdout.splitlines(), nat.stdout.splitlines()
    mism = [(r, n) for r, n in zip(refL, natL) if r != n]
    sanitizer = nat.returncode != 0 or "Sanitizer" in nat.stderr or "runtime error" in nat.stderr
    decls = sorted({v[0] for v in vecs})
    print(f"[h31-native] decls={len(decls)} vectors={len(vecs)} compared={min(len(refL), len(natL))} "
          f"mismatch={len(mism) + abs(len(refL) - len(natL))} sanitizer_errors={int(sanitizer)} "
          f"exit={nat.returncode} workdir={wd}")
    for r, n in mism[:10]:
        print(f"  ref: {r}\n  nat: {n}")
    if sanitizer:
        print(nat.stderr[-4000:])
    ok = not mism and len(refL) == len(natL) == len(vecs) and not sanitizer
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
