#!/usr/bin/env python3
"""H3.4 foundation: real pinned con-leche declarations through the real LeanNative pipeline.

No surrogate language, no handwritten oracle. For the blocker-free scalar slice of the census:
  G2  `lean-native eval-lcnf` on the pinned con-leche *source modules*: the frontend's own LCNF
      `.impure` decls, lowered by `RealLCNFBridge`, evaluated by `RealLCNFSemantics`, compared
      against Lean's compiled IR and kernel reduction.
  N   `lean-native compile-llvm` on a thin `@[export]` wrapper that only calls the real decls;
      clang -O2 builds the emitted `.ll` with a small C driver, and its output must equal stock
      Lean (`lean --run`) running the same pinned con-leche code on the same vectors.
      (No sanitizer claim: clang does not instrument a pre-built `.ll` with frontend UBSan, and
      the emitted functions carry no `sanitize_address` attribute.)
  M   Mutants of the *emitted* LLVM IR must change the output (a no-op mutant fails the gate).
The con-leche pin is read from verification/con-leche-bridge/lakefile.toml (single source).
Network boundary: the comparison never touches the network. It resolves, first hit wins, a git
checkout whose HEAD is exactly the pin with no tracked modifications:
  --con-leche-src DIR / $TURBO_CON_LECHE_SRC (an explicit source that fails the check is an error),
  the con-leche-bridge Lake package, the user cache ($XDG_CACHE_HOME/turbo-lean/con-leche-<rev>).
With none, it fails (never skips) and says how to provision. The only fetch is the separate opt-in
`--ensure-source`: it fetches exactly the pin into the user cache, re-checks it and exits.
"""
from __future__ import annotations
import argparse, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULES = {"ConLeche/Kernel/Expr.lean": 7, "ConLeche/Frontend/Scan/Fast.lean": 3}  # min compared decls
U64 = [0, 1, 2, 7, 32766, 32767, 32768, 65535, 65536, 2**32 - 1, 2**32, 12885164043,
       2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1, 0x1234567890ABCDEF]
BYTES = [0, 9, 10, 13, 32, 47, 48, 53, 57, 58, 65, 127, 128, 255]
# (export, C ret, C params, Lean wrapper body, arg kinds)
FNS = [
    ("cl_pack_data", "uint64_t", "uint64_t,uint64_t,uint64_t,uint8_t", "(h b f : UInt64) (lp : UInt8) : UInt64 := ConLeche.packData h b f (lp != 0)", "pack"),
    ("cl_hash_of_data", "uint64_t", "uint64_t", "(w : UInt64) : UInt64 := ConLeche.hashOfData w", "u64"),
    ("cl_bvar_of_data", "uint64_t", "uint64_t", "(w : UInt64) : UInt64 := ConLeche.bvarOfData w", "u64"),
    ("cl_fvar_of_data", "uint64_t", "uint64_t", "(w : UInt64) : UInt64 := ConLeche.fvarOfData w", "u64"),
    ("cl_lp_of_data", "uint8_t", "uint64_t", "(w : UInt64) : UInt8 := if ConLeche.lpOfData w then 1 else 0", "u64"),
    ("cl_hash32", "uint64_t", "uint64_t", "(w : UInt64) : UInt64 := ConLeche.hash32 w", "u64"),
    ("cl_sat_pred", "uint64_t", "uint64_t", "(x : UInt64) : UInt64 := ConLeche.satPred x", "u64"),
    ("cl_is_ws", "uint8_t", "uint8_t", "(c : UInt8) : UInt8 := if ConLeche.Frontend.isWs c then 1 else 0", "u8"),
    ("cl_is_digit", "uint8_t", "uint8_t", "(c : UInt8) : UInt8 := if ConLeche.Frontend.isDigit c then 1 else 0", "u8"),
]
PACK_B = [0, 1, 65535, 2**32 - 1]
# (name, function, regex on that function's body, replacement): each must change observed output.
MUTANTS = [
    ("pack_shl32", "cl_pack_data", r"shl i64 (%\w+), 32\b", r"shl i64 \1, 31"),
    ("pack_shl16", "cl_pack_data", r"shl i64 (%\w+), 16\b", r"shl i64 \1, 17"),
    ("satpred_bound", "cl_sat_pred", r"icmp eq i64 (%\w+), 32767\b", r"icmp eq i64 \1, 32766"),
    ("satpred_sub", "cl_sat_pred", r"sub i64 (%\w+), 1\b", r"add i64 \1, 1"),
    ("digit_upper", "cl_is_digit", r"icmp ule i64 (%\w+), 57\b", r"icmp ule i64 \1, 56"),
    ("digit_lower", "cl_is_digit", r"icmp ule i64 48,", r"icmp ult i64 48,"),
    ("ws_space", "cl_is_ws", r"icmp eq i64 (%\w+), 32\b", r"icmp eq i64 \1, 33"),
    ("hash32_mod", "cl_hash32", r"urem i64 (%\w+), 4294967296\b", r"urem i64 \1, 2147483648"),
    ("fvar_shift", "cl_fvar_of_data", r"lshr i64 (%\w+), 1\b", r"lshr i64 \1, 2"),
    ("fvar_mask", "cl_fvar_of_data", r"urem i64 (%\w+), 32768\b", r"urem i64 \1, 16384"),
]



class Fail(Exception):
    pass


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise Fail(f"{' '.join(map(str, cmd))}\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return r.stdout


def pin() -> str:
    t = (ROOT / "verification/con-leche-bridge/lakefile.toml").read_text()
    m = re.search(r'git = "https://github.com/leanprover/con-leche(?:\.git)?"\s*\nrev = "([0-9a-f]{40})"', t)
    if not m:
        raise Fail("con-leche pin not found in verification/con-leche-bridge/lakefile.toml")
    return m.group(1)


def check_pin(src: Path, rev: str) -> str | None:
    """None if `src` is a clean checkout of exactly `rev`, else the reason it is not."""
    if not (src / ".git").exists():
        return f"{src} is not a git checkout"
    r = subprocess.run(["git", "-C", str(src), "rev-parse", "HEAD"], capture_output=True, text=True)
    if r.returncode != 0 or r.stdout.strip() != rev:
        return f"{src} is at {r.stdout.strip() or '?'}, pin is {rev}"
    r = subprocess.run(["git", "-C", str(src), "status", "--porcelain", "--untracked-files=no"],
                       capture_output=True, text=True)
    if r.returncode != 0 or r.stdout.strip():
        return f"{src} has tracked modifications"
    return None


def cache_dir(rev: str) -> Path:
    base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    return base / "turbo-lean" / f"con-leche-{rev}"


def fetch(dest: Path, rev: str, url: str) -> None:
    tmp = dest.with_name(dest.name + f".tmp{os.getpid()}")
    shutil.rmtree(tmp, ignore_errors=True)
    try:
        run(["git", "init", "-q", str(tmp)])
        run(["git", "-C", str(tmp), "fetch", "-q", "--depth", "1", url, rev])
        run(["git", "-C", str(tmp), "checkout", "-q", "FETCH_HEAD"])
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.rmtree(dest, ignore_errors=True)
        tmp.rename(dest)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


UPSTREAM = "https://github.com/leanprover/con-leche.git"
CLANG_PROBE_C = "#include <stddef.h>\n#include <stdio.h>\n#include <stdint.h>\nint main(void){return 0;}\n"
SYSTEM_CLANG_FALLBACKS = ("/usr/bin/clang-18", "/usr/bin/clang")


def _is_elan_clang(cand: str) -> bool:
    paths = {cand}
    try:
        paths.add(str(Path(cand).resolve()))
    except OSError:
        pass
    return any(".elan/toolchains" in p or "caches/elan" in p for p in paths)


def _clang_probe(cand: str) -> bool:
    try:
        r = subprocess.run([cand, "-x", "c", "-fsyntax-only", "-"],
                           input=CLANG_PROBE_C, capture_output=True, text=True, timeout=15)
        return r.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def resolve_clang(explicit: str | None, path_env: str | None = None,
                  sys_fallbacks: tuple[str, ...] = SYSTEM_CLANG_FALLBACKS,
                  probe=_clang_probe) -> str:
    """Resolve clang: explicit --clang is honored verbatim; otherwise prefer a system clang
    (clang-18, /usr/bin/clang, or non-.elan PATH candidates) that passes a stddef.h/stdio.h probe."""
    if explicit is not None:
        return explicit
    raw_path = os.environ.get("PATH", "") if path_env is None else path_env
    path_dirs = [d for d in raw_path.split(os.pathsep) if d]
    raw: list[str] = [str(Path(d) / "clang-18") for d in path_dirs]
    raw.extend(sys_fallbacks)
    raw.extend(str(Path(d) / "clang") for d in path_dirs)
    seen: set[str] = set()
    preferred: list[str] = []
    elan: list[str] = []
    for cand in raw:
        if cand in seen:
            continue
        seen.add(cand)
        if not (os.path.isfile(cand) and os.access(cand, os.X_OK)):
            continue
        (elan if _is_elan_clang(cand) else preferred).append(cand)
    tried = preferred + elan
    for cand in tried:
        if probe(cand):
            return cand
    raise Fail(f"no working clang found (checked {tried or ['PATH']}; need <stddef.h>/<stdio.h>); pass --clang")


def resolve_source(rev: str, explicit: Path | None, cache: Path, bridge_pkg: Path) -> tuple[Path, str]:
    """The verified pinned checkout for the comparison. Local only: never fetches."""
    if explicit is not None:
        why = check_pin(explicit, rev)
        if why:
            raise Fail(f"--con-leche-src/$TURBO_CON_LECHE_SRC rejected: {why}")
        return explicit, "explicit"
    for src, kind in ((bridge_pkg, "bridge_package"), (cache, "cache")):
        if src.exists() and check_pin(src, rev) is None:
            return src, kind
    raise Fail(f"no clean checkout of con-leche@{rev} in {bridge_pkg} or {cache} (this run never fetches); "
               "provision it with `--ensure-source` (network) or pass --con-leche-src")


def ensure_source(rev: str, cache: Path, url: str = UPSTREAM) -> str:
    """Opt-in provisioning, the only network step: exactly `rev` into the user cache, re-checked."""
    if cache.exists() and check_pin(cache, rev) is None:
        return "cache"
    try:
        fetch(cache, rev, url)
    except Fail as e:
        raise Fail(f"--ensure-source: fetch of con-leche@{rev} failed: {e}") from None
    why = check_pin(cache, rev)
    if why:
        raise Fail(f"--ensure-source: fetched con-leche rejected: {why}")
    return "fetched"


def root_toolchain() -> str:
    return (ROOT / "lean/lean-toolchain").read_text().strip()


def prepare_con_leche_for_toolchain(src: Path, scratch: Path, target_tc: str) -> tuple[Path, dict[str, str]]:
    """Build the two scalar con-leche modules under `target_tc` without mutating `src`.

    When `src`'s own `lean-toolchain` matches `target_tc`, builds directly in `src` (the
    fast path). When `lean-native` has moved to a newer root toolchain (e.g. v4.36.0)
    while `verification/con-leche-bridge` stays pinned on an earlier toolchain (e.g.
    v4.35.0), copies `src` (excluding `.git`/`.lake`) into `scratch`, pins `ELAN_TOOLCHAIN`
    to `target_tc`, and builds the two modules there so `lean-native` reads matching
    `.olean` headers while `src` stays clean and untouched.
    """
    tc_cl = (src / "lean-toolchain").read_text().strip()
    tc_br = (ROOT / "verification/con-leche-bridge/lean-toolchain").read_text().strip()
    if tc_cl != tc_br:
        raise Fail(f"con-leche toolchain {tc_cl} != con-leche-bridge toolchain {tc_br}")
    tc_env = dict(os.environ, ELAN_TOOLCHAIN=target_tc)
    build_env = dict(tc_env, SANDBOXED_ALLOW_RAW_LAKE="1", GIT_ALLOW_PROTOCOL="file")
    if tc_cl == target_tc:
        run(["lake", "build", "ConLeche.Kernel.Expr", "ConLeche.Frontend.Scan.Fast"],
            cwd=src, env=build_env)
        return src, tc_env
    eval_src = scratch / "con-leche-eval"
    shutil.copytree(src, eval_src, ignore=shutil.ignore_patterns(".git", ".lake"))
    (eval_src / "lean-toolchain").write_text(target_tc + "\n", encoding="utf-8")
    run(["lake", "build", "ConLeche.Kernel.Expr", "ConLeche.Frontend.Scan.Fast"],
        cwd=eval_src, env=build_env)
    return eval_src, tc_env


def sources(prefix: str):
    lean = ["import ConLeche.Kernel.Expr", "import ConLeche.Frontend.Scan.Fast", ""]
    lean += [f"@[export {n}] def {prefix}{i} {body}" for i, (n, _, _, body, _) in enumerate(FNS)]
    ref = [f"import {prefix}", f"def vs : List UInt64 := {json.dumps(U64)}", f"def bs : List UInt8 := {json.dumps(BYTES)}",
           f"def ps : List UInt64 := {json.dumps(PACK_B)}", "def main : IO Unit := do", "  for a in vs do"]
    cdecl = ["#include <stdio.h>", "#include <stdint.h>"]
    cdecl += [f"{r} {n}({p});" for n, r, p, _, _ in FNS]
    cmain = ["int main(void){", f"  uint64_t vs[]={{{','.join(f'{v}ULL' for v in U64)}}};",
             f"  uint8_t bs[]={{{','.join(map(str, BYTES))}}};", f"  uint64_t ps[]={{{','.join(f'{v}ULL' for v in PACK_B)}}};",
             "  for(unsigned i=0;i<sizeof vs/8;i++){uint64_t a=vs[i];"]
    for i, (n, _, _, _, k) in enumerate(FNS):
        if k == "u64":
            ref.append(f'    IO.println s!"{n} {{a}} {{{prefix}{i} a}}"')
            cmain.append(f'    printf("{n} %llu %llu\\n",(unsigned long long)a,(unsigned long long){n}(a));')
        elif k == "pack":
            ref.append(f'    for b in ps do IO.println s!"{n} {{a}} {{b}} {{{prefix}{i} a b (a ^^^ b) (UInt8.ofNat (a.toNat % 2))}}"')
            cmain.append(f'    for(int j=0;j<4;j++){{uint64_t b=ps[j]; printf("{n} %llu %llu %llu\\n",(unsigned long long)a,'
                         f'(unsigned long long)b,(unsigned long long){n}(a,b,a^b,(uint8_t)(a%2)));}}')
    ref.append("  for c in bs do")
    cmain.append("  }\n  for(unsigned i=0;i<sizeof bs;i++){uint8_t c=bs[i];")
    for i, (n, _, _, _, k) in enumerate(FNS):
        if k == "u8":
            ref.append(f'    IO.println s!"{n} {{c}} {{{prefix}{i} c}}"')
            cmain.append(f'    printf("{n} %u %u\\n",(unsigned)c,(unsigned){n}(c));')
    cmain.append("  }\n  return 0;\n}")
    return "\n".join(lean) + "\n", "\n".join(ref) + "\n", "\n".join(cdecl + cmain) + "\n"


def mutate(ll: str, fn: str, pat: str, rep: str) -> str:
    m = re.search(rf"^define [^\n]*@{fn}\(.*?^}}", ll, re.S | re.M)
    if not m:
        raise Fail(f"emitted function {fn} not found")
    body, n = re.subn(pat, rep, m.group(0), count=1)
    if n == 0:
        raise Fail(f"mutant pattern {pat!r} is a no-op on @{fn}")
    return ll[:m.start()] + body + ll[m.end():]


def self_test() -> None:
    """Network boundary, network-free: the comparison path fails missing/wrong-pin/dirty with 0 fetches."""
    with tempfile.TemporaryDirectory(prefix="h34-st-") as td:
        t = Path(td)
        g = ["git", "-c", "user.email=t@t", "-c", "user.name=t", "-c", "commit.gpgsign=false"]
        up = t / "up"
        run(["git", "init", "-q", str(up)])
        (up / "f").write_text("a")
        run(g + ["-C", str(up), "add", "f"]); run(g + ["-C", str(up), "commit", "-qm", "a"])
        rev_a = run(["git", "-C", str(up), "rev-parse", "HEAD"]).strip()
        (up / "f").write_text("b")
        run(g + ["-C", str(up), "commit", "-qam", "b"])
        rev_b = run(["git", "-C", str(up), "rev-parse", "HEAD"]).strip()
        none, cache = t / "absent", t / "cache"

        def fails(fn, needle):
            try:
                fn()
            except Fail as e:
                assert needle in str(e), (needle, str(e))
                return
            raise AssertionError(f"expected failure containing {needle!r}")

        global fetch
        real_fetch, fetches = fetch, []
        fetch = lambda *args: (fetches.append(args), real_fetch(*args))[1]
        try:
            # Comparison path: local only, every outcome without a fetch.
            fails(lambda: resolve_source(rev_b, None, cache, none), "never fetches")
            fails(lambda: resolve_source(rev_b, none, cache, none), "not a git checkout")
            assert fetches == []
            # Opt-in provisioning: a missing pin upstream fails, the exact pin is fetched once.
            fails(lambda: ensure_source(rev_b, cache, str(t / "nowhere")), "fetch of con-leche")
            assert ensure_source(rev_b, cache, str(up)) == "fetched" and len(fetches) == 2
            assert ensure_source(rev_b, cache, str(up)) == "cache" and len(fetches) == 2
            n = len(fetches)
            assert resolve_source(rev_b, None, cache, none) == (cache, "cache")
            assert resolve_source(rev_b, None, cache, cache) == (cache, "bridge_package")
            fails(lambda: resolve_source(rev_a, None, cache, none), "never fetches")  # cache at wrong pin
            fails(lambda: resolve_source(rev_a, cache, cache, none), "is at")          # explicit wrong pin
            (cache / "f").write_text("tampered")
            fails(lambda: resolve_source(rev_b, cache, cache, none), "tracked modifications")
            fails(lambda: resolve_source(rev_b, None, cache, none), "never fetches")   # dirty cache unused
            assert len(fetches) == n
            assert ensure_source(rev_b, cache, str(up)) == "fetched"                    # dirty cache replaced
            assert check_pin(cache, rev_b) is None
        finally:
            fetch = real_fetch
        # Default clang resolution: explicit verbatim, skips .elan/toolchains and broken headers.
        assert resolve_clang("/explicit/clang") == "/explicit/clang"
        assert resolve_clang("/x/.elan/toolchains/lean4/bin/clang") == "/x/.elan/toolchains/lean4/bin/clang"
        elan_bin = t / ".elan" / "toolchains" / "lean4" / "bin"
        bad_bin, sys_bin = t / "badbin", t / "sysbin"
        for d, name, body in ((elan_bin, "clang", "#!/bin/sh\nexit 0\n"),
                              (bad_bin, "clang-18", "#!/bin/sh\nexit 1\n"),
                              (sys_bin, "clang", "#!/bin/sh\nexit 0\n")):
            d.mkdir(parents=True, exist_ok=True)
            exe = d / name
            exe.write_text(body)
            exe.chmod(0o755)
        assert resolve_clang(None, path_env=f"{elan_bin}{os.pathsep}{sys_bin}",
                             sys_fallbacks=()) == str(sys_bin / "clang")
        assert resolve_clang(None, path_env=f"{bad_bin}{os.pathsep}{sys_bin}",
                             sys_fallbacks=()) == str(sys_bin / "clang")
        fails(lambda: resolve_clang(None, path_env=str(bad_bin), sys_fallbacks=()), "no working clang")
    for name, fn, pat, rep in MUTANTS:
        assert re.compile(pat) and fn in {f[0] for f in FNS}, name
    toy = "define i64 @a(i64 %x) {\n  %y = shl i64 %x, 32\n}\ndefine i64 @b(i64 %x) {\n  %y = shl i64 %x, 32\n}\n"
    assert mutate(toy, "b", r"shl i64 (%\w+), 32\b", r"shl i64 \1, 31").count(", 31") == 1  # scoped to @b
    assert "@a(i64 %x) {\n  %y = shl i64 %x, 32" in mutate(toy, "b", r"shl i64 (%\w+), 32\b", r"shl i64 \1, 31")
    try:
        mutate(toy, "b", r"urem", "udiv")
        raise AssertionError("no-op mutant accepted")
    except Fail:
        pass
    print(f"[h34] self-test OK: comparison never fetches (missing/wrong pin/dirty fail, 0 fetches); "
          f"--ensure-source fetches exactly the pin; {len(MUTANTS)} mutant specs")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean-native", default=str(ROOT / "lean/.lake/build/bin/lean-native"))
    ap.add_argument("--con-leche-src", type=Path, default=os.environ.get("TURBO_CON_LECHE_SRC") or None,
                    help="clean checkout at exactly the pin (also $TURBO_CON_LECHE_SRC)")
    ap.add_argument("--ensure-source", action="store_true",
                    help="network: fetch exactly the pin into the user cache, verify it and exit (no comparison)")
    ap.add_argument("--clang", default=None,
                    help="C/LLVM compiler (default: auto-detect system clang with <stddef.h>/<stdio.h>)")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    if a.self_test:
        self_test()
        return 0
    rev = pin()
    if a.ensure_source:
        print(f"[h34] con-leche@{rev} {ensure_source(rev, cache_dir(rev))}: {cache_dir(rev)}")
        return 0
    clang = resolve_clang(a.clang)
    ln = Path(a.lean_native).expanduser().resolve()  # before any cwd change
    if not os.access(ln, os.X_OK):
        raise Fail(f"lean-native not executable: {ln}")
    explicit = Path(a.con_leche_src).expanduser().resolve() if a.con_leche_src else None
    src, src_kind = resolve_source(rev, explicit, cache_dir(rev),
                                   ROOT / "verification/con-leche-bridge/.lake/packages/con-leche")
    target_tc = root_toolchain()
    with tempfile.TemporaryDirectory(prefix="h34-") as td:
        w = Path(td)
        eval_src, tc_env = prepare_con_leche_for_toolchain(src, w, target_tc)
        lean_bin = Path(run(["lean", "--print-prefix"], cwd=eval_src, env=tc_env).strip()) / "bin" / "lean"
        version = run([str(lean_bin), "--version"], env=tc_env).strip()
        sysroot = run([str(lean_bin), "--print-prefix"], env=tc_env).strip()
        lp = f"{sysroot}/lib/lean:{eval_src}/.lake/build/lib/lean"
        report = {"con_leche_rev": rev, "con_leche_source": src_kind, "lean": version,
                  "lean_native": str(ln), "clang": run([clang, "--version"]).splitlines()[0],
                  "g2": {}, "native": {}, "mutants": {}}
        for mod, need in MODULES.items():  # G2 on the real source modules
            d = json.loads(run([str(ln), "eval-lcnf", "--json", mod], cwd=eval_src, env=tc_env))
            report["g2"][mod] = {k: d[k] for k in ("compared_count", "mismatch_count", "skipped_count", "verdict")}
            report["g2"][mod]["compared"] = sorted(d["decl_references"])
            if d["verdict"] != "pass" or d["mismatch_count"] or d["compared_count"] < need:
                raise Fail(f"eval-lcnf on {mod}: {report['g2'][mod]}")
        wl, rl, hc = sources("ClH34W")
        (w / "ClH34W.lean").write_text(wl); (w / "ref.lean").write_text(rl); (w / "h.c").write_text(hc)
        env = dict(tc_env, LEAN_PATH=lp)
        run([str(lean_bin), "-o", "ClH34W.olean", "ClH34W.lean"], env=env, cwd=w)
        ref = run([str(lean_bin), "--run", "ref.lean"], env=dict(env, LEAN_PATH=f"{lp}:{w}"), cwd=w)
        run([str(ln), "compile-llvm", "--input", "ClH34W.lean", "-o", "cl.ll"], env=env, cwd=w)
        ll = (w / "cl.ll").read_text()

        def native(ll_path: Path) -> str:
            exe = w / "nat"
            run([clang, "-O2", "-Wno-override-module", str(w / "h.c"), str(ll_path), "-o", str(exe)])
            return run([str(exe)])

        out = native(w / "cl.ll")
        report["native"] = {"lines": len(ref.splitlines()), "match": out == ref}
        if out != ref:
            raise Fail("native output of emitted LLVM differs from stock Lean")
        for name, fn, pat, rep in MUTANTS:
            (w / "m.ll").write_text(mutate(ll, fn, pat, rep))
            killed = native(w / "m.ll") != ref
            report["mutants"][name] = "killed" if killed else "survived"
            if not killed:
                raise Fail(f"emitted-IR mutant {name} survived")
    print(json.dumps(report, indent=1) if a.json else
          f"[h34] PASS con-leche@{rev[:8]} ({src_kind}), {version}: G2 "
          f"{sum(v['compared_count'] for v in report['g2'].values())} real decls; native "
          f"{report['native']['lines']} lines == stock Lean; {len(MUTANTS)}/{len(MUTANTS)} emitted-IR mutants killed")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Fail as e:
        print(f"[h34] FAIL: {e}", file=sys.stderr)
        sys.exit(1)
