#!/usr/bin/env python3
"""H3.5 accelerator keep/delete measurement. Python standard library only.

For each mode, `lean-native-core calibrate-cost --emit-accel-harness DIR MODE` emits the canonical
module after the default pipeline (`b_`) and after the default pipeline plus the certified
accelerator pass for catalog rule MODE (`o_`); `aa` emits the same module twice (A/A control).
The harness interleaves variants with a rotating order per trial (paired trials) and checks
output parity on 2 x 128 seeds before timing. A pass is kept only if its paired median
speedup exceeds the A/A noise band on some kernel without slowing another kernel beyond it, and
its machine code differs from the base.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import re
import statistics
import subprocess
import tempfile

from bench_rust_parity import CORE, ENV, ROOT, RUST

MODES = ['aa', 'fma_split', 'deep_local']


def run(args, **kw):
    return subprocess.check_output(list(map(str, args)), text=True, cwd=ROOT, env=ENV, **kw)


def build(tmp, mode):
    run([CORE, 'calibrate-cost', '--emit-accel-harness', tmp, mode])
    rs = tmp / 'kernels.rs'
    rs.write_text(RUST)
    lib = tmp / 'rust.a'
    run(['rustc', '-C', 'opt-level=3', '-C', 'target-cpu=native', '--crate-type=staticlib', rs, '-o', lib])
    asm = {}
    for pfx in ['b_', 'o_']:
        obj = tmp / f'{pfx}module.o'
        run(['clang', '-O3', '-march=native', '-Wno-override-module', '-c', tmp / f'{pfx}module.ll', '-o', obj])
        text = run(['objdump', '-d', '--no-show-raw-insn', '--no-addresses', obj])
        # Strip the variant prefix so identical code compares equal.
        asm[pfx] = re.sub(r'\b[bo]_', 'X_', text.split('\n', 3)[-1])
    # Time only the 8 canonical LNIR kernels the accelerator pass can touch. The three feature
    # kernels (d5/d1/d2) are hand-written C/runtime paths, identical in both variants, and d5_heap
    # currently crashes in lean_native_dec_obj independent of this pass (see the JSON note).
    harness = tmp / 'harness.c'
    src = harness.read_text()
    if 'count=PAIRED?11:8' not in src:
        raise RuntimeError('harness layout changed')
    harness.write_text(src.replace('count=PAIRED?11:8', 'count=8'))
    exe = tmp / 'bench'
    run(['clang', '-O3', '-march=native', '-Wno-override-module', tmp / 'harness.c',
         *sorted(tmp.glob('*.ll')), lib, '-ldl', '-lpthread', '-lm', '-o', exe])
    ll = {p: re.sub(r'\b[bo]_', 'X_', (tmp / f'{p}module.ll').read_text()) for p in ['b_', 'o_']}
    ir_diff = [l for l in set(ll['b_'].splitlines()) ^ set(ll['o_'].splitlines())]
    return exe, {
        'llvm_ir_identical': ll['b_'] == ll['o_'],
        'llvm_ir_changed_lines': len(ir_diff),
        'machine_code_identical': asm['b_'] == asm['o_'],
        'machine_code_sha256': {p: hashlib.sha256(a.encode()).hexdigest() for p, a in asm.items()},
    }


def measure(exe, trials, names):
    samples = {}
    for line in run([exe, trials]).splitlines():
        t, k, v, ns, _ = map(int, line.split())
        samples.setdefault((k, v), {})[t] = ns / 2000
    rows = {}
    for k, name in enumerate(names):
        b, o = samples[k, 1], samples[k, 2]
        ratios = [b[t] / o[t] for t in sorted(b)]  # >1: accelerated variant faster
        rows[name] = {'base_median_ns': statistics.median(b.values()),
                      'accel_median_ns': statistics.median(o.values()),
                      'paired_speedup_median': statistics.median(ratios),
                      'paired_speedup_min': min(ratios), 'paired_speedup_max': max(ratios)}
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=15)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    if args.trials < 7:
        parser.error('at least seven trials required')
    result = {'commit': run(['git', 'rev-parse', 'HEAD']).strip(), 'trials': args.trials,
              'kernel': platform.platform(), 'cpu': run(['lscpu']).split('\n')[7:8],
              'clang': run(['clang', '--version']).splitlines()[0], 'modes': {}}
    for mode in MODES:
        with tempfile.TemporaryDirectory(prefix=f'h35-{mode}-') as d:
            exe, diff = build(Path(d), mode)
            names = json.loads((Path(d) / 'names.json').read_text())[:8]
            result['modes'][mode] = {'diff': diff, 'kernels': measure(exe, args.trials, names)}
    aa = result['modes']['aa']['kernels']
    noise = max(abs(r['paired_speedup_median'] - 1) for r in aa.values())
    result['aa_noise_band'] = noise
    for mode in MODES[1:]:
        m = result['modes'][mode]
        sp = [r['paired_speedup_median'] for r in m['kernels'].values()]
        wins = [n for n, r in m['kernels'].items() if r['paired_speedup_median'] > 1 + noise]
        losses = [n for n, r in m['kernels'].items() if r['paired_speedup_median'] < 1 - noise]
        keep = bool(wins) and not losses and not m['diff']['machine_code_identical']
        m['verdict'] = {'keep': keep, 'wins_beyond_aa': wins, 'losses_beyond_aa': losses,
                        'geomean_speedup': statistics.geometric_mean(sp)}
    text = json.dumps(result, indent=2)
    if args.json:
        args.json.write_text(text + '\n')
    print(text)


if __name__ == '__main__':
    main()
