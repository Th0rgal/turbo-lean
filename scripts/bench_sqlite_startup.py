"""Run on Linux: python3 scripts/bench_sqlite_startup.py BASE_CLI CANDIDATE_CLI > runs.jsonl.

Use separate cargo build --locked -p turbo-lean --bin turbo-lean binaries
(CARGO_PROFILE_DEV_DEBUG=0). This exercises startup, not proof throughput.
"""

import hashlib
import json
import os
import pathlib
import platform
import select
import sqlite3
import subprocess
import sys
import tempfile
import time

WORKERS = 16
ROUNDS = 20
LAUNCH = '''import os,sys
os.write(int(sys.argv[1]), b'r')
os.read(int(sys.argv[2]), 1)
os.execv(sys.argv[3], sys.argv[3:])'''


def burst(binary, directory, condition):
    root = directory / 'cache'
    command = [str(binary), '--cache-dir', str(root), '--no-daemon', '--no-telemetry', '--json', 'status']
    database = root / 'state.db'
    if condition == 'warm':
        subprocess.run(command, cwd=directory, check=True, stdout=subprocess.PIPE, timeout=30)
        if database.stat().st_size == 0:
            raise RuntimeError('warm-up did not initialize database')
    elif condition == 'interrupted':
        root.mkdir(mode=0o700)
        database.touch(mode=0o600)
    elif condition != 'fresh' or database.exists():
        raise ValueError('invalid initial state')
    ready, signal = os.pipe()
    gate, release = os.pipe()
    children = []
    outcomes = []
    try:
        for worker in range(WORKERS):
            children.append(subprocess.Popen(
                [sys.executable, '-c', LAUNCH, str(signal), str(gate), *command],
                pass_fds=(signal, gate), cwd=directory, stdout=subprocess.PIPE, stderr=subprocess.PIPE))
        for worker in range(WORKERS):
            if not select.select([ready], [], [], 30)[0] or os.read(ready, 1) != b'r':
                raise TimeoutError('worker failed to reach launch barrier')
        start = time.monotonic_ns()
        os.write(release, b'x' * WORKERS)
        for child in children:
            stdout, stderr = child.communicate(timeout=45)
            if child.returncode == 0:
                report = json.loads(stdout)
                if report['cache_root'] != str(root) or report['total_actions'] != 0:
                    raise RuntimeError('unexpected cache state')
            outcomes.append([child.returncode, stderr.decode(errors='replace')])
        elapsed = (time.monotonic_ns() - start) / 1e6
    finally:
        for descriptor in (ready, signal, gate, release):
            os.close(descriptor)
        for child in children:
            if child.poll() is None:
                child.kill()
                child.wait()
    connection = sqlite3.connect(database.as_uri() + '?mode=ro', uri=True)
    try:
        integrity = connection.execute('PRAGMA integrity_check').fetchall()
        version = connection.execute('PRAGMA user_version').fetchone()[0]
        if integrity != [('ok',)] or version != 8:
            raise RuntimeError((integrity, version))
    finally:
        connection.close()
    failures = [message for code, message in outcomes if code]
    locks = sum('Error code 5:' in message for message in failures)
    return dict(elapsed_ms=elapsed, outcomes=outcomes, failures=len(failures), locks=locks,
                integrity='ok', schema_version=version)


if __name__ == '__main__':
    binaries = [pathlib.Path(name).resolve(strict=True) for name in sys.argv[1:]]
    if len(binaries) != 2:
        sys.exit(__doc__)
    hashes = [hashlib.sha256(binary.read_bytes()).hexdigest() for binary in binaries]
    print(json.dumps(dict(sha256=hashes, workers=WORKERS, rounds=ROUNDS,
                          platform=platform.platform(), affinity=len(os.sched_getaffinity(0)),
                          method='status CLI, template permitted')), flush=True)
    for conditions in [('fresh', 'warm'), ('interrupted',)]:
        for pair in range(ROUNDS):
            for condition in conditions:
                for arm in ([0, 1] if pair % 2 == 0 else [1, 0]):
                    with tempfile.TemporaryDirectory() as directory:
                        result = burst(binaries[arm], pathlib.Path(directory).resolve(), condition)
                        print(json.dumps(dict(pair=pair, condition=condition, arm=arm, **result)), flush=True)
