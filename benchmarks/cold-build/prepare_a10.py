"""Generate a corrected A10 runner from the frozen A10 receipt, without running it."""
import argparse
import hashlib
from pathlib import Path
import tarfile

RUNNER_SHA = "5453ab53519cc42f8d8cf386cebdbfff3054d3cce2045ae1592cdd6ac1a1becd"
CHECK = '''
# Both domains use the same path sets. See EXP-A10.md for independent derivation.
PUBLICATION_SHA = {
    "B": "5ec6724888e96f7a096d6f1c30b25d8970119ef481d4d562375ce98b589d6b70",
    "C": "fde07865c044e05c390da7539ad334381e424895522aea3ddfff7344b209fad5",
}


def check_publications(corpus, arm, rows):
    domain = "trusted" if arm in AUDIT else "local_unaudited"
    paths = set()
    keys = set()
    for authority, status, key, path in rows:
        if authority != domain or status != "completed":
            raise ValueError(f"{path}: unexpected {authority}/{status}, expected {domain}/completed")
        if not re.fullmatch("[a-f0-9]{64}", key) or key in keys:
            raise ValueError(f"{path}: invalid or duplicate publication key")
        if not path or "\\n" in path or path in paths:
            raise ValueError(f"invalid or duplicate publication path {path!r}")
        keys.add(key)
        paths.add(path)
    digest = hashlib.sha256("\\n".join(sorted(paths)).encode()).hexdigest()
    if len(paths) != EXPECTED[corpus][3] or digest != PUBLICATION_SHA[corpus]:
        raise ValueError(f"{corpus}/{arm}: unexpected publication set ({len(paths)} paths, {digest})")


'''


def prepare(archive):
    with tarfile.open(archive) as receipt:
        source = receipt.extractfile("./run.py").read()
    if hashlib.sha256(source).hexdigest() != RUNNER_SHA:
        raise ValueError("unexpected A10 runner revision")
    code = source.decode().replace("(189, 189, 0, 188)", "(189, 189, 0, 186)")
    code = code.replace("def attest(meta):", CHECK + "def attest(meta):")
    call = '    check_publications(meta["corpus"], meta["arm"], meta["store"]["publications"])'
    marker = '    if tuple(meta.get(x) for x in ("compiled", "cached", "reused"))'
    if code.count(marker) != 1:
        raise ValueError("missing Turbo attestation site")
    code = code.replace(marker, call + "\n" + marker)
    compile(code, "run.py", "exec")
    return code


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    runner = prepare(args.archive)
    with args.output.open("x") as out:
        out.write(runner)
