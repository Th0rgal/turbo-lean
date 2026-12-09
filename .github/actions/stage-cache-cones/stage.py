"""Use the producing compiler's own cache-key calculation for older Lean projects."""
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def inventory(pack):
    with pack.open("rb") as stream:
        if stream.read(8) not in (b"TLPK\0\0\0\2", b"TLPK\0\0\0\3"):
            raise ValueError(f"Unknown portable pack format: {pack}")
        size, = struct.unpack("<Q", stream.read(8))
        if size > 256 * 1024**2 or size + 16 > pack.stat().st_size:
            raise ValueError(f"Invalid pack manifest length: {size}")
        manifest = json.loads(stream.read(size))
    actions = set()
    for action in manifest["actions"]:
        key = action["action_key"]
        if action["trust_domain"] != "trusted":
            raise ValueError("Producer included an untrusted action")
        if action["kind"] != "module_unit" or not re.fullmatch("[0-9a-f]{64}", key):
            raise ValueError(f"Expected a scoped module action, received {action['kind']}")
        actions.add(key)
    replays = {entry["artifact_digest"] for entry in manifest.get("replayed_oleans", [])}
    return actions, replays


def main():
    producer = Path(os.environ["CACHE_PRODUCER"])
    if not producer.is_absolute():
        raise ValueError("CACHE_PRODUCER must be the absolute path of the pinned verifier")
    project = Path(os.environ["CACHE_PROJECT"]).resolve(strict=True)
    stage = Path(os.environ["CACHE_STAGE"]).resolve()
    stage.mkdir(parents=True, exist_ok=True)
    targets = list(dict.fromkeys(t.strip() for t in os.environ["CACHE_TARGETS"].splitlines() if t.strip()))
    if not targets:
        raise ValueError("Provide at least one target")

    def git(*args):
        return subprocess.check_output(["git", "-C", project, "rev-parse", *args], text=True).strip()

    with tempfile.TemporaryDirectory(dir=stage) as scratch:
        tmp = Path(scratch)
        packs = []
        actions, replays = set(), set()
        for i, target in enumerate(targets):
            pack = tmp / f"cone-{i}.tlpack"
            subprocess.run([producer, "--no-daemon", "export", "-o", pack,
                            "--project-dir", project, f"--cone={target}"], check=True, cwd=project)
            cone_actions, cone_replays = inventory(pack)
            actions.update(cone_actions)
            replays.update(cone_replays)
            packs.append(pack)
        if not actions:
            raise ValueError("Selected targets have no trusted portable module actions")

        merged = packs[0]
        if len(packs) > 1:
            # Combine only these scoped inputs in a new private store. Check the exported
            # inventory again before handing a pack to the publishing job.
            cli = [producer, "--no-daemon", "--cache-dir", tmp / "store"]
            for pack in packs:
                subprocess.run([*cli, "import", pack, "--allow-unattested-trusted"], check=True, cwd=tmp)
            merged = tmp / "merged.tlpack"
            subprocess.run([*cli, "export", "-o", merged], check=True, cwd=tmp)
            merged_actions, merged_replays = inventory(merged)
            if merged_actions != actions or not merged_replays.issubset(replays):
                raise ValueError("Merged cache inventory differs from the selected cones")
            # Older verifiers may intentionally omit replay receipts on import.
            replays = merged_replays

        scope = {"repo": os.environ["GITHUB_REPOSITORY"], "commit": git("HEAD"),
                 "tree": git("HEAD^{tree}"), "project": git("--show-prefix"),
                 "actions": sorted(actions), "replay_digests": sorted(replays)}
        receipt = tmp / "scope.json"
        receipt.write_text(json.dumps(scope) + "\n")
        merged.replace(stage / "cache.tlpack")
        receipt.replace(stage / "scope.json")
        print(f"Staged {len(actions)} trusted module actions across {len(targets)} targets")


if __name__ == "__main__":
    main()
