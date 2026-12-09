"""Use the producing compiler's own cache-key calculation for older Lean projects."""
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile


def read_manifest(stream):
    header = stream.read(16)
    if len(header) != 16 or header[:8] not in (b"TLPK\0\0\0\2", b"TLPK\0\0\0\3"):
        raise ValueError("Invalid portable pack header")
    size, = struct.unpack_from("<Q", header, 8)
    if size > 256 * 1024**2:
        raise ValueError(f"Invalid pack manifest length: {size}")
    data = stream.read(size)
    if len(data) != size:
        raise ValueError("Truncated portable pack manifest")
    return json.loads(data)


def pack_manifest(pack):
    with pack.open("rb", buffering=0) as stream:
        magic = stream.read(4)
        stream.seek(0)
        if magic != bytes.fromhex("28b52ffd"):
            return read_manifest(stream)
        # Match the producer's optional system-zstd wrapper. Only decompress the
        # bounded manifest here; the publisher's import verifies all blob bytes.
        system_path = "/usr/bin:/bin:/usr/local/bin:/opt/homebrew/bin:/run/current-system/sw/bin"
        zstd = shutil.which("zstd", path=system_path)
        if not zstd:
            raise ValueError("Install zstd to stage a compressed portable pack")
        with subprocess.Popen([zstd, "-qdc", "-M128MB"], stdin=stream, stdout=subprocess.PIPE) as decoder:
            try:
                return read_manifest(decoder.stdout)
            finally:
                decoder.stdout.close()
                if decoder.poll() is None:
                    decoder.terminate()


def inventory(pack):
    manifest = pack_manifest(pack)
    actions = set()
    outputs = {}
    for action in manifest["actions"]:
        key = action["action_key"]
        if action["trust_domain"] != "trusted":
            raise ValueError("Producer included an untrusted action")
        if action["kind"] != "module_unit" or not re.fullmatch("[0-9a-f]{64}", key):
            raise ValueError(f"Expected a scoped module action, received {action['kind']}")
        actions.add(key)
        for out in action["outputs"]:
            path = out["rel_path"]
            if ".lake/build/" in path:
                relative = path.rsplit(".lake/build/", 1)[1]
                outputs.setdefault(relative, set()).add(out["blob_hash"])
    replays = {entry["artifact_digest"] for entry in manifest.get("replayed_oleans", [])}
    return actions, replays, outputs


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

    def git(directory, *args):
        return subprocess.check_output(["git", "-C", directory, "rev-parse", *args], text=True).strip()

    projects = {project: targets}
    extra = json.loads(os.environ.get("CACHE_ADDITIONAL_PROJECTS", "{}"))
    if not isinstance(extra, dict):
        raise ValueError("additional-projects must map project directories to target lists")
    for path, names in extra.items():
        relative = Path(path)
        if relative.is_absolute() or not isinstance(names, list) or not names:
            raise ValueError(f"Invalid additional project or target list: {path}")
        if not all(isinstance(name, str) and name.strip() for name in names):
            raise ValueError(f"Invalid target in {path}")
        sibling = (project / relative).resolve(strict=True)
        if sibling in projects or git(sibling, "--show-toplevel") != git(project, "--show-toplevel"):
            raise ValueError(f"Project must be distinct and in the same Git checkout: {path}")
        if (sibling / "lean-toolchain").read_text().strip() != (project / "lean-toolchain").read_text().strip():
            raise ValueError(f"Different Lean toolchain in {path}")
        projects[sibling] = list(dict.fromkeys(names))

    with tempfile.TemporaryDirectory(dir=stage) as scratch:
        tmp = Path(scratch)
        packs = []
        actions, replays = set(), set()
        all_outputs = {}
        for directory, names in projects.items():
            project_outputs = {}
            project_actions = set()
            for target in names:
                pack = tmp / f"cone-{len(packs)}.tlpack"
                subprocess.run([producer, "--no-daemon", "export", "-o", pack,
                                "--project-dir", directory, f"--cone={target}"], check=True, cwd=directory)
                cone_actions, cone_replays, cone_outputs = inventory(pack)
                project_actions.update(cone_actions)
                replays.update(cone_replays)
                for path, hashes in cone_outputs.items():
                    project_outputs.setdefault(path, set()).update(hashes)
                packs.append(pack)
            if not project_actions:
                raise ValueError(f"No trusted module actions for selected targets in {directory}")
            for path, hashes in project_outputs.items():
                if path in all_outputs and all_outputs[path] != hashes:
                    raise ValueError(f"Conflicting package outputs at .lake/build/{path}")
                all_outputs[path] = hashes
            actions.update(project_actions)

        merged = packs[0]
        if len(packs) > 1:
            # Combine only these scoped inputs in a new private store. Check the exported
            # inventory again before handing a pack to the publishing job.
            cli = [producer, "--no-daemon", "--cache-dir", tmp / "store"]
            for pack in packs:
                subprocess.run([*cli, "import", pack, "--allow-unattested-trusted"], check=True, cwd=tmp)
            merged = tmp / "merged.tlpack"
            subprocess.run([*cli, "export", "-o", merged], check=True, cwd=tmp)
            merged_actions, merged_replays, _ = inventory(merged)
            if merged_actions != actions or not merged_replays.issubset(replays):
                raise ValueError("Merged cache inventory differs from the selected cones")
            # Older verifiers may intentionally omit replay receipts on import.
            replays = merged_replays

        scope = {"repo": os.environ["GITHUB_REPOSITORY"], "commit": git(project, "HEAD"),
                 "tree": git(project, "HEAD^{tree}"), "project": git(project, "--show-prefix"),
                 "actions": sorted(actions), "replay_digests": sorted(replays)}
        if extra:
            scope["projects"] = {git(directory, "--show-prefix"): names for directory, names in projects.items()}
        receipt = tmp / "scope.json"
        receipt.write_text(json.dumps(scope) + "\n")
        merged.replace(stage / "cache.tlpack")
        receipt.replace(stage / "scope.json")
        print(f"Staged {len(actions)} trusted module actions across {len(packs)} target cones")


if __name__ == "__main__":
    main()
