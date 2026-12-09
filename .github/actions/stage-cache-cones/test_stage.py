"""Regression cases for rejecting incompatible sibling project caches before publication."""
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from stage import main, pack_manifest


class PortableManifestTest(unittest.TestCase):
    def test_compressed_and_plain_headers_match(self):
        manifest = {"actions": [], "replayed_oleans": []}
        header = json.dumps(manifest).encode()
        raw = b"TLPK\0\0\0\2" + struct.pack("<Q", len(header)) + header + bytes(2**20)
        with tempfile.TemporaryDirectory() as temp:
            pack = Path(temp, "fixture.tlpack")
            pack.write_bytes(raw)
            self.assertEqual(pack_manifest(pack), manifest)
            compressed = subprocess.check_output(["zstd", "-qc"], input=raw)
            self.assertLess(len(compressed), len(raw))
            pack.write_bytes(compressed)
            self.assertEqual(pack_manifest(pack), manifest)

    def test_compressed_oversized_manifest_is_rejected(self):
        raw = b"TLPK\0\0\0\3" + struct.pack("<Q", 2**40)
        with tempfile.TemporaryDirectory() as temp:
            pack = Path(temp, "fixture.tlpack")
            pack.write_bytes(subprocess.check_output(["zstd", "-qc"], input=raw))
            with self.assertRaisesRegex(ValueError, "manifest length"):
                pack_manifest(pack)


class SiblingScopeTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        subprocess.run(["git", "init", "-q", self.root], check=True)
        for name in ("one", "two"):
            directory = self.root / name
            directory.mkdir()
            (directory / "lean-toolchain").write_text("leanprover/lean4:v4.35.0")
        self.producer = self.root / "producer"
        self.producer.write_text(
            "#!/usr/bin/env python3\n"
            "import json, struct, sys\nfrom pathlib import Path\n"
            "n = '1' if Path.cwd().name == 'one' else '2'\n"
            "a = {'trust_domain':'trusted','kind':'module_unit','action_key':n*64,"
            "'outputs':[{'rel_path':'.lake/build/lib/lean/Foo.olean','blob_hash':n*64}]}\n"
            "h = json.dumps({'actions':[a]}).encode()\n"
            "Path(sys.argv[sys.argv.index('-o')+1]).write_bytes(b'TLPK\\0\\0\\0\\2'+struct.pack('<Q', len(h))+h)\n"
        )
        self.producer.chmod(0o755)
        env = dict(CACHE_PRODUCER=str(self.producer), CACHE_PROJECT=str(self.root / "one"),
                   CACHE_STAGE=str(self.root / "stage"), CACHE_TARGETS="Foo",
                   CACHE_ADDITIONAL_PROJECTS=json.dumps({"../two": ["Foo"]}),
                   GITHUB_REPOSITORY="example/project")
        use_env = patch.dict(os.environ, env)
        use_env.start()
        self.addCleanup(use_env.stop)

    def test_conflicting_outputs_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "Conflicting package outputs"):
            main()
        self.assertFalse((self.root / "stage/cache.tlpack").exists())

    def test_incompatible_toolchain_is_rejected(self):
        (self.root / "two/lean-toolchain").write_text("leanprover/lean4:v4.36.0")
        with self.assertRaisesRegex(ValueError, "Different Lean toolchain"):
            main()

    def test_foreign_checkout_is_rejected(self):
        subprocess.run(["git", "init", "-q", self.root / "two"], check=True)
        with self.assertRaisesRegex(ValueError, "same Git checkout"):
            main()


if __name__ == "__main__":
    unittest.main()
