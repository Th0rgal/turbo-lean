"""Offline regression for checking the cache client's artifact and isolated build paths."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile


HERE = Path(__file__).resolve().parent


class InstallClientTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.bin = self.root / "bin"
        self.bin.mkdir()
        self.env = dict(os.environ, HOME=str(self.root), RUNNER_TEMP=str(self.root),
                        GITHUB_ACTION_PATH=str(HERE), REVISION="a" * 40,
                        RUNNER_OS="Linux", RUNNER_ARCH="X64", OUTPUT_DIR=str(self.root / "out"),
                        PATH=f"{self.bin}:{os.environ['PATH']}")
        self.script("lean", 'if [ "$1" = "--print-prefix" ]; then echo "$HOME"; else echo "Lean (version 4.36.0, test)"; fi')
        self.script("lake", 'test "$*" = "build LeanSys"')
        self.script("elan", "exit 21")
        self.script("cargo", """test "$TURBO_LEAN_BIN" = "$HOME/bin/lean"
mkdir -p "$CARGO_TARGET_DIR/release"
printf '#!/bin/sh\\necho built\\n' > "$CARGO_TARGET_DIR/release/turbo-lean"
chmod 755 "$CARGO_TARGET_DIR/release/turbo-lean" """)

    def script(self, name, body):
        path = self.bin / name
        path.write_text("#!/bin/sh\nset -eu\n" + body + "\n")
        path.chmod(0o755)

    def install(self):
        return subprocess.run(["bash", HERE / "install.sh"], env=self.env,
                              capture_output=True, text=True)

    def test_isolated_build_accepts_direct_toolchain(self):
        self.env["TURBO_LEAN_BIN"] = "/consumer/verifier"
        self.script("gh", "exit 1")
        proc = self.install()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(subprocess.check_output([self.root / "out/turbo-lean"]).strip(), b"built")

    def test_download_digest_is_enforced_before_execution(self):
        archive = self.root / "binary.zip"
        with zipfile.ZipFile(archive, "w") as z:
            z.writestr("turbo-lean", "#!/bin/sh\necho artifact\n")
        self.env["ARCHIVE"] = str(archive)
        self.script("gh", """case "$2" in
  *workflows*) echo 42 ;;
  *runs/42/artifacts*) printf '91\\tsha256:%s\\n' "$DIGEST" ;;
  *artifacts/91/zip*) cat "$ARCHIVE" ;;
  *) exit 2 ;;
esac""")
        self.env["DIGEST"] = "0" * 64
        self.assertNotEqual(self.install().returncode, 0)
        self.assertFalse((self.root / "out/turbo-lean").exists())
        self.env["DIGEST"] = hashlib.sha256(archive.read_bytes()).hexdigest()
        proc = self.install()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(subprocess.check_output([self.root / "out/turbo-lean"]).strip(), b"artifact")


if __name__ == "__main__":
    unittest.main()
