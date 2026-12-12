"""Offline tests for the root install.sh and scripts/release_binary.sh (stubbed curl, uname, objdump)."""
import hashlib
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NAME = "turbo-lean-x86_64-linux"


class InstallTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.bin, self.dl, self.dest = (self.root / d for d in ("bin", "dl", "dest"))
        self.bin.mkdir()
        self.dl.mkdir()
        # Stub binary packaged by the real script (objdump stubbed to a clean glibc profile).
        fake = self.root / "turbo-lean"
        fake.write_text("#!/bin/sh\necho 'turbo-lean 0.1.0 (deadbeef)'\n")
        fake.chmod(0o755)
        self.stub("objdump", self.objdump(("0x00", "GLIBC_2.34")))
        self.stub("curl", 'while [ $# -gt 1 ]; do [ "$1" = -o ] && out=$2; shift; done\n'
                          'cp "$DL/$(basename "$1")" "$out"')
        self.stub("sysctl", 'echo "${PROC_TRANSLATED:-0}"')
        self.stub("uname", 'if [ "$1" = -s ]; then echo "${UNAME_S:-Linux}"; else echo "${UNAME_M:-x86_64}"; fi')
        self.env = dict(os.environ, PATH=f"{self.bin}:{os.environ['PATH']}", HOME=str(self.root),
                        DL=str(self.dl), TURBO_LEAN_INSTALL_DIR=str(self.dest))
        self.package(fake)

    def stub(self, name, body):
        path = self.bin / name
        path.write_text("#!/bin/sh\n" + body + "\n")
        path.chmod(0o755)

    def package(self, binary):
        proc = subprocess.run(["bash", ROOT / "scripts/release_binary.sh", "package", binary, "x86_64", "linux", self.dl],
                              env=dict(self.env, COMMIT="a" * 40), capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return proc

    def install(self, **env):
        return subprocess.run(["sh", ROOT / "install.sh"], env=dict(self.env, **env), capture_output=True, text=True)

    def test_install_is_idempotent(self):
        for _ in range(2):
            proc = self.install()
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertIn("Next: turbo-lean setup", proc.stdout)
            self.assertIn("export PATH=", proc.stdout)
        self.assertEqual(subprocess.check_output([self.dest / "turbo-lean", "--version"]).split()[0], b"turbo-lean")
        self.assertEqual(os.listdir(self.dest), ["turbo-lean"])

    def test_checksum_mismatch_aborts(self):
        (self.dl / f"{NAME}.tar.gz.sha256").write_text(f"{'0' * 64}  {NAME}.tar.gz\n")
        proc = self.install()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("SHA-256 mismatch", proc.stderr)
        self.assertEqual(os.listdir(self.dest), [])

    def test_unsupported_platform_prints_source_fallback_before_any_tool_check(self):
        for system, machine in (("Darwin", "arm64"), ("FreeBSD", "amd64"), ("Linux", "riscv64")):
            proc = self.install(UNAME_S=system, UNAME_M=machine)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("cargo install --locked --git https://github.com/Th0rgal/turbo-lean turbo-lean", proc.stderr)
            self.assertEqual(os.listdir(self.dest), [])

    def test_apple_silicon_installs_the_darwin_asset_and_intel_macs_build_from_source(self):
        subprocess.run(["bash", ROOT / "scripts/release_binary.sh", "package", self.root / "turbo-lean", "aarch64", "darwin", self.dl],
                       env=dict(self.env, COMMIT="a" * 40), check=True, capture_output=True)
        proc = self.install(UNAME_S="Darwin", UNAME_M="arm64")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(os.listdir(self.dest), ["turbo-lean"])
        os.remove(self.dest / "turbo-lean")
        # An x86_64 shell under Rosetta on Apple Silicon still gets the arm64 binary.
        proc = self.install(UNAME_S="Darwin", UNAME_M="x86_64", PROC_TRANSLATED="1")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        os.remove(self.dest / "turbo-lean")
        proc = self.install(UNAME_S="Darwin", UNAME_M="x86_64")
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("cargo install --locked", proc.stderr)
        self.assertEqual(os.listdir(self.dest), [])

    @unittest.skipIf(shutil.which("gtar"), "GNU tar is installed as gtar")
    def test_darwin_packaging_demands_gnu_tar(self):
        proc = subprocess.run(["bash", ROOT / "scripts/release_binary.sh", "package", self.root / "turbo-lean", "aarch64", "darwin", self.root / "o"],
                              env=dict(self.env, UNAME_S="Darwin", COMMIT="a" * 40), capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("install GNU tar", proc.stderr)

    def test_missing_asset_prints_source_fallback(self):
        proc = self.install(UNAME_M="aarch64")  # linux-aarch64 asset was never published in dl/
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("cargo install --locked", proc.stderr)
        self.assertEqual(os.listdir(self.dest), [])

    def test_broken_binary_is_not_installed(self):
        broken = self.root / "broken"
        broken.write_text("#!/bin/sh\nexit 127\n")
        broken.chmod(0o755)
        self.package(broken)
        proc = self.install()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("does not run on this machine", proc.stderr)
        self.assertIn("cargo install --locked", proc.stderr)
        self.assertEqual(os.listdir(self.dest), [])

    def test_truncated_script_runs_nothing(self):
        script = (ROOT / "install.sh").read_text().split("main \"$@\"")[0]
        proc = subprocess.run(["sh", "-c", script], env=self.env, capture_output=True, text=True)
        self.assertEqual((proc.returncode, proc.stdout, proc.stderr), (0, "", ""))
        self.assertFalse(self.dest.exists())

    @staticmethod
    def objdump(*requirements, needed=("libc.so.6",)):
        lines = [f"  NEEDED               {lib}" for lib in needed]
        lines += ["  required from libc.so.6:"] + [f"    0x0969191a {flags} 03 {version}" for flags, version in requirements]
        return "cat <<EOF\n" + "\n".join(lines) + "\nEOF"

    def gate(self, objdump, os_name="linux"):
        self.stub("objdump", objdump)
        return subprocess.run(["bash", ROOT / "scripts/release_binary.sh", "gate", self.root / "turbo-lean", os_name],
                              env=self.env, capture_output=True, text=True)

    def test_glibc_gate(self):
        self.assertEqual(self.gate(self.objdump(("0x00", "GLIBC_2.34"), ("0x02", "GLIBC_2.39"), ("0x00", "GLIBC_PRIVATE"))).returncode, 0)
        for bad, text in (
            (self.objdump(("0x00", "GLIBC_2.39")), "GLIBC_2.39 newer than GLIBC_2.34"),
            (self.objdump(("0x00", "GLIBC_ABI_DT_RELR")), "non-numeric GLIBC_ABI_DT_RELR"),
            (self.objdump(("0x00", "GLIBC_2.2.5"), needed=("libc.so.6", "libssl.so.3")), "unexpected library libssl.so.3"),
        ):
            proc = self.gate(bad)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(text, proc.stderr)
        self.assertEqual(self.gate("exit 1", os_name="darwin").returncode, 0)  # only linux is gated

    def test_package_runs_the_gate(self):
        self.stub("objdump", self.objdump(("0x00", "GLIBC_2.39")))
        proc = subprocess.run(["bash", ROOT / "scripts/release_binary.sh", "package", self.root / "turbo-lean", "x86_64", "linux", self.root / "o"],
                              env=self.env, capture_output=True, text=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertFalse((self.root / "o").exists())

    def test_sha256_file_matches_asset(self):
        digest = hashlib.sha256((self.dl / f"{NAME}.tar.gz").read_bytes()).hexdigest()
        self.assertEqual((self.dl / f"{NAME}.tar.gz.sha256").read_text().split()[0], digest)
        self.assertEqual((self.dl / f"{NAME}.commit").read_text().strip(), "a" * 40)


if __name__ == "__main__":
    unittest.main()
