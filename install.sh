#!/bin/sh
# TurboLean installer: downloads the prebuilt `turbo-lean` CLI, verifies its SHA-256 and installs it.
#   curl -fsSL https://raw.githubusercontent.com/Th0rgal/turbo-lean/main/install.sh | sh
# Env: TURBO_LEAN_INSTALL_DIR (default ~/.local/bin), TURBO_LEAN_REPO (default Th0rgal/turbo-lean),
#      TURBO_LEAN_RELEASE_TAG (default turbo-lean-bin, the rolling release of green main).
# Provenance: CI attests every asset. To verify one independently of the SHA-256 published beside it:
#   gh attestation verify turbo-lean-<arch>-<os>.tar.gz --repo Th0rgal/turbo-lean
# Everything runs inside main(), called on the last line, so a truncated `curl | sh` does nothing.
set -eu

main() {
  repo=${TURBO_LEAN_REPO:-Th0rgal/turbo-lean}
  tag=${TURBO_LEAN_RELEASE_TAG:-turbo-lean-bin}
  dest=${TURBO_LEAN_INSTALL_DIR:-${HOME:?HOME is not set}/.local/bin}

  case "$(uname -s)" in Linux) os=linux ;; Darwin) os=darwin ;; *) os= ;; esac
  case "$(uname -m)" in x86_64 | amd64) arch=x86_64 ;; aarch64 | arm64) arch=aarch64 ;; *) arch= ;; esac
  # Under Rosetta (an x86_64 shell on Apple Silicon) `uname -m` lies; the arm64 binary is the right one.
  [ "$os$arch" != darwinx86_64 ] || [ "$(sysctl -n sysctl.proc_translated 2>/dev/null)" != 1 ] || arch=aarch64
  case "$os-$arch" in
    linux-x86_64|linux-aarch64|darwin-aarch64) ;;
    *) from_source "no prebuilt turbo-lean for $(uname -m)-$(uname -s)" ;;
  esac

  if command -v curl >/dev/null 2>&1; then fetch() { curl -fsSL --retry 3 -o "$2" "$1"; }
  elif command -v wget >/dev/null 2>&1; then fetch() { wget -q -O "$2" "$1"; }
  else die "missing required tool 'curl' or 'wget'"; fi

  name=turbo-lean-$arch-$os
  url=https://github.com/$repo/releases/download/$tag/$name.tar.gz
  mkdir -p "$dest"
  tmp=$(mktemp -d "$dest/.turbo-lean-install.XXXXXX")
  trap 'rm -rf "$tmp"' EXIT
  trap 'exit 1' HUP INT TERM

  # Download first: a platform without a published asset (404) goes straight to the from-source help.
  { fetch "$url" "$tmp/$name.tar.gz" && fetch "$url.sha256" "$tmp/$name.sha256"; } ||
    from_source "could not download $url (no prebuilt turbo-lean for $arch-$os yet, or a network problem)"

  command -v tar >/dev/null 2>&1 || die "missing required tool 'tar'"
  if command -v sha256sum >/dev/null 2>&1; then sha256() { sha256sum "$1" | cut -d' ' -f1; }
  elif command -v shasum >/dev/null 2>&1; then sha256() { shasum -a 256 "$1" | cut -d' ' -f1; }
  else die "missing required tool 'sha256sum' or 'shasum'"; fi

  want=$(cut -d' ' -f1 "$tmp/$name.sha256")
  case "$want" in *[!0-9a-f]* | "") die "malformed checksum file for $name" ;; esac
  [ "${#want}" -eq 64 ] || die "malformed checksum file for $name"
  got=$(sha256 "$tmp/$name.tar.gz")
  [ "$got" = "$want" ] || die "SHA-256 mismatch for $name.tar.gz (expected $want, got $got); nothing installed. Retry in a minute if a release is publishing."

  if command -v gh >/dev/null 2>&1 && gh attestation verify "$tmp/$name.tar.gz" --repo "$repo"; then
    echo "Verified build provenance for $repo"
  elif [ "${TURBO_LEAN_REQUIRE_ATTESTATION:-0}" = 1 ]; then
    die "could not verify build provenance with gh attestation verify; nothing installed"
  else
    echo "install.sh: warning: build provenance unverified (install and authenticate gh to verify); using SHA-256 only" >&2
  fi

  tar -xzf "$tmp/$name.tar.gz" -C "$tmp" turbo-lean || die "could not unpack $name.tar.gz; nothing installed"
  chmod 755 "$tmp/turbo-lean"
  version=$("$tmp/turbo-lean" --version) ||
    from_source "the downloaded turbo-lean does not run on this machine (musl/Alpine, or glibc older than 2.34?); nothing installed"
  mv -f "$tmp/turbo-lean" "$dest/turbo-lean"
  echo "Installed $version -> $dest/turbo-lean"
  case ":$PATH:" in *":$dest:"*) ;; *) echo "Add it to your PATH:  export PATH=\"$dest:\$PATH\"" ;; esac
  echo "Next: turbo-lean setup"
}

die() { echo "install.sh: $*" >&2; exit 1; }

from_source() {
  cat >&2 <<EOT
install.sh: $1.
Retry later, or build from source (takes ~20 minutes; needs git >= 2.46, a C toolchain, rustup, and elan with Lean):
  cargo install --locked --git https://github.com/$repo turbo-lean
EOT
  exit 1
}

main "$@"
