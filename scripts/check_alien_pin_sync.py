#!/usr/bin/env python3
"""Verify `PINNED_ALIEN_REV` and `PINNED_ALIEN_REPO` stay synced across Rust and scripts."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PINNED_ALIEN_REV = "13cd627417c91985ff593a705c3945602a09f19d"
PINNED_ALIEN_REPO = "https://github.com/tani/alien"


def main() -> int:
    kernel_rs = (ROOT / "crates" / "turbo-lean" / "src" / "kernel.rs").read_text(encoding="utf-8")
    errors: list[str] = []
    for name, expected in [("PINNED_ALIEN_REV", PINNED_ALIEN_REV), ("PINNED_ALIEN_REPO", PINNED_ALIEN_REPO)]:
        m = re.search(rf'pub\s+const\s+{name}\s*:\s*&str\s*=\s*"([^"]+)"\s*;', kernel_rs)
        if not m:
            errors.append(f"Missing `{name}` constant in crates/turbo-lean/src/kernel.rs")
        elif m.group(1) != expected:
            errors.append(f"`{name}` drift: kernel.rs has {m.group(1)!r}, expected {expected!r}")
    if not re.fullmatch(r"[0-9a-f]{40}", PINNED_ALIEN_REV):
        errors.append(f"PINNED_ALIEN_REV is not a 40-char lowercase SHA: {PINNED_ALIEN_REV!r}")
    if errors:
        print(json.dumps({"ok": False, "errors": errors}, indent=2), file=sys.stderr)
        return 1
    print(json.dumps({"ok": True, "alien_rev": PINNED_ALIEN_REV, "alien_repo": PINNED_ALIEN_REPO}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
