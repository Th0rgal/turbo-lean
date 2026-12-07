//! Build-time drift gate for the `lean-sys` pin.
//!
//! `lean/lakefile.lean` pins `lean-sys` by full revision (`@ "<40-hex>"`) and
//! `lean/lake-manifest.json` records the resolved `"rev"` for the same entry.
//! The gate asserts the two name one revision and, when
//! `.lake/packages/lean-sys` is a readable git checkout, that its `HEAD` is
//! that revision too. A mismatch is a build error naming every revision and
//! the hand-fix; only an unreadable checkout (no `.git`, no usable `git`) is
//! skipped. Parse errors and drift messages name the repository-relative
//! files.
//!
//! Shared between `build.rs` and `tests/leansys_pin_gate.rs` via `#[path]`
//! includes, so the gate itself stays under test.

use std::path::Path;
use std::process::Command;

const PACKAGE: &str = "lean-sys";

fn is_full_rev(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

/// The first `"…"`-quoted string in `text`.
fn quoted(text: &str) -> Option<&str> {
    let open = text.find('"')?;
    let rest = &text[open + 1..];
    rest.find('"').map(|close| &rest[..close])
}

/// The revision `lean/lakefile.lean` pins `lean-sys` to: the first `@ "<rev>"`
/// inside the `lean-sys` require stanza (plain string extraction, in keeping
/// with the rest of the build script; no new dependencies).
pub fn lakefile_lean_sys_rev(lakefile_text: &str) -> Result<String, String> {
    let anchor = lakefile_text.find(PACKAGE).ok_or_else(|| {
        format!("lean/lakefile.lean has no `{PACKAGE}` require; the pinned dependency is gone")
    })?;
    let after = &lakefile_text[anchor..];
    // Stay inside this require stanza: stop at the next `require`, if any.
    let block = match after.find("require") {
        Some(next) => &after[..next],
        None => after,
    };
    let at = block.find('@').ok_or_else(|| {
        format!(
            "lean/lakefile.lean requires `{PACKAGE}` without an `@ \"<rev>\"` pin; \
             pin it to a full 40-hex revision"
        )
    })?;
    let rev = quoted(&block[at..]).ok_or_else(|| {
        format!("lean/lakefile.lean has `@` after `{PACKAGE}` but no quoted revision follows")
    })?;
    if !is_full_rev(rev) {
        return Err(format!(
            "lean/lakefile.lean pins `{PACKAGE}` to `{rev}`, which is not a full 40-hex \
             revision; pin the exact commit so the dependency cannot float"
        ));
    }
    Ok(rev.to_string())
}

/// The `"rev"` recorded for the `lean-sys` entry of `lean/lake-manifest.json`
/// (plain string extraction over the lake-written file; no new dependencies).
pub fn manifest_lean_sys_rev(manifest_text: &str) -> Result<String, String> {
    let anchor = manifest_text.find(PACKAGE).ok_or_else(|| {
        format!(
            "lean/lake-manifest.json has no `{PACKAGE}` entry; run `lake update {PACKAGE}` in lean/"
        )
    })?;
    // The entry's object ends at the next `}`.
    let entry = match manifest_text[anchor..].find('}') {
        Some(end) => &manifest_text[anchor..anchor + end],
        None => &manifest_text[anchor..],
    };
    let rev_key = entry
        .find("\"rev\"")
        .ok_or_else(|| format!("lean/lake-manifest.json `{PACKAGE}` entry has no \"rev\" field"))?;
    let rev = quoted(&entry[rev_key + "\"rev\"".len()..]).ok_or_else(|| {
        format!("lean/lake-manifest.json `{PACKAGE}` \"rev\" has no quoted value")
    })?;
    if !is_full_rev(rev) {
        return Err(format!(
            "lean/lake-manifest.json records `{PACKAGE}` rev `{rev}`, which is not a full \
             40-hex revision; run `lake update {PACKAGE}` in lean/"
        ));
    }
    Ok(rev.to_string())
}

/// `HEAD` of the checked-out package at `<lean_dir>/.lake/packages/lean-sys`,
/// read with `git rev-parse HEAD`. `None` when the checkout or a usable `git`
/// is absent: an unreadable checkout is skipped; only a mismatch is an error.
pub fn checked_out_lean_sys_rev(lean_dir: &Path) -> Option<String> {
    let pkg_dir = lean_dir.join(".lake/packages").join(PACKAGE);
    if !pkg_dir.join(".git").exists() {
        return None;
    }
    let out = Command::new("git")
        .arg("-C")
        .arg(&pkg_dir)
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let rev = String::from_utf8_lossy(&out.stdout).trim().to_string();
    is_full_rev(&rev).then_some(rev)
}

/// The drift gate: lakefile pin == manifest rev == checked-out `HEAD` (when
/// readable). Returns the pinned revision on success.
pub fn enforce_lean_sys_pin(lean_dir: &Path) -> Result<String, String> {
    let lakefile_path = lean_dir.join("lakefile.lean");
    let lakefile_text = std::fs::read_to_string(&lakefile_path).map_err(|e| {
        format!(
            "cannot read {} to verify the `{PACKAGE}` pin: {e}",
            lakefile_path.display()
        )
    })?;
    let manifest_path = lean_dir.join("lake-manifest.json");
    let manifest_text = std::fs::read_to_string(&manifest_path).map_err(|e| {
        format!(
            "cannot read {} to verify the `{PACKAGE}` pin: {e}",
            manifest_path.display()
        )
    })?;
    let pinned = lakefile_lean_sys_rev(&lakefile_text)?;
    let resolved = manifest_lean_sys_rev(&manifest_text)?;
    if pinned != resolved {
        return Err(format!(
            "`{PACKAGE}` pin drift: lean/lakefile.lean pins rev={pinned} but \
             lean/lake-manifest.json records rev={resolved}; run `lake update {PACKAGE}` \
             in lean/ or align lakefile.lean so both name one revision"
        ));
    }
    if let Some(checked_out) = checked_out_lean_sys_rev(lean_dir) {
        if checked_out != pinned {
            return Err(format!(
                "`{PACKAGE}` pin drift: lean/lakefile.lean and lean/lake-manifest.json pin \
                 rev={pinned} but .lake/packages/{PACKAGE} is checked out at {checked_out}; \
                 run `lake update {PACKAGE}` in lean/ to re-align the checkout"
            ));
        }
    }
    Ok(pinned)
}
