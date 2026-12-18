use super::*;

/// Glob specification for a `lean_lib` target (`Glob.one`, `Glob.submodules`, `Glob.andSubmodules`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum GlobSpec {
    One(String),
    Submodules(String),
    AndSubmodules(String),
}
/// One component of a Lean `Name` (`Name.str` or `Name.num`), preserving structural distinction.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum LeanNamePart {
    Str(String),
    Num(u64),
}
/// Structural Lean `Name` ordered by `Lean.Name.quickCmp` (`hash` first, then `quickCmpAux`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct LeanName(pub Vec<LeanNamePart>);
/// Typed `Lean.LeanOptionValue` (`ofBool` | `ofNat` | `ofString`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "k", content = "v")]
pub enum LeanOptionValue {
    Bool(bool),
    Nat(u64),
    Str(String),
}
pub type LeanOptionsMap = BTreeMap<LeanName, LeanOptionValue>;
impl Serialize for LeanName {
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        self.0.serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for LeanName {
    fn deserialize<D: serde::Deserializer<'de>>(
        deserializer: D,
    ) -> std::result::Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Repr {
            Parts(Vec<LeanNamePart>),
            Legacy(String),
        }
        match Repr::deserialize(deserializer)? {
            Repr::Parts(parts) => Ok(LeanName(parts)),
            Repr::Legacy(s) => LeanName::from_str_to_name(&s).map_err(serde::de::Error::custom),
        }
    }
}
impl LeanOptionValue {
    /// `LeanOptionValue.asCliFlagValue`: strings wrap in `"..."` with NO backslash escaping.
    pub fn as_cli_flag_value(&self) -> String {
        match self {
            LeanOptionValue::Bool(b) => b.to_string(),
            LeanOptionValue::Nat(n) => n.to_string(),
            LeanOptionValue::Str(s) => format!("\"{s}\""),
        }
    }
    /// Raw CLI value for flat `-D` invocation without `setup.json`.
    pub fn raw_cli_value(&self) -> String {
        match self {
            LeanOptionValue::Bool(b) => b.to_string(),
            LeanOptionValue::Nat(n) => n.to_string(),
            LeanOptionValue::Str(s) => s.clone(),
        }
    }
    pub fn to_json_value(&self) -> serde_json::Value {
        match self {
            LeanOptionValue::Bool(b) => serde_json::Value::Bool(*b),
            LeanOptionValue::Nat(n) => serde_json::Value::Number((*n).into()),
            LeanOptionValue::Str(s) => serde_json::Value::String(s.clone()),
        }
    }
}
/// Static configuration of a `lean_lib` target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanLibConfig {
    /// The target's own `srcDir` was refused by the static gate (`..`, root package only), so
    /// `src_dir` falls back to the package source directory and its modules cannot be located.
    #[serde(default)]
    pub src_dir_refused: bool,
    pub name: String,
    pub src_dir: Option<PathBuf>,
    pub roots: Vec<String>,
    pub globs: Vec<GlobSpec>,
    pub more_lean_args: Vec<String>,
    pub weak_lean_args: Vec<String>,
    pub lean_options: LeanOptionsMap,
    pub precompile_modules: Option<bool>,
    /// `platformIndependent` (`None` = unset, `Some(false)` traces the platform, `Some(true)` drops
    /// platform-dependent inputs).
    #[serde(default)]
    pub platform_independent: Option<bool>,
    pub default_facets: Vec<String>,
    pub is_default_target: bool,
    /// `needs := #[...]`: names of the package's `input_file` / `input_dir` targets.
    #[serde(default)]
    pub needs: Vec<String>,
    /// The other entries of `needs := #[...]` in a dependency package: names of its custom
    /// `target`s, sibling libraries or executables and `extern_lib`s, and package-qualified build
    /// keys (`@pkg/target`, `@pkg/+Module:facet`, which start with `@`). turbo-lean builds none
    /// of these, so a non-empty list also marks the library `unsupported`. The serialized name is
    /// the old one, kept so stored configs read back; it now also holds the `@` keys, so a reader
    /// of the serialized config must not take every entry for one of the package's own targets.
    #[serde(default, rename = "custom_target_needs")]
    pub target_needs: Vec<String>,
    /// Why turbo-lean cannot build this dependency target like Lake (see `PackageConfig`).
    #[serde(default)]
    pub unsupported: Option<String>,
    /// The first field or line of the target's block the reader did not read, other than its
    /// `needs` (which the pinned trust follows itself): set only by the unread-field paths, never
    /// by a `needs` entry, so a `needs` written first cannot hide it. A stored config that
    /// predates this record reads as unread.
    #[serde(default = "unread_field_not_recorded")]
    pub unread_field: Option<String>,
    /// Native C-compilation setting (`buildType`, `moreLeancArgs`, `weakLeancArgs`) turbo-lean does not mirror.
    #[serde(default)]
    pub native_unsupported: Option<String>,
    #[serde(default)]
    pub lib_name: Option<String>,
    /// Shared/dynlib linker setting (`moreLinkObjs`, `moreLinkLibs`, `moreLinkArgs`, `weakLinkArgs`, `libName`, `libPrefixOnWindows`).
    #[serde(default)]
    pub link_unsupported: Option<String>,
    /// Raw `srcDir` of a root library the static gate refused (`target_src_dir`, e.g. `".."`):
    /// consumers that can prove containment (the CoW pool's source roots) resolve it relative to
    /// the package `srcDir`; everything else keeps treating the target as unsupported. The value
    /// is UNVALIDATED — it is exactly what the gate refused (possibly absolute or `..`-escaping),
    /// and `Path::join` with an absolute right side REPLACES the base — so resolving it without a
    /// containment proof is the escape the gate exists to stop. Recorded as the
    /// resolved-and-joined expression text from every refused form (plain literal, bound name,
    /// `/`-join), never only the plain-literal class.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refused_src_dir: Option<PathBuf>,
}
/// The `unread_field` of a stored config written before the field existed: unknown, so unread.
pub(super) fn unread_field_not_recorded() -> Option<String> {
    Some("config stored before unread fields were recorded".to_string())
}
/// Static `input_file` / `input_dir` target (Lake's declarative file inputs).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InputTargetConfig {
    #[serde(skip)]
    pub(crate) materialized_output: bool,
    pub name: String,
    pub path: PathBuf,
    pub is_dir: bool,
    /// `filter := .extension "<ext>"` of an `input_dir`; `None` selects every file.
    pub extension: Option<String>,
    /// `filter := .extension <| .mem #[...]` of an `input_dir`; when `Some`, matches any listed extension.
    #[serde(default)]
    pub extensions: Option<Vec<String>>,
    pub text: bool,
    /// BLAKE3 of the selected files (relative paths and contents), folded into the module cache
    /// key of every module a `needs`-ing library can build.
    pub blake3: String,
    /// Lake's own 16-hex file hash of the same files (an `input_dir` folds them left-to-right),
    /// so the `.trace` files written here keep matching Lake's `extraDep` trace.
    pub lake_hash: String,
    /// Why turbo-lean cannot read this dependency's input the way Lake does: an unknown field, or
    /// a `filter` that is not `.extension "<ext>"`. The root package fails closed at parse time
    /// instead (see `unsupported_lake_field`); for a dependency this is promoted onto
    /// `PackageConfig::unsupported` by `finalize_package_config` and fails closed (`Err`) in
    /// `module_lake_input_digest`, `workspace_lake_inputs_digest`, and `try_project_lake_inputs_tag`.
    #[serde(default)]
    pub unsupported: Option<String>,
}

impl InputTargetConfig {
    pub fn matches_extension(&self, ext: Option<&std::ffi::OsStr>) -> bool {
        if let Some(ref exts) = self.extensions {
            return ext
                .and_then(|s| s.to_str())
                .is_some_and(|s| exts.iter().any(|w| w == s));
        }
        match &self.extension {
            Some(want) => ext == Some(std::ffi::OsStr::new(want)),
            None => true,
        }
    }
}
/// Static configuration of a `lean_exe` target.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanExeConfig {
    /// The target's own `srcDir` was refused by the static gate (`..`, root package only), so
    /// `src_dir` falls back to the package source directory and its modules cannot be located.
    #[serde(default)]
    pub src_dir_refused: bool,
    pub name: String,
    #[serde(default)]
    pub exe_name: Option<String>,
    pub src_dir: Option<PathBuf>,
    pub root: String,
    pub support_interpreter: bool,
    pub more_lean_args: Vec<String>,
    pub weak_lean_args: Vec<String>,
    pub lean_options: LeanOptionsMap,
    /// `platformIndependent` (`None` = unset, `Some(false)` traces the platform, `Some(true)` drops
    /// platform-dependent inputs).
    #[serde(default)]
    pub platform_independent: Option<bool>,
    pub is_default_target: bool,
    /// Names of package `input_file` / `input_dir` targets declared in `needs := #[...]`.
    #[serde(default)]
    pub needs: Vec<String>,
    /// The other `needs` entries of a dependency executable, as for
    /// [`LeanLibConfig::target_needs`] (the same old serialized name, `@` keys included).
    #[serde(default, rename = "custom_target_needs")]
    pub target_needs: Vec<String>,
    #[serde(default)]
    pub unsupported: Option<String>,
    /// As [`LeanLibConfig::unread_field`].
    #[serde(default = "unread_field_not_recorded")]
    pub unread_field: Option<String>,
    #[serde(default)]
    pub native_unsupported: Option<String>,
    #[serde(default)]
    pub link_unsupported: Option<String>,
    /// As [`LeanLibConfig::refused_src_dir`], for a root executable: the resolved-and-joined
    /// `srcDir` expression text the static gate refused. UNVALIDATED the same way.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub refused_src_dir: Option<PathBuf>,
}
/// Static representation of an `extern_lib` declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExternLibConfig {
    pub name: String,
    pub is_dynamic_recipe: bool,
    pub static_artifact_path: Option<PathBuf>,
    pub static_artifact_blake3: Option<String>,
}
/// Resolved package entry from `lake-manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestPackageEntry {
    pub name: String,
    pub pkg_type: String,
    pub dir: PathBuf,
    pub rev: Option<String>,
    pub url: Option<String>,
    pub config_file: Option<String>,
    pub inherited: bool,
}
pub(super) fn default_bin_dir() -> PathBuf {
    PathBuf::from("bin")
}

/// Canonical static configuration for a single Lake package (root or dependency).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PackageConfig {
    /// Lake `origName`: the name the lakefile declares (directory name when it declares none).
    pub name: String,
    /// Lake `baseName`: the manifest's package name when the manifest loaded the package, else
    /// `name`. Target specs and trace captions address a package by this name.
    #[serde(default)]
    pub base_name: String,
    pub pkg_root: PathBuf,
    pub config_file_kind: String,
    pub src_dir: PathBuf,
    pub build_dir: PathBuf,
    #[serde(default = "default_bin_dir")]
    pub bin_dir: PathBuf,
    pub lean_lib_dir: PathBuf,
    pub native_lib_dir: PathBuf,
    pub ir_dir: PathBuf,
    pub packages_dir: PathBuf,
    pub more_lean_args: Vec<String>,
    pub weak_lean_args: Vec<String>,
    pub lean_options: LeanOptionsMap,
    pub precompile_modules: bool,
    /// `platformIndependent` (`None` = unset, `Some(false)` traces the platform, `Some(true)` drops
    /// platform-dependent inputs).
    #[serde(default)]
    pub platform_independent: Option<bool>,
    pub default_targets: Vec<String>,
    pub libs: Vec<LeanLibConfig>,
    pub exes: Vec<LeanExeConfig>,
    pub extern_libs: Vec<ExternLibConfig>,
    pub custom_targets: Vec<String>,
    #[serde(default)]
    pub inputs: Vec<InputTargetConfig>,
    pub config_digest: String,
    #[serde(default)]
    pub(crate) pre_recipe_config_digest: String,
    #[serde(skip)]
    pub(crate) output_ownership_known: bool,
    /// The package's output directories (`buildDir`, `leanLibDir`, `nativeLibDir`, `binDir`,
    /// `irDir`) were read like Lake reads them, even if a recipe body (`def`, `target`,
    /// `extern_lib`, `script`, ...) was not: such a body cannot set a package field. Implied by
    /// `output_ownership_known`; it lets a dependency's confined build root be owned (#819).
    #[serde(skip)]
    pub(crate) output_dirs_known: bool,
    /// Why turbo-lean cannot build this dependency's modules like Lake (a compile-affecting
    /// setting it does not mirror). A root package fails to parse instead; a dependency can
    /// still be used through Lake's own fresh build outputs.
    #[serde(default)]
    pub unsupported: Option<String>,
    #[serde(default)]
    pub native_unsupported: Option<String>,
    #[serde(default)]
    pub link_unsupported: Option<String>,
    /// H-B10: why this dependency's Lake recipes were not materialized (Lake may not load the
    /// workspace and nothing the root imports reaches the package). One plan for every consumer:
    /// artifact validation and input digests skip its recipes, and any module DAG that reaches
    /// one of its modules (an import or an explicitly requested target) is refused.
    #[serde(default)]
    pub recipes_deferred: Option<String>,
}
/// Resolved workspace configuration combining root package, `lean-toolchain`, `lake-manifest.json`,
/// and dependency packages.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectConfig {
    pub toolchain: String,
    pub lean_bin: PathBuf,
    pub lean_githash: String,
    pub toolchain_lib_lean: PathBuf,
    pub toolchain_lib: PathBuf,
    pub root_pkg: PackageConfig,
    pub manifest_packages: Vec<ManifestPackageEntry>,
    pub dep_pkgs: Vec<PackageConfig>,
    pub canonical_config_digest: String,
    pub is_untrusted: bool,
}
/// A single parsed import directive with Lake v4.36 module-system visibility flags.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedImport {
    pub module: String,
    pub is_exported: bool,
    pub is_meta: bool,
    pub import_all: bool,
}
/// Parsed header metadata from a `.lean` module file, aligned with Lean v4.36 `Lean.ParseImports`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeaderInfo {
    pub is_module: bool,
    pub has_prelude: bool,
    pub has_c_export: bool,
    pub body_byte_offset: usize,
    pub header_error: Option<String>,
    pub imports: Vec<String>,
    pub import_specs: Vec<ParsedImport>,
}
/// A single module node in the resolved compilation DAG.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleNode {
    pub module_name: String,
    /// Lake `Package.id?` / `origName`.
    pub pkg_name: String,
    /// Lake `Package.baseName`: the manifest's name for the package, else `pkg_name`.
    #[serde(default)]
    pub pkg_base_name: String,
    pub target_name: String,
    pub is_root_pkg: bool,
    pub pkg_root: PathBuf,
    pub src_root: PathBuf,
    pub src_path: PathBuf,
    pub build_lib_lean_dir: PathBuf,
    pub build_native_lib_dir: PathBuf,
    pub build_ir_dir: PathBuf,
    pub olean_path: PathBuf,
    pub ilean_path: PathBuf,
    pub c_path: PathBuf,
    pub is_module: bool,
    pub has_prelude: bool,
    pub needs_c: bool,
    pub needs_co_export: bool,
    pub needs_dynlib: bool,
    pub precompile_modules: bool,
    #[serde(default)]
    pub is_exe_target: bool,
    /// Effective `platformIndependent`: the target's value, else the package's.
    #[serde(default)]
    pub platform_independent: Option<bool>,
    #[serde(default)]
    pub import_specs: Vec<ParsedImport>,
    #[serde(default)]
    pub lean_options: LeanOptionsMap,
    pub strong_args: Vec<String>,
    pub weak_args: Vec<String>,
    pub src_blake3: String,
    /// Public export + meta interface digest of the `.lean` source (`extract_public_signature`)
    /// when `is_module == true`, else `src_blake3`. Invariant under private proof/body edits.
    #[serde(default)]
    pub public_export_digest: String,
    /// Private implementation/proof body digest of the `.lean` source.
    #[serde(default)]
    pub private_body_digest: String,
    pub direct_dag_deps: Vec<String>,
    pub external_olean_deps: Vec<(String, PathBuf)>,
    /// Source-less prebuilt `.olean`s among `external_olean_deps` (no replay provenance).
    #[serde(default)]
    pub prebuilt_olean_deps: Vec<String>,
    pub expected_all_deps: Vec<String>,
    pub extern_lib_digests: Vec<String>,
    pub pkg_config_digest: String,
    #[serde(default)]
    pub native_unsupported: Option<String>,
    #[serde(default)]
    pub link_unsupported: Option<String>,
}
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SharedLibSpec {
    pub pkg_name: String,
    #[serde(default)]
    pub pkg_base_name: String,
    #[serde(default)]
    pub pkg_root: PathBuf,
    pub lib_name: String,
    pub stem: String,
    pub path: PathBuf,
    pub is_plugin: bool,
    pub local_modules: Vec<String>,
}
/// Deterministic Module DAG with topological waves.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleDag {
    pub nodes: BTreeMap<String, ModuleNode>,
    pub topological_order: Vec<String>,
    pub waves: Vec<Vec<String>>,
    pub root_modules: Vec<String>,
    #[serde(default)]
    pub shared_libs: Vec<SharedLibSpec>,
}
/// Summary report returned by `build_project_modules_native`.
/// Strip surrounding whitespace, leading backtick `` ` ``, and Lake guillemets `«...»`.
pub fn clean_lake_ident(raw: &str) -> String {
    let mut s = raw.trim();
    if let Some(rest) = s.strip_prefix('`') {
        s = rest.trim();
    }
    if s.starts_with('"') && s.ends_with('"') && s.len() >= 2 {
        s = &s[1..s.len() - 1];
    }
    if s.starts_with('\'') && s.ends_with('\'') && s.len() >= 2 {
        s = &s[1..s.len() - 1];
    }
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        if ch != '«' && ch != '»' {
            out.push(ch);
        }
    }
    out.trim().to_string()
}
#[inline]
pub(super) fn is_lean_letter_like(c: char) -> bool {
    let v = c as u32;
    ((0x3b1..=0x3c9).contains(&v) && v != 0x3bb)
        || ((0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3)
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
        || ((0x00c0..=0x00ff).contains(&v) && v != 0x00d7 && v != 0x00f7)
        || (0x0100..=0x017f).contains(&v)
}

#[inline]
pub(super) fn is_lean_subscript_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

#[inline]
pub(super) fn is_lean_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_lean_letter_like(c)
}

#[inline]
pub(super) fn is_lean_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || c == '_'
        || c == '\''
        || c == '!'
        || c == '?'
        || is_lean_letter_like(c)
        || is_lean_subscript_alnum(c)
}

impl LeanName {
    pub fn from_strs<I, S>(parts: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        LeanName(
            parts
                .into_iter()
                .map(|s| LeanNamePart::Str(s.into()))
                .collect(),
        )
    }

    /// `Lean.Name.hash` (`Init/Prelude.lean:4887`).
    pub fn lean_hash(&self) -> u64 {
        let mut h = 1723u64;
        for p in &self.0 {
            let k = match p {
                LeanNamePart::Str(s) => lake_murmur64a(s.as_bytes(), 11),
                LeanNamePart::Num(v) => *v,
            };
            h = lake_mix_hash(h, k);
        }
        h
    }

    pub fn has_macro_scopes(&self) -> bool {
        let mut idx = self.0.len();
        while idx > 0 {
            match &self.0[idx - 1] {
                LeanNamePart::Str(s) => return s == "_hyg",
                LeanNamePart::Num(_) => idx -= 1,
            }
        }
        false
    }

    pub fn is_inaccessible_user_name(&self) -> bool {
        self.0.iter().any(|p| match p {
            LeanNamePart::Str(s) => s.contains('✝') || s == "_inaccessible",
            LeanNamePart::Num(_) => false,
        })
    }

    pub fn maybe_pseudo_syntax(&self) -> bool {
        if self.0.len() == 1 && matches!(&self.0[0], LeanNamePart::Str(s) if s == "_") {
            return true;
        }
        matches!(self.0.first(), Some(LeanNamePart::Str(s)) if s.starts_with('#') || s.starts_with('?'))
    }

    pub(super) fn escape_part(s: &str, force: bool) -> String {
        let mut chars = s.chars();
        if let Some(first) = chars.next() {
            if !force && is_lean_id_first(first) && chars.all(is_lean_id_rest) {
                return s.to_string();
            }
            if s.contains('»') {
                return s.to_string();
            }
        }
        format!("«{s}»")
    }

    /// `Lean.Name.toString` (`escape = true`, `isToken = fun _ => false`).
    pub fn to_lean_string(&self) -> String {
        if self.0.is_empty() {
            return "[anonymous]".to_string();
        }
        let escape = !self.is_inaccessible_user_name()
            && !self.has_macro_scopes()
            && !self.maybe_pseudo_syntax();
        let mut out = String::new();
        for (i, p) in self.0.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match p {
                LeanNamePart::Str(s) => {
                    if escape {
                        out.push_str(&Self::escape_part(s, false));
                    } else {
                        out.push_str(s);
                    }
                }
                LeanNamePart::Num(v) => out.push_str(&v.to_string()),
            }
        }
        out
    }

    /// Parse `String.toName` (`Init/Meta/Defs.lean:1187-1239`).
    pub fn from_str_to_name(s: &str) -> Result<Self> {
        if s.is_empty() {
            anyhow::bail!("Empty Lean option name");
        }
        let mut parts = Vec::new();
        let mut rem = s;
        loop {
            let Some(curr) = rem.chars().next() else {
                anyhow::bail!("Trailing `.` in Lean name `{s}`");
            };
            if curr == '«' {
                let after_open = &rem['«'.len_utf8()..];
                let Some(end_idx) = after_open.find('»') else {
                    anyhow::bail!("Unterminated `«` in Lean name `{s}`");
                };
                let inner = &after_open[..end_idx];
                parts.push(LeanNamePart::Str(inner.to_string()));
                rem = &after_open[end_idx + '»'.len_utf8()..];
            } else if is_lean_id_first(curr) {
                let len: usize = rem
                    .chars()
                    .take_while(|&c| is_lean_id_rest(c))
                    .map(char::len_utf8)
                    .sum();
                parts.push(LeanNamePart::Str(rem[..len].to_string()));
                rem = &rem[len..];
            } else if curr.is_ascii_digit() {
                let len: usize = rem
                    .chars()
                    .take_while(|c| c.is_ascii_digit())
                    .map(char::len_utf8)
                    .sum();
                let digits = &rem[..len];
                let val: u64 = digits.parse().map_err(|_| {
                    anyhow::anyhow!("Numeric Lean name part `{digits}` overflows u64")
                })?;
                parts.push(LeanNamePart::Num(val));
                rem = &rem[len..];
            } else {
                anyhow::bail!("Invalid Lean name `{s}`");
            }
            if rem.is_empty() {
                break;
            }
            if let Some(after_dot) = rem.strip_prefix('.') {
                rem = after_dot;
            } else {
                anyhow::bail!("Invalid Lean name `{s}`");
            }
        }
        Ok(LeanName(parts))
    }

    /// Parse a backtick literal `` `... `` per `Lean.Parser.identFnAux` (`Lean/Parser/Basic.lean:975-1025`).
    pub fn from_backtick_literal(raw: &str) -> Result<Self> {
        let raw = raw.trim();
        let Some(mut rem) = raw.strip_prefix('`') else {
            anyhow::bail!("Unsupported non-literal `leanOptions` name `{raw}` in lakefile.lean");
        };
        if rem.is_empty() || rem.starts_with('`') {
            anyhow::bail!("Unsupported non-literal `leanOptions` name `{raw}` in lakefile.lean");
        }
        let mut parts = Vec::new();
        loop {
            let Some(curr) = rem.chars().next() else {
                anyhow::bail!(
                    "Unsupported non-literal `leanOptions` name `{raw}` in lakefile.lean"
                );
            };
            if curr == '«' {
                let after_open = &rem['«'.len_utf8()..];
                let Some(end_idx) = after_open.find('»') else {
                    anyhow::bail!("Unterminated `«` in `{raw}` in lakefile.lean");
                };
                parts.push(LeanNamePart::Str(after_open[..end_idx].to_string()));
                rem = &after_open[end_idx + '»'.len_utf8()..];
            } else if is_lean_id_first(curr) {
                let len: usize = rem
                    .chars()
                    .take_while(|&c| is_lean_id_rest(c))
                    .map(char::len_utf8)
                    .sum();
                parts.push(LeanNamePart::Str(rem[..len].to_string()));
                rem = &rem[len..];
            } else {
                anyhow::bail!(
                    "Unsupported non-literal `leanOptions` name `{raw}` in lakefile.lean"
                );
            }
            if rem.is_empty() {
                break;
            }
            if let Some(after_dot) = rem.strip_prefix('.') {
                rem = after_dot;
            } else {
                anyhow::bail!(
                    "Unsupported non-literal `leanOptions` name `{raw}` in lakefile.lean"
                );
            }
        }
        Ok(LeanName(parts))
    }

    pub fn with_weak_prefix(&self) -> Self {
        let mut out = Vec::with_capacity(self.0.len() + 1);
        out.push(LeanNamePart::Str("weak".to_string()));
        out.extend(self.0.iter().cloned());
        LeanName(out)
    }

    pub(super) fn quick_cmp_aux(a: &[LeanNamePart], b: &[LeanNamePart]) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        match (a.split_last(), b.split_last()) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some((LeanNamePart::Num(_), _)), Some((LeanNamePart::Str(_), _))) => Ordering::Less,
            (Some((LeanNamePart::Str(_), _)), Some((LeanNamePart::Num(_), _))) => Ordering::Greater,
            (Some((LeanNamePart::Num(v1), p1)), Some((LeanNamePart::Num(v2), p2))) => {
                v1.cmp(v2).then_with(|| Self::quick_cmp_aux(p1, p2))
            }
            (Some((LeanNamePart::Str(s1), p1)), Some((LeanNamePart::Str(s2), p2))) => s1
                .as_bytes()
                .cmp(s2.as_bytes())
                .then_with(|| Self::quick_cmp_aux(p1, p2)),
        }
    }
}

impl Ord for LeanName {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.lean_hash()
            .cmp(&other.lean_hash())
            .then_with(|| Self::quick_cmp_aux(&self.0, &other.0))
    }
}

impl PartialOrd for LeanName {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[inline]
pub(super) fn is_lean_header_ws(c: char) -> bool {
    c == ' ' || c == '\r' || c == '\n'
}

pub(super) fn skip_parse_imports_whitespace(src: &str, mut pos: usize) -> std::result::Result<usize, String> {
    let bytes = src.as_bytes();
    while pos < bytes.len() {
        let ch = src[pos..].chars().next().unwrap();
        if ch == '\t' {
            return Err(
                "tabs are not allowed; please configure your editor to expand them".to_string(),
            );
        }
        if is_lean_header_ws(ch) {
            pos += ch.len_utf8();
            continue;
        }
        if ch == '-' && pos + 1 < bytes.len() && bytes[pos + 1] == b'-' {
            pos += 2;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        if ch == '/' && pos + 1 < bytes.len() && bytes[pos + 1] == b'-' {
            let after_open = pos + 2;
            let next_ch = src[after_open..].chars().next();
            if matches!(next_ch, Some('-') | Some('!')) {
                break;
            }
            pos = after_open;
            let mut nesting = 1usize;
            while nesting > 0 {
                if pos >= bytes.len() {
                    return Err("unterminated comment".to_string());
                }
                let c = src[pos..].chars().next().unwrap();
                pos += c.len_utf8();
                if c == '-' && pos < bytes.len() && bytes[pos] == b'/' {
                    pos += 1;
                    nesting -= 1;
                } else if c == '/' && pos < bytes.len() && bytes[pos] == b'-' {
                    pos += 1;
                    nesting += 1;
                }
            }
            continue;
        }
        break;
    }
    Ok(pos)
}

pub(super) fn match_parse_imports_keyword(
    src: &str,
    pos: usize,
    kw: &str,
) -> std::result::Result<Option<usize>, String> {
    if !src[pos..].starts_with(kw) {
        return Ok(None);
    }
    skip_parse_imports_whitespace(src, pos + kw.len()).map(Some)
}

#[inline]
pub(super) fn lean_name_part_needs_no_escape(part: &str) -> bool {
    let mut chars = part.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    is_lean_id_first(first) && chars.all(is_lean_id_rest)
}

#[inline]
pub(super) fn format_lean_name_part(raw_part: &str) -> String {
    if lean_name_part_needs_no_escape(raw_part) || raw_part.contains('»') {
        raw_part.to_string()
    } else {
        format!("«{}»", raw_part)
    }
}

/// Convert a dot-separated Lean `Name.toString` module identifier (possibly containing
/// `«...»`-escaped segments) into its unescaped filesystem slash path (`Lean.modToFilePath`).
pub fn module_name_to_rel_slash(mod_name: &str) -> String {
    let mut segs: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut in_escape = false;
    for ch in mod_name.chars() {
        if ch == '«' && !in_escape {
            in_escape = true;
        } else if ch == '»' && in_escape {
            in_escape = false;
        } else if ch == '.' && !in_escape {
            if !cur.is_empty() {
                segs.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        segs.push(cur);
    }
    segs.join("/")
}

pub(crate) fn module_first_rel_segment(mod_name: &str) -> String {
    let rel = module_name_to_rel_slash(mod_name);
    rel.split('/').next().unwrap_or(mod_name).to_string()
}

pub(crate) fn rel_slash_to_module_name(rel_slash: &str) -> String {
    format_lean_module_name_from_parts(rel_slash.replace('\\', "/").trim_matches('/').split('/'))
}

/// Resolve `mod_name` along `search_dirs` matching Lean's `findOLean` (`findWithExt`):
/// the first directory containing the module's root package (`<pkg>/` or `<pkg>.olean`) wins,
/// and `<rel>.olean` is looked up only inside that winning directory.
pub(crate) fn resolve_olean_along_search_dirs<P: AsRef<Path>>(
    search_dirs: &[P],
    mod_name: &str,
) -> Option<PathBuf> {
    let rel = module_name_to_rel_slash(mod_name);
    let pkg = rel.split('/').next().unwrap_or_default();
    if pkg.is_empty() {
        return None;
    }
    let pkg_olean = format!("{pkg}.olean");
    let root = search_dirs
        .iter()
        .map(AsRef::as_ref)
        .find(|d| d.join(pkg).is_dir() || d.join(&pkg_olean).exists())?;
    Some(root.join(format!("{rel}.olean"))).filter(|p| p.is_file())
}

/// Format raw filesystem path components into a round-trippable `Lean.Name.toString` module name.
pub fn format_lean_module_name_from_parts<'a, I: IntoIterator<Item = &'a str>>(parts: I) -> String {
    parts
        .into_iter()
        .filter(|p| !p.is_empty())
        .map(format_lean_name_part)
        .collect::<Vec<_>>()
        .join(".")
}

pub(super) fn parse_module_ident_at(
    src: &str,
    mut pos: usize,
) -> std::result::Result<(String, usize), String> {
    let mut parts: Vec<String> = Vec::new();
    loop {
        if pos >= src.len() {
            return Err("unexpected end of input".to_string());
        }
        let curr = src[pos..].chars().next().unwrap();
        if curr == '«' {
            let start_part = pos + curr.len_utf8();
            let Some(rel_end) = src[start_part..].find('»') else {
                return Err("unterminated identifier escape".to_string());
            };
            let stop_part = start_part + rel_end;
            parts.push(format_lean_name_part(&src[start_part..stop_part]));
            pos = stop_part + '»'.len_utf8();
        } else if is_lean_id_first(curr) {
            let start_part = pos;
            pos += curr.len_utf8();
            while let Some(c) = src[pos..].chars().next() {
                if is_lean_id_rest(c) {
                    pos += c.len_utf8();
                } else {
                    break;
                }
            }
            parts.push(src[start_part..pos].to_string());
        } else {
            return Err("expected identifier".to_string());
        }

        if src[pos..].starts_with('.') {
            let after_dot = pos + 1;
            if let Some(nc) = src[after_dot..].chars().next() {
                if is_lean_id_first(nc) || nc == '«' {
                    pos = after_dot;
                    continue;
                }
            }
        }
        break;
    }
    let next_pos = skip_parse_imports_whitespace(src, pos)?;
    Ok((parts.join("."), next_pos))
}

/// Exact Lean v4.36 `Lean.ParseImports` (`ParseImportsFast.lean` + `Lean.Parser.Module`) header parser:
/// handles `module`, `prelude` (and implicit `Init` + `meta Init` when `prelude` is omitted),
/// per-import visibility modifiers (`public`, `meta`, `all`), duplicate imports with distinct flags,
/// strict termination at the first non-header token (including `;`, doc comments `/--`/`/-!`, attributes, etc.),
/// and rejects illegal modifiers (`public`/`meta`/`all` without `module`, or `public import all`).
pub fn parse_header_info(src: &str) -> HeaderInfo {
    let clean = splitter::strip_lean_comments(src);
    let has_c_export = clean.contains("@[export ")
        || clean.contains("@[inline, export ")
        || clean.contains(", export ");
    let mut info = HeaderInfo {
        is_module: false,
        has_prelude: false,
        has_c_export,
        body_byte_offset: 0,
        header_error: None,
        imports: Vec::new(),
        import_specs: Vec::new(),
    };

    let mut pos = match skip_parse_imports_whitespace(src, 0) {
        Ok(p) => p,
        Err(e) => {
            info.header_error = Some(e);
            return info;
        }
    };

    match match_parse_imports_keyword(src, pos, "module") {
        Ok(Some(next_pos)) => {
            info.is_module = true;
            pos = next_pos;
        }
        Ok(None) => {}
        Err(e) => {
            info.header_error = Some(e);
            return info;
        }
    }

    match match_parse_imports_keyword(src, pos, "prelude") {
        Ok(Some(next_pos)) => {
            info.has_prelude = true;
            pos = next_pos;
        }
        Ok(None) => {
            info.has_prelude = false;
            info.imports.push("Init".to_string());
            info.import_specs.push(ParsedImport {
                module: "Init".to_string(),
                is_exported: true,
                is_meta: false,
                import_all: false,
            });
            info.import_specs.push(ParsedImport {
                module: "Init".to_string(),
                is_exported: true,
                is_meta: true,
                import_all: false,
            });
        }
        Err(e) => {
            info.header_error = Some(e);
            return info;
        }
    }

    let mut seen_imports: HashSet<String> = info.imports.iter().cloned().collect();

    loop {
        let mut p = pos;
        let mut has_public = false;
        let mut has_meta = false;

        match match_parse_imports_keyword(src, p, "public") {
            Ok(Some(np)) => {
                has_public = true;
                p = np;
            }
            Ok(None) => {}
            Err(e) => {
                if !has_public {
                    break;
                }
                info.header_error = Some(e);
                return info;
            }
        }
        match match_parse_imports_keyword(src, p, "meta") {
            Ok(Some(np)) => {
                has_meta = true;
                p = np;
            }
            Ok(None) => {}
            Err(_) => {
                break;
            }
        }
        let after_import = match match_parse_imports_keyword(src, p, "import") {
            Ok(Some(np)) => np,
            Ok(None) | Err(_) => break,
        };

        let mut has_all = false;
        let after_all = match match_parse_imports_keyword(src, after_import, "all") {
            Ok(Some(np)) => {
                has_all = true;
                np
            }
            Ok(None) => after_import,
            Err(e) => {
                info.header_error = Some(e);
                return info;
            }
        };

        let (mod_name, next_pos) = match parse_module_ident_at(src, after_all) {
            Ok(pair) => pair,
            Err(e) => {
                info.header_error = Some(e);
                return info;
            }
        };

        if !info.is_module && (has_public || has_meta || has_all) {
            info.header_error =
                Some("cannot use 'public', 'meta', or 'all' without 'module'".to_string());
            return info;
        }
        if info.is_module && has_public && has_all {
            info.header_error = Some("cannot use `all` with `public import`".to_string());
            return info;
        }

        if seen_imports.insert(mod_name.clone()) {
            info.imports.push(mod_name.clone());
        }
        info.import_specs.push(ParsedImport {
            module: mod_name,
            is_exported: !info.is_module || has_public,
            is_meta: has_meta,
            import_all: has_all,
        });
        pos = next_pos;
    }

    info.body_byte_offset = pos;
    info
}
/// Comment-safe replacement for `lake_build::parse_header_imports`.
pub fn parse_header_imports(src: &str) -> Vec<String> {
    parse_header_info(src).imports
}

/// Split a module's `.lean` source into `(public_export_digest, private_body_digest)`.
///
/// For native Lean 4 `module` files (`header.is_module && header.header_error.is_none()`),
/// `public_export_digest` binds `extract_public_signature`'s `public_signature_digest` and
/// `meta_signature_digest` (100% invariant under `private` theorem/def edits and unexposed
/// proof/body edits), while `private_body_digest` binds the private body / full source BLAKE3.
/// For legacy non-`module` files (or malformed headers), both digests fall back to `src_blake3`.
pub fn compute_module_source_split_digests(
    src_str: &str,
    header: &HeaderInfo,
    src_blake3: &str,
) -> (String, String) {
    if header.is_module && header.header_error.is_none() {
        let sig = crate::splitter::extract_public_signature(src_str);
        let mut pub_h = blake3::Hasher::new();
        pub_h.update(b"module-pub-export:v1\n");
        update_hasher_lp(&mut pub_h, sig.public_signature_digest.as_bytes());
        update_hasher_lp(&mut pub_h, sig.meta_signature_digest.as_bytes());
        let pub_dig = pub_h.finalize().to_hex().to_string();

        let mut priv_h = blake3::Hasher::new();
        priv_h.update(b"module-priv-body:v1\n");
        update_hasher_lp(&mut priv_h, pub_dig.as_bytes());
        update_hasher_lp(&mut priv_h, src_blake3.as_bytes());
        let priv_dig = priv_h.finalize().to_hex().to_string();
        (pub_dig, priv_dig)
    } else {
        (src_blake3.to_string(), src_blake3.to_string())
    }
}

pub(super) fn read_le_u64_at(bytes: &[u8], off: usize) -> Option<u64> {
    let slice = bytes.get(off..off.checked_add(8)?)?;
    Some(u64::from_le_bytes(slice.try_into().ok()?))
}

pub(super) fn read_olean_name_at(bytes: &[u8], base_addr: u64, mut ptr: u64) -> Option<String> {
    let mut rev_parts: Vec<String> = Vec::new();
    let mut depth = 0usize;
    while ptr != 1 {
        depth += 1;
        if depth > 256 || (ptr & 1) != 0 || ptr < base_addr {
            return None;
        }
        let off = usize::try_from(ptr - base_addr).ok()?;
        let tag = *bytes.get(off.checked_add(7)?)?;
        match tag {
            1 => {
                let pre_ptr = read_le_u64_at(bytes, off.checked_add(8)?)?;
                let str_ptr = read_le_u64_at(bytes, off.checked_add(16)?)?;
                if (str_ptr & 1) != 0 || str_ptr < base_addr {
                    return None;
                }
                let str_off = usize::try_from(str_ptr - base_addr).ok()?;
                if *bytes.get(str_off.checked_add(7)?)? != 249 {
                    return None;
                }
                let m_size =
                    usize::try_from(read_le_u64_at(bytes, str_off.checked_add(8)?)?).ok()?;
                if m_size == 0 {
                    return None;
                }
                let data_start = str_off.checked_add(32)?;
                let data_end = data_start.checked_add(m_size - 1)?;
                let raw_part = std::str::from_utf8(bytes.get(data_start..data_end)?).ok()?;
                rev_parts.push(format_lean_name_part(raw_part));
                ptr = pre_ptr;
            }
            2 => {
                let pre_ptr = read_le_u64_at(bytes, off.checked_add(8)?)?;
                let num_ptr = read_le_u64_at(bytes, off.checked_add(16)?)?;
                if (num_ptr & 1) == 1 {
                    rev_parts.push((num_ptr >> 1).to_string());
                } else {
                    return None;
                }
                ptr = pre_ptr;
            }
            _ => return None,
        }
    }
    if rev_parts.is_empty() {
        return None;
    }
    rev_parts.reverse();
    Some(rev_parts.join("."))
}

/// Parse `(imports, is_module)` directly from a Lean v4 `.olean` binary header/heap
/// (`ModuleData` root object), enabling transitive dependency discovery even when `.lean`
/// sources or `.trace` sidecars are absent.
pub fn parse_olean_binary_imports(bytes: &[u8]) -> Option<(Vec<ParsedImport>, bool)> {
    let root_ptr_off = olean_root_ptr_offset(bytes)?;
    let base_addr = read_le_u64_at(bytes, 80)?;
    let root_ptr = read_le_u64_at(bytes, root_ptr_off)?;
    if (root_ptr & 1) != 0 || root_ptr < base_addr {
        return None;
    }
    let root_off = usize::try_from(root_ptr - base_addr).ok()?;
    let root_num_objs = *bytes.get(root_off.checked_add(6)?)?;
    let root_tag = *bytes.get(root_off.checked_add(7)?)?;
    if root_tag != 0 || root_num_objs < 5 {
        return None;
    }
    let imports_ptr = read_le_u64_at(bytes, root_off.checked_add(8)?)?;
    let is_mod_off = root_off.checked_add(8 + (root_num_objs as usize) * 8)?;
    let is_module = *bytes.get(is_mod_off)? != 0;
    if (imports_ptr & 1) != 0 || imports_ptr < base_addr {
        return None;
    }
    let arr_off = usize::try_from(imports_ptr - base_addr).ok()?;
    if *bytes.get(arr_off.checked_add(7)?)? != 246 {
        return None;
    }
    let arr_sz = usize::try_from(read_le_u64_at(bytes, arr_off.checked_add(8)?)?).ok()?;
    if arr_sz > 65_536 {
        return None;
    }
    let elems_base = arr_off.checked_add(24)?;
    let mut out = Vec::with_capacity(arr_sz);
    for idx in 0..arr_sz {
        let elem_ptr = read_le_u64_at(bytes, elems_base.checked_add(idx * 8)?)?;
        if (elem_ptr & 1) != 0 || elem_ptr < base_addr {
            return None;
        }
        let imp_off = usize::try_from(elem_ptr - base_addr).ok()?;
        let imp_num_objs = *bytes.get(imp_off.checked_add(6)?)?;
        let imp_tag = *bytes.get(imp_off.checked_add(7)?)?;
        if imp_tag != 0 || imp_num_objs < 1 {
            return None;
        }
        let name_ptr = read_le_u64_at(bytes, imp_off.checked_add(8)?)?;
        let module = read_olean_name_at(bytes, base_addr, name_ptr)?;
        let flags_off = imp_off.checked_add(8 + (imp_num_objs as usize) * 8)?;
        let import_all = *bytes.get(flags_off)? != 0;
        let is_exported = *bytes.get(flags_off.checked_add(1)?)? != 0;
        let is_meta = *bytes.get(flags_off.checked_add(2)?)? != 0;
        out.push(ParsedImport {
            module,
            is_exported,
            is_meta,
            import_all,
        });
    }
    Some((out, is_module))
}
#[allow(clippy::type_complexity)]
pub(super) static LEAN_INFO_CACHE: OnceLock<Mutex<HashMap<(PathBuf, String), (String, PathBuf, PathBuf)>>> =
    OnceLock::new();

const LEAN_GITHASH_CACHE_SCHEMA: &str = "lean_githash_v1";
const LAKE_MAT_CACHE_SCHEMA: &str = "lake_mat_v1";

#[derive(Serialize, Deserialize)]
struct LeanGithashCacheEntry {
    schema: String,
    key_hash: String,
    githash: String,
    entry_blake3: String,
}

#[derive(Serialize, Deserialize)]
struct LakeMatCacheArtifact {
    name: String,
    path: String,
    blake3: String,
}

#[derive(Serialize, Deserialize)]
struct LakeMatCacheEntry {
    schema: String,
    key_hash: String,
    artifacts: Vec<LakeMatCacheArtifact>,
    entry_blake3: String,
}

fn hash_file_stat_tuple(h: &mut blake3::Hasher, label: &str, path: &Path) {
    update_hasher_lp(h, label.as_bytes());
    let sym = match fs::symlink_metadata(path) {
        Ok(m) => m,
        Err(_) => {
            h.update(b"absent\n");
            return;
        }
    };
    let is_symlink = sym.file_type().is_symlink();
    h.update(if is_symlink { b"symlink\n" } else { b"direct\n" });
    if is_symlink {
        if let Ok(canon) = path.canonicalize() {
            update_hasher_lp(h, canon.as_os_str().as_encoded_bytes());
        } else {
            h.update(b"dangling\n");
            return;
        }
    }
    let meta = match fs::metadata(path) {
        Ok(m) => m,
        Err(_) => {
            h.update(b"missing_target\n");
            return;
        }
    };
    h.update(b"present\n");
    h.update(&meta.len().to_le_bytes());
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        h.update(&meta.dev().to_le_bytes());
        h.update(&meta.ino().to_le_bytes());
        h.update(&meta.mtime().to_le_bytes());
        h.update(&meta.mtime_nsec().to_le_bytes());
        // ctime_ns is mandatory: defeats `touch -r` mtime-restoring library/binary swaps (L6/L7).
        h.update(&meta.ctime().to_le_bytes());
        h.update(&meta.ctime_nsec().to_le_bytes());
        h.update(&meta.mode().to_le_bytes());
    }
    #[cfg(not(unix))]
    {
        if let Ok(mt) = meta.modified() {
            if let Ok(d) = mt.duration_since(std::time::UNIX_EPOCH) {
                h.update(&d.as_nanos().to_le_bytes());
            }
        }
    }
}

fn turbo_lean_build_epoch_identity() -> &'static str {
    static ID: OnceLock<String> = OnceLock::new();
    ID.get_or_init(|| {
        let mut h = blake3::Hasher::new();
        h.update(b"turbo-lean-build-epoch-v1\n");
        update_hasher_lp(&mut h, env!("CARGO_PKG_VERSION").as_bytes());
        if let Ok(exe) = std::env::current_exe() {
            let canon = exe.canonicalize().unwrap_or(exe);
            update_hasher_lp(&mut h, canon.as_os_str().as_encoded_bytes());
            hash_file_stat_tuple(&mut h, "current_exe", &canon);
        }
        h.finalize().to_hex().to_string()
    })
}

/// Only persist `lean --githash` when the canonical binary is a real regular file directly inside
/// `.../toolchains/<name>/bin/lean` (never for an `elan` proxy or arbitrary wrapper).
pub(crate) fn is_persistable_toolchain_lean_bin(canon_bin: &Path) -> bool {
    if path_is_elan_proxy_bin(canon_bin) {
        return false;
    }
    let Ok(sym) = fs::symlink_metadata(canon_bin) else {
        return false;
    };
    if sym.file_type().is_symlink() || !sym.file_type().is_file() {
        return false;
    }
    let comps: Vec<String> = canon_bin
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_string())
        .collect();
    let n = comps.len();
    if n < 4 {
        return false;
    }
    (comps[n - 1] == "lean" || comps[n - 1] == "lean.exe")
        && comps[n - 2] == "bin"
        && !comps[n - 3].is_empty()
        && comps[n - 4] == "toolchains"
}

/// Compute the fail-closed stat-bound cache key for `lean --githash` covering `lean`, `lake`,
/// `leanc`, and every toolchain shared library (`lib/lean/lib{leanshared*,Init_shared}.{so,dylib}`).
pub(crate) fn compute_lean_githash_key(canon_bin: &Path) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"lean_githash_v1\n");
    update_hasher_lp(&mut h, turbo_lean_build_epoch_identity().as_bytes());
    update_hasher_lp(&mut h, canon_bin.as_os_str().as_encoded_bytes());
    hash_file_stat_tuple(&mut h, "bin/lean", canon_bin);
    if let Some(bin_dir) = canon_bin.parent() {
        hash_file_stat_tuple(&mut h, "bin/lake", &bin_dir.join("lake"));
        hash_file_stat_tuple(&mut h, "bin/leanc", &bin_dir.join("leanc"));
        if let Some(tc_root) = bin_dir.parent() {
            let lib_lean = tc_root.join("lib").join("lean");
            for lib in [
                "libleanshared.so",
                "libleanshared_1.so",
                "libleanshared_2.so",
                "libInit_shared.so",
                "libleanshared.dylib",
                "libleanshared_1.dylib",
                "libleanshared_2.dylib",
                "libInit_shared.dylib",
            ] {
                hash_file_stat_tuple(&mut h, lib, &lib_lean.join(lib));
            }
        }
    }
    h.finalize().to_hex().to_string()
}

fn lean_githash_entry_digest(schema: &str, key_hash: &str, githash: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"lean_githash_v1_entry\n");
    update_hasher_lp(&mut h, schema.as_bytes());
    update_hasher_lp(&mut h, key_hash.as_bytes());
    update_hasher_lp(&mut h, githash.as_bytes());
    h.finalize().to_hex().to_string()
}

fn read_persistent_lean_githash(canon_bin: &Path, key_hash: &str) -> Option<String> {
    if !is_persistable_toolchain_lean_bin(canon_bin) {
        return None;
    }
    let fname = format!("{key_hash}.json");
    let bytes = crate::shm_cache::read_verified_private_store_file(LEAN_GITHASH_CACHE_SCHEMA, &fname)?;
    let entry: LeanGithashCacheEntry = serde_json::from_slice(&bytes).ok()?;
    if entry.schema != LEAN_GITHASH_CACHE_SCHEMA
        || entry.key_hash != key_hash
        || entry.githash.is_empty()
    {
        return None;
    }
    let expected = lean_githash_entry_digest(&entry.schema, &entry.key_hash, &entry.githash);
    if entry.entry_blake3 != expected {
        return None;
    }
    Some(entry.githash)
}

fn write_persistent_lean_githash(canon_bin: &Path, key_hash: &str, githash: &str) {
    if githash.is_empty() || !is_persistable_toolchain_lean_bin(canon_bin) {
        return;
    }
    let entry = LeanGithashCacheEntry {
        schema: LEAN_GITHASH_CACHE_SCHEMA.to_string(),
        key_hash: key_hash.to_string(),
        githash: githash.to_string(),
        entry_blake3: lean_githash_entry_digest(LEAN_GITHASH_CACHE_SCHEMA, key_hash, githash),
    };
    if let Ok(bytes) = serde_json::to_vec(&entry) {
        let fname = format!("{key_hash}.json");
        let _ = crate::shm_cache::write_verified_private_store_file(
            LEAN_GITHASH_CACHE_SCHEMA,
            &fname,
            &bytes,
        );
    }
}

pub(crate) fn query_lean_githash_cached(canon_bin: &Path, sys_path: &str) -> Result<(String, String)> {
    let key_hash = compute_lean_githash_key(canon_bin);
    if let Some(gh) = read_persistent_lean_githash(canon_bin, &key_hash) {
        return Ok((gh, key_hash));
    }
    let githash_out = Command::new(canon_bin)
        .env("PATH", sys_path)
        .arg("--githash")
        .output()
        .context("Failed to execute `lean --githash`")?;
    if !githash_out.status.success() {
        anyhow::bail!(
            "`lean --githash` failed for {}: {}",
            canon_bin.display(),
            String::from_utf8_lossy(&githash_out.stderr)
        );
    }
    let githash = String::from_utf8_lossy(&githash_out.stdout)
        .trim()
        .to_string();
    if githash.is_empty() {
        anyhow::bail!(
            "`lean --githash` returned empty output for {}: fail-closed toolchain gate",
            canon_bin.display()
        );
    }
    write_persistent_lean_githash(canon_bin, &key_hash, &githash);
    Ok((githash, key_hash))
}
pub(super) fn path_has_toolchain_component(path: &Path, tc_dir_name: &str) -> bool {
    let comps: Vec<String> = path
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_string())
        .collect();
    for w in comps.windows(2) {
        if w[0] == "toolchains" && w[1] == tc_dir_name {
            return true;
        }
    }
    false
}

pub(super) fn path_is_inside_any_toolchains_dir(path: &Path) -> bool {
    path.components()
        .any(|c| c.as_os_str().to_string_lossy() == "toolchains")
}

pub(super) fn path_has_elan_bin_component(p: &Path) -> bool {
    let comps: Vec<String> = p
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_string())
        .collect();
    if comps
        .windows(2)
        .any(|w| (w[0] == ".elan" || w[0] == "elan") && w[1] == "bin")
    {
        return true;
    }
    if let Some(bin_dir) = p.parent() {
        if (bin_dir.join("elan").is_file() || bin_dir.join("elan.exe").is_file())
            && bin_dir
                .parent()
                .map(|gp| gp.join("toolchains").is_dir())
                .unwrap_or(false)
        {
            return true;
        }
    }
    false
}

pub(super) fn path_is_elan_proxy_bin(path: &Path) -> bool {
    if path_is_inside_any_toolchains_dir(path) {
        return false;
    }
    if let Ok(canon) = path.canonicalize() {
        if path_is_inside_any_toolchains_dir(&canon) {
            return false;
        }
        if let Some(fname) = canon.file_name().and_then(|s| s.to_str()) {
            if fname == "elan" || fname == "elan.exe" {
                return true;
            }
        }
        if path_has_elan_bin_component(&canon) {
            return true;
        }
    }
    path_has_elan_bin_component(path)
}

pub(super) fn allow_toolchain_fallback_opt_in() -> bool {
    std::env::var("TURBO_LEAN_ALLOW_TOOLCHAIN_FALLBACK")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false)
}

pub(super) fn is_toolchain_eligible_for_fleet_fallback(toolchain: &str) -> bool {
    let trimmed = toolchain.trim();
    if trimmed.is_empty() || trimmed == "unknown" {
        return true;
    }
    if allow_toolchain_fallback_opt_in() {
        if let Some(ver) = extract_toolchain_version_token(trimmed) {
            let mut parts = ver.split('.');
            if let (Some(major_str), Some(minor_raw)) = (parts.next(), parts.next()) {
                let minor_str = minor_raw.split('-').next().unwrap_or(minor_raw);
                if let (Ok(4), Ok(minor)) = (major_str.parse::<u32>(), minor_str.parse::<u32>()) {
                    return minor <= 35;
                }
            }
        }
    }
    false
}

pub(super) fn extract_toolchain_version_token(toolchain: &str) -> Option<String> {
    let trimmed = toolchain.trim();
    if trimmed.is_empty() || trimmed == "unknown" {
        return None;
    }
    let after_colon = trimmed.rsplit(':').next().unwrap_or(trimmed).trim();
    let ver = after_colon.strip_prefix('v').unwrap_or(after_colon).trim();
    if ver.is_empty() {
        None
    } else {
        Some(ver.to_string())
    }
}

pub(crate) const FLEET_SYSTEM_ELAN_ROOTS: [&str; 7] = [
    "/root/.elan",
    "/var/lib/sandboxed-node/.elan",
    "/var/lib/sandboxed-node/caches/elan",
    "/var/lib/orb-node/.elan",
    "/var/lib/orb-node/caches/elan",
    "/var/lib/orb-node/work/caches/elan",
    "/opt/orb/elan",
];

/// Offset of the `.olean` root object pointer for the header layout version in `bytes[5]`:
/// v2 (Lean <= 4.36) stores it at 88..96; v4 (Lean 4.37+) inserts an 8-byte region-size field
/// at 88..96 and stores it at 96..104. The magic, version string (7..40), githash (40..80), and
/// `base_addr` (80..88) are shared. Any other version (including v3 `allowClosures` regions)
/// fails closed with `None`. Callers bounds-check the pointer read itself.
pub(crate) fn olean_root_ptr_offset(bytes: &[u8]) -> Option<usize> {
    match (bytes.get(0..5)?, bytes.get(5)?) {
        (b"olean", 2) => Some(88),
        (b"olean", 4) => Some(96),
        _ => None,
    }
}

pub(crate) fn parse_olean_header_version_and_githash(bytes: &[u8]) -> Option<(String, String)> {
    if bytes.len() < 80 {
        return None;
    }
    olean_root_ptr_offset(bytes)?;
    let gh_bytes = &bytes[40..80];
    if !gh_bytes.iter().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    let ver_end = bytes[7..40]
        .iter()
        .position(|&b| b == 0)
        .map(|i| 7 + i)
        .unwrap_or(40);
    let version = String::from_utf8_lossy(&bytes[7..ver_end])
        .trim()
        .to_string();
    let githash = String::from_utf8_lossy(gh_bytes).to_string();
    Some((version, githash))
}

pub(crate) fn read_olean_header_version_and_githash_confined(
    base_root: &Path,
    path: &Path,
) -> Option<(String, String)> {
    let canon_base = canonicalize_dir_cached(base_root)?;
    let rel = path.strip_prefix(&canon_base).ok()?;
    if rel.as_os_str().is_empty() {
        return None;
    }
    let mut cur = canon_base;
    let comps: Vec<_> = rel.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        let std::path::Component::Normal(seg) = comp else {
            return None;
        };
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).ok()?;
        if meta.file_type().is_symlink() {
            return None;
        }
        if idx + 1 == comps.len() {
            if !meta.is_file() {
                return None;
            }
        } else if !meta.is_dir() {
            return None;
        }
    }
    read_olean_header_version_and_githash(&cur)
}

/// The first 80 header bytes of a regular (non-symlink) `.olean` file.
fn read_olean_header_prefix(path: &Path) -> Option<[u8; 80]> {
    use std::io::Read;
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let mut f = opts.open(path).ok()?;
    if !f.metadata().ok()?.is_file() {
        return None;
    }
    let mut hdr = [0u8; 80];
    f.read_exact(&mut hdr).ok()?;
    Some(hdr)
}

pub(crate) fn read_olean_header_version_and_githash(path: &Path) -> Option<(String, String)> {
    parse_olean_header_version_and_githash(&read_olean_header_prefix(path)?)
}

pub(super) fn find_project_olean_header_with<F>(
    project_dir: &Path,
    mut pred: F,
) -> Option<(PathBuf, String, String)>
where
    F: FnMut(&str) -> bool,
{
    let is_real_rel_dir = |base: &Path, rel: &[&str]| -> Option<PathBuf> {
        let mut cur = base.to_path_buf();
        for seg in rel {
            cur.push(seg);
            if !fs::symlink_metadata(&cur).is_ok_and(|m| m.is_dir()) {
                return None;
            }
        }
        Some(cur)
    };
    let mut lib_dirs: Vec<PathBuf> = Vec::new();
    if let Some(root_lib) = is_real_rel_dir(project_dir, &[".lake", "build", "lib", "lean"]) {
        lib_dirs.push(root_lib);
    }
    if let Some(pkgs_dir) = is_real_rel_dir(project_dir, &[".lake", "packages"]) {
        if let Ok(entries) = fs::read_dir(&pkgs_dir) {
            let mut pkg_paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
            pkg_paths.sort();
            for p in pkg_paths {
                if fs::symlink_metadata(&p).is_ok_and(|m| m.is_dir()) {
                    if let Some(dep_lib) = is_real_rel_dir(&p, &[".lake", "build", "lib", "lean"]) {
                        lib_dirs.push(dep_lib);
                    }
                }
            }
        }
    }
    for dir in lib_dirs {
        for entry in walkdir::WalkDir::new(&dir)
            .follow_links(false)
            .sort_by_file_name()
            .into_iter()
            .flatten()
        {
            let p = entry.path();
            if p.extension().and_then(|s| s.to_str()) != Some("olean")
                || !entry.file_type().is_file()
            {
                continue;
            }
            let Some(hdr) = read_olean_header_prefix(p) else {
                continue;
            };
            // A full `olean`-magic header in a layout this build cannot parse (e.g. a future
            // format version) is reported with an empty githash so the skew gate fails closed
            // instead of skipping it.
            let (ver, gh) = match parse_olean_header_version_and_githash(&hdr) {
                Some(parsed) => parsed,
                None if hdr.starts_with(b"olean") => {
                    (format!("<unsupported .olean format v{}>", hdr[5]), String::new())
                }
                None => continue,
            };
            if pred(&gh) {
                return Some((p.to_path_buf(), ver, gh));
            }
        }
    }
    None
}

pub(super) fn detect_project_olean_header_sample(project_dir: &Path) -> Option<(PathBuf, String, String)> {
    find_project_olean_header_with(project_dir, |_| true)
}

pub(crate) fn enforce_project_olean_githash_gate(
    project_dir: &Path,
    toolchain: &str,
    resolved_bin: &Path,
    resolved_githash: &str,
    elan_roots: &[PathBuf],
) -> Result<()> {
    let expected = resolved_githash.trim();
    let Some((olean_path, olean_ver, olean_gh)) =
        find_project_olean_header_with(project_dir, |gh| !gh.eq_ignore_ascii_case(expected))
    else {
        return Ok(());
    };
    let roots_str = elan_roots
        .iter()
        .map(|r| r.display().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    anyhow::bail!(
        "Prebuilt `.olean` toolchain/githash skew detected for {} (requested toolchain `{}`): `{}` has header version `{}` (githash `{}`), whereas resolved compiler `{}` has githash `{}` (scanned elan roots: [{}]): fail-closed toolchain gate",
        project_dir.display(),
        toolchain,
        olean_path.display(),
        olean_ver,
        olean_gh,
        resolved_bin.display(),
        expected,
        roots_str
    );
}

pub(crate) fn parse_toolchain_major_minor(toolchain: &str) -> Option<(u32, u32)> {
    let ver = extract_toolchain_version_token(toolchain)?;
    let mut parts = ver.split('.');
    let major_str = parts.next()?;
    let minor_raw = parts.next()?;
    let minor_str = minor_raw.split('-').next().unwrap_or(minor_raw);
    Some((major_str.parse().ok()?, minor_str.parse().ok()?))
}

/// Lean/Lake `< 4.33` nests `deps` + `libs` inside `[format!("{}:deps", mod_name), [...]]`
/// in `.trace` `"inputs"`, whereas `>= 4.33` emits `deps` and `libs` as separate top-level entries.
pub(crate) fn lake_trace_uses_nested_mod_deps(toolchain: &str) -> bool {
    matches!(parse_toolchain_major_minor(toolchain), Some((4, minor)) if minor < 33)
}

/// A Lake `.trace`'s recorded `inputs`, or `None` when it records none to check: absent, or a
/// trace Lake restored from its artifact cache (`"synthetic": true`, `"inputs": []`). Such a
/// trace is judged like one without `inputs`: its `depHash` must equal the hash recomputed from
/// source, options and imports (`compute_expected_lake_module_dep_hash`).
pub(crate) fn lake_trace_inputs(tv: &serde_json::Value) -> Option<&serde_json::Value> {
    let inputs = tv.get("inputs")?;
    (!lake_trace_is_synthetic(tv)).then_some(inputs)
}

/// Whether a Lake `.trace` was restored from Lake's artifact cache (`"synthetic": true`,
/// `"inputs": []`). Only its `depHash` binds it to source, options and imports, so a caller that
/// does not recompute that hash must not accept it.
pub(crate) fn lake_trace_is_synthetic(tv: &serde_json::Value) -> bool {
    tv.get("synthetic").and_then(|v| v.as_bool()) == Some(true)
        && tv
            .get("inputs")
            .and_then(|v| v.as_array())
            .is_some_and(|a| a.is_empty())
}

pub(super) fn trace_recorded_src_hash(tv: &serde_json::Value) -> Option<&str> {
    let inputs = lake_trace_inputs(tv)?.as_array()?;
    let first_tag = inputs.first()?.as_array()?.first()?.as_str()?;
    if first_tag.ends_with(":deps") {
        tv.pointer("/inputs/2/1")?.as_str()
    } else if first_tag == "deps" || inputs.len() >= 4 {
        tv.pointer("/inputs/3/1")?.as_str()
    } else {
        None
    }
}

pub(super) fn trace_recorded_imports_array(tv: &serde_json::Value) -> Option<&serde_json::Value> {
    let inputs = lake_trace_inputs(tv)?.as_array()?;
    let first_tag = inputs.first()?.as_array()?.first()?.as_str()?;
    let imports_pair = if first_tag == "deps" {
        tv.pointer("/inputs/0/1/1")?
    } else if first_tag.ends_with(":deps") {
        let deps_pair = tv.pointer("/inputs/0/1/0")?;
        if deps_pair.get(0).and_then(|v| v.as_str()) != Some("deps") {
            return None;
        }
        deps_pair.pointer("/1/1")?
    } else {
        return None;
    };
    if imports_pair.get(0).and_then(|v| v.as_str()) != Some("imports") {
        return None;
    }
    imports_pair.get(1)
}

pub(super) fn is_valid_16hex_hash(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

pub(super) fn lean_version_output_matches_exact(ver_str: &str, expected_ver: &str) -> bool {
    let pat_comma = format!("version {},", expected_ver);
    let pat_space = format!("version {} ", expected_ver);
    let pat_paren = format!("version {})", expected_ver);
    let pat_nl = format!("version {}\n", expected_ver);
    ver_str.contains(&pat_comma)
        || ver_str.contains(&pat_space)
        || ver_str.contains(&pat_paren)
        || ver_str.contains(&pat_nl)
        || ver_str
            .trim()
            .ends_with(&format!("version {}", expected_ver))
}

/// Resolve `(lean_bin, lean_githash, toolchain_lib_lean, toolchain_lib)` for `toolchain` and `project_dir`.
pub fn resolve_toolchain_compiler(
    project_dir: &Path,
    toolchain: &str,
) -> Result<(PathBuf, String, PathBuf, PathBuf)> {
    resolve_toolchain_compiler_with_trust(project_dir, toolchain, false)
}

/// Resolve `(lean_bin, lean_githash, toolchain_lib_lean, toolchain_lib)` with explicit `is_untrusted` policy.
/// When `is_untrusted` is true or a specific `lean-toolchain` is requested, never executes `spawn_lake_env`,
/// rejects any candidate binary inside `project_dir`, and verifies exact toolchain identity.
pub fn resolve_toolchain_compiler_with_trust(
    project_dir: &Path,
    toolchain: &str,
    is_untrusted: bool,
) -> Result<(PathBuf, String, PathBuf, PathBuf)> {
    resolve_toolchain_compiler_with_roots(project_dir, toolchain, is_untrusted, None)
}

pub(super) fn resolve_toolchain_compiler_with_roots(
    project_dir: &Path,
    toolchain: &str,
    is_untrusted: bool,
    explicit_elan_roots: Option<&[PathBuf]>,
) -> Result<(PathBuf, String, PathBuf, PathBuf)> {
    if let Some(version) = extract_toolchain_version_token(toolchain) {
        let mut parts = version.split('.');
        if let (Some(major), Some(minor)) = (
            parts.next().and_then(|s| s.parse::<u32>().ok()),
            parts.next().and_then(|s| s.parse::<u32>().ok()),
        ) {
            anyhow::ensure!(
                (major, minor) >= (4, 31),
                "Unsupported Lean toolchain `{toolchain}`: turbo-lean requires Lean >= 4.31.0; update lean-toolchain and rebuild the project with Lake"
            );
        }
    }
    let canon_proj = project_dir
        .canonicalize()
        .unwrap_or_else(|_| project_dir.to_path_buf());
    let tc_dir_name = toolchain.trim().replace('/', "--").replace(':', "---");
    let has_specific_tc = !tc_dir_name.is_empty() && tc_dir_name != "unknown";
    let mut candidate_bins: Vec<PathBuf> = Vec::new();
    if !is_untrusted {
        if let Ok(explicit) = std::env::var("TURBO_LEAN_BIN") {
            let p = PathBuf::from(explicit.trim());
            if p.is_file() {
                candidate_bins.push(p);
            } else if !explicit.trim().is_empty() {
                anyhow::bail!(
                    "`TURBO_LEAN_BIN` points to non-existent binary `{}`",
                    explicit
                );
            }
        }
    }
    let mut elan_roots: Vec<PathBuf> = Vec::new();
    if let Some(roots) = explicit_elan_roots {
        elan_roots.extend_from_slice(roots);
    } else {
        if !is_untrusted {
            if let Ok(extra_roots) = std::env::var("TURBO_LEAN_ELAN_ROOTS") {
                for r in std::env::split_paths(&extra_roots) {
                    if r.is_dir() {
                        elan_roots.push(r);
                    }
                }
            }
        }
        if let Ok(eh) = std::env::var("ELAN_HOME") {
            elan_roots.push(PathBuf::from(eh));
        }
        if let Ok(home) = std::env::var("HOME") {
            let home_path = PathBuf::from(&home);
            elan_roots.push(home_path.join(".elan"));
            let mut anc = home_path.parent();
            for _ in 0..3 {
                if let Some(p) = anc {
                    elan_roots.push(p.join(".elan"));
                    elan_roots.push(p.join("caches/elan"));
                    anc = p.parent();
                }
            }
        }
        for sys_elan in FLEET_SYSTEM_ELAN_ROOTS {
            let p = PathBuf::from(sys_elan);
            if p.is_dir() && !elan_roots.contains(&p) {
                elan_roots.push(p);
            }
        }
        if !is_untrusted {
            if let Ok(cwd) = std::env::current_dir() {
                let mut anc = Some(cwd.as_path());
                for _ in 0..4 {
                    if let Some(p) = anc {
                        if p.join(".elan/toolchains").is_dir() {
                            elan_roots.push(p.join(".elan"));
                        }
                        if p.join("caches/elan/toolchains").is_dir() {
                            elan_roots.push(p.join("caches/elan"));
                        }
                        anc = p.parent();
                    }
                }
            }
            if let Ok(path_var) = std::env::var("PATH") {
                for dir in std::env::split_paths(&path_var) {
                    if let Some(parent) = dir.parent() {
                        if parent.join("toolchains").is_dir() {
                            elan_roots.push(parent.to_path_buf());
                        } else if let Some(gp) = parent.parent().and_then(|p| p.parent()) {
                            if gp.join("toolchains").is_dir() {
                                elan_roots.push(gp.to_path_buf());
                            }
                        }
                    }
                }
            }
        }
    }
    for root in &elan_roots {
        let exact_tc = root.join("toolchains").join(&tc_dir_name).join("bin/lean");
        if exact_tc.is_file() {
            candidate_bins.push(exact_tc);
        }
    }
    if candidate_bins.is_empty() {
        if let Some(nix_lean) = option_env!("TURBO_LEAN_NIX_DEFAULT_LEAN").filter(|s| !s.is_empty())
        {
            let p = PathBuf::from(nix_lean);
            if p.is_file() {
                candidate_bins.push(p);
            }
        }
    }
    let strict_tc = is_untrusted
        || !is_toolchain_eligible_for_fleet_fallback(toolchain)
        || std::env::var("TURBO_LEAN_STRICT_TOOLCHAIN")
            .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
            .unwrap_or(false);
    let allow_explicit_fallback = allow_toolchain_fallback_opt_in() && !strict_tc;
    let mut used_fallback_tc = false;
    if candidate_bins.is_empty() && allow_explicit_fallback {
        for root in &elan_roots {
            let v435 = root
                .join("toolchains")
                .join("leanprover--lean4---v4.36.0")
                .join("bin/lean");
            if v435.is_file() {
                candidate_bins.push(v435);
                used_fallback_tc = true;
            }
        }
    }
    if candidate_bins.is_empty() && !is_untrusted && (!has_specific_tc || allow_explicit_fallback) {
        if let Ok(path_var) = std::env::var("PATH") {
            for dir in std::env::split_paths(&path_var) {
                let cand = dir.join("lean");
                if cand.is_file() {
                    if path_is_elan_proxy_bin(&cand) {
                        continue;
                    }
                    if has_specific_tc && !path_has_toolchain_component(&cand, &tc_dir_name) {
                        used_fallback_tc = true;
                    }
                    candidate_bins.push(cand);
                }
            }
        }
    }
    if candidate_bins.is_empty() && (!has_specific_tc || allow_explicit_fallback) {
        for root in &elan_roots {
            let tc_dir = root.join("toolchains");
            if let Ok(entries) = fs::read_dir(&tc_dir) {
                let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
                dirs.sort();
                dirs.reverse();
                for d in dirs {
                    let cand = d.join("bin/lean");
                    if cand.is_file() {
                        if has_specific_tc {
                            used_fallback_tc = true;
                        }
                        candidate_bins.push(cand);
                    }
                }
            }
        }
    }
    let lean_bin = candidate_bins
        .into_iter()
        .find(|cand| {
            let c = cand.canonicalize().unwrap_or_else(|_| cand.clone());
            !c.starts_with(&canon_proj)
        })
        .ok_or_else(|| {
            let roots_str = elan_roots
                .iter()
                .map(|r| r.display().to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let olean_note = match detect_project_olean_header_sample(&canon_proj) {
                Some((op, ver, gh)) => format!(
                    "; detected prebuilt `.olean` `{}` with version `{}` (githash `{}`)",
                    op.display(),
                    ver,
                    gh
                ),
                None => String::new(),
            };
            anyhow::anyhow!(
                "Could not locate installed `lean` compiler binary matching toolchain `{}` for {} (scanned elan roots: [{}]{}): fail-closed toolchain gate",
                toolchain,
                project_dir.display(),
                roots_str,
                olean_note
            )
        })?;
    let canon_bin = lean_bin.canonicalize().unwrap_or_else(|_| lean_bin.clone());
    if canon_bin.starts_with(&canon_proj) {
        anyhow::bail!(
            "Refusing to execute `lean` compiler binary `{}` located inside project directory `{}`: fail-closed toolchain gate",
            canon_bin.display(),
            canon_proj.display()
        );
    }
    let githash_key = compute_lean_githash_key(&canon_bin);
    let cache = LEAN_INFO_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some((gh, lib_lean, lib)) = guard.get(&(canon_bin.clone(), githash_key.clone())) {
            if !has_specific_tc
                || used_fallback_tc
                || path_has_toolchain_component(&canon_bin, &tc_dir_name)
            {
                let (gh, lib_lean, lib) = (gh.clone(), lib_lean.clone(), lib.clone());
                drop(guard);
                if used_fallback_tc || crate::lake_build::worktree_auto_link_disabled(&canon_proj) {
                    enforce_project_olean_githash_gate(
                        &canon_proj,
                        toolchain,
                        &canon_bin,
                        &gh,
                        &elan_roots,
                    )?;
                }
                return Ok((canon_bin, gh, lib_lean, lib));
            }
        }
    }
    let (githash, _) = query_lean_githash_cached(&canon_bin, &crate::trusted_tools::trusted_sys_path())?;
    // Verify that `canon_bin` matches the requested `toolchain` when `strict_tc` and `has_specific_tc` are true
    if !used_fallback_tc
        && has_specific_tc
        && !path_has_toolchain_component(&canon_bin, &tc_dir_name)
    {
        let is_nix_default = option_env!("TURBO_LEAN_NIX_DEFAULT_LEAN")
            .filter(|s| !s.is_empty())
            .and_then(|p| Path::new(p).canonicalize().ok())
            .as_deref()
            == Some(canon_bin.as_path());
        if (is_untrusted && !is_nix_default)
            || path_is_inside_any_toolchains_dir(&canon_bin)
            || path_is_elan_proxy_bin(&canon_bin)
        {
            anyhow::bail!(
                "Resolved `lean` binary `{}` does not match requested toolchain `{}`: fail-closed toolchain gate",
                canon_bin.display(),
                toolchain
            );
        }
        let Some(expected_ver) = extract_toolchain_version_token(toolchain) else {
            anyhow::bail!(
                "Resolved `lean` binary `{}` outside toolchains dir cannot be verified for toolchain `{}`: fail-closed toolchain gate",
                canon_bin.display(),
                toolchain
            );
        };
        let is_hex_commit =
            expected_ver.len() >= 7 && expected_ver.chars().all(|c| c.is_ascii_hexdigit());
        if is_hex_commit {
            if !githash.starts_with(&expected_ver) {
                anyhow::bail!(
                    "Resolved `lean` binary `{}` githash `{}` does not match requested commit toolchain `{}`: fail-closed toolchain gate",
                    canon_bin.display(),
                    githash,
                    toolchain
                );
            }
        } else if expected_ver
            .chars()
            .next()
            .map(|c| c.is_ascii_digit())
            .unwrap_or(false)
        {
            let ver_out = Command::new(&canon_bin)
                .env("PATH", crate::trusted_tools::trusted_sys_path())
                .arg("--version")
                .output()
                .context("Failed to execute `lean --version` for toolchain verification")?;
            let ver_str = String::from_utf8_lossy(&ver_out.stdout);
            if !ver_out.status.success()
                || !lean_version_output_matches_exact(&ver_str, &expected_ver)
            {
                anyhow::bail!(
                    "Resolved `lean` binary `{}` reported version `{}` which does not match requested toolchain `{}`: fail-closed toolchain gate",
                    canon_bin.display(),
                    ver_str.trim(),
                    toolchain
                );
            }
        } else {
            anyhow::bail!(
                "Resolved `lean` binary `{}` outside toolchains dir cannot be verified for non-semver toolchain `{}`: fail-closed toolchain gate",
                canon_bin.display(),
                toolchain
            );
        }
    }
    let prefix_root = canon_bin
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .filter(|p| p.join("lib/lean").is_dir())
        .or_else(|| {
            let out = Command::new(&canon_bin)
        .env("PATH", "/usr/bin:/bin")
                .arg("--print-prefix")
                .output()
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let p = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim().to_string());
            let canon_p = p.canonicalize().unwrap_or(p);
            if canon_p.join("lib/lean").is_dir() {
                Some(canon_p)
            } else {
                None
            }
        })
        .ok_or_else(|| {
            anyhow::anyhow!(
                "Could not resolve valid toolchain library prefix (`lib/lean`) for compiler `{}`: fail-closed toolchain gate",
                canon_bin.display()
            )
        })?;
    let lib_lean = prefix_root.join("lib/lean");
    let lib = prefix_root.join("lib");
    if let Ok(mut guard) = cache.lock() {
        guard.insert(
            (canon_bin.clone(), githash_key),
            (githash.clone(), lib_lean.clone(), lib.clone()),
        );
    }
    if used_fallback_tc || crate::lake_build::worktree_auto_link_disabled(&canon_proj) {
        enforce_project_olean_githash_gate(
            &canon_proj,
            toolchain,
            &canon_bin,
            &githash,
            &elan_roots,
        )?;
    }
    Ok((canon_bin, githash, lib_lean, lib))
}
/// Absolute verifier tools from one installed toolchain. Never derive these from Lake's
/// environment: Lake prepends project executable directories to PATH.
#[derive(Clone, Debug)]
pub(crate) struct ToolchainExecutables {
    pub lean: PathBuf,
    pub lake: PathBuf,
    pub leanc: PathBuf,
}

impl ToolchainExecutables {
    pub fn resolve(project: &Path, toolchain: &str) -> Result<Self> {
        let project = lake_build::find_project_root(project);
        let (lean, _, _, _) = resolve_toolchain_compiler_with_trust(&project, toolchain, true)?;
        let tools = Self::from_lean(&lean)?;
        let project = project.canonicalize()?;
        for tool in [&tools.lean, &tools.lake, &tools.leanc] {
            anyhow::ensure!(
                !tool.starts_with(&project),
                "Verifier executable `{}` is inside project: fail-closed toolchain gate",
                tool.display()
            );
        }
        Ok(tools)
    }

    pub fn from_lean(lean: &Path) -> Result<Self> {
        anyhow::ensure!(
            lean.is_absolute(),
            "Verifier compiler `{}` must be absolute: fail-closed toolchain gate",
            lean.display()
        );
        let lean = lean.canonicalize().with_context(|| {
            format!(
                "Missing verifier compiler `{}`: fail-closed toolchain gate",
                lean.display()
            )
        })?;
        let bin = lean
            .parent()
            .context("Missing verifier toolchain bin directory")?;
        let sibling = |name: &str| -> Result<PathBuf> {
            let path = bin.join(name);
            let canonical = path.canonicalize().with_context(|| {
                format!(
                    "Missing required toolchain sibling `{}`: fail-closed toolchain gate",
                    path.display()
                )
            })?;
            anyhow::ensure!(
                canonical.is_file() && canonical.parent() == Some(bin),
                "Invalid toolchain sibling `{}`: fail-closed toolchain gate",
                path.display()
            );
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                anyhow::ensure!(
                    canonical.metadata()?.permissions().mode() & 0o111 != 0,
                    "Toolchain sibling `{}` is not executable: fail-closed toolchain gate",
                    path.display()
                );
            }
            Ok(canonical)
        };
        Ok(Self {
            lake: sibling("lake")?,
            leanc: sibling("leanc")?,
            lean,
        })
    }

    pub fn path(&self) -> String {
        verifier_path(&self.lean)
    }

    pub fn lake_build_path(&self, canon_dir: &Path) -> String {
        trusted_lake_build_path(&self.lean, canon_dir)
    }

    pub fn apply_env(&self, env: &mut HashMap<String, String>) {
        env.insert("PATH".into(), self.path());
        for (name, path) in [
            ("LEAN", &self.lean),
            ("LAKE", &self.lake),
            ("LEANC", &self.leanc),
        ] {
            env.insert(name.into(), path.to_string_lossy().into_owned());
        }
    }
}

impl PackageConfig {
    // Keep "." as a Git pathspec, but never embed it in an artifact name.
    pub(crate) fn build_root(&self) -> PathBuf {
        if self.build_dir == Path::new(".") {
            self.pkg_root.clone()
        } else {
            self.pkg_root.join(&self.build_dir)
        }
    }

    pub(crate) fn pkg_src_dir(&self) -> PathBuf {
        if self.src_dir == Path::new(".") || self.src_dir.as_os_str().is_empty() { self.pkg_root.clone() } else { self.pkg_root.join(&self.src_dir) }
    }
    pub(crate) fn lib_src_dir(&self, lib: &LeanLibConfig) -> PathBuf {
        match &lib.src_dir { Some(sd) if sd != Path::new(".") && !sd.as_os_str().is_empty() => self.pkg_src_dir().join(sd), _ => self.pkg_src_dir() }
    }
    pub(crate) fn exe_src_dir(&self, exe: &LeanExeConfig) -> PathBuf {
        match &exe.src_dir { Some(sd) if sd != Path::new(".") && !sd.as_os_str().is_empty() => self.pkg_src_dir().join(sd), _ => self.pkg_src_dir() }
    }

    /// Expected linked executable path for `exe` (`<pkg_root>/<build_dir>/<bin_dir>/<exe_name>`).
    pub fn exe_binary_path(&self, exe: &LeanExeConfig) -> PathBuf {
        let stem = exe
            .exe_name
            .clone()
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| module_name_to_rel_slash(&exe.name).replace('/', "-"));
        let mut rel = PathBuf::from(&stem);
        let suffix = std::env::consts::EXE_SUFFIX;
        if !suffix.is_empty() && !stem.ends_with(suffix) {
            let mut os = rel.into_os_string();
            os.push(suffix);
            rel = PathBuf::from(os);
        }
        self.build_root().join(&self.bin_dir).join(rel)
    }
}

/// Only the resolved toolchain and fixed system utilities, never caller/project bins.
pub(crate) fn verifier_path(lean: &Path) -> String {
    let sys = crate::trusted_tools::trusted_sys_path();
    match lean.parent().filter(|p| p.is_absolute()) {
        Some(bin) => format!("{}:{sys}", bin.display()),
        None => sys,
    }
}

///Trusted `lake build` PATH: toolchain bin first, then caller's existing absolute PATH entries
/// outside the checkout's `.lake/` tree (so `LEAN_CC` wrappers can resolve `ccache`/`clang`/`lld`),
/// plus standard system utility directories.
pub(crate) fn trusted_lake_build_path(lean: &Path, canon_dir: &Path) -> String {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let lake_sub = canon_dir.join(".lake");
    let has_lake_component = |p: &Path| p.components().any(|c| c.as_os_str() == ".lake");
    let mut push_dir = |p: PathBuf| {
        if p.is_absolute()
            && !p.starts_with(&lake_sub)
            && !has_lake_component(&p)
            && !dirs.contains(&p)
        {
            dirs.push(p);
        }
    };
    if let Some(bin) = lean.parent() {
        push_dir(bin.to_path_buf());
    }
    if let Some(raw) = std::env::var_os("PATH") {
        for entry in std::env::split_paths(&raw) {
            if entry.is_absolute() && entry.is_dir() && !has_lake_component(&entry) {
                let canon_ok = entry
                    .canonicalize()
                    .map(|c| !c.starts_with(&lake_sub) && !has_lake_component(&c))
                    .unwrap_or(false);
                if canon_ok {
                    push_dir(entry);
                }
            }
        }
    }
    for sys in ["/usr/local/bin", "/usr/bin", "/bin"] {
        push_dir(PathBuf::from(sys));
    }
    std::env::join_paths(&dirs)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|_| verifier_path(lean))
}

/// Revalidate toolchain siblings and replace executable overrides after supplied envs.
pub(crate) fn verifier_command(lean: &Path, env: &HashMap<String, String>) -> Result<Command> {
    let tools = ToolchainExecutables::from_lean(lean)?;
    let mut env = env.clone();
    tools.apply_env(&mut env);
    let mut command = Command::new(&tools.lean);
    command.envs(env);
    Ok(command)
}

/// Parse `lake-manifest.json` in `project_dir` if present. `packagesDir`, package names and
/// `subDir` must stay inside the workspace; so must a `path` dependency's `dir` when
/// `is_untrusted` (a trusted workspace may point one at a sibling checkout, as Lake allows).
pub fn parse_lake_manifest(
    project_dir: &Path,
    is_untrusted: bool,
) -> Result<(PathBuf, Vec<ManifestPackageEntry>, Option<String>)> {
    let manifest_path = project_dir.join("lake-manifest.json");
    if !manifest_path.is_file() {
        return Ok((PathBuf::from(".lake/packages"), Vec::new(), None));
    }
    let raw = fs::read_to_string(&manifest_path)
        .with_context(|| format!("Failed to read {}", manifest_path.display()))?;
    parse_lake_manifest_str(project_dir, &manifest_path, &raw, is_untrusted)
}

pub(crate) fn parse_lake_manifest_str(
    project_dir: &Path,
    manifest_path: &Path,
    raw: &str,
    is_untrusted: bool,
) -> Result<(PathBuf, Vec<ManifestPackageEntry>, Option<String>)> {
    let val: serde_json::Value = serde_json::from_str(raw)
        .with_context(|| format!("Invalid JSON in {}", manifest_path.display()))?;
    let manifest_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
    let packages_dir_str = val
        .get("packagesDir")
        .and_then(|v| v.as_str())
        .unwrap_or(".lake/packages");
    let packages_dir = lake_rel_path("packagesDir", packages_dir_str)?;
    let mut entries = Vec::new();
    if let Some(pkgs) = val.get("packages").and_then(|v| v.as_array()) {
        for pkg in pkgs {
            let raw_name = pkg.get("name").and_then(|v| v.as_str()).unwrap_or("");
            let dir_name = module_name_to_rel_slash(raw_name).replace('/', ".");
            let dir_name = if dir_name.is_empty() {
                clean_lake_ident(raw_name)
            } else {
                dir_name
            };
            if dir_name.is_empty() {
                continue;
            }
            // The name is a directory under `packagesDir`.
            if dir_name.contains('/') || dir_name == "." || dir_name == ".." || raw_name.contains('/') {
                anyhow::bail!(
                    "Unsupported package name `{}` in {}: fail-closed static Lake config gate",
                    dir_name,
                    manifest_path.display()
                );
            }
            let name = lake_module_ident(raw_name)
                .map(|c| pkg_base_from_canon(&c))
                .unwrap_or_else(|_| dir_name.clone());
            let pkg_type = pkg
                .get("type")
                .and_then(|v| v.as_str())
                .unwrap_or("git")
                .to_string();
            let sub_dir = pkg
                .get("subDir")
                .and_then(|v| v.as_str())
                .filter(|s| !s.is_empty())
                .map(|sd| lake_rel_path("subDir", sd))
                .transpose()?;
            let base_dir = if pkg_type == "path" {
                if let Some(d) = pkg.get("dir").and_then(|v| v.as_str()) {
                    if is_untrusted {
                        lake_rel_path("dir", d)?;
                    }
                    project_dir.join(d)
                } else {
                    project_dir.join(&packages_dir).join(&dir_name)
                }
            } else {
                project_dir.join(&packages_dir).join(&dir_name)
            };
            let dir = match sub_dir {
                Some(sd) => base_dir.join(sd),
                None => base_dir,
            };
            entries.push(ManifestPackageEntry {
                name,
                pkg_type,
                dir,
                rev: pkg.get("rev").and_then(|v| v.as_str()).map(String::from),
                url: pkg.get("url").and_then(|v| v.as_str()).map(String::from),
                config_file: pkg
                    .get("configFile")
                    .and_then(|v| v.as_str())
                    .map(String::from),
                inherited: pkg
                    .get("inherited")
                    .and_then(|v| v.as_bool())
                    .unwrap_or(false),
            });
        }
    }
    Ok((packages_dir, entries, Some(manifest_hash)))
}
pub(super) fn check_extern_lib_artifact(
    build_root: &Path,
    raw_name: &str,
) -> (Option<PathBuf>, Option<String>) {
    let clean = clean_lake_ident(raw_name);
    let base_name = clean.strip_prefix("lib").unwrap_or(&clean);
    let lib_dir = build_root.join("lib");
    let candidates = [
        lib_dir.join(format!("lib{}.a", base_name)),
        lib_dir.join(format!("{}.a", clean)),
        lib_dir.join(format!("lib{}.so", base_name)),
        lib_dir.join(format!("lib{}.dylib", base_name)),
    ];
    for cand in candidates {
        if cand.is_file() {
            if let Ok(bytes) = fs::read(&cand) {
                let h = blake3::hash(&bytes).to_hex().to_string();
                return (Some(cand), Some(h));
            }
        }
    }
    (None, None)
}
pub(super) fn update_hasher_lp(h: &mut blake3::Hasher, s: &[u8]) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s);
}

pub(super) fn update_hasher_lean_options(h: &mut blake3::Hasher, opts: &LeanOptionsMap) {
    h.update(&(opts.len() as u64).to_le_bytes());
    for (k, v) in opts {
        h.update(&(k.0.len() as u64).to_le_bytes());
        for p in &k.0 {
            match p {
                LeanNamePart::Str(s) => {
                    h.update(&[1]);
                    update_hasher_lp(h, s.as_bytes());
                }
                LeanNamePart::Num(n) => {
                    h.update(&[2]);
                    h.update(&n.to_le_bytes());
                }
            }
        }
        match v {
            LeanOptionValue::Bool(b) => {
                h.update(&[1, u8::from(*b)]);
            }
            LeanOptionValue::Nat(n) => {
                h.update(&[2]);
                h.update(&n.to_le_bytes());
            }
            LeanOptionValue::Str(s) => {
                h.update(&[3]);
                update_hasher_lp(h, s.as_bytes());
            }
        }
    }
}

pub(super) fn compute_package_config_digest(pkg: &PackageConfig, raw_config_hash: &str) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-pkg-config-v5\n");
    update_hasher_lp(&mut h, crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    update_hasher_lp(&mut h, pkg.name.as_bytes());
    update_hasher_lp(&mut h, pkg.base_name.as_bytes());
    update_hasher_lp(&mut h, pkg.config_file_kind.as_bytes());
    update_hasher_lp(&mut h, raw_config_hash.as_bytes());
    // Keep the v5 default spelling in the digest, without adding "/./" to source paths.
    // The raw configuration hash above still binds explicit directory declarations.
    let src_dir = if pkg.src_dir.as_os_str().is_empty() {
        Path::new(".")
    } else {
        &pkg.src_dir
    };
    update_hasher_lp(&mut h, src_dir.to_string_lossy().as_bytes());
    update_hasher_lp(&mut h, pkg.build_dir.to_string_lossy().as_bytes());
    if pkg.bin_dir != Path::new("bin") {
        h.update(b"bin_dir:");
        update_hasher_lp(&mut h, pkg.bin_dir.to_string_lossy().as_bytes());
    }
    update_hasher_lp(&mut h, pkg.lean_lib_dir.to_string_lossy().as_bytes());
    update_hasher_lp(&mut h, pkg.native_lib_dir.to_string_lossy().as_bytes());
    update_hasher_lp(&mut h, pkg.ir_dir.to_string_lossy().as_bytes());
    update_hasher_lp(&mut h, pkg.packages_dir.to_string_lossy().as_bytes());
    h.update(&[
        u8::from(pkg.precompile_modules),
        match pkg.platform_independent {
            None => 0,
            Some(false) => 1,
            Some(true) => 2,
        },
    ]);
    h.update(&(pkg.default_targets.len() as u64).to_le_bytes());
    for dt in &pkg.default_targets {
        update_hasher_lp(&mut h, dt.as_bytes());
    }
    h.update(&(pkg.more_lean_args.len() as u64).to_le_bytes());
    for a in &pkg.more_lean_args {
        update_hasher_lp(&mut h, a.as_bytes());
    }
    h.update(&(pkg.weak_lean_args.len() as u64).to_le_bytes());
    for a in &pkg.weak_lean_args {
        update_hasher_lp(&mut h, a.as_bytes());
    }
    update_hasher_lean_options(&mut h, &pkg.lean_options);
    h.update(&(pkg.libs.len() as u64).to_le_bytes());
    for lib in &pkg.libs {
        update_hasher_lp(&mut h, lib.name.as_bytes());
        if let Some(ref ln) = lib.lib_name {
            h.update(b"lib_name:");
            update_hasher_lp(&mut h, ln.as_bytes());
        }
        match lib.src_dir {
            Some(ref sd) => {
                h.update(&[1]);
                update_hasher_lp(&mut h, sd.to_string_lossy().as_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
        h.update(&[
            match lib.precompile_modules {
                None => 0,
                Some(false) => 1,
                Some(true) => 2,
            },
            match lib.platform_independent {
                None => 0,
                Some(false) => 1,
                Some(true) => 2,
            },
            u8::from(lib.is_default_target),
        ]);
        h.update(&(lib.default_facets.len() as u64).to_le_bytes());
        for df in &lib.default_facets {
            update_hasher_lp(&mut h, df.as_bytes());
        }
        h.update(&(lib.roots.len() as u64).to_le_bytes());
        for r in &lib.roots {
            update_hasher_lp(&mut h, r.as_bytes());
        }
        h.update(&(lib.globs.len() as u64).to_le_bytes());
        for g in &lib.globs {
            match g {
                GlobSpec::One(m) => {
                    h.update(&[1]);
                    update_hasher_lp(&mut h, m.as_bytes());
                }
                GlobSpec::Submodules(m) => {
                    h.update(&[2]);
                    update_hasher_lp(&mut h, m.as_bytes());
                }
                GlobSpec::AndSubmodules(m) => {
                    h.update(&[3]);
                    update_hasher_lp(&mut h, m.as_bytes());
                }
            }
        }
        update_hasher_lean_options(&mut h, &lib.lean_options);
        h.update(&(lib.more_lean_args.len() as u64).to_le_bytes());
        for a in &lib.more_lean_args {
            update_hasher_lp(&mut h, a.as_bytes());
        }
        h.update(&(lib.weak_lean_args.len() as u64).to_le_bytes());
        for a in &lib.weak_lean_args {
            update_hasher_lp(&mut h, a.as_bytes());
        }
    }
    h.update(&(pkg.exes.len() as u64).to_le_bytes());
    for exe in &pkg.exes {
        update_hasher_lp(&mut h, exe.name.as_bytes());
        if let Some(ref en) = exe.exe_name {
            h.update(b"exe_name:");
            update_hasher_lp(&mut h, en.as_bytes());
        }
        match exe.src_dir {
            Some(ref sd) => {
                h.update(&[1]);
                update_hasher_lp(&mut h, sd.to_string_lossy().as_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
        update_hasher_lp(&mut h, exe.root.as_bytes());
        h.update(&[
            u8::from(exe.support_interpreter),
            match exe.platform_independent {
                None => 0,
                Some(false) => 1,
                Some(true) => 2,
            },
            u8::from(exe.is_default_target),
        ]);
        update_hasher_lean_options(&mut h, &exe.lean_options);
        h.update(&(exe.more_lean_args.len() as u64).to_le_bytes());
        for a in &exe.more_lean_args {
            update_hasher_lp(&mut h, a.as_bytes());
        }
        h.update(&(exe.weak_lean_args.len() as u64).to_le_bytes());
        for a in &exe.weak_lean_args {
            update_hasher_lp(&mut h, a.as_bytes());
        }
    }
    h.update(&(pkg.extern_libs.len() as u64).to_le_bytes());
    for ext in &pkg.extern_libs {
        update_hasher_lp(&mut h, ext.name.as_bytes());
        h.update(&[u8::from(ext.is_dynamic_recipe)]);
        // A dynamic `extern_lib` recipe is always materialized by `materialize_lake_recipes`
        // (trusted mode) and folded by `fold_materialized_recipe_config_digests` (both trusted
        // and untrusted modes). Hashing whatever pre-build archive happened to sit on disk
        // before materialization makes cold vs. warm `pre_recipe_config_digest` disagree.
        let static_blake3 = if ext.is_dynamic_recipe {
            None
        } else {
            ext.static_artifact_blake3.as_deref()
        };
        match static_blake3 {
            Some(bh) => {
                h.update(&[1]);
                update_hasher_lp(&mut h, bh.as_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    // The `input_*` / `needs` *declarations* are already pinned by `raw_config_hash`. The input
    // file *contents* are deliberately not folded in here: they only affect the libraries that
    // `needs` them, so `module_lake_input_digest` folds them per module instead of invalidating
    // every module of the package.
    h.finalize().to_hex().to_string()
}
use crate::shm_cache::{strip_toml_comment, strip_toml_comment_state};
pub(super) fn toml_step_5state(b: &[u8], i: &mut usize, q: &mut u8, brk: &mut i32, brc: &mut i32) -> bool {
    let c = b[*i];
    match *q {
        0 if b[*i..].starts_with(b"\"\"\"") => { *q = 2; *i += 3; return true; }
        0 if b[*i..].starts_with(b"'''") => { *q = 4; *i += 3; return true; }
        0 => match c {
            b'"' => *q = 1, b'\'' => *q = 3, b'[' => *brk += 1, b'{' => *brc += 1,
            b']' => { *brk -= 1; if *brk < 0 { return false; } }
            b'}' => { *brc -= 1; if *brc < 0 { return false; } }
            _ => {}
        },
        1 | 2 if c == b'\\' => { *i += if *i + 1 < b.len() { 2 } else { 1 }; return true; }
        1 => { if matches!(c, b'\n' | b'\r') { return false; } if c == b'"' { *q = 0; } }
        3 => { if matches!(c, b'\n' | b'\r') { return false; } if c == b'\'' { *q = 0; } }
        2 | 4 if c == (if *q == 2 { b'"' } else { b'\'' }) => {
            let k = b[*i..].iter().take_while(|&&x| x == c).count();
            if k > 5 { return false; } else if k >= 3 { *q = 0; }
            *i += k; return true;
        }
        _ => {}
    }
    *i += 1; true
}
pub(super) fn split_toml_comma_ml(s: &str) -> Result<Vec<String>> {
    let (b, mut i, mut start, mut q, mut brk, mut brc, mut items) = (s.as_bytes(), 0, 0, 0u8, 0i32, 0i32, Vec::new());
    while i < b.len() {
        if q == 0 && brk == 0 && brc == 0 && b[i] == b',' {
            let t = s[start..i].trim();
            if !t.is_empty() { items.push(t.to_string()); }
            i += 1; start = i;
        } else if !toml_step_5state(b, &mut i, &mut q, &mut brk, &mut brc) {
            anyhow::bail!("Malformed or unclosed literal in TOML expression: `{s}`");
        }
    }
    anyhow::ensure!(q == 0 && brk == 0 && brc == 0, "Malformed or unclosed literal in TOML expression: `{s}`");
    let t = s[start..].trim();
    if !t.is_empty() { items.push(t.to_string()); }
    Ok(items)
}
pub(super) fn split_top_level_comma(s: &str) -> Result<Vec<String>> {
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut in_double = false;
    let mut in_single = false;
    let mut in_guillemet = false;
    let mut bracket_depth = 0i32;
    let mut brace_depth = 0i32;
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if i == 0 && (s.contains("\"\"\"") || s.contains("'''")) { return split_toml_comma_ml(s); }
        if in_double {
            cur.push(c);
            if c == '\\' && i + 1 < chars.len() {
                i += 1;
                cur.push(chars[i]);
            } else if c == '"' {
                in_double = false;
            }
        } else if in_single {
            cur.push(c);
            if c == '\'' {
                in_single = false;
            }
        } else {
            match c {
                '«' => {
                    in_guillemet = true;
                    cur.push(c);
                }
                '»' => {
                    in_guillemet = false;
                    cur.push(c);
                }
                '"' => {
                    in_double = true;
                    cur.push(c);
                }
                '\'' if !in_guillemet
                    && !(i > 0
                        && (chars[i - 1].is_alphanumeric()
                            || matches!(chars[i - 1], '_' | '\'' | '»'))) =>
                {
                    in_single = true;
                    cur.push(c);
                }
                '[' => {
                    bracket_depth += 1;
                    cur.push(c);
                }
                ']' => {
                    bracket_depth -= 1;
                    cur.push(c);
                }
                '{' => {
                    brace_depth += 1;
                    cur.push(c);
                }
                '}' => {
                    brace_depth -= 1;
                    cur.push(c);
                }
                ',' if bracket_depth == 0 && brace_depth == 0 => {
                    let trimmed = cur.trim().to_string();
                    if !trimmed.is_empty() {
                        items.push(trimmed);
                    }
                    cur.clear();
                }
                _ => cur.push(c),
            }
        }
        i += 1;
    }
    if in_double || in_single || bracket_depth != 0 || brace_depth != 0 {
        anyhow::bail!("Malformed or unclosed literal in TOML expression: `{}`", s);
    }
    let trimmed = cur.trim().to_string();
    if !trimmed.is_empty() {
        items.push(trimmed);
    }
    Ok(items)
}
pub(super) fn parse_toml_string(val: &str) -> Result<String> {
    let (s, mut i, mut q, mut brk, mut brc) = (val.trim(), 0usize, 0u8, 0i32, 0i32);
    anyhow::ensure!(s.starts_with(['"', '\'']) && toml_step_5state(s.as_bytes(), &mut i, &mut q, &mut brk, &mut brc), "Expected TOML string literal, found `{val}`");
    while i < s.len() && q != 0 {
        anyhow::ensure!(toml_step_5state(s.as_bytes(), &mut i, &mut q, &mut brk, &mut brc), "Malformed TOML string literal `{val}`");
    }
    anyhow::ensure!(q == 0 && i == s.len(), "Expected single TOML string literal, found `{val}`");
    fn strip_nl(r: &str) -> &str { r.strip_prefix("\r\n").or_else(|| r.strip_prefix('\n')).unwrap_or(r) }
    if let Some(inner) = s.strip_prefix("'''").and_then(|r| r.strip_suffix("'''")) { return Ok(strip_nl(inner).to_string()); }
    if let Some(inner) = s.strip_prefix('\'').and_then(|r| r.strip_suffix('\'')) { return Ok(inner.to_string()); }
    let (inner, ml) = s.strip_prefix("\"\"\"").and_then(|r| r.strip_suffix("\"\"\"")).map_or((&s[1..s.len() - 1], false), |r| (strip_nl(r), true));
    let (chars, mut idx, mut out) = (inner.chars().collect::<Vec<_>>(), 0usize, String::with_capacity(inner.len()));
    while idx < chars.len() {
        if chars[idx] == '\\' && idx + 1 < chars.len() {
            idx += 1;
            match chars[idx] {
                'n' => out.push('\n'), 'r' => out.push('\r'), 't' => out.push('\t'),
                'b' => out.push('\u{8}'), 'f' => out.push('\u{c}'), '\\' => out.push('\\'), '"' => out.push('"'),
                u @ ('u' | 'U') => {
                    let len = if u == 'u' { 4 } else { 8 };
                    let hex: String = chars.get(idx + 1..idx + 1 + len).unwrap_or(&[]).iter().collect();
                    let Some(c) = (hex.len() == len).then(|| u32::from_str_radix(&hex, 16).ok()).flatten().and_then(char::from_u32) else {
                        anyhow::bail!("Invalid `\\{u}` escape in string `{val}`");
                    };
                    out.push(c); idx += len;
                }
                c if ml && matches!(c, ' ' | '\t' | '\r' | '\n') => {
                    let mut saw_nl = matches!(c, '\r' | '\n');
                    while idx + 1 < chars.len() && chars[idx + 1].is_ascii_whitespace() { idx += 1; saw_nl |= matches!(chars[idx], '\r' | '\n'); }
                    anyhow::ensure!(saw_nl, "Invalid line-ending backslash in `{val}`");
                }
                other => anyhow::bail!("Unsupported escape `\\{other}` in string `{val}`"),
            }
        } else { out.push(chars[idx]); }
        idx += 1;
    }
    Ok(out)
}
pub(super) fn parse_toml_bool(val: &str) -> Result<bool> {
    match val.trim() {
        "true" => Ok(true),
        "false" => Ok(false),
        other => anyhow::bail!(
            "Expected TOML boolean (`true` or `false`), found `{}`",
            other
        ),
    }
}
pub(super) fn parse_toml_string_array(val: &str) -> Result<Vec<String>> {
    let s = val.trim();
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!("Expected TOML array `[...]`, found `{}`", val);
    }
    let inner = &s[1..s.len() - 1];
    let raw_items = split_top_level_comma(inner)?;
    let mut out = Vec::with_capacity(raw_items.len());
    for item in raw_items {
        out.push(parse_toml_string(&item)?);
    }
    Ok(out)
}
/// Validate a TOML value recursively for inline-table duplicate/conflicting keys,
/// mirroring `Lake.Toml.elabInlineTable` (`Lake/Toml/Elab/Value.lean:211-234`).
pub(super) fn validate_toml_value_keys(val: &str) -> Result<()> {
    let s = val.trim();
    if s.starts_with('{') && s.ends_with('}') {
        let mut dict: BTreeMap<Vec<String>, bool> = BTreeMap::new(); // true = static value, false = partial table
        for entry in split_top_level_comma(&s[1..s.len() - 1])? {
            let Some((k, v)) = entry.split_once('=') else {
                anyhow::bail!("Invalid inline table entry `{}`", entry);
            };
            let ks = split_toml_dotted_key(k)?;
            let mut cur = Vec::with_capacity(ks.len());
            for seg in &ks[..ks.len() - 1] {
                cur.push(seg.clone());
                if let Some(&is_static) = dict.get(&cur) {
                    if is_static {
                        anyhow::bail!(
                            "cannot redefine key `{}` in TOML inline table",
                            cur.join(".")
                        );
                    }
                } else {
                    dict.insert(cur.clone(), false);
                }
            }
            cur.push(ks[ks.len() - 1].clone());
            if dict.contains_key(&cur) {
                anyhow::bail!(
                    "cannot redefine key `{}` in TOML inline table",
                    cur.join(".")
                );
            }
            validate_toml_value_keys(v)?;
            dict.insert(cur, true);
        }
    } else if s.starts_with('[') && s.ends_with(']') {
        for item in split_top_level_comma(&s[1..s.len() - 1])? {
            validate_toml_value_keys(&item)?;
        }
    }
    Ok(())
}
pub(super) fn parse_toml_inline_table(val: &str) -> Result<BTreeMap<String, String>> {
    validate_toml_value_keys(val)?;
    let s = val.trim();
    if !s.starts_with('{') || !s.ends_with('}') {
        anyhow::bail!("Expected TOML inline table `{{...}}`, found `{}`", val);
    }
    let inner = &s[1..s.len() - 1];
    let entries = split_top_level_comma(inner)?;
    let mut map = BTreeMap::new();
    for entry in entries {
        let Some((k, v)) = entry.split_once('=') else {
            anyhow::bail!("Invalid inline table entry `{}`", entry);
        };
        let ks = split_toml_dotted_key(k)?;
        let key = ks.join(".");
        let v_trim = v.trim();
        let val_str = if (v_trim.starts_with('"') && v_trim.ends_with('"'))
            || (v_trim.starts_with('\'') && v_trim.ends_with('\''))
        {
            parse_toml_string(v_trim)?
        } else {
            v_trim.to_string()
        };
        map.insert(key, val_str);
    }
    Ok(map)
}
/// Split a TOML dotted key (`Lake/Toml/Grammar.lean:345-535`) into `simpleKey` string segments.
/// Each segment is either an `unquotedKey` (`[A-Za-z0-9_-]+`), a `basicString` (`"..."`), or a
/// `literalString` (`'...'`, no backslash escaping). Every TOML table key segment becomes `Name.str`.
pub(super) fn split_toml_dotted_key(raw: &str) -> Result<Vec<String>> {
    let mut rem = raw.trim();
    if rem.is_empty() {
        anyhow::bail!("Empty TOML key in lakefile.toml");
    }
    let mut parts = Vec::new();
    loop {
        rem = rem.trim_start();
        let Some(first) = rem.chars().next() else {
            anyhow::bail!("Trailing `.` in TOML key `{raw}` in lakefile.toml");
        };
        let (seg, rest) = if first == '"' {
            let mut idx = 1usize;
            let bytes = rem.as_bytes();
            let mut end_q = None;
            while idx < bytes.len() {
                if bytes[idx] == b'\\' {
                    idx += 2;
                    continue;
                }
                if bytes[idx] == b'"' {
                    end_q = Some(idx);
                    break;
                }
                idx += 1;
            }
            let Some(q) = end_q else {
                anyhow::bail!("Unterminated quoted TOML key `{raw}` in lakefile.toml");
            };
            (parse_toml_string(&rem[..=q])?, &rem[q + 1..])
        } else if first == '\'' {
            let Some(q) = rem[1..].find('\'') else {
                anyhow::bail!("Unterminated literal TOML key `{raw}` in lakefile.toml");
            };
            (rem[1..1 + q].to_string(), &rem[2 + q..])
        } else {
            let len: usize = rem
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
                .map(char::len_utf8)
                .sum();
            if len == 0 {
                anyhow::bail!("Unsupported TOML key `{raw}` in lakefile.toml");
            }
            (rem[..len].to_string(), &rem[len..])
        };
        if seg.is_empty() || seg.contains('»') || seg.chars().any(char::is_control) {
            anyhow::bail!("Unsupported TOML `leanOptions` key `{raw}` in lakefile.toml");
        }
        parts.push(seg);
        let rest = rest.trim_start();
        if rest.is_empty() {
            break;
        }
        if let Some(after_dot) = rest.strip_prefix('.') {
            rem = after_dot;
        } else {
            anyhow::bail!("Unsupported TOML key `{raw}` in lakefile.toml");
        }
    }
    Ok(parts)
}

/// Parse a TOML `Nat` literal (`Lake/Toml/Grammar.lean:445-485`, `Decode.lean:105-120`):
/// decimal (`0` or `[+]?[1-9](_?[0-9])*`), hex (`0x`), octal (`0o`), or binary (`0b`), with single `_` between digits.
pub(super) fn parse_toml_nat(raw: &str) -> Option<u64> {
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    let sep_digits = |body: &str, radix: u32| -> Option<u64> {
        if body.is_empty() || body.starts_with('_') || body.ends_with('_') || body.contains("__") {
            return None;
        }
        if !body.chars().all(|c| c == '_' || c.is_digit(radix)) {
            return None;
        }
        let clean: String = body.chars().filter(|&c| c != '_').collect();
        u64::from_str_radix(&clean, radix).ok()
    };
    if let Some(hex) = s.strip_prefix("0x") {
        return sep_digits(hex, 16);
    }
    if let Some(oct) = s.strip_prefix("0o") {
        return sep_digits(oct, 8);
    }
    if let Some(bin) = s.strip_prefix("0b") {
        return sep_digits(bin, 2);
    }
    let dec = s.strip_prefix('+').unwrap_or(s);
    if dec == "0" {
        return Some(0);
    }
    if dec.starts_with('0') {
        return None;
    }
    sep_digits(dec, 10)
}

pub(super) fn parse_toml_lean_option_value(raw: &str, key_ctx: &str) -> Result<LeanOptionValue> {
    let v = raw.trim();
    if v.starts_with('"') || v.starts_with('\'') {
        let s = parse_toml_string(v)?;
        if matches!(s.as_str(), "true" | "false")
            || s.parse::<u64>().is_ok()
            || s.is_empty()
            || s.chars().any(char::is_control)
        {
            anyhow::bail!(
                "Unsupported `leanOptions` string value `{}` for `{}` in lakefile.toml",
                v,
                key_ctx
            );
        }
        Ok(LeanOptionValue::Str(s))
    } else if v == "true" {
        Ok(LeanOptionValue::Bool(true))
    } else if v == "false" {
        Ok(LeanOptionValue::Bool(false))
    } else if let Some(n) = parse_toml_nat(v) {
        Ok(LeanOptionValue::Nat(n))
    } else {
        anyhow::bail!(
            "Unsupported `leanOptions` value `{}` for `{}` in lakefile.toml",
            v,
            key_ctx
        )
    }
}

/// Insert one or more TOML `leanOptions` entries under `prefix` (handling nested inline tables `{...}`).
/// Duplicate keys are rejected, matching Lake `KeyTy` / `elabInlineTable` elaboration.
pub(super) fn insert_toml_lean_option_entry(
    map: &mut LeanOptionsMap,
    prefix: &[String],
    raw_key: &str,
    raw_val: &str,
) -> Result<()> {
    let key_segs = split_toml_dotted_key(raw_key)?;
    let mut full_segs = Vec::with_capacity(prefix.len() + key_segs.len());
    full_segs.extend(prefix.iter().cloned());
    full_segs.extend(key_segs);
    let v = raw_val.trim();
    if v.starts_with('{') && v.ends_with('}') {
        validate_toml_value_keys(v)?;
        for entry in split_top_level_comma(&v[1..v.len() - 1])? {
            let Some((k, sub_v)) = entry.split_once('=') else {
                anyhow::bail!("Invalid inline table entry `{}`", entry);
            };
            insert_toml_lean_option_entry(map, &full_segs, k, sub_v)?;
        }
        return Ok(());
    }
    let name = LeanName(full_segs.into_iter().map(LeanNamePart::Str).collect());
    if map.contains_key(&name) {
        anyhow::bail!(
            "cannot redefine `leanOptions` key `{}` in lakefile.toml",
            name.to_lean_string()
        );
    }
    let val = parse_toml_lean_option_value(v, &name.to_lean_string())?;
    map.insert(name, val);
    Ok(())
}

/// Parse `leanOptions = { ... }` or `leanOptions = [ ... ]` (`Lake/Load/Toml.lean:116-140`).
pub(super) fn parse_toml_lean_options_value(val: &str, prefix: &[String]) -> Result<LeanOptionsMap> {
    validate_toml_value_keys(val)?;
    let s = val.trim();
    if s.starts_with('{') && s.ends_with('}') {
        let mut map = LeanOptionsMap::new();
        for entry in split_top_level_comma(&s[1..s.len() - 1])? {
            let Some((k, v)) = entry.split_once('=') else {
                anyhow::bail!("Invalid inline table entry `{}`", entry);
            };
            insert_toml_lean_option_entry(&mut map, prefix, k, v)?;
        }
        return Ok(map);
    }
    if s.starts_with('[') && s.ends_with(']') {
        anyhow::ensure!(
            prefix.is_empty(),
            "TOML `leanOptions` array syntax is only valid on `leanOptions = [...]`, found `{}`",
            val
        );
        let mut map = LeanOptionsMap::new();
        for item in split_top_level_comma(&s[1..s.len() - 1])? {
            let t = item.trim();
            if t.starts_with('[') && t.ends_with(']') {
                let elems = split_top_level_comma(&t[1..t.len() - 1])?;
                if elems.len() != 2 {
                    anyhow::bail!(
                        "Expected 2-element `[name, value]` in TOML `leanOptions`, found `{}`",
                        t
                    );
                }
                let name_str = parse_toml_string(&elems[0])?;
                let name = LeanName::from_str_to_name(&name_str)?;
                let opt_v = parse_toml_lean_option_value(&elems[1], &name_str)?;
                map.insert(name, opt_v);
            } else if t.starts_with('{') && t.ends_with('}') {
                let mut name_opt: Option<LeanName> = None;
                let mut val_raw_opt: Option<String> = None;
                for kv in split_top_level_comma(&t[1..t.len() - 1])? {
                    let Some((fk, fv)) = kv.split_once('=') else {
                        anyhow::bail!("Invalid TOML `leanOptions` record `{}`", t);
                    };
                    let fk_segs = split_toml_dotted_key(fk)?;
                    if fk_segs.len() != 1 {
                        anyhow::bail!(
                            "Invalid field `{}` in TOML `leanOptions` record `{}`",
                            fk,
                            t
                        );
                    }
                    match fk_segs[0].as_str() {
                        "name" => {
                            if name_opt.is_some() {
                                anyhow::bail!(
                                    "Duplicate field `name` in TOML `leanOptions` record `{}`",
                                    t
                                );
                            }
                            let ns = parse_toml_string(fv)?;
                            name_opt = Some(LeanName::from_str_to_name(&ns)?);
                        }
                        "value" => {
                            if val_raw_opt.is_some() {
                                anyhow::bail!(
                                    "Duplicate field `value` in TOML `leanOptions` record `{}`",
                                    t
                                );
                            }
                            val_raw_opt = Some(fv.trim().to_string());
                        }
                        other => {
                            anyhow::bail!(
                                "Unknown field `{}` in TOML `leanOptions` record `{}`",
                                other,
                                t
                            );
                        }
                    }
                }
                let (Some(name), Some(val_raw)) = (name_opt, val_raw_opt) else {
                    anyhow::bail!(
                        "TOML `leanOptions` record `{}` requires both `name` and `value`",
                        t
                    );
                };
                let opt_v = parse_toml_lean_option_value(&val_raw, &name.to_lean_string())?;
                map.insert(name, opt_v);
            } else {
                anyhow::bail!("Unsupported TOML `leanOptions` array item `{}`", t);
            }
        }
        return Ok(map);
    }
    anyhow::bail!(
        "Expected TOML inline table `{{...}}` or array `[...]` for `leanOptions`, found `{}`",
        val
    )
}

pub(super) fn toml_expr_is_unclosed(s: &str) -> bool {
    let (b, mut i, mut q, mut bracket_depth, mut brace_depth) = (s.as_bytes(), 0usize, 0u8, 0i32, 0i32);
    while i < b.len() {
        if !toml_step_5state(b, &mut i, &mut q, &mut bracket_depth, &mut brace_depth) { return false; }
    }
    matches!(q, 1..=4) || bracket_depth > 0 || brace_depth > 0
}

pub(super) fn parse_toml_glob_item(item: &str) -> Result<GlobSpec> {
    let str_val = parse_toml_string(item.trim())?;
    if str_val.contains(['«', '»']) {
        anyhow::bail!("Unsupported escaped TOML glob `{item}`");
    }
    let (base, mk): (&str, fn(String) -> GlobSpec) = if let Some(p) = str_val.strip_suffix(".+") {
        (p, GlobSpec::Submodules)
    } else if let Some(p) = str_val.strip_suffix(".*") {
        (p, GlobSpec::AndSubmodules)
    } else {
        (&str_val, GlobSpec::One)
    };
    Ok(mk(LeanName::from_str_to_name(base)?.to_lean_string()))
}
pub(super) fn parse_toml_globs(val: &str) -> Result<Vec<GlobSpec>> {
    let s = val.trim();
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!("Expected TOML globs array `[...]`, found `{}`", val);
    }
    let inner = &s[1..s.len() - 1];
    let items = split_top_level_comma(inner)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        out.push(parse_toml_glob_item(&item)?);
    }
    Ok(out)
}
/// `lake_rel_path`'s containment refusal (a `\`, a `..`, an absolute or prefixed path): the one
/// error class `target_src_dir` may record as `src_dir_refused` instead of propagating. A typed
/// error keeps that discrimination off the message text.
#[derive(Debug)]
pub(super) struct LakePathRefusal {
    field: String,
    raw: String,
}
impl std::fmt::Display for LakePathRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Unsupported path `{}` for `{}`: must be relative and free of `..`: fail-closed static Lake config gate", self.raw, self.field)
    }
}
impl std::error::Error for LakePathRefusal {}
/// Whether `raw` escapes its package directory: a `\`, a `..`, an absolute or prefixed path.
/// The one containment predicate, side-effect-free, shared by [`lake_rel_path`] (whose refusal
/// arm runs the static-gate call and returns the typed error) and [`set_checked_lib_name`]
/// (which tolerates such a `libName`: Lake accepts it, and `lib_name = None` already fails the
/// link side closed). Sharing the predicate instead of probing `lake_rel_path` keeps a
/// tolerated value from registering as a gate refusal, and keeps the two readings of
/// containment from drifting apart.
pub(super) fn lake_rel_path_refused(raw: &str) -> bool {
    raw.contains('\\')
        || Path::new(raw).components().any(|c| !matches!(c, std::path::Component::Normal(_) | std::path::Component::CurDir))
}
/// A lakefile or manifest directory field, which must stay relative to its package: an absolute
/// path or `..` would point builds (and their writes) outside it.
///
/// This is a containment rule, not Lake parity. Lake accepts `srcDir = "../sibling"` and builds
/// the modules a library's globs find there as that library's own: Lake 5.0.0 on Lean 4.36.0
/// applied the expanding package's and library's `leanOptions`, not the sibling's, and wrote the
/// artifacts under the expanding package. A dependency checked out below the package directory
/// (`.lake/packages/<dep>`) needs no `..` and passes this check.
pub(super) fn lake_rel_path(field: &str, raw: &str) -> Result<PathBuf> {
    if lake_rel_path_refused(raw) {
        let _ = c_abi::verify_static_lake_config(true, true, false, false);
        return Err(anyhow::Error::new(LakePathRefusal { field: field.to_string(), raw: raw.to_string() }));
    }
    let p = PathBuf::from(raw);
    // Empty and dot buildDir both mean the package root. Git needs a nonempty pathspec.
    if field == "buildDir" && (raw.is_empty() || p == Path::new(".")) {
        return Ok(PathBuf::from("."));
    }
    if matches!(field, "binDir" | "srcDir" | "buildDir" | "irDir" | "leanLibDir" | "nativeLibDir") {
        return Ok(p.components().filter(|c| *c != std::path::Component::CurDir).collect());
    }
    Ok(p)
}
/// A root `lean_lib`/`lean_exe` `srcDir` the gate refuses (riemann-hypothesis' `Challenge` and
/// `cache` use `".."`) is recorded on that target instead: `finalize_package_config` still fails
/// closed when it is a default target, and so does building any module it resolves. Dependencies
/// (and non-root resolves of a root directory) keep failing closed at once. Only the containment
/// refusal (`LakePathRefusal`) is recordable: Lake loads such a lakefile and only the confined
/// build refuses the directory. A `srcDir` naming a column-0 `def`/`abbrev` of a plain
/// lakefile, or `/`-joining literals and such names (`"src" / "cli"`, `srcRoot / "cli"`),
/// resolves through the bindings (`parse_lean_path_literal_with_bindings`) the way Lake
/// evaluates it, so it never reaches this tolerance. What still fails the parse is what the
/// static reader cannot take: a TOML type error (`srcDir = 42`), an unbound name (a lakefile
/// Lake itself refuses to load), or an expression the reader cannot evaluate (which Lake may
/// load; that residue stays fail-closed at the parse).
pub(super) fn target_src_dir(r: Result<PathBuf>, slot: &mut Option<String>, is_root_pkg: bool, loc: &dyn Fn() -> String) -> Result<Option<PathBuf>> {
    match r {
        Err(e) if is_root_pkg && e.is::<LakePathRefusal>() => {
            slot.get_or_insert(format!("{} in {}", format!("{e:#}").trim_end_matches(": fail-closed static Lake config gate"), loc()));
            Ok(None)
        }
        r => r.map(Some),
    }
}
/// Any custom `libName` disables native precompilation for the library: record it once as
/// `link_unsupported`, like every other tolerated Lake field, instead of erroring a parse Lake
/// itself accepts. An empty stem (Lake builds from it verbatim) and a stem `lake_rel_path`
/// refuses are recorded with `lib_name` left `None`, so the link side fails closed while the
/// library's modules still resolve. The pre-existing single-stem gate (upstream #869's) keeps
/// its hard error for the ROOT package through `unsupported_lake_field`, which records it on a
/// dependency instead: one dependency's `libName` must not fail the whole workspace resolve.
/// Both checks are side-effect-free: the containment reading is [`lake_rel_path_refused`], the
/// same predicate `lake_rel_path` gates on, taken without the static-gate call its refusal arm
/// runs, so a value this setter tolerates never registers as a gate refusal.
pub(super) fn set_checked_lib_name(lib: &mut LeanLibConfig, raw: &str, expr: &str, is_root_pkg: bool, loc: &dyn Fn() -> String) -> Result<()> {
    if raw.is_empty() || lake_rel_path_refused(raw) {
        lib.link_unsupported.get_or_insert_with(|| format!("Custom `libName` (`{expr}`) for native precompilation in {}", loc()));
        lib.lib_name = None;
        return Ok(());
    }
    if raw == "." || raw.contains(['/', '\0']) {
        unsupported_lake_field(&mut lib.unsupported, is_root_pkg, format!("Unsupported `libName` `{raw}`: must be a single relative file-name stem"))?;
        lib.lib_name = None;
        return Ok(());
    }
    lib.link_unsupported.get_or_insert_with(|| format!("Custom `libName` (`{expr}`) for native precompilation in {}", loc()));
    lib.lib_name = Some(raw.to_string());
    Ok(())
}
pub(super) fn reject_pkg_decl(pkg: &mut PackageConfig, is_root: bool, why: String) -> Result<()> {
    pkg.output_ownership_known = false;
    unsupported_lake_field(&mut pkg.unsupported, is_root, why)
}
/// The lakefile scope a field belongs to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LakeScope {
    Package,
    Lib,
    Exe,
}
/// How a Lake 4.36 field that turbo-lean does not read itself affects the build.
pub(super) enum LakeField {
    /// Metadata, server, linker and native-library settings: no effect on a module's
    /// `.olean`/`.ilean`/`.c` or on the trace turbo-lean writes for it.
    Passive,
    /// A compile-affecting value turbo-lean does not mirror.
    Unsupported,
    Unknown,
}
/// Classify a field by `scope`, `key` and its raw value (`lakefile.toml` or `lakefile.lean`
/// syntax). Compile-affecting fields pass only at the value turbo-lean builds with.
pub(super) fn classify_lake_field(scope: LakeScope, key: &str, val: &str) -> LakeField {
    use LakeScope::*;
    let v = val.trim();
    let only_if = |ok: bool| {
        if ok {
            LakeField::Passive
        } else {
            LakeField::Unsupported
        }
    };
    // An enum value passes only as a TOML string (decoded like Lake's `ofString?`) or as a Lean
    // `.ctor` naming a real constructor: a qualified name (`Backend.default`) or a non-constructor
    // (`.C`) can name a lakefile's own helper, and any other expression is evaluated by Lake.
    let toml_str = v
        .starts_with(['"', '\''])
        .then(|| parse_toml_string(v).ok())
        .flatten();
    let dot_ctor = v.strip_prefix('.');
    let enum_is = |toml_ok: &dyn Fn(&str) -> bool, ctors: &[&str]| match (&toml_str, dot_ctor) {
        (Some(t), _) => toml_ok(t),
        (None, Some(c)) => ctors.contains(&c),
        _ => false,
    };
    const BUILD_TYPES: [&str; 3] = ["release", "relWithDebInfo", "minSizeRel"];
    // `[ ]` and multi-line empty arrays too (comments are already stripped).
    let compact: String = v.chars().filter(|c| !c.is_whitespace()).collect();
    let empty_array = matches!(compact.as_str(), "[]" | "#[]");
    match (scope, key) {
        (_, "moreLeancArgs" | "weakLeancArgs" | "moreLinkObjs" | "moreLinkLibs" | "moreLinkArgs"
            | "weakLinkArgs" | "moreServerOptions" | "requiresModuleSystem" | "allowNonModules") => LakeField::Passive,
        (_, "buildType") => only_if(enum_is(&|t| {
            let mut cs = t.chars();
            let lower: String = cs.next().map(|c| c.to_ascii_lowercase()).into_iter().chain(cs).collect();
            BUILD_TYPES.contains(&lower.as_str())
        }, &BUILD_TYPES)),
        (_, "backend") => only_if(enum_is(&|t| matches!(t, "c" | "default"), &["c", "default"])),
        (_, "precompileImports") => only_if(v == "false"),
        (_, "dynlibs" | "plugins" | "extraDepTargets") => only_if(empty_array),
        (Lib | Exe, "needs") => only_if(empty_array),
        (Package, "version" | "versionTags" | "description" | "keywords" | "homepage" | "license"
            | "licenseFiles" | "readmeFile" | "reservoir" | "testDriver" | "testRunner" | "testDriverArgs"
            | "lintDriver" | "lintDriverArgs" | "releaseRepo" | "releaseRepo?" | "buildArchive"
            | "buildArchive?" | "preferReleaseBuild" | "moreServerArgs" | "moreGlobalServerArgs"
            | "fixedToolchain" | "restoreAllArtifacts" | "restoreAllArtifacts?" | "enableArtifactCache"
            | "enableArtifactCache?" | "libPrefixOnWindows" | "allowImportAll" | "builtinLint"
            | "builtinLint?" | "checks") => LakeField::Passive,
        (Package, "bootstrap") => only_if(v == "false"),
        // Lake 4.37 `downloadCacheService` (TOML) / `downloadCacheService?` (Lean DSL): which
        // `[[cache_service]]` Lake downloads this package's artifacts from, by `lake cache get` and
        // during optional build-cache fetches. A known field turbo-lean does not mirror (building a
        // module of the package still fails closed; the root refuses it), but it names a download
        // source, never one of the five output directories, so unlike an unknown field it leaves those
        // known (H-B10b; TauCeti in riemann-hypothesis). Other spellings stay Unknown.
        (Package, "downloadCacheService" | "downloadCacheService?") => LakeField::Unsupported,
        (Lib, "libPrefixOnWindows" | "allowImportAll") => LakeField::Passive,
        _ => LakeField::Unknown,
    }
}
/// A field turbo-lean cannot build like Lake: the root package fails closed now; a dependency
/// records `why` in `slot`, so only building one of its modules fails closed.
pub(super) fn unsupported_lake_field(slot: &mut Option<String>, is_root_pkg: bool, why: String) -> Result<()> {
    if is_root_pkg && !c_abi::verify_static_lake_config(true, true, false, false) {
        anyhow::bail!("{}: fail-closed static Lake config gate", why);
    }
    slot.get_or_insert(why);
    Ok(())
}
/// Whether a dependency package declares `name` as one of its own build targets: a custom
/// `target`, a `lean_lib`, a `lean_exe` or an `extern_lib`. turbo-lean builds none of these as a
/// `needs` prerequisite, so a dependency's `needs` on one is recorded as unsupported on the needing
/// library or executable (building one of *its* modules still fails closed) instead of
/// rejecting the whole package. ProofWidgets (Mathlib v4.36.0) declares
/// `lean_lib test where needs := #[ProofWidgets.Demos]`, which no dependent ever builds.
/// The root package keeps failing closed on any such `needs`.
pub(super) fn dep_declares_target(pkg: &PackageConfig, name: &str) -> bool {
    dep_declared_target_names(pkg).iter().any(|t| t == name)
}

/// The names [`dep_declares_target`] accepts, snapshotted so a caller holding a mutable borrow of
/// one of the package's targets can still consult them.
pub(super) fn dep_declared_target_names(pkg: &PackageConfig) -> Vec<String> {
    pkg.custom_targets
        .iter()
        .cloned()
        .chain(pkg.libs.iter().map(|l| l.name.clone()))
        .chain(pkg.exes.iter().map(|e| e.name.clone()))
        .chain(extern_target_names(pkg))
        .collect()
}

/// The `extern_lib` names [`dep_declared_target_names`] includes: each `extern_lib`'s own name
/// and its `.static` facet name, the two spellings a `needs` entry reaches it by. Kept its own
/// list so classifiers label both spellings `extern_lib` rather than `sibling target`.
pub(super) fn extern_target_names(pkg: &PackageConfig) -> Vec<String> {
    pkg.extern_libs
        .iter()
        .filter(|e| !e.name.is_empty())
        .flat_map(|e| [e.name.clone(), format!("{}.static", e.name)])
        .collect()
}

/// Why a `needs` entry the package may not record is refused: a non-root package may also name
/// a target it declared so far.
pub(super) fn needs_refusal_reason(entry: &str, is_root_pkg: bool) -> &'static str {
    if entry.starts_with('@') {
        "a package-qualified target is read only in a dependency package of the workspace"
    } else if is_root_pkg {
        "not a previously declared `input_file` / `input_dir` of the package"
    } else {
        "not a previously declared `input_file` / `input_dir` or target of the package"
    }
}

/// How [`split_target_needs`] begins the reason it records on a target whose `needs` names
/// targets.
const NEEDS_MARK: &str = "Unsupported `needs` ";

/// Records a dependency target's unread field (`why`, from an empty slot) in `slot`, where the
/// first reason recorded stays: the slot only says that the target cannot be built here, and
/// which of its fields was unread is recorded in the target's `unread_field`
/// ([`record_unread_field`]), never read back from this text.
pub(super) fn mark_unread_field(slot: &mut Option<String>, why: Option<String>) {
    if let Some(why) = why {
        slot.get_or_insert(why);
    }
}

/// Records a target's unread field (`why`, from an empty slot) as [`mark_unread_field`] does,
/// and in the target's `unread_field`, the one record of an unread field that the pinned trust
/// reads (the `unsupported` slot may hold the mark the target's `needs` leave instead).
pub(super) fn record_unread_field(
    unsupported: &mut Option<String>,
    unread_field: &mut Option<String>,
    why: Option<String>,
) {
    if let Some(why) = why {
        unread_field.get_or_insert_with(|| why.clone());
        mark_unread_field(unsupported, Some(why));
    }
}

/// Sorts one library's or executable's `needs` entries into `(needs, target_needs)`. A declared
/// `input_file` / `input_dir` stays in `needs`. Any package but the root may name one of its own
/// targets declared so far (`declared_targets`, see [`dep_declared_target_names`]), the needing
/// target itself included (Lake cannot load that `needs`, but the package resolves as it did
/// before this reader named targets, and the pinned trust refuses the self-reference as a
/// cycle), and a workspace dependency may also name another package's target (`@pkg/target`);
/// such an entry moves to `target_needs` and marks the needing target unsupported. Anything else
/// fails closed.
#[allow(clippy::too_many_arguments)]
pub(super) fn split_target_needs(
    needs: Vec<String>,
    inputs: &[InputTargetConfig],
    custom_targets: &[String],
    extern_libs: &[ExternLibConfig],
    declared_targets: &[String],
    role: LakefileRole,
    unsupported: &mut Option<String>,
    (kind, target): (&str, &str),
    location: &dyn Fn() -> String,
) -> Result<(Vec<String>, Vec<String>)> {
    let is_root_pkg = role == LakefileRole::Root;
    let mut input_needs = Vec::with_capacity(needs.len());
    let mut target_needs = Vec::new();
    for n in needs {
        // Checked before the input and target lists: a guillemet-named target or input
        // (`target «@pkg/evil»`) puts a literal `@` entry in those lists, and a
        // package-qualified entry must never classify as one of the package's own.
        let qualified = n.starts_with('@');
        if !qualified && inputs.iter().any(|i| i.name == n) {
            input_needs.push(n);
        } else if (role == LakefileRole::WorkspaceDependency && qualified)
            || (!qualified && !is_root_pkg && declared_targets.contains(&n))
        {
            let what = if qualified {
                "package-qualified target"
            } else if n == target {
                "self-reference"
            } else if custom_targets.contains(&n) {
                "custom target"
            } else if extern_libs.iter().any(|x| {
                !x.name.is_empty()
                    && (x.name == n || n.strip_suffix(".static").is_some_and(|b| b == x.name))
            }) {
                // Both spellings `dep_declared_target_names` records: `<extern>` and
                // `<extern>.static`.
                "extern_lib"
            } else {
                "sibling target"
            };
            unsupported_lake_field(
                unsupported,
                is_root_pkg,
                format!(
                    "{NEEDS_MARK}{} `{}` on {} `{}` in {}",
                    what,
                    n,
                    kind,
                    target,
                    location()
                ),
            )?;
            target_needs.push(n);
        } else {
            if is_root_pkg {
                let _ = c_abi::verify_static_lake_config(true, true, false, false);
            }
            anyhow::bail!(
                "Unsupported `needs` entry `{}` on {} `{}` in {} ({}): \
                 fail-closed static Lake config gate",
                n,
                kind,
                target,
                location(),
                needs_refusal_reason(&n, is_root_pkg)
            );
        }
    }
    Ok((input_needs, target_needs))
}
/// A `needs := [...]` in a `lakefile.toml` that actually names a target.
///
/// Such a `needs` fails closed for *every* package, so its call sites pass `is_root_pkg = true`
/// to [`unsupported_lake_field`]. Recording it in `unsupported` would only fail once one of the
/// package's own modules is built, but this parser reads no `input_file` / `input_dir`
/// declarations out of TOML (`[[input_dir]]` / `[[input_file]]` fail closed), so the named input
/// is one that nothing hashes: the digest and staleness callers that merely resolve the config
/// would see a clean config and vouch for a stale `.olean`.
pub(super) fn toml_needs_names_a_target(val: &str) -> bool {
    !parse_toml_string_array(val)
        .unwrap_or_else(|_| vec![val.to_string()])
        .is_empty()
}
/// Handle a field the parser does not read: pass it, or fail closed via
/// `unsupported_lake_field`.
pub(super) fn check_lake_field(
    output_ownership_known: &mut bool,
    slot: &mut Option<String>,
    is_root_pkg: bool,
    scope: LakeScope,
    key: &str,
    val: &str,
    location: impl FnOnce() -> String,
) -> Result<()> {
    let (what, passive) = match classify_lake_field(scope, key, val) {
        LakeField::Passive => ("", true),
        LakeField::Unsupported => ("Unsupported value for", false),
        LakeField::Unknown => { *output_ownership_known = false; ("Unsupported", false) }
    };
    if c_abi::verify_static_lake_config(true, !passive, false, false) { return Ok(()); }
    let scope_name = match scope { LakeScope::Package => "package", LakeScope::Lib => "lean_lib", LakeScope::Exe => "lean_exe" };
    unsupported_lake_field(slot, is_root_pkg, format!("{} {} field `{}` in {}", what, scope_name, key, location()))
}
/// Check whether a passive field becomes unsupported for C object compilation vs shared/dynlib linking.
pub(super) fn classify_native_unsupported_field(scope: LakeScope, key: &str, val: &str, location: &dyn Fn() -> String) -> (Option<String>, Option<String>) {
    let v = val.trim();
    let empty_array = matches!(v.chars().filter(|c| !c.is_whitespace()).collect::<String>().as_str(), "[]" | "#[]");
    let toml_str = v.starts_with(['"', '\'']).then(|| parse_toml_string(v).ok()).flatten();
    match (scope, key) {
        (_, "moreLeancArgs" | "weakLeancArgs") if !empty_array => (Some(format!("Non-empty native compiler field `{key}` in {}", location())), None),
        (_, "moreLinkObjs" | "moreLinkLibs" | "moreLinkArgs" | "weakLinkArgs") if !empty_array => (None, Some(format!("Non-empty native linker field `{key}` in {}", location()))),
        (_, "buildType") => if toml_str.as_ref().is_some_and(|t| t.eq_ignore_ascii_case("release")) || (toml_str.is_none() && v == ".release") { (None, None) }
            else { (Some(format!("Non-release `buildType` (`{v}`) for native precompilation in {}", location())), None) },
        (_, "libPrefixOnWindows") if v != "false" => (None, Some(format!("Non-default `libPrefixOnWindows` (`{v}`) for native precompilation in {}", location()))),
        _ => (None, None),
    }
}
/// `precompileLibrary` fails closed everywhere; `precompileModules` parses as a boolean and is
/// built natively in trusted mode (and rejected in untrusted mode).
pub(super) fn lake_precompile(key: &str, val: &str, location: &dyn Fn() -> String) -> Result<bool> {
    let on = parse_toml_bool(val)?;
    if key == "precompileLibrary" && !c_abi::verify_static_lake_config(true, on, false, false) {
        anyhow::bail!("Unsupported `{key} = true` in {}: Lake loads precompiled shared libraries turbo-lean does not build: fail-closed static Lake config gate", location());
    }
    Ok(on)
}
/// Parse Lean DSL `platformIndependent : Option Bool` (`true`, `false`, `some true`, `some false`,
/// `none`, with optional outer parentheses). Anything else fails closed.
pub(super) fn parse_lean_option_bool(val: &str, location: &dyn Fn() -> String) -> Result<Option<bool>> {
    fn strip_p(mut x: &str) -> &str { while let Some(p) = x.strip_prefix('(').and_then(|r| r.strip_suffix(')')).map(str::trim) { if matches!(lean_scan(p, ""), Ok((_, 0))) { x = p; } else { break; } } x }
    match strip_p(val.trim()) {
        "none" | "Option.none" => Ok(None), "true" => Ok(Some(true)), "false" => Ok(Some(false)),
        s => match s.strip_prefix("some").or_else(|| s.strip_prefix("Option.some")).filter(|r| r.starts_with(char::is_whitespace) || r.starts_with('(')).map(|r| strip_p(r.trim())) {
            Some("true") => Ok(Some(true)), Some("false") => Ok(Some(false)),
            _ => { let _ = c_abi::verify_static_lake_config(true, true, false, false); anyhow::bail!("Unsupported `platformIndependent` expression `{}` in {}: fail-closed static Lake config gate", val.trim(), location()) }
        },
    }
}
/// A token that starts a Lean or Lake command (`#eval`, `def`, `package`, ...).
pub(super) fn is_lean_command_token(t: &str) -> bool {
    (t.starts_with('#') && t.len() > 1) || matches!(t,
        "@[" | "abbrev" | "add_decl_doc" | "assert_not_exists" | "assert_not_imported" | "attribute" | "aux_def" | "axiom"
        | "binder_predicate" | "builtin_cbv_simproc" | "builtin_cbv_simproc_decl" | "builtin_cbv_simproc_pattern%" | "builtin_dsimproc" | "builtin_dsimproc_decl" | "builtin_facet" | "builtin_grind_propagator"
        | "builtin_initialize" | "builtin_simproc" | "builtin_simproc_decl" | "builtin_simproc_pattern%" | "cbv_simproc" | "cbv_simproc_decl" | "cbv_simproc_pattern%" | "class"
        | "coinductive" | "configuration" | "constant" | "custom_data" | "data_type" | "declare_bitwise_int_theorems" | "declare_bitwise_uint_theorems" | "declare_command_config_elab"
        | "declare_command_config_elab_legacy" | "declare_config_elab" | "declare_config_elab_legacy" | "declare_core_config_elab" | "declare_decidable_int_quantifiers" | "declare_decidable_uint_quantifiers" | "declare_eval_bin"
        | "declare_eval_bin_bitwise" | "declare_eval_bin_bool_pred" | "declare_int_theorems" | "declare_simp_like_tactic" | "declare_sint_simprocs" | "declare_syntax_cat" | "declare_term_config_elab" | "declare_uint_simprocs"
        | "declare_uint_theorems" | "def" | "def_eval_config_item" | "deprecated_module" | "deprecated_syntax" | "derive_eval_expr_instance_using_meta_eval" | "deriving" | "docs_to_verso"
        | "dsimproc" | "dsimproc_decl" | "elab" | "elab_rules" | "elab_stx_quot" | "end" | "end_local_scope" | "ensure_eval_expr_instance"
        | "ensure_eval_term_expr_instances" | "ensure_eval_term_instance" | "example" | "export" | "extern_lib" | "facet_data" | "family_def" | "gen_injective_theorems%"
        | "grind_annotated" | "grind_pattern" | "grind_propagator" | "hydrate_opaque_type" | "import" | "include" | "inductive" | "infix" | "infixl" | "infixr"
        | "init_grind_norm" | "init_quot" | "initialize" | "input_dir" | "input_file" | "instance" | "lean_exe" | "lean_lib" | "lean_script" | "lemma"
        | "library_data" | "library_facet" | "macro" | "macro_rules" | "meta" | "module" | "module_data" | "module_facet" | "mutual" | "namespace"
        | "nonempty_type" | "norm_cast_add_elim" | "notation" | "omit" | "opaque" | "open" | "package" | "package_data" | "package_facet" | "post_update"
        | "postfix" | "postprocess_traces" | "prefix" | "prelude" | "recall" | "recall?" | "recommended_spelling" | "register_builtin_option" | "register_error_explanation"
        | "register_grind_attr" | "register_label_attr" | "register_linter_set" | "register_option" | "register_parser_alias" | "register_simp_attr" | "register_sym_dsimp" | "register_sym_simp"
        | "register_sym_simp_attr" | "register_tactic_tag" | "register_try?_tactic" | "reprove" | "require" | "reset_grind_attrs%" | "run_cmd" | "run_elab" | "run_meta"
        | "script" | "seal" | "section" | "set_library_suggestions" | "set_option" | "show_panel_widgets" | "simproc" | "simproc_decl" | "simproc_pattern%"
        | "store_traces_as" | "structure" | "syntax" | "tactic_extension" | "target" | "test_extern" | "theorem" | "unif_hint" | "universe"
        | "unlock_limits" | "unseal" | "variable" | "wait_for_cancel_once_command" | "with_weak_namespace")
}
/// Parse a static `lakefile.toml` file into `PackageConfig`.
/// Fails closed if unsupported dynamic targets, plugins, or facets are configured.
pub fn parse_lakefile_toml(
    pkg_root: &Path,
    toml_path: &Path,
    is_root_pkg: bool,
) -> Result<PackageConfig> {
    parse_lakefile_toml_inner(pkg_root, toml_path, is_root_pkg, true)
}

pub(crate) fn parse_lakefile_toml_without_disk_inputs(
    pkg_root: &Path,
    toml_path: &Path,
    is_root_pkg: bool,
) -> Result<PackageConfig> {
    parse_lakefile_toml_inner(pkg_root, toml_path, is_root_pkg, false)
}

pub(super) fn parse_lakefile_toml_inner(
    pkg_root: &Path,
    toml_path: &Path,
    is_root_pkg: bool,
    hash_inputs_from_disk: bool,
) -> Result<PackageConfig> {
    let raw = fs::read_to_string(toml_path)
        .with_context(|| format!("Failed to read {}", toml_path.display()))?;
    // The line-based reader below does not model multi-line TOML strings.
    if raw.contains("\"\"\"") || raw.contains("'''") {
        anyhow::bail!(
            "Unsupported multi-line string in {}: fail-closed static Lake config gate",
            toml_path.display()
        );
    }
    let raw_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
    let mut empty_roots: BTreeSet<usize> = BTreeSet::new();
    let default_pkg_name = pkg_root
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "lean-pkg".to_string());
    let mut pkg = PackageConfig { recipes_deferred: None,
        base_name: default_pkg_name.clone(),
        name: default_pkg_name,
        pkg_root: pkg_root.to_path_buf(),
        config_file_kind: "toml".to_string(),
        src_dir: PathBuf::new(),
        build_dir: PathBuf::from(".lake/build"),
        bin_dir: PathBuf::from("bin"),
        lean_lib_dir: PathBuf::from("lib/lean"),
        native_lib_dir: PathBuf::from("lib"),
        ir_dir: PathBuf::from("ir"),
        packages_dir: PathBuf::from(".lake/packages"),
        more_lean_args: Vec::new(),
        weak_lean_args: Vec::new(),
        lean_options: BTreeMap::new(),
        precompile_modules: false,
        platform_independent: None,
        default_targets: Vec::new(),
        libs: Vec::new(),
        exes: Vec::new(),
        extern_libs: Vec::new(),
        custom_targets: Vec::new(),
        inputs: Vec::new(),
        config_digest: String::new(),
        pre_recipe_config_digest: String::new(),
        output_ownership_known: true,
        output_dirs_known: false,
        unsupported: None,
        native_unsupported: None,
        link_unsupported: None,
    };
    #[derive(Clone, PartialEq, Eq)]
    enum Section {
        Top,
        LeanOptions(Vec<String>),
        Require,
        LeanLib(usize),
        LeanLibOptions(usize, Vec<String>),
        LeanExe(usize),
        LeanExeOptions(usize, Vec<String>),
        ExternLib(usize),
        CacheService,
        Cache,
    }
    let mut named_package = false;
    let mut section = Section::Top;
    // Lake TOML `KeyTy` state (`Lake/Toml/Elab/Expression.lean`): redefining a key, or using a
    // key as both a value and a table/array/dotted prefix, is an elaboration error.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum KeyTy {
        Value,
        StdTable,
        Array,
        DottedPrefix,
        HeaderPrefix,
    }
    impl KeyTy {
        fn label(self) -> &'static str {
            match self {
                KeyTy::Value => "value",
                KeyTy::StdTable => "table",
                KeyTy::Array => "array",
                KeyTy::DottedPrefix => "dotted",
                KeyTy::HeaderPrefix => "header",
            }
        }
    }
    #[derive(Clone)]
    struct TomlElabState {
        key_tys: BTreeMap<Vec<String>, KeyTy>,
        arr_key_tys: BTreeMap<Vec<String>, BTreeMap<Vec<String>, KeyTy>>,
        arr_parents: BTreeMap<Vec<String>, Vec<String>>,
        curr_arr_key: Vec<String>,
        curr_key: Vec<String>,
    }
    impl TomlElabState {
        fn new() -> Self {
            Self {
                key_tys: BTreeMap::new(),
                arr_key_tys: BTreeMap::new(),
                arr_parents: BTreeMap::new(),
                curr_arr_key: Vec::new(),
                curr_key: Vec::new(),
            }
        }
        fn elab_header_keys(
            &mut self,
            prefix_segs: &[String],
        ) -> std::result::Result<Vec<String>, String> {
            self.arr_key_tys
                .insert(self.curr_arr_key.clone(), self.key_tys.clone());
            self.curr_arr_key.clear();
            self.key_tys = self
                .arr_key_tys
                .get(&Vec::<String>::new())
                .cloned()
                .unwrap_or_default();
            let mut k = Vec::new();
            for seg in prefix_segs {
                k.push(seg.clone());
                if let Some(&ty) = self.key_tys.get(&k) {
                    match ty {
                        KeyTy::Array => {
                            let arr_map = self
                                .arr_key_tys
                                .get(&k)
                                .cloned()
                                .ok_or_else(|| format!("bad array key `{}`", k.join(".")))?;
                            self.key_tys = arr_map;
                            self.curr_arr_key = k.clone();
                        }
                        KeyTy::StdTable | KeyTy::HeaderPrefix | KeyTy::DottedPrefix => {}
                        _ => {
                            return Err(format!(
                                "cannot redefine {} key `{}`",
                                ty.label(),
                                k.join(".")
                            ));
                        }
                    }
                } else {
                    self.key_tys.insert(k.clone(), KeyTy::HeaderPrefix);
                }
            }
            Ok(k)
        }
        fn elab_std_table(&mut self, segs: &[String]) -> std::result::Result<(), String> {
            if segs.is_empty() {
                return Err("empty table header".to_string());
            }
            let mut k = self.elab_header_keys(&segs[..segs.len() - 1])?;
            k.push(segs[segs.len() - 1].clone());
            if let Some(&ty) = self.key_tys.get(&k) {
                if ty != KeyTy::HeaderPrefix {
                    return Err(format!(
                        "cannot redefine {} key `{}`",
                        ty.label(),
                        k.join(".")
                    ));
                }
            }
            self.curr_key = k.clone();
            self.key_tys.insert(k, KeyTy::StdTable);
            Ok(())
        }
        fn elab_array_table(&mut self, segs: &[String]) -> std::result::Result<(), String> {
            if segs.is_empty() {
                return Err("empty array table header".to_string());
            }
            let mut k = self.elab_header_keys(&segs[..segs.len() - 1])?;
            k.push(segs[segs.len() - 1].clone());
            if let Some(&ty) = self.key_tys.get(&k) {
                if ty == KeyTy::Array {
                    let parent = self
                        .arr_parents
                        .get(&k)
                        .and_then(|p| self.arr_key_tys.get(p))
                        .cloned()
                        .ok_or_else(|| format!("bad array key `{}`", k.join(".")))?;
                    self.key_tys = parent;
                    self.curr_key = k.clone();
                    self.curr_arr_key = k;
                } else {
                    return Err(format!(
                        "cannot redefine {} key `{}`",
                        ty.label(),
                        k.join(".")
                    ));
                }
            } else {
                self.key_tys.insert(k.clone(), KeyTy::Array);
                self.arr_key_tys
                    .insert(self.curr_arr_key.clone(), self.key_tys.clone());
                self.arr_parents
                    .insert(k.clone(), self.curr_arr_key.clone());
                self.curr_key = k.clone();
                self.curr_arr_key = k;
            }
            Ok(())
        }
        fn elab_keyval(&mut self, segs: &[String]) -> std::result::Result<(), String> {
            if segs.is_empty() {
                return Err("empty key".to_string());
            }
            let mut k = self.curr_key.clone();
            for seg in &segs[..segs.len() - 1] {
                k.push(seg.clone());
                if let Some(&ty) = self.key_tys.get(&k) {
                    if ty != KeyTy::DottedPrefix {
                        return Err(format!(
                            "cannot redefine {} key `{}`",
                            ty.label(),
                            k.join(".")
                        ));
                    }
                } else {
                    self.key_tys.insert(k.clone(), KeyTy::DottedPrefix);
                }
            }
            k.push(segs[segs.len() - 1].clone());
            if let Some(&ty) = self.key_tys.get(&k) {
                return Err(format!(
                    "cannot redefine {} key `{}`",
                    ty.label(),
                    k.join(".")
                ));
            }
            self.key_tys.insert(k, KeyTy::Value);
            Ok(())
        }
    }
    let mut toml_elab = TomlElabState::new();
    let mut toml_base_name: Option<String> = None;
    let key_err = |line_no: usize, msg: String| -> anyhow::Error {
        let _ = c_abi::verify_static_lake_config(true, true, false, false);
        anyhow::anyhow!(
            "{} in {} at line {}: fail-closed static Lake config gate",
            msg,
            toml_path.display(),
            line_no
        )
    };
    let lines: Vec<&str> = raw.lines().collect();
    let mut idx = 0usize;
    while idx < lines.len() {
        let line_no = idx + 1;
        let stripped = strip_toml_comment(lines[idx]).trim();
        idx += 1;
        if stripped.is_empty() {
            continue;
        }
        if stripped.starts_with('[') && stripped.ends_with(']') {
            if stripped.starts_with("[[") && stripped.ends_with("]]") {
                let sec_name = stripped[2..stripped.len() - 2].trim();
                let sec_segs =
                    split_toml_dotted_key(sec_name).map_err(|e| key_err(line_no, e.to_string()))?;
                toml_elab
                    .elab_array_table(&sec_segs)
                    .map_err(|e| key_err(line_no, e))?;
                match sec_segs.as_slice() {
                    [head] if head == "require" => section = Section::Require,
                    [head] if head == "cache_service" => section = Section::CacheService,
                    [c, s] if c == "cache" && s == "service" => section = Section::CacheService,
                    [head] if head == "lean_lib" => {
                        let lib_idx = pkg.libs.len();
                        pkg.libs.push(LeanLibConfig { src_dir_refused: false,
                            name: String::new(),
                            src_dir: None,
                            roots: Vec::new(),
                            globs: Vec::new(),
                            more_lean_args: Vec::new(),
                            weak_lean_args: Vec::new(),
                            lean_options: BTreeMap::new(),
                            precompile_modules: None,
                            platform_independent: None,
                            default_facets: Vec::new(),
                            is_default_target: false,
                            needs: Vec::new(),
                            target_needs: Vec::new(),
                            unsupported: None,
                            native_unsupported: None,
                            lib_name: None,
                            link_unsupported: None,
                            unread_field: None,
                            refused_src_dir: None,
                        });
                        section = Section::LeanLib(lib_idx);
                    }
                    [head] if head == "lean_exe" => {
                        let exe_idx = pkg.exes.len();
                        pkg.exes.push(LeanExeConfig { src_dir_refused: false,
                            name: String::new(),
                            exe_name: None,
                            src_dir: None,
                            root: String::new(),
                            support_interpreter: false,
                            more_lean_args: Vec::new(),
                            weak_lean_args: Vec::new(),
                            lean_options: BTreeMap::new(),
                            platform_independent: None,
                            is_default_target: false,
                            needs: Vec::new(),
                            target_needs: Vec::new(),
                            unsupported: None,
                            native_unsupported: None,
                            link_unsupported: None,
                            unread_field: None,
                            refused_src_dir: None,
                        });
                        section = Section::LeanExe(exe_idx);
                    }
                    [head] if head == "extern_lib" => {
                        let ext_idx = pkg.extern_libs.len();
                        pkg.extern_libs.push(ExternLibConfig {
                            name: String::new(),
                            is_dynamic_recipe: false,
                            static_artifact_path: None,
                            static_artifact_blake3: None,
                        });
                        section = Section::ExternLib(ext_idx);
                    }
                    _ => {
                        let _ = c_abi::verify_static_lake_config(true, true, false, false);
                        anyhow::bail!(
                            "Unsupported table array `[[{}]]` in {} at line {}: fail-closed static Lake config gate",
                            sec_name,
                            toml_path.display(),
                            line_no
                        );
                    }
                }
            } else {
                let sec_name = stripped[1..stripped.len() - 1].trim();
                let sec_segs =
                    split_toml_dotted_key(sec_name).map_err(|e| key_err(line_no, e.to_string()))?;
                toml_elab
                    .elab_std_table(&sec_segs)
                    .map_err(|e| key_err(line_no, e))?;
                match sec_segs.as_slice() {
                    [head, rest @ ..] if head == "leanOptions" => {
                        section = Section::LeanOptions(rest.to_vec());
                    }
                    [head] if head == "cache" => section = Section::Cache,
                    [t, head, rest @ ..]
                        if t == "lean_lib" && head == "leanOptions" && !pkg.libs.is_empty() =>
                    {
                        section = Section::LeanLibOptions(pkg.libs.len() - 1, rest.to_vec());
                    }
                    [t, head, rest @ ..]
                        if t == "lean_exe" && head == "leanOptions" && !pkg.exes.is_empty() =>
                    {
                        section = Section::LeanExeOptions(pkg.exes.len() - 1, rest.to_vec());
                    }
                    _ => {
                        let _ = c_abi::verify_static_lake_config(true, true, false, false);
                        anyhow::bail!(
                            "Unsupported table `[{}]` in {} at line {}: fail-closed static Lake config gate",
                            sec_name,
                            toml_path.display(),
                            line_no
                        );
                    }
                }
            }
            continue;
        }
        let Some((raw_key, raw_val_start)) = stripped.split_once('=') else {
            anyhow::bail!(
                "Invalid TOML statement in {} at line {}: `{}`",
                toml_path.display(),
                line_no,
                stripped
            );
        };
        let key_segs =
            split_toml_dotted_key(raw_key).map_err(|e| key_err(line_no, e.to_string()))?;
        let key_owned = if key_segs.len() == 1 {
            key_segs[0].clone()
        } else {
            key_segs.join(".")
        };
        let key = key_owned.as_str();
        let mut val_accum = raw_val_start.trim().to_string();
        let mut tq = 0u8;
        let _ = strip_toml_comment_state(&val_accum, &mut tq);
        if matches!(tq, 1 | 3) {
            anyhow::bail!("Unterminated string for key `{}` in {} at line {}", key, toml_path.display(), line_no);
        }
        while toml_expr_is_unclosed(&val_accum) {
            if idx >= lines.len() {
                anyhow::bail!("Unclosed multi-line literal for key `{}` in {} starting at line {}", key, toml_path.display(), line_no);
            }
            let was_str = matches!(tq, 2 | 4);
            let next_part = strip_toml_comment_state(lines[idx], &mut tq);
            idx += 1;
            if matches!(tq, 1 | 3) {
                anyhow::bail!("Unterminated string for key `{}` in {} at line {}", key, toml_path.display(), idx);
            }
            if was_str { val_accum.push('\n'); val_accum.push_str(next_part); }
            else if !next_part.trim().is_empty() { val_accum.push(' '); val_accum.push_str(next_part.trim()); }
        }
        toml_elab
            .elab_keyval(&key_segs)
            .map_err(|e| key_err(line_no, e))?;
        validate_toml_value_keys(&val_accum).map_err(|e| key_err(line_no, e.to_string()))?;
        let try_insert_dotted_lean_options =
            |map: &mut LeanOptionsMap, segs: &[String], raw_v: &str| -> Result<bool> {
                if segs.len() >= 2 && segs[0] == "leanOptions" {
                    let v_trim = raw_v.trim();
                    if v_trim.starts_with('{') && v_trim.ends_with('}') {
                        let tbl = parse_toml_lean_options_value(v_trim, &segs[1..])?;
                        for (k, v) in tbl {
                            if map.contains_key(&k) {
                                anyhow::bail!(
                                    "cannot redefine `leanOptions` key `{}` in lakefile.toml",
                                    k.to_lean_string()
                                );
                            }
                            map.insert(k, v);
                        }
                    } else {
                        let name =
                            LeanName(segs[1..].iter().cloned().map(LeanNamePart::Str).collect());
                        if map.contains_key(&name) {
                            anyhow::bail!(
                                "cannot redefine `leanOptions` key `{}` in lakefile.toml",
                                name.to_lean_string()
                            );
                        }
                        let val = parse_toml_lean_option_value(v_trim, &name.to_lean_string())?;
                        map.insert(name, val);
                    }
                    return Ok(true);
                }
                Ok(false)
            };
        let toml_path_field =
            || -> Result<PathBuf> { lake_rel_path(key, &parse_toml_string(&val_accum)?) };
        if matches!(section, Section::Top) && key == "name" {
            let raw_n = parse_toml_string(&val_accum)?;
            // Lake accepts any string here, and every sibling reader tolerates one outside the
            // ident alphabet (`assign_manifest_dep_base_name` falls back to `clean_lake_ident`,
            // `parse_lake_manifest_str` to the directory name, the `"name"` arm below cleans),
            // so a canonicalization failure keeps the `"name"` arm's cleaned base instead of
            // failing the whole parse. `assign_manifest_dep_base_name` would fall back to that
            // same cleaned value, so skipping the assignment is behavior-identical.
            if !raw_n.is_empty() {
                if let Ok(canon) = lake_module_ident(&raw_n) {
                    toml_base_name = Some(pkg_base_from_canon(&canon));
                }
            }
        }
        let location = || format!("{} at line {}", toml_path.display(), line_no);
        match &section {
            Section::Top => {
                if try_insert_dotted_lean_options(&mut pkg.lean_options, &key_segs, &val_accum)? {
                    continue;
                }
                match key {
                    "name" => {
                        let n = clean_lake_ident(&parse_toml_string(&val_accum)?);
                        named_package = !n.is_empty();
                        pkg.base_name = n.clone();
                        pkg.name = n;
                    }
                    "srcDir" => pkg.src_dir = toml_path_field()?,
                    "buildDir" => pkg.build_dir = toml_path_field()?,
                    "leanLibDir" => pkg.lean_lib_dir = toml_path_field()?,
                    "nativeLibDir" => pkg.native_lib_dir = toml_path_field()?,
                    "irDir" => pkg.ir_dir = toml_path_field()?,
                    "packagesDir" => pkg.packages_dir = toml_path_field()?,
                    "binDir" => pkg.bin_dir = toml_path_field()?,
                    "defaultTargets" => {
                        let raw_targets = parse_toml_string_array(&val_accum)?;
                        let mut validated = Vec::with_capacity(raw_targets.len());
                        for raw in raw_targets {
                            let t = raw.trim();
                            if !is_valid_lake_target_name(t) {
                                anyhow::bail!(
                                    "Unsupported `defaultTargets` entry `{}` in {}: fail-closed static Lake config gate",
                                    t,
                                    location()
                                );
                            }
                            validated.push(lake_module_ident(t)?);
                        }
                        pkg.default_targets = validated;
                    }
                    "moreLeanArgs" => pkg.more_lean_args = parse_toml_string_array(&val_accum)?,
                    "weakLeanArgs" => pkg.weak_lean_args = parse_toml_string_array(&val_accum)?,
                    "precompileModules" => {
                        pkg.precompile_modules = lake_precompile(key, &val_accum, &location)?
                    }
                    "platformIndependent" => {
                        pkg.platform_independent = Some(parse_toml_bool(&val_accum)?)
                    }
                    "leanOptions" => {
                        let tbl = parse_toml_lean_options_value(&val_accum, &[])?;
                        pkg.lean_options.extend(tbl);
                    }
                    "needs" if toml_needs_names_a_target(&val_accum) => unsupported_lake_field(
                        &mut pkg.unsupported,
                        true,
                        format!("Unsupported `needs` in {}", location()),
                    )?,
                    other => {
                        let (c_why, l_why) = classify_native_unsupported_field(
                            LakeScope::Package,
                            other,
                            &val_accum,
                            &location,
                        );
                        if let Some(nwhy) = c_why {
                            pkg.native_unsupported.get_or_insert(nwhy);
                        }
                        if let Some(lwhy) = l_why {
                            pkg.link_unsupported.get_or_insert(lwhy);
                        }
                        check_lake_field(
                            &mut pkg.output_ownership_known,
                            &mut pkg.unsupported,
                            is_root_pkg,
                            LakeScope::Package,
                            other,
                            &val_accum,
                            location,
                        )?;
                    }
                }
            }
            Section::LeanOptions(prefix) => {
                insert_toml_lean_option_entry(&mut pkg.lean_options, prefix, raw_key, &val_accum)?;
            }
            Section::Require => {
                let (git_k, src_k, v) = (|k: &str| matches!(k, "url" | "subDir"), |k: &str| matches!(k, "type" | "dir" | "copy" | "url" | "rev" | "subDir"), val_accum.trim());
                let opts_tbl_ok = |s: &str| s.starts_with('{') && s.ends_with('}') && parse_toml_inline_table(s).is_ok()
                    && split_top_level_comma(&s[1..s.len() - 1]).is_ok_and(|es| es.iter().all(|e| e.split_once('=').is_some_and(|(ek, ev)| split_toml_dotted_key(ek).is_ok_and(|ks| ks.len() == 1) && parse_toml_string(ev.trim()).is_ok())));
                let known = match key_segs.as_slice() {
                    [k] if matches!(k.as_str(), "name" | "rev" | "path" | "copy" | "subDir" | "scope" | "version") => true,
                    [k] if k == "git" => parse_toml_string(v).is_ok() || (v.starts_with('{') && parse_toml_inline_table(v)?.keys().all(|gk| git_k(gk))),
                    [g, gk] if g == "git" => git_k(gk),
                    [k] if k == "source" => v.starts_with('{') && parse_toml_inline_table(v)?.keys().all(|sk| src_k(sk)),
                    [s, sk] if s == "source" => src_k(sk),
                    [k] if k == "options" => opts_tbl_ok(v),
                    [k, _] if k == "options" => parse_toml_string(v).is_ok(),
                    _ => false,
                };
                if !known { reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported require field `{key}` in {}", location()))?; }
            }
            Section::LeanLib(i) => {
                let i = *i;
                let lib = &mut pkg.libs[i];
                if try_insert_dotted_lean_options(&mut lib.lean_options, &key_segs, &val_accum)? {
                    continue;
                }
                match key {
                    "name" => lib.name = lake_module_ident(&parse_toml_string(&val_accum)?)?,
                    "srcDir" => {
                        lib.src_dir = target_src_dir(toml_path_field(), &mut lib.unsupported, is_root_pkg, &location)?;
                        lib.src_dir_refused = lib.src_dir.is_none();
                        lib.refused_src_dir = lib.src_dir_refused.then(|| parse_toml_string(&val_accum).ok().map(PathBuf::from)).flatten();
                    }
                    "roots" => {
                        lib.roots = parse_toml_string_array(&val_accum)?
                            .into_iter()
                            .map(|s| lake_module_name(&s))
                            .collect::<Result<_>>()?;
                        if lib.roots.is_empty() {
                            empty_roots.insert(i);
                        }
                    }
                    "globs" => lib.globs = nonempty(parse_toml_globs(&val_accum)?, "globs")?,
                    "moreLeanArgs" => lib.more_lean_args = parse_toml_string_array(&val_accum)?,
                    "weakLeanArgs" => lib.weak_lean_args = parse_toml_string_array(&val_accum)?,
                    "precompileModules" => {
                        lib.precompile_modules = Some(lake_precompile(key, &val_accum, &location)?)
                    }
                    "platformIndependent" => {
                        lib.platform_independent = Some(parse_toml_bool(&val_accum)?)
                    }
                    "precompileLibrary" => {
                        lake_precompile(key, &val_accum, &location)?;
                    }
                    "libName" => {
                        set_checked_lib_name(lib, &parse_toml_string(&val_accum)?, val_accum.trim(), is_root_pkg, &location)?;
                    }
                    "leanOptions" => {
                        let tbl = parse_toml_lean_options_value(&val_accum, &[])?;
                        lib.lean_options.extend(tbl);
                    }
                    // Lake's TOML decoder excludes `nativeFacets` (`Load/Toml.lean`), so it has
                    // no effect in a lakefile.toml.
                    "nativeFacets" => {}
                    "defaultFacets" => {
                        let facets = parse_toml_string_array(&val_accum)?;
                        for f in &facets {
                            if !matches!(
                                f.as_str(),
                                "leanArts"
                                    | "olean"
                                    | "ilean"
                                    | "c"
                                    | "static"
                                    | "shared"
                                    | "default"
                                    | "modules"
                            ) {
                                let _ = c_abi::verify_static_lake_config(true, false, false, true);
                                pkg.output_ownership_known = false;
                                let mut why = None;
                                unsupported_lake_field(
                                    &mut why,
                                    is_root_pkg,
                                    format!(
                                        "Unsupported defaultFacet `{}` on library `{}` in {}",
                                        f,
                                        lib.name,
                                        toml_path.display()
                                    ),
                                )?;
                                record_unread_field(
                                    &mut lib.unsupported,
                                    &mut lib.unread_field,
                                    why,
                                );
                            }
                        }
                        lib.default_facets = facets;
                    }
                    "needs" if toml_needs_names_a_target(&val_accum) => {
                        // Not split into `target_needs`: the field stays unread.
                        let mut why = None;
                        unsupported_lake_field(
                            &mut why,
                            true,
                            format!(
                                "Unsupported `needs` on library `{}` in {}",
                                lib.name,
                                location()
                            ),
                        )?;
                        record_unread_field(&mut lib.unsupported, &mut lib.unread_field, why);
                    }
                    other => {
                        let (c_why, l_why) = classify_native_unsupported_field(
                            LakeScope::Lib,
                            other,
                            &val_accum,
                            &location,
                        );
                        if let Some(nwhy) = c_why {
                            lib.native_unsupported.get_or_insert(nwhy);
                        }
                        if let Some(lwhy) = l_why {
                            lib.link_unsupported.get_or_insert(lwhy);
                        }
                        let mut why = None;
                        check_lake_field(
                            &mut pkg.output_ownership_known,
                            &mut why,
                            is_root_pkg,
                            LakeScope::Lib,
                            other,
                            &val_accum,
                            location,
                        )?;
                        record_unread_field(&mut lib.unsupported, &mut lib.unread_field, why);
                    }
                }
            }
            Section::LeanLibOptions(i, prefix) => {
                insert_toml_lean_option_entry(
                    &mut pkg.libs[*i].lean_options,
                    prefix,
                    raw_key,
                    &val_accum,
                )?;
            }
            Section::LeanExe(i) => {
                let exe = &mut pkg.exes[*i];
                if try_insert_dotted_lean_options(&mut exe.lean_options, &key_segs, &val_accum)? {
                    continue;
                }
                match key {
                    "name" => exe.name = lake_module_ident(&parse_toml_string(&val_accum)?)?,
                    "exeName" => {
                        let p = toml_path_field()?;
                        exe.exe_name = Some(p.to_string_lossy().replace('\\', "/"));
                    }
                    "srcDir" => {
                        exe.src_dir = target_src_dir(toml_path_field(), &mut exe.unsupported, is_root_pkg, &location)?;
                        exe.src_dir_refused = exe.src_dir.is_none();
                        exe.refused_src_dir = exe.src_dir_refused.then(|| parse_toml_string(&val_accum).ok().map(PathBuf::from)).flatten();
                    }
                    "root" => exe.root = lake_module_name(&parse_toml_string(&val_accum)?)?,
                    "supportInterpreter" => exe.support_interpreter = parse_toml_bool(&val_accum)?,
                    "platformIndependent" => {
                        exe.platform_independent = Some(parse_toml_bool(&val_accum)?)
                    }
                    // Excluded by Lake's TOML decoder, as for `[[lean_lib]]`.
                    "nativeFacets" => {}
                    "moreLeanArgs" => exe.more_lean_args = parse_toml_string_array(&val_accum)?,
                    "weakLeanArgs" => exe.weak_lean_args = parse_toml_string_array(&val_accum)?,
                    "leanOptions" => {
                        let tbl = parse_toml_lean_options_value(&val_accum, &[])?;
                        exe.lean_options.extend(tbl);
                    }
                    "needs" if toml_needs_names_a_target(&val_accum) => {
                        // Not split into `target_needs`: the field stays unread.
                        let mut why = None;
                        unsupported_lake_field(
                            &mut why,
                            true,
                            format!(
                                "Unsupported `needs` on executable `{}` in {}",
                                exe.name,
                                location()
                            ),
                        )?;
                        record_unread_field(&mut exe.unsupported, &mut exe.unread_field, why);
                    }
                    other => {
                        let (c_why, l_why) = classify_native_unsupported_field(
                            LakeScope::Exe,
                            other,
                            &val_accum,
                            &location,
                        );
                        if let Some(nwhy) = c_why {
                            exe.native_unsupported.get_or_insert(nwhy);
                        }
                        if let Some(lwhy) = l_why {
                            exe.link_unsupported.get_or_insert(lwhy);
                        }
                        let mut why = None;
                        check_lake_field(
                            &mut pkg.output_ownership_known,
                            &mut why,
                            is_root_pkg,
                            LakeScope::Exe,
                            other,
                            &val_accum,
                            location,
                        )?;
                        record_unread_field(&mut exe.unsupported, &mut exe.unread_field, why);
                    }
                }
            }
            Section::LeanExeOptions(i, prefix) => {
                insert_toml_lean_option_entry(
                    &mut pkg.exes[*i].lean_options,
                    prefix,
                    raw_key,
                    &val_accum,
                )?;
            }
            Section::ExternLib(i) => {
                let ext = &mut pkg.extern_libs[*i];
                match key {
                    "name" => ext.name = lake_module_ident(&parse_toml_string(&val_accum)?)?,
                    "path" => {
                        let p = pkg_root.join(toml_path_field()?);
                        if p.is_file() {
                            if let Ok(b) = fs::read(&p) {
                                ext.static_artifact_blake3 =
                                    Some(blake3::hash(&b).to_hex().to_string());
                                ext.static_artifact_path = Some(p);
                            }
                        }
                    }
                    other => reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported extern_lib field `{other}` in {}", location()))?,
                }
            }
            // Lake 4.37+ `[[cache_service]]` (`CacheService.decodeTomlCore`): only declares a
            // remote artifact service, so it is passive. Lake downloads from it only for a package
            // whose `downloadCacheService` names it, and that field stays unsupported (fail-closed).
            Section::CacheService => match key {
                "name" | "kind" | "type" | "apiEndpoint" | "artifactEndpoint"
                | "revisionEndpoint" | "hasPackageScopes" => {}
                other => reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported cache_service field `{other}` in {}", location()))?,
            },
            // Lake's `CacheConfig` (`[cache]`, read when this file is also `LAKE_CONFIG`): names the
            // services `lake cache get/put` use, never what `lake build` compiles. Its services are
            // `[[cache.service]]` entries, checked like `[[cache_service]]` above.
            Section::Cache => match key {
                "defaultService" | "defaultUploadService" => { parse_toml_string(&val_accum)?; }
                other => reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported cache field `{other}` in {}", location()))?,
            },
        }
    }
    let all_targets_named = pkg.libs.iter().all(|l| !l.name.is_empty())
        && pkg.exes.iter().all(|e| !e.name.is_empty())
        && pkg.extern_libs.iter().all(|x| !x.name.is_empty());
    pkg.output_ownership_known &= named_package && all_targets_named && hash_inputs_from_disk;
    pkg.output_dirs_known = pkg.output_ownership_known;
    check_empty_roots(&pkg, &empty_roots)?;
    finalize_package_config(
        &mut pkg,
        is_root_pkg,
        toml_path,
        &raw_hash,
        &empty_roots,
        hash_inputs_from_disk,
    )?;
    if let Some(bn) = toml_base_name {
        assign_manifest_dep_base_name(&mut pkg, &bn, raw.as_bytes());
    }
    Ok(pkg)
}
pub(super) fn parse_lean_string_array_expr(expr: &str) -> Result<Vec<String>> {
    let mut s = expr.trim();
    if let Some(rest) = s.strip_prefix('#') {
        s = rest.trim_start();
    }
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!(
            "Unsupported non-literal array expression `{}` in lakefile.lean",
            expr
        );
    }
    // The inner text must be balanced on its own, so `#["a"] ++ #["b"]` is not one literal.
    if !matches!(lean_scan(&s[1..s.len() - 1], ""), Ok((_, 0))) {
        anyhow::bail!(
            "Unsupported array expression `{}` in lakefile.lean (one `#[...]` literal only)",
            expr
        );
    }
    let inner = &s[1..s.len() - 1];
    let items = split_top_level_comma(inner)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let t = item.trim();
        if t.starts_with('"') {
            out.push(plain_string_literal(t)?);
        } else if t.starts_with('`') {
            out.push(clean_lake_ident(t));
        } else {
            anyhow::bail!(
                "Unsupported non-literal element `{}` inside array `{}` in lakefile.lean",
                t,
                expr
            );
        }
    }
    Ok(out)
}
pub(super) fn parse_lean_ident_array_expr(expr: &str) -> Result<Vec<String>> {
    let mut s = expr.trim();
    if let Some(rest) = s.strip_prefix('#') {
        s = rest.trim_start();
    }
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!(
            "Unsupported non-literal identifier array `{}` in lakefile.lean",
            expr
        );
    }
    let inner = &s[1..s.len() - 1];
    if !matches!(lean_scan(inner, ""), Ok((_, 0))) {
        anyhow::bail!(
            "Unsupported identifier array `{}` in lakefile.lean (one `#[...]` literal only)",
            expr
        );
    }
    let items = split_top_level_comma(inner)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        // A bare identifier may be a binding (`abbrev entry : Name := `Actual`), so only
        // name literals are read.
        out.push(lake_name_literal(&item, expr)?);
    }
    Ok(out)
}

/// `defaultFacets := #[...]` / `needs := #[...]`: names written bare (`LeanLib.staticFacet`) or
/// as name literals; callers check them (facet allowlist, `needs` against the package inputs).
pub(super) fn parse_lean_bare_name_array_expr(expr: &str, field: &str) -> Result<Vec<String>> {
    parse_lean_name_array_expr(expr, field, false)
}

/// `needs := #[...]`: like [`parse_lean_bare_name_array_expr`], and a package-qualified target
/// reference (`` `@pkg/target ``, `` `@pkg/+Module:facet ``) is read too, returned as written
/// without its backtick and `«»` (`@pkg/target`). A bare name never starts with `@`, so callers
/// tell the two apart by that character.
pub(super) fn parse_lean_needs_array_expr(expr: &str, field: &str) -> Result<Vec<String>> {
    parse_lean_name_array_expr(expr, field, true)
}

/// Bytes of the name component at the start of `s`: `«...»` over the target-name alphabet, or a
/// plain identifier.
fn build_key_component_len(s: &str) -> Option<usize> {
    if let Some(body) = s.strip_prefix('«') {
        let end = body.find('»')?;
        let name = &body[..end];
        let ok = !name.is_empty()
            && !name.contains("--")
            && name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'));
        return ok.then_some('«'.len_utf8() + end + '»'.len_utf8());
    }
    // A character count, which is the byte length only because the alphabet is ASCII.
    let len = s
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .count();
    (len > 0 && !s.starts_with(|c: char| c.is_ascii_digit())).then_some(len)
}

/// Bytes of the dotted name (`A.B.«c-d»`) at the start of `s`.
fn build_key_name_len(s: &str) -> Option<usize> {
    let mut len = build_key_component_len(s)?;
    while s[len..].starts_with('.') {
        len += 1 + build_key_component_len(&s[len + 1..])?;
    }
    Some(len)
}

/// A package-qualified Lake build key written as a name literal: `` `@pkg/target ``,
/// `` `@pkg/target:facet `` or `` `@pkg/+Module.Name:facet ``, where the package, target and
/// module names are plain identifiers or `«»` over the target-name alphabet and the facet is a
/// plain (dotted) identifier (the lexical guard admits no `«»` after the `:`).
pub(super) fn is_package_qualified_build_key(item: &str) -> bool {
    let Some(rest) = item.trim().strip_prefix("`@") else {
        return false;
    };
    let Some(pkg_len) = build_key_component_len(rest) else {
        return false;
    };
    let Some(rest) = rest[pkg_len..].strip_prefix('/') else {
        return false;
    };
    let rest = rest.strip_prefix('+').unwrap_or(rest);
    let Some(name_len) = build_key_name_len(rest) else {
        return false;
    };
    match &rest[name_len..] {
        "" => true,
        facet => facet
            .strip_prefix(':')
            .is_some_and(|f| !f.contains('«') && build_key_name_len(f) == Some(f.len())),
    }
}

fn parse_lean_name_array_expr(
    expr: &str,
    field: &str,
    allow_package_qualified: bool,
) -> Result<Vec<String>> {
    let s = expr.trim();
    let s = s.strip_prefix('#').map_or(s, str::trim_start);
    if !s.starts_with('[')
        || !s.ends_with(']')
        || !matches!(lean_scan(&s[1..s.len() - 1], ""), Ok((_, 0)))
    {
        anyhow::bail!(
            "Unsupported `{}` expression `{}` in lakefile.lean: fail-closed static Lake config gate",
            field,
            expr
        );
    }
    let mut out = Vec::new();
    for item in split_top_level_comma(&s[1..s.len() - 1])? {
        // Read before the `needs` arm below: `lake_module_name` cannot read a `@pkg/target` key
        // (the `@` is no Lean name), so a key checked after it would always fail that arm and a
        // package-qualified `needs` entry could never parse on the `lakefile.lean` path.
        if allow_package_qualified && is_package_qualified_build_key(&item) {
            out.push(clean_lake_ident(&item));
            continue;
        }
        if field == "needs" {
            let t = item.trim();
            let Ok(n) = lake_module_name(t.strip_prefix('`').unwrap_or(t)) else {
                anyhow::bail!(
                    "Unsupported `{}` entry `{}` in `{}`: fail-closed static Lake config gate",
                    field,
                    item,
                    expr
                );
            };
            out.push(n);
            continue;
        }
        let cleaned = clean_lake_ident(&item);
        if cleaned.is_empty()
            || !cleaned
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.'))
        {
            anyhow::bail!(
                "Unsupported `{}` entry `{}` in `{}`: fail-closed static Lake config gate",
                field,
                item,
                expr
            );
        }
        out.push(cleaned);
    }
    Ok(out)
}

pub(crate) fn lake_module_name(raw: &str) -> Result<String> {
    let name = LeanName::from_str_to_name(raw)?;
    let mut parts = Vec::new();
    for part in name.0 {
        let LeanNamePart::Str(s) = part else {
            anyhow::bail!("Unsupported numeric component in Lake name `{raw}`");
        };
        anyhow::ensure!(valid_lake_segment(&s), "Unsupported Lake name `{raw}`");
        parts.push(format_lean_name_part(&s));
    }
    Ok(parts.join("."))
}

pub(crate) fn lake_module_ident(raw: &str) -> Result<String> {
    if LeanName::from_str_to_name(raw).is_err() && valid_lake_segment(raw) {
        return Ok(format_lean_name_part(raw));
    }
    lake_module_name(raw)
}

fn pkg_base_from_canon(canon: &str) -> String {
    if let Some(inner) = canon.strip_prefix('«').and_then(|s| s.strip_suffix('»')) {
        if !inner.contains(['«', '»']) && LeanName::from_str_to_name(inner).is_err() {
            return inner.to_string();
        }
    }
    canon.to_string()
}

fn pkg_matches_cli_spec(pkg: &PackageConfig, spec: &str) -> bool {
    lake_module_ident(spec).is_ok_and(|id| {
        lake_module_ident(pkg_target_base_name(pkg)).ok().as_ref() == Some(&id)
    })
}

fn lean_target_header(token: &str) -> Result<String> {
    if let Some(s) = token.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        anyhow::ensure!(valid_lake_segment(s), "Unsupported Lake target `{s}`");
        return Ok(format_lean_name_part(s));
    }
    lake_module_name(token)
}

pub(super) fn is_valid_lake_target_name(name: &str) -> bool {
    lake_module_ident(name).is_ok()
}

fn valid_lake_segment(s: &str) -> bool {
    !s.is_empty()
        && !s.contains("..")
        && s.chars()
            .next()
            .is_some_and(|f| f.is_alphanumeric() || f == '_')
        && s.chars()
            .all(|ch| ch.is_alphanumeric() || matches!(ch, '_' | '-' | '\'' | '!' | '?' | '.'))
}

/// A backtick name literal of plain dotted identifiers (or a `«...»` component of the
/// target-name alphabet), as its name string.
pub(super) fn lake_name_literal(item: &str, context: &str) -> Result<String> {
    let t = item.trim();
    let ok = t
        .strip_prefix('`')
        .is_some_and(|name| !name.starts_with('`') && lake_module_name(name).is_ok());
    if !ok {
        anyhow::bail!(
            "Unsupported non-literal name `{}` in `{}` in lakefile.lean",
            t,
            context
        );
    }
    lake_module_name(&t[1..])
}
pub(super) fn parse_lean_globs_expr(expr: &str) -> Result<Vec<GlobSpec>> {
    let mut s = expr.trim();
    if let Some(rest) = s.strip_prefix('#') {
        s = rest.trim_start();
    }
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!(
            "Unsupported non-literal `globs` expression `{}` in lakefile.lean",
            expr
        );
    }
    let inner = &s[1..s.len() - 1];
    if !matches!(lean_scan(inner, ""), Ok((_, 0))) {
        anyhow::bail!(
            "Unsupported `globs` expression `{}` in lakefile.lean (one `#[...]` literal only)",
            expr
        );
    }
    let items = split_top_level_comma(inner)?;
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let t = item.trim();
        if let Some(rest) = t
            .strip_prefix(".submodules ")
            .or_else(|| t.strip_prefix("Glob.submodules "))
        {
            out.push(GlobSpec::Submodules(lake_name_literal(rest, expr)?));
        } else if let Some(rest) = t
            .strip_prefix(".andSubmodules ")
            .or_else(|| t.strip_prefix("Glob.andSubmodules "))
        {
            out.push(GlobSpec::AndSubmodules(lake_name_literal(rest, expr)?));
        } else if let Some(rest) = t
            .strip_prefix(".one ")
            .or_else(|| t.strip_prefix("Glob.one "))
        {
            out.push(GlobSpec::One(lake_name_literal(rest, expr)?));
        } else if let Some(base) = t.strip_suffix(".+").filter(|_| t.starts_with('`')) {
            // Lake's name-literal glob syntax: `X.+ is X's submodules, `X.* adds X itself.
            out.push(GlobSpec::Submodules(lake_name_literal(base, expr)?));
        } else if let Some(base) = t.strip_suffix(".*").filter(|_| t.starts_with('`')) {
            out.push(GlobSpec::AndSubmodules(lake_name_literal(base, expr)?));
        } else if t.starts_with('`') {
            out.push(GlobSpec::One(lake_name_literal(t, expr)?));
        } else {
            anyhow::bail!("Unsupported glob expression `{}` in lakefile.lean", t);
        }
    }
    Ok(out)
}
/// An option name must be a backtick name literal (`Lean.Parser.identFnAux`). Bare identifiers
/// (`Name` values Lake would evaluate) and operators are rejected.
pub(super) fn lean_option_name_literal(raw: &str) -> Result<LeanName> {
    LeanName::from_backtick_literal(raw)
}

/// `v` is exactly one `"..."` token: its first unescaped closing quote is its last character
/// (so `"a" ++ "b"` is rejected).
pub(super) fn is_single_string_literal(v: &str) -> bool {
    let Some(body) = v.strip_prefix('"') else {
        return false;
    };
    let mut chars = body.char_indices();
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '"' => return i + 1 == body.len(),
            _ => {}
        }
    }
    false
}

/// A decimal literal exactly as Lean prints a `Nat` (no sign, no leading zero), so `-D` and
/// `setup.json` carry the value Lake would.
pub(super) fn is_canonical_nat(v: &str) -> bool {
    !v.is_empty()
        && v.bytes().all(|c| c.is_ascii_digit())
        && (v == "0" || !v.starts_with('0'))
        && v.parse::<u64>().is_ok()
}

/// The value of `t` if it is exactly one `"..."` token using only escapes that Lean and the
/// TOML decoder read identically.
pub(super) fn plain_string_literal(t: &str) -> Result<String> {
    let mut chars = t.chars();
    let mut plain = is_single_string_literal(t);
    while let Some(c) = chars.next() {
        if c == '\\' && !matches!(chars.next(), Some('\\' | '"' | 'n' | 't' | 'r')) {
            plain = false;
        }
    }
    if !plain {
        anyhow::bail!("Unsupported string expression `{}` in lakefile.lean", t);
    }
    parse_toml_string(t)
}

/// Normalise a `LeanOptionValue` literal: a bool, a natural number or a quoted string, optionally
/// wrapped in `LeanOptionValue.of*` / `.of*`. Anything else (e.g. a bare identifier, which would
/// otherwise reach Lean verbatim as `-Dkey=ident`) fails closed.
pub(super) fn lean_option_literal(raw: &str, key: &str) -> Result<LeanOptionValue> {
    let raw = raw.trim();
    let lit = |long: &str, short: &str, ok: fn(&str) -> bool| {
        Some(
            raw.strip_prefix(long)
                .or_else(|| raw.strip_prefix(short))
                .map_or(raw, str::trim),
        )
        .filter(|v| ok(v))
    };
    if let Some(b) = lit("LeanOptionValue.ofBool ", ".ofBool ", |v| {
        matches!(v, "true" | "false")
    }) {
        return Ok(LeanOptionValue::Bool(b == "true"));
    }
    if let Some(n) = lit("LeanOptionValue.ofNat ", ".ofNat ", is_canonical_nat) {
        return Ok(LeanOptionValue::Nat(n.parse::<u64>()?));
    }
    if let Some(q) = lit(
        "LeanOptionValue.ofString ",
        ".ofString ",
        is_single_string_literal,
    ) {
        // Only escapes that Lean and the TOML decoder read identically (no `\x`, `\u`, `\'`),
        // and no value that `-D`/`setup.json` would re-read as a bool or a number.
        let mut chars = q.chars();
        let mut plain_escapes = true;
        while let Some(c) = chars.next() {
            if c == '\\' && !matches!(chars.next(), Some('\\' | '"' | 'n' | 't' | 'r')) {
                plain_escapes = false;
            }
        }
        let v = parse_toml_string(q)?;
        if plain_escapes
            && !matches!(v.as_str(), "true" | "false")
            && v.parse::<u64>().is_err()
            && !v.chars().all(|c| c.is_ascii_digit())
            && !v.is_empty()
            && !v.chars().any(char::is_control)
        {
            return Ok(LeanOptionValue::Str(v));
        }
    }
    anyhow::bail!(
        "Unsupported non-literal `leanOptions` value `{}` for `{}`",
        raw,
        key
    )
}
pub(super) fn parse_lean_options_expr(expr: &str) -> Result<LeanOptionsMap> {
    let mut s = expr.trim();
    if let Some(rest) = s.strip_prefix('#') {
        s = rest.trim_start();
    }
    if !s.starts_with('[') || !s.ends_with(']') {
        anyhow::bail!(
            "Unsupported non-literal `leanOptions` expression `{}` in lakefile.lean",
            expr
        );
    }
    let inner = s[1..s.len() - 1].trim();
    if inner.is_empty() {
        return Ok(LeanOptionsMap::new());
    }
    let mut map = LeanOptionsMap::new();
    let (pairs, open) = lean_scan(inner, ",")?;
    if open != 0 {
        anyhow::bail!("Unclosed bracket in `leanOptions` expression `{}`", expr);
    }
    let pairs: Vec<String> = pairs.into_iter().filter(|p| !p.is_empty()).collect();
    for p in pairs {
        let trimmed = p
            .trim()
            .strip_prefix('⟨')
            .and_then(|r| r.strip_suffix('⟩'))
            .or_else(|| p.trim().strip_prefix('(').and_then(|r| r.strip_suffix(')')))
            .map(str::trim);
        if let Some(inner_pair) = trimmed {
            let Some((k_raw, v_raw)) = inner_pair.split_once(',') else {
                anyhow::bail!("Invalid `leanOptions` tuple `{}` in lakefile.lean", p);
            };
            let k = lean_option_name_literal(k_raw)?;
            let v = lean_option_literal(v_raw, &k.to_lean_string())?;
            map.insert(k, v);
        } else if let Some(rest) = p.trim().strip_prefix("LeanOption.mk ") {
            let Some((k_raw, v_raw)) = rest.trim().split_once(char::is_whitespace) else {
                anyhow::bail!("Unsupported `leanOptions` entry `{}` in lakefile.lean", p);
            };
            let v_raw = v_raw.trim();
            let v_raw = v_raw
                .strip_prefix('(')
                .and_then(|r| r.strip_suffix(')'))
                .filter(|inner| lean_scan(inner, "").is_ok_and(|(_, d)| d == 0))
                .unwrap_or(v_raw);
            let k = lean_option_name_literal(k_raw)?;
            let v = lean_option_literal(v_raw, &k.to_lean_string())?;
            map.insert(k, v);
        } else {
            anyhow::bail!("Unsupported `leanOptions` entry `{}` in lakefile.lean", p);
        }
    }
    Ok(map)
}

/// Maximum identifier indirection depth when resolving `leanOptions` expressions.
pub(super) const LEAN_OPTIONS_MAX_DEPTH: usize = 16;

/// Lean-aware lexical scan of `s`: `"..."` strings (with `\` escapes) and char literals are
/// opaque, a `'` after an identifier character is a prime, and `()[]{}⟨⟩` must nest correctly.
/// Splits on `sep` at depth 0 (`sep` empty: no splitting) and returns the trimmed pieces plus
/// the final open-bracket depth.
pub(super) fn lean_scan(s: &str, sep: &str) -> Result<(Vec<String>, usize)> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut stack = Vec::new();
    let mut in_str = false;
    let mut prev_ident = false;
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let after_ident = std::mem::replace(
            &mut prev_ident,
            c.is_alphanumeric() || matches!(c, '_' | '\'' | '«' | '»' | '.' | '!' | '?'),
        );
        if !in_str && c == '\'' && !after_ident {
            // A char literal such as '[' or '"' is opaque; a prime after a name is not one.
            if let Some(end) = splitter::scan_lean_char_lit_end(s, i) {
                cur.push_str(&s[i..end]);
                while chars.peek().is_some_and(|(j, _)| *j < end) {
                    chars.next();
                }
                prev_ident = false;
                continue;
            }
        }
        if in_str {
            cur.push(c);
            if c == '\\' {
                if let Some((_, e)) = chars.next() {
                    cur.push(e);
                }
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '(' | '[' | '{' | '⟨' => stack.push(c),
            ')' | ']' | '}' | '⟩' => {
                let open = match c {
                    ')' => '(',
                    ']' => '[',
                    '}' => '{',
                    _ => '⟨',
                };
                if stack.pop() != Some(open) {
                    anyhow::bail!("Mismatched `{}` in lakefile.lean expression `{}`", c, s);
                }
            }
            _ if stack.is_empty() && !sep.is_empty() && s[i..].starts_with(sep) => {
                for _ in 1..sep.chars().count() {
                    chars.next();
                }
                parts.push(std::mem::take(&mut cur).trim().to_string());
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    if in_str {
        anyhow::bail!("Unclosed string in lakefile.lean expression `{}`", s);
    }
    parts.push(cur.trim().to_string());
    Ok((parts, stack.len()))
}

/// Column-0 parameterless `abbrev`/`def` bindings of a comment-stripped `lakefile.lean`, and the
/// names that must not be resolved statically (indented, declared more than once, with binders,
/// attributes or modifiers). A non-plain lakefile disables resolution entirely.
#[derive(Default)]
pub(super) struct LakefileBindings {
    /// name -> (body, first line, last line) of the declaration (1-based, comment-stripped).
    pub(super) defs: BTreeMap<String, (String, usize, usize)>,
    pub(super) rejected: std::collections::BTreeSet<String>,
    /// Names bound by any `abbrev` / `def` (including parameterised, modified or duplicate ones),
    /// so `input_file` / `input_dir` collisions with value declarations fail closed.
    pub(super) value_decls: std::collections::BTreeSet<String>,
    /// The lakefile is not plain (`lakefile_is_plain`): scopes, `where`, `open` or notation could
    /// change what an option expression denotes (even a literal one), so none is resolved.
    pub(super) scoped: bool,
}

/// Column-0 commands a "plain" Lake configuration may contain for its identifiers to be
/// resolved statically (Lake's own DSL plus option bindings; `post_update` hooks are blocks).
pub(super) const PLAIN_LAKEFILE_COMMANDS: [&str; 13] = [
    "import ",
    "require ",
    "package ",
    "lean_lib ",
    "lean_exe ",
    "input_file ",
    "input_dir ",
    "abbrev ",
    "def ",
    "nonrec def ",
    "target ",
    "extern_lib ",
    "post_update ",
];

/// Keywords that can introduce, scope or shadow bindings (declarations, scopes, `where`,
/// notation, `open`, modifiers, ...); see `lakefile_is_plain` for where they may appear.
pub(super) fn is_binding_command_token(tok: &str) -> bool {
    is_lean_command_token(tok)
        || matches!(tok, "where" | "private" | "protected" | "noncomputable" | "partial" | "unsafe" | "nonrec" | "public" | "scoped" | "local" | "in" | ";")
}

/// Keep every lakefile.lean inside a lexical subset of Lean on which the line-based scanners
/// (`strip_lean_comments`, `lean_tokens_by_line`, `lean_scan`) agree with Lean. This is for
/// fidelity: soundness does not rest on it, because `is_allowed_lean_arg` admits only harmless
/// option keys and every compile forces `warn.sorry=true` and `debug.skipKernelTC=false`.
/// Rejects raw strings, char literals, `«»` anywhere but a target or `require` name or a
/// package-qualified target reference (`` `@pkg/«name» ``) read as code, string braces
/// (interpolation) holding anything but one dotted name, `;`, `--` glued to an operator (Lean
/// lexes `<--` as `<-` `-`), non-ASCII letters in code (Lean's identifier boundaries differ from
/// Rust's), `#command`s, attributes other than Lake's target attributes, and every word in
/// `FORBIDDEN_IDENTS` (metaprogramming, elaboration-time IO, `buildType`). Returns `src` with
/// comments blanked byte for byte, as `strip_lean_comments` does, so the caller can check that
/// both lexers agree (`/--/` opens a doc comment in Lean and fails that check), and the lines
/// where it admitted a `«»` inside a reference, each of which the caller must find in a `needs`
/// array it read.
pub(super) fn scan_lean_ident_core(s: &str) -> Option<usize> {
    let mut e = 0usize;
    loop {
        match s[e..].chars().next()? {
            '«' => { let b = &s[e + '«'.len_utf8()..]; e += '«'.len_utf8() + b.find('»').filter(|&k| !b[..k].contains(['\n', '\r']))? + '»'.len_utf8(); }
            c if is_lean_id_first(c) => e += c.len_utf8() + s[e + c.len_utf8()..].find(|d: char| !is_lean_id_rest(d)).unwrap_or(s.len() - e - c.len_utf8()),
            _ => return None,
        }
        if s[e..].starts_with('.') && s[e + 1..].chars().next().is_some_and(|d| is_lean_id_first(d) || d == '«') { e += 1; } else { return Some(e); }
    }
}
pub(super) fn scan_lean_name_lit(s: &str) -> Option<usize> {
    let p = if s.starts_with("``") { 2 } else if s.starts_with('`') { 1 } else { return None };
    scan_lean_ident_core(&s[p..]).map(|n| p + n)
}
pub(super) fn char_col(s: &str) -> usize { s.chars().count() }
pub(super) fn lead_ws_cols(s: &str) -> usize { char_col(&s[..s.len() - s.trim_start().len()]) }
pub(super) fn scan_lean_number(s: &str) -> Option<usize> {
    let b = s.as_bytes();
    if !b.first().is_some_and(u8::is_ascii_digit) { return None; }
    let take = |mut i: usize, mut need: bool, ok: fn(u8) -> bool| -> Option<usize> {
        while i < b.len() { if b[i] == b'_' { need = true; i += 1; } else if ok(b[i]) { need = false; i += 1; } else { break; } }
        (!need).then_some(i)
    };
    if b.len() >= 2 && b[0] == b'0' && matches!(b[1], b'b' | b'B' | b'o' | b'O' | b'x' | b'X') {
        return take(2, true, match b[1] { b'b' | b'B' => |c| matches!(c, b'0' | b'1'), b'o' | b'O' => |c| matches!(c, b'0'..=b'7'), _ => |c| c.is_ascii_hexdigit() });
    }
    let (mut i, mut bare_dot) = (take(1, false, |c| c.is_ascii_digit())?, false);
    if b.get(i) == Some(&b'.') && b.get(i + 1) != Some(&b'.') {
        i += 1;
        if b.get(i).is_some_and(u8::is_ascii_digit) { i = take(i + 1, false, |c| c.is_ascii_digit())?; } else { bare_dot = true; }
    }
    if matches!(b.get(i), Some(b'e' | b'E')) {
        i += 1 + usize::from(matches!(b.get(i + 1), Some(b'+' | b'-')));
        if !b.get(i).is_some_and(u8::is_ascii_digit) { return None; }
        i = take(i + 1, false, |c| c.is_ascii_digit())?;
    } else if bare_dot && s[i..].chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«') { return None; }
    Some(i)
}
/// Words no lakefile may contain: metaprogramming, elaboration-time IO and `buildType`.
pub(super) const FORBIDDEN_IDENTS: [&str; 41] = [
    "run_io", "run_cmd", "run_elab", "run_meta", "run_tac", "buildType", "elab", "elab_rules", "elab_stx_quot", "macro", "macro_rules",
    "notation", "syntax", "declare_syntax_cat", "infix", "infixl", "infixr", "prefix", "postfix", "initialize", "builtin_initialize",
    "set_option", "local", "scoped", "attribute", "instance", "unsafe", "html%", "register_option", "register_builtin_option",
    "register_linter_set", "register_simp_attr", "register_label_attr", "register_grind_attr", "register_sym_simp_attr",
    "register_sym_simp", "register_sym_dsimp", "register_tactic_tag", "register_try?_tactic", "register_error_explanation", "register_parser_alias",
];
/// Where [`lakefile_lexical_guard`]'s scan sits inside a `` `@pkg/target `` package-qualified
/// reference: `At` right after a backtick that a `@` follows, `Pkg` across the package name,
/// `Target` across the target or module name after the `/`. A `:` (the facet separator) and any
/// other character outside a reference reset to `None`, so a `«»` after a `:` is never admitted
/// as a reference name.
#[derive(Clone, Copy, PartialEq)]
enum RefState {
    None,
    At,
    Pkg,
    Target,
}

pub(super) fn lakefile_lexical_guard(
    src: &str,
    is_root_pkg: bool,
) -> std::result::Result<GuardedLakefile, String> {
    let forbidden_word = |word: &str| -> std::result::Result<(), String> {
        match word.split('.').find(|s| FORBIDDEN_IDENTS.contains(s)) {
            Some(bad) => Err(format!("`{bad}`")),
            None => Ok(()),
        }
    };
    let mut out = String::with_capacity(src.len());
    let blank = |out: &mut String, c: char| {
        if c == '\n' {
            out.push('\n');
        } else {
            out.extend(std::iter::repeat_n(' ', c.len_utf8()));
        }
    };
    let mut chars = src.char_indices().peekable();
    let mut line_start = 0usize;
    // 0-based line of `out` being written: the count of `\n` pushed so far, kept next to
    // `line_start` so a reference's line is known without rescanning `out`.
    let mut line = 0usize;
    let mut prev: Option<char> = None;
    let mut prev_non_ws: Option<char> = None;
    let mut needs_depth = 0usize;
    let mut needs_state = 0u8;
    // Byte spans of string interiors that cross a line break.
    let mut multiline_strings: Vec<(usize, usize)> = Vec::new();
    // 0-based lines a multi-line string starts, ends or runs through.
    let mut multiline_lines: BTreeSet<usize> = BTreeSet::new();
    // Where the scan sits inside a `` `@pkg/target `` reference read as code (never in a string
    // or comment): `At` right after the opening backtick, `Pkg` across the package name, `Target`
    // across the target or module name after `/`, kept across name components and `+` / `.`,
    // reset to `None` by a `:` (a facet never spells a `«»` name) and by anything else.
    let mut ref_state = RefState::None;
    // 0-based lines of each `«»` admitted only because the reference machine sits on a name
    // component (after `@`, `/`, `+` or `.`); the caller checks that a `needs` array it read
    // holds every one.
    let mut reference_lines: BTreeSet<usize> = BTreeSet::new();
    let mut docs: Vec<(char, usize, usize, usize)> = Vec::new();
    while let Some((i, c)) = chars.next() {
        let next = chars.peek().map(|&(_, d)| d);
        if c == '-' && next == Some('-') {
            if prev.is_some_and(|p| {
                !(p.is_whitespace()
                    || p.is_ascii_alphanumeric()
                    || matches!(p, '_' | ')' | ']' | '}' | ','))
            }) {
                return Err(format!("`--` right after `{}`", prev.unwrap_or(' ')));
            }
            blank(&mut out, c);
            while let Some(&(_, d)) = chars.peek() {
                if d == '\n' {
                    break;
                }
                blank(&mut out, d);
                chars.next();
            }
            prev = None;
            ref_state = RefState::None;
            continue;
        }
        if c == '/' && next == Some('-') {
            // Lean lexes `\/-` as `\/` `-` and `//-` as `//` `-` (operator tokens).
            if matches!(prev, Some('\\' | '/')) { return Err(format!("`/-` right after `{}`", prev.unwrap_or(' '))); }
            chars.next(); out.push_str("  ");
            let doc_k = chars.peek().map(|&(_, k)| k).filter(|&k| matches!(k, '-' | '!'));
            if doc_k.is_some() {
                if i != line_start { return Err("non-column-0 doc comment".into()); }
                chars.next(); out.push(' ');
            }
            let (s_ln, mut depth) = (out[..i].matches('\n').count(), 1usize);
            while depth > 0 {
                let Some((_, d)) = chars.next() else { return Err("unterminated block comment".into()); };
                let e = chars.peek().map(|&(_, e)| e);
                if (d == '/' && e == Some('-')) || (d == '-' && e == Some('/')) {
                    chars.next(); out.push_str("  "); depth = if d == '/' { depth + 1 } else { depth - 1 };
                } else {
                    if d == '\n' {
                        line_start = out.len() + 1;
                        line += 1;
                    }
                    blank(&mut out, d);
                }
            }
            if let Some(k) = doc_k { docs.push((k, i, s_ln, out.len())); }
            prev = None;
            ref_state = RefState::None;
            continue;
        }
        if c == '"' {
            out.push('"');
            let body_start = out.len();
            loop {
                let Some((_, d)) = chars.next() else {
                    return Err("unterminated string literal".into());
                };
                out.push(d);
                match d {
                    '"' => break,
                    '\\' => {
                        let Some((_, e)) = chars.next() else {
                            return Err("unterminated string literal".into());
                        };
                        out.push(e);
                        if e == '\n' {
                            line_start = out.len();
                            line += 1;
                        }
                    }
                    '\n' => {
                        line_start = out.len();
                        line += 1;
                    }
                    '{' => {
                        let mut name = String::new();
                        loop {
                            let Some((_, e)) = chars.next() else {
                                return Err("unterminated string literal".into());
                            };
                            out.push(e);
                            if e == '}' {
                                break;
                            }
                            name.push(e);
                        }
                        let dotted = name.split('.').all(|s| {
                            s.chars()
                                .next()
                                .is_some_and(|f| f.is_ascii_alphabetic() || f == '_')
                                && s.chars().all(|f| f.is_ascii_alphanumeric() || f == '_')
                        });
                        if !dotted {
                            return Err(format!(
                                "string braces `{{{name}}}` hold more than one dotted name"
                            ));
                        }
                        forbidden_word(&name)?;
                    }
                    '}' => return Err("unmatched `}` in a string literal".into()),
                    _ => {}
                }
            }
            let body_end = out.len() - 1;
            if out[body_start..body_end].contains('\n') {
                multiline_strings.push((body_start, body_end));
                let first = out[..body_start].matches('\n').count();
                let last = out[..body_end].matches('\n').count();
                multiline_lines.extend(first..=last);
            }
            prev = Some('"');
            prev_non_ws = Some('"');
            needs_state = 0;
            ref_state = RefState::None;
            continue;
        }
        // Words are consumed whole below, so a `'` or `r"`/`r#` seen here is never inside one.
        if c == '\'' {
            return Err("char literal".into());
        }
        if c == ';' && is_root_pkg {
            return Err("`;`".into());
        }
        if c == 'r' && matches!(next, Some('"' | '#')) {
            return Err("raw string literal".into());
        }
        if c == '#' && next.is_some_and(|d| d.is_alphabetic() || d == '_') {
            return Err("`#` command".into());
        }
        if c == '@' && next == Some('[') {
            let mut pre = &out[line_start..];
            if pre.starts_with(char::is_whitespace) { return Err("indented attribute".into()); }
            while let Some((r, _, _)) = strip_lake_target_attr_block(pre) { pre = r.trim_start(); }
            let line_end = src[i..].find(['\n', '\r']).map_or(src.len(), |off| i + off);
            if !pre.is_empty() || strip_lake_target_attr_block(&src[i..line_end]).is_none() {
                return Err("attribute other than a Lake target attribute".into());
            }
        }
        // A package-qualified target reference (`` `@pkg/«tool-name» ``) spells a name that is
        // not a plain identifier in `«»` right after its `@`, `/`, `+` or a module-name `.`
        // (never after `:`: the machine is `None` there, so a facet `«»` is refused below).
        let in_target_reference = c == '«'
            && matches!(ref_state, RefState::Pkg | RefState::Target)
            && matches!(prev, Some('@' | '/' | '+' | '.'));
        if in_target_reference {
            // The caller matches these lines against the lines of the `needs` values it
            // read. That is sound because a `needs` line holds that value and nothing else:
            // the `needs` reader parses every byte after `:=` on each of its lines as one
            // array, and a lakefile with a `needs` token fails closed in every role when it is
            // not plain (a `;` outside a dependency's recipe body makes it so).
            reference_lines.insert(line);
        }
        if c == '«' {
            let p_out = &out[line_start..];
            if prev == Some('`') && p_out.ends_with("```") { return Err("invalid backtick name literal".into()); }
            if prev == Some('.') && !in_target_reference {
                let bt_ok = p_out.rfind('`').is_some_and(|lb| {
                    let b0 = p_out[..lb].rfind(|ch| ch != '`').map_or(0, |p| p + p_out[p..].chars().next().unwrap().len_utf8());
                    scan_lean_name_lit(&src[line_start + b0..]).is_some_and(|n| line_start + b0 + n > i)
                });
                let mut h = p_out;
                while !p_out.starts_with(char::is_whitespace) { let Some((r, _, _)) = strip_lake_target_attr_block(h) else { break }; h = r.trim_start(); }
                let hdr_ok = !p_out.starts_with(char::is_whitespace) && ["package ", "lean_lib ", "lean_exe ", "input_file ", "input_dir ", "require ", "target ", "extern_lib "]
                    .iter().find_map(|kw| h.strip_prefix(kw)).is_some_and(|r| { let ns = p_out.len() - r.trim_start().len(); scan_lean_ident_core(&src[line_start + ns..]).is_some_and(|n| line_start + ns + n > i) });
                if !(bt_ok || hdr_ok) { return Err("`«»` after `.` outside backtick name literal".into()); }
            }
        }
        if c == '«' {
            let pre = &src[line_start..i];
            let mut head = pre.trim_end();
            while let Some((rest, _, _)) = strip_lake_target_attr_block(head) {
                head = rest.trim_start();
            }
            let in_name_literal = matches!(prev, Some('`' | '.'))
                || (needs_depth > 0 && matches!(prev_non_ws, Some('[' | ',')));
            if !in_name_literal
                && !in_target_reference
                && (!matches!(
                    head,
                    "package"
                        | "lean_lib"
                        | "lean_exe"
                        | "input_file"
                        | "input_dir"
                        | "require"
                        | "target"
                        | "extern_lib"
                ) || !pre.ends_with(char::is_whitespace))
            {
                return Err("`«»` outside a target name".into());
            }
            out.push(c);
            let mut name = String::new();
            loop {
                let Some((_, d)) = chars.next() else {
                    return Err("unterminated `«`".into());
                };
                out.push(d);
                if d == '»' {
                    break;
                }
                if !(d.is_ascii_alphanumeric()
                    || matches!(d, '_' | '-' | '.' | '\'' | '!' | '?'))
                {
                    return Err(format!("unsupported `{d}` inside `«»`"));
                }
                name.push(d);
            }
            if name.is_empty() || name.contains("--") {
                return Err("unsupported `«»` name".into());
            }
            prev = Some('»');
            prev_non_ws = Some('»');
            needs_state = 0;
            continue;
        }
        if c == '»' {
            return Err("unmatched `»`".into());
        }
        if !c.is_ascii() && c.is_alphabetic() {
            return Err(format!(
                "non-ASCII letter `{c}` outside strings and comments"
            ));
        }
        if is_lean_id_first(c) {
            if matches!(prev, Some('"' | ')' | ']' | '}' | '⟩' | '⦄' | '›' | '⌝' | '⟧' | '»')) { return Err("identifier glued after closing token".into()); }
            if c == 's' && src[i..].starts_with("scoped") && !src[i + 6..].chars().next().is_some_and(|d| is_lean_id_rest(d) || d == '.') {
                let pl = &out[line_start..];
                if pl.ends_with(char::is_whitespace) && (matches!(pl.trim(), "open" | "in open") || pl.trim_end().ends_with(" in open")) {
                    for _ in 0..5 { chars.next(); }
                    out.push_str("scoped"); prev = Some('d'); continue;
                }
            }
            let mut end = i + c.len_utf8();
            while let Some(&(j, d)) = chars.peek() {
                // Like Lean, a `.` continues the name only when an identifier starts after it.
                let dot_continues =
                    d == '.' && src[j + 1..].chars().next().is_some_and(is_lean_id_first);
                if !(is_lean_id_rest(d) || dot_continues) {
                    break;
                }
                if !d.is_ascii() && d.is_alphabetic() {
                    return Err(format!(
                        "non-ASCII letter `{d}` outside strings and comments"
                    ));
                }
                end = j + d.len_utf8();
                chars.next();
            }
            let word = &src[i..end];
            forbidden_word(word)?;
            needs_state = if needs_depth == 0
                && word == "needs"
                && ((!out[line_start..].is_empty()
                    && out[line_start..].chars().all(char::is_whitespace))
                    || prev_non_ws == Some('{'))
            {
                1
            } else {
                0
            };
            out.push_str(word);
            prev = word.chars().last();
            prev_non_ws = prev;
            continue;
        }
        if !c.is_whitespace() {
            if needs_depth > 0 {
                if c == '[' { needs_depth += 1; } else if c == ']' { needs_depth -= 1; }
            } else {
                needs_state = match (needs_state, c) {
                    (1, ':') => 2,
                    (2, '=') if prev == Some(':') => 3,
                    (3, '#') => 4,
                    (3, '[') => { needs_depth = 1; 0 }
                    (4, '[') if prev == Some('#') => { needs_depth = 1; 0 }
                    _ => 0,
                };
            }
            prev_non_ws = Some(c);
        }
        out.push(c);
        if c == '\n' {
            line_start = out.len();
            line += 1;
        }
        ref_state = if c == '`' {
            if next == Some('@') { RefState::At } else { RefState::None }
        } else {
            match (ref_state, c) {
                (RefState::At, '@') => RefState::Pkg,
                (RefState::Pkg, '/') => RefState::Target,
                (RefState::Target, '+' | '.') => RefState::Target,
                _ => RefState::None,
            }
        };
        prev = Some(c);
    }
    if !docs.is_empty() {
        let ol: Vec<&str> = out.split('\n').collect();
        for &(k, open_b, s_ln, close_b) in &docs {
            let (e_ln, close_col) = (out[..close_b].matches('\n').count(), close_b - out[..close_b].rfind('\n').map_or(0, |p| p + 1));
            if !ol[e_ln][close_col..].trim().is_empty() || expr_state(&out[..open_b]) != Some((0, false)) || has_trailing_op(&out[..open_b]) { return Err("invalid doc comment context".into()); }
            if ol[..s_ln].iter().rev().find(|l| !l.trim().is_empty()).is_some_and(|p| { let (mut s, mut a) = (p.trim(), false); while let Some((r, _, _)) = strip_lake_target_attr_block(s) { a = true; s = r.trim(); } a && s.is_empty() }) { return Err("doc comment after standalone target attribute".into()); }
            let (next_doc, next_code) = (docs.iter().find(|&&(_, _, ds, _)| ds > e_ln).map(|&(_, _, ds, _)| ds), ol.iter().enumerate().skip(e_ln + 1).find(|(_, l)| !l.trim().is_empty()));
            if k == '-' && (next_code.is_none() || next_doc.is_some_and(|ds| next_code.is_none_or(|(cl, _)| ds <= cl))) { return Err("dangling `/--` doc comment".into()); }
            if let Some((cl, l)) = next_code.filter(|&(cl, _)| next_doc.is_none_or(|ds| cl < ds)) {
                let t = l.trim();
                if l.starts_with(char::is_whitespace) || starts_with_cont_op(t) || t.starts_with([']', ')', '}', '⟩', '"']) || (k == '-' && matches!(t.split_whitespace().next(), Some("import" | "open"))) { return Err(format!("invalid line {} after doc comment", cl + 1)); }
            }
        }
    }
    let mut flat = out.clone().into_bytes();
    for (a, b) in multiline_strings {
        for byte in &mut flat[a..b] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    let flat = String::from_utf8(flat).expect("only ASCII spaces were written over whole chars");
    Ok(GuardedLakefile(out, flat, multiline_lines, reference_lines))
}

/// What [`lakefile_lexical_guard`] returns for a lakefile it accepts. The fields are positional,
/// in the order the guard has always returned them.
#[must_use]
#[derive(Debug)]
pub(super) struct GuardedLakefile(
    /// The source with comments blanked byte for byte.
    pub(super) String,
    /// The same text with the interiors of multi-line strings blanked too, for the line-based
    /// declaration scanners.
    pub(super) String,
    /// The 0-based lines a multi-line string starts, ends or runs through.
    pub(super) BTreeSet<usize>,
    /// The 0-based lines where a `«»` was admitted inside a package-qualified reference; the
    /// caller must find each of them in a `needs` value it read.
    pub(super) BTreeSet<usize>,
);

fn take_lake_decl_name_token(rest: &str) -> &str {
    let (s, mut in_guil, mut in_str, mut esc) = (rest.trim_start(), false, false, false);
    for (i, c) in s.char_indices() {
        if in_str {
            if esc { esc = false; } else if c == '\\' { esc = true; } else if c == '"' { in_str = false; }
        } else if in_guil {
            if c == '»' { in_guil = false; }
        } else if c == '"' && i == 0 {
            in_str = true;
        } else if c == '«' {
            in_guil = true;
        } else if c.is_whitespace() || matches!(c, ':' | '(' | '{' | '[') {
            return &s[..i];
        }
    }
    s
}

/// Lake's target attributes (`Lake.DSL` registers exactly these three tags for targets).
const LAKE_TARGET_ATTRS: [&str; 3] = ["default_target", "test_driver", "lint_driver"];

/// Strips one leading single-line Lake target attribute block — `@[default_target]` or a comma
/// list such as Lake 4.x's `@[default_target, test_driver]` — returning the rest of the line,
/// whether the block marks a default target, and how many attribute names it held. Returns `None`
/// for multi-line blocks, empty elements, duplicate names, or any non-Lake attribute so all
/// non-canonical `@[...]` forms fail closed.
pub(super) fn strip_lake_target_attr_block(s: &str) -> Option<(&str, bool, usize)> {
    let body = s.strip_prefix("@[")?;
    let end = body.find(']')?;
    let inner = &body[..end];
    if inner.contains(['\n', '\r']) {
        return None;
    }
    let mut seen: Vec<&str> = Vec::new();
    for raw in inner.split(',') {
        let name = raw.trim();
        if name.is_empty() || !LAKE_TARGET_ATTRS.contains(&name) || seen.contains(&name) {
            return None;
        }
        seen.push(name);
    }
    if seen.is_empty() {
        return None;
    }
    Some((
        &body[end + 1..],
        seen.contains(&"default_target"),
        seen.len(),
    ))
}

/// Identifier-like tokens (plus `#command`s and `;`) of each line of `src`, skipping string
/// literals, char literals and backtick name literals; a `«...»` identifier is one token. The
/// scan runs over the whole file, so a
/// string spanning lines (Lean string gaps) stays a string on its continuation lines.
pub(super) fn lean_tokens_by_line(src: &str) -> Vec<Vec<&str>> {
    let mut lines = vec![Vec::new()];
    let mut chars = src.char_indices().peekable();
    let mut prev_ident = false;
    let mut in_str = false;
    let ident_char = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.');
    while let Some((i, c)) = chars.next() {
        if c == '\n' {
            lines.push(Vec::new());
            prev_ident = false;
            continue;
        }
        if in_str {
            match c {
                '\\' => {
                    if chars.peek().is_some_and(|(_, d)| *d == '\n') {
                        continue;
                    }
                    chars.next();
                }
                '"' => in_str = false,
                _ => {}
            }
            continue;
        }
        let line = lines.last_mut().expect("at least one line");
        if c == '"' {
            in_str = true;
        } else if c == '\'' && !prev_ident {
            if let Some(end) = splitter::scan_lean_char_lit_end(src, i) {
                while chars.peek().is_some_and(|(j, _)| *j < end) {
                    chars.next();
                }
            }
        } else if c == '`' {
            let end = scan_lean_name_lit(&src[i..]).map(|n| i + n);
            while chars.peek().is_some_and(|&(j, d)| end.map_or(d == '`', |e| j < e)) { chars.next(); }
        } else if c == ';' {
            line.push(";");
        } else if c.is_ascii_digit() {
            if i > 0 && src.as_bytes()[i - 1] == b'.' { while chars.peek().is_some_and(|(_, d)| d.is_ascii_digit()) { chars.next(); } }
            else if let Some(n) = scan_lean_number(&src[i..]) { while chars.peek().is_some_and(|&(j, _)| j < i + n) { chars.next(); } }
        } else if c == '«' {
            // `«...»` is one identifier, whatever words it spells.
            let mut end = i + c.len_utf8();
            while let Some(&(j, d)) = chars.peek() {
                if d == '\n' {
                    break;
                }
                end = j + d.len_utf8();
                chars.next();
                if d == '»' {
                    break;
                }
            }
            line.push(&src[i..end]);
            prev_ident = true;
            continue;
        } else if c.is_alphabetic()
            || c == '_'
            || (c == '#' && chars.peek().is_some_and(|(_, d)| d.is_alphabetic()))
        {
            let mut end = i + c.len_utf8();
            while let Some(&(j, d)) = chars.peek() {
                let dot_ok = d == '.' && src[j + 1..].chars().next().is_some_and(is_lean_id_first);
                if !(d != '.' && ident_char(d) || dot_ok) {
                    break;
                }
                end = j + d.len_utf8();
                chars.next();
            }
            if chars.peek().is_some_and(|(_, d)| *d == '%') && is_lean_command_token(&src[i..end + 1]) { end += 1; chars.next(); }
            line.push(&src[i..end]);
            prev_ident = true;
            continue;
        }
        prev_ident = false;
    }
    lines
}

/// Whether identifier resolution may be trusted for this comment-stripped lakefile: every
/// column-0 line is a plain Lake command, an exact `open Lake DSL` form, a Lake target attribute
/// or a continuation; no indented line starts a binding command; and no binding keyword occurs
/// anywhere else on a line (commands can share a line), except a declaration's leading
/// `abbrev`/`def`, the allowed `open` lines and the trailing `where` of a target header.
/// Checked over every line, independently of body collection.
pub(super) fn lakefile_is_plain_with_policy(clean: &str, is_root_pkg: bool) -> bool {
    lakefile_first_non_plain_line(clean, is_root_pkg).is_none()
}

/// The 1-based line on which [`lakefile_is_plain_with_policy`] fails, if any.
pub(super) fn lakefile_first_non_plain_line(clean: &str, is_root_pkg: bool) -> Option<usize> {
    let tokens_by_line = lean_tokens_by_line(clean);
    let mut in_dep_recipe_body = false;
    clean.lines().zip(tokens_by_line).position(|(line, tokens)| !(|| -> bool {
        let t = line.trim();
        if t.is_empty() {
            return tokens.is_empty();
        }
        let indented = line.starts_with(char::is_whitespace);
        // Inline `@[default_target] lean_lib X where` (Lake 4.x `lake new` style, root or
        // dependency) or a dependency's `... {` structure-instance form: the attribute names are
        // not part of the header, so the header's trailing `where` stays allowed.
        let (mut attr_rest, mut attr_n) = (t, 0usize);
        while let Some((r, _, n)) = strip_lake_target_attr_block(attr_rest) { attr_rest = r.trim(); attr_n += n; }
        let inline_attr = (attr_n > 0
            && (attr_rest.starts_with("lean_lib ") || attr_rest.starts_with("lean_exe "))
            && (is_root_pkg || attr_rest.ends_with('{') || attr_rest.ends_with(" where")))
            .then_some(attr_n);
        let tokens = match inline_attr {
            Some(n) if tokens.len() >= n => &tokens[n..],
            _ => &tokens[..],
        };
        if !indented {
            in_dep_recipe_body = !is_root_pkg
                && [
                    "def ",
                    "nonrec def ",
                    "target ",
                    "extern_lib ",
                    "script ",
                    "lean_script ",
                    "post_update ",
                ]
                .iter()
                .any(|kw| t.starts_with(kw))
                && !t.starts_with([']', ')', '}', '⟩'])
                && !t.starts_with("++")
                && !t.starts_with("|>");
        }
        let header = matches!(
            tokens.first(),
            Some(&("package" | "lean_lib" | "lean_exe" | "input_file" | "input_dir"))
        );
        let open_line = matches!(
            t,
            "open Lake DSL"
                | "open System Lake DSL"
                | "open Lake DSL System"
                | "open Lake System DSL"
                | "open Lake"
        );
        let keywords_ok = tokens.iter().enumerate().all(|(i, tok)| {
            !is_binding_command_token(tok)
                || (i == 0
                    && !indented
                    && matches!(
                        *tok,
                        "import"
                            | "abbrev"
                            | "def"
                            | "nonrec"
                            | "package"
                            | "lean_lib"
                            | "lean_exe"
                            | "input_file"
                            | "input_dir"
                            | "target"
                            | "extern_lib"
                            | "require"
                            | "post_update"
                    ))
                || (i == 1 && !indented && tokens.first() == Some(&"nonrec") && *tok == "def")
                || (i == 0 && *tok == "open" && open_line)
                || (*tok == "where" && header && i + 1 == tokens.len())
                || (*tok == ";" && indented && in_dep_recipe_body)
        });
        if !keywords_ok {
            return false;
        }
        if indented {
            return splitter::strip_decl_prefixes(t).len() == t.len()
                && !splitter::is_section_header_line(t);
        }
        PLAIN_LAKEFILE_COMMANDS.iter().any(|c| t.starts_with(c))
            || open_line
            || strip_lake_target_attr_block(t).is_some()
            || (!is_root_pkg && t == "}")
            || t.starts_with([']', ')'])
            || (t.starts_with(['}', '⟩']) && t.len() > 1)
            || (is_root_pkg && t.starts_with(['}', '⟩']))
            || t.starts_with("++")
            || t.starts_with("|>")
    })()).map(|i| i + 1)
}

#[cfg(test)]
pub(super) fn lakefile_is_plain(clean: &str) -> bool {
    lakefile_is_plain_with_policy(clean, true)
}

/// A body runs from `:=` until the next column-0 line once all brackets are closed; column-0
/// lines that close a bracket or continue with `++` still belong to it.
#[cfg(test)]
pub(super) fn collect_lakefile_abbrevs(clean: &str) -> LakefileBindings {
    collect_lakefile_abbrevs_with_policy(clean, true)
}

pub(super) fn collect_lakefile_abbrevs_with_policy(clean: &str, is_root_pkg: bool) -> LakefileBindings {
    let mut out = LakefileBindings {
        scoped: !lakefile_is_plain_with_policy(clean, is_root_pkg),
        ..Default::default()
    };
    let lines: Vec<&str> = clean.lines().collect();
    let mut attr_pending = false;
    let mut i = 0usize;
    while i < lines.len() {
        let line = lines[i];
        i += 1;
        let first_line = i;
        let indented = line.starts_with(char::is_whitespace);
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        // Attributes, `set_option ... in` and modifiers (same or previous line) make a
        // declaration unbindable; they are recognised by the splitter's command grammar.
        let decl = splitter::strip_decl_prefixes(t);
        let modified = std::mem::take(&mut attr_pending) || decl.len() != t.len();
        if decl.is_empty() {
            attr_pending = modified;
            continue;
        }
        // Lake target commands (`lean_lib`, `lean_exe`, `input_file`, `input_dir`, `extern_lib`,
        // `target`, `script`, `lean_script`) bind Lean identifiers in the lakefile namespace.
        // Reject any `abbrev`/`def` sharing a name with such a target so option resolution fails
        // closed on collisions in either declaration order.
        if let Some(target_rest) = [
            "lean_lib ",
            "lean_exe ",
            "input_file ",
            "input_dir ",
            "extern_lib ",
            "target ",
            "script ",
            "lean_script ",
        ]
        .iter()
        .find_map(|kw| decl.strip_prefix(kw))
        {
            let target_raw = take_lake_decl_name_token(target_rest);
            let target_name = clean_lake_ident(target_raw.trim_end_matches('.'));
            if !target_name.is_empty() {
                out.defs.remove(&target_name);
                if target_name.contains('.') {
                    if let Some(last) = target_name.rsplit('.').next() {
                        out.defs.remove(last);
                        out.rejected.insert(last.to_string());
                    }
                }
                out.rejected.insert(target_name);
            }
            continue;
        }
        let Some(rest) = decl
            .strip_prefix("abbrev ")
            .or_else(|| decl.strip_prefix("def "))
            .or_else(|| t.strip_prefix("nonrec def "))
        else {
            continue;
        };
        let raw_name = take_lake_decl_name_token(rest);
        let name = lean_target_header(raw_name.trim_end_matches('.'))
            .unwrap_or_else(|_| clean_lake_ident(raw_name.trim_end_matches('.')));
        if name.is_empty() {
            continue;
        }
        out.value_decls.insert(name.clone());
        let header = rest[raw_name.len()..].trim_start();
        let body_start = match header.split_once(":=") {
            Some((ty, body)) if ty.trim().is_empty() || ty.starts_with(':') => Some(body),
            _ => None,
        };
        let mut body = body_start.unwrap_or_default().to_string();
        let mut lexed = lean_scan(&body, "");
        while i < lines.len() {
            let next = lines[i];
            let col0 = next.chars().next().is_some_and(|c| !c.is_whitespace());
            let nt = next.trim_start();
            let continues = nt.starts_with([']', ')', '}', '⟩'])
                || nt.starts_with("++")
                || nt.starts_with("|>");
            let open = lexed.as_ref().is_ok_and(|(_, d)| *d > 0);
            if col0 && !continues && !open {
                break;
            }
            body.push('\n');
            body.push_str(next);
            lexed = lean_scan(&body, "");
            i += 1;
        }
        let dotted = name.contains('.');
        let is_lake_pkg_ext = !is_root_pkg && name.starts_with("Lake.Package.");
        // `def LeanOption.mk ...` or `def LeanOptionValue.ofBool ...` would change what the
        // spellings the resolver reads mean, so such a lakefile is not plain.
        const RESERVED: [&str; 15] = [
            "LeanOption",
            "LeanOptionValue",
            "mk",
            "ofBool",
            "ofNat",
            "ofString",
            "true",
            "false",
            "weak",
            "Array",
            "Name",
            "Lake",
            "Lean",
            "Bool",
            "String",
        ];
        if (dotted && !is_lake_pkg_ext)
            || name
                .rsplit('.')
                .next()
                .is_some_and(|n| RESERVED.contains(&n))
        {
            out.scoped = true;
        }
        if modified
            || indented
            || dotted
            || body_start.is_none()
            || lexed.is_err()
            || out.defs.contains_key(&name)
        {
            out.defs.remove(&name);
            if let Some(last) = name
                .rsplit('.')
                .next()
                .filter(|_| dotted && !is_lake_pkg_ext)
            {
                out.defs.remove(last);
                out.rejected.insert(last.to_string());
            }
            out.rejected.insert(name);
        } else if !out.rejected.contains(&name) {
            out.defs
                .insert(name, (body.trim().to_string(), first_line, i));
        }
    }
    out
}

pub(super) fn is_lake_ident(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_')
        && s.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))
}

/// Recognise `IDENT.map fun s ↦ { s with name := `weak ++ s.name }` (also `=>`), Mathlib's
/// idiom for passing options as `weak.`-prefixed, and return `IDENT`.
pub(super) fn parse_weak_prefix_map(expr: &str) -> Option<String> {
    let norm = expr.split_whitespace().collect::<Vec<_>>().join(" ");
    let (ident, rest) = norm.split_once(".map fun ")?;
    let (var, rest) = rest.split_once(' ')?;
    let rest = rest.strip_prefix("↦ ").or_else(|| rest.strip_prefix("=> "))?;
    (rest == format!("{{ {var} with name := `weak ++ {var}.name }}") && is_lake_ident(ident) && is_lake_ident(var)).then(|| ident.to_string())
}

/// Statically resolve a `leanOptions` expression: literal arrays, top-level `++`,
/// parameterless top-level `abbrev`/`def` bindings of the same lakefile, parenthesised
/// subexpressions and the `weak.`-prefix `map`. Anything else fails closed; nothing is evaluated.
/// `line` is the (1-based) line of the expression: Lean elaborates declarations in order, so
/// only bindings that end before it are in scope.
pub(super) fn resolve_lean_options_expr(expr: &str, bindings: &LakefileBindings, line: usize) -> Result<LeanOptionsMap> {
    anyhow::ensure!(!bindings.scoped, "Unsupported `leanOptions` expression `{}`: lakefile.lean is not plain (scopes, where, open, notation or metaprogramming)", expr.trim());
    resolve_lean_options_in(expr, bindings, line, 0, &mut BindingCache::default())
}

/// Each binding is resolved once (memoised), and a binding reached again while it is being
/// resolved is a cycle, so resolution is linear in the lakefile size.
#[derive(Default)]
pub(super) struct BindingCache {
    pub(super) done: BTreeMap<String, LeanOptionsMap>,
    pub(super) visiting: std::collections::BTreeSet<String>,
}

pub(super) fn resolve_lean_options_in(expr: &str, bindings: &LakefileBindings, line: usize, depth: usize, cache: &mut BindingCache) -> Result<LeanOptionsMap> {
    anyhow::ensure!(depth <= LEAN_OPTIONS_MAX_DEPTH, "`leanOptions` expression `{expr}` nests deeper than {LEAN_OPTIONS_MAX_DEPTH} in lakefile.lean");
    let (parts, _) = lean_scan(expr, "++")?;
    if parts.len() > 1 {
        let mut map = LeanOptionsMap::new();
        for part in &parts { map.extend(resolve_lean_options_in(part, bindings, line, depth, cache)?); }
        return Ok(map);
    }
    let (s, (pipes, _), (pushes, _)) = (expr.trim(), lean_scan(expr.trim(), "|>")?, lean_scan(expr.trim(), ".push")?);
    let push = if pipes.len() > 1 {
        pipes.last().and_then(|p| p.strip_prefix(".push")).map(|elem| (pipes[..pipes.len() - 1].join(" |> "), elem.to_string()))
    } else if let Some(rest) = s.strip_prefix("Array.push").filter(|r| r.starts_with(char::is_whitespace)).map(str::trim_start) {
        rest.char_indices().find_map(|(i, c)| (c.is_whitespace() && lean_scan(&rest[..i], "").is_ok_and(|(_, d)| d == 0)).then(|| (rest[..i].to_string(), rest[i..].to_string())))
    } else if pushes.len() > 1 {
        Some((pushes[..pushes.len() - 1].join(".push"), pushes.last().unwrap().clone()))
    } else { None };
    if let Some((base, elem)) = push {
        let (mut elem, mut nesting) = (elem.trim(), depth + 1);
        while let Some(inner) = elem.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
            if !lean_scan(inner, "").is_ok_and(|(_, d)| d == 0) { break; }
            nesting += 1; anyhow::ensure!(nesting <= LEAN_OPTIONS_MAX_DEPTH, "`leanOptions` push nests too deeply");
            elem = inner.trim();
        }
        anyhow::ensure!(!elem.is_empty() && lean_scan(elem, ",")?.0.len() == 1, "Expected one `leanOptions` push element");
        let mut map = resolve_lean_options_in(&base, bindings, line, depth + 1, cache)?;
        map.extend(parse_lean_options_expr(&format!("#[{elem}]"))?);
        return Ok(map);
    }
    if s.starts_with('[') || s.starts_with("#[") { return parse_lean_options_expr(s); }
    if let Some(inner) = s.strip_prefix('(').and_then(|r| r.strip_suffix(')')).filter(|i| lean_scan(i, "").is_ok_and(|(_, d)| d == 0)) {
        return resolve_lean_options_in(inner, bindings, line, depth + 1, cache);
    }
    if let Some((ident, weak)) = is_lake_ident(s).then(|| (s.to_string(), false)).or_else(|| parse_weak_prefix_map(s).map(|i| (i, true))) {
        anyhow::ensure!(!bindings.rejected.contains(&ident), "Unsupported `leanOptions` binding `{ident}` (scoped, duplicated, parameterised or in a non-plain lakefile) in lakefile.lean");
        if let Some((body, first, last)) = bindings.defs.get(&ident) {
            anyhow::ensure!(*last < line, "`leanOptions` binding `{ident}` is used before its declaration ends (line {last}) in lakefile.lean");
            let map = match cache.done.get(&ident) {
                Some(m) => m.clone(),
                None => {
                    anyhow::ensure!(cache.visiting.insert(ident.clone()), "Cyclic `leanOptions` binding `{ident}` in lakefile.lean");
                    let m = resolve_lean_options_in(body, bindings, *first, depth + 1, cache)?;
                    cache.visiting.remove(&ident); cache.done.insert(ident, m.clone()); m
                }
            };
            return Ok(if weak { map.into_iter().map(|(k, v)| (k.with_weak_prefix(), v)).collect() } else { map });
        }
    }
    parse_lean_options_expr(s)
}
/// `filter := .extension "<ext>"` or `.extension <| .mem #[...]` / `.extension (.mem #[...])`.
pub(super) fn lean_extension_filter(expr: &str) -> Option<(Option<String>, Option<Vec<String>>)> {
    let rest = expr.trim().strip_prefix(".extension")?.trim();
    if let Ok(single) = plain_string_literal(rest) { return Some((Some(single), None)); }
    let mem_arg = if let Some(after_pipe) = rest.strip_prefix("<|") { after_pipe.trim().strip_prefix(".mem")?.trim() } else {
        let inner = rest.strip_prefix('(').and_then(|s| s.strip_suffix(')')).filter(|i| lean_scan(i, "").is_ok_and(|(_, d)| d == 0))?;
        inner.trim().strip_prefix(".mem")?.trim()
    };
    let arr = mem_arg.strip_prefix("#[")?.strip_suffix(']').filter(|a| lean_scan(a, "").is_ok_and(|(_, d)| d == 0))?;
    let exts = split_top_level_comma(arr).ok()?.into_iter().map(|it| { let t = it.trim(); t.starts_with('"').then(|| plain_string_literal(t).ok()).flatten() }).collect::<Option<Vec<_>>>()?;
    Some((None, Some(exts)))
}

/// The resolved-and-joined raw path string a path-class Lean expression denotes — what Lake
/// itself would evaluate — BEFORE the [`lake_rel_path`] containment gate. The one producer
/// behind [`parse_lean_path_literal_with_bindings`] and the `srcDir` refusal arms that record
/// `refused_src_dir`, so the recorded raw can never drift from the bytes the gate refused.
/// The join is textual (`/` between resolved segments): an absolute right-hand segment stays
/// in the text instead of replacing the base the way `Path::join` would, which is one of the
/// reasons the recorded value is UNVALIDATED for consumers.
pub(super) fn lean_path_join_raw(expr: &str, bindings: Option<(&LakefileBindings, usize)>) -> Result<String> {
    let s = expr.trim();
    let parts = match lean_scan(s, "/") {
        Ok((parts, 0)) => parts,
        _ => Vec::new(),
    };
    // One bare string literal takes the direct road. A literal-LED join (`"src" / "cli"`)
    // must reach the segment loop below instead: `plain_string_literal` refuses the trailing
    // join, and returning its `?` here would fail the whole parse for a form Lake evaluates.
    if s.starts_with('"') && parts.len() <= 1 {
        return plain_string_literal(s);
    }
    if let Some((b, line)) = bindings {
        if !parts.is_empty() && (parts.len() > 1 || is_lake_ident(s)) {
            let mut rel = String::new();
            for (idx, p) in parts.iter().enumerate() {
                let seg_t = p.trim();
                let seg = if seg_t.starts_with('"') { plain_string_literal(seg_t)? }
                    else if let Some((body, _, _)) = (is_lake_ident(seg_t) && !b.rejected.contains(seg_t)).then(|| b.defs.get(seg_t)).flatten().filter(|(_, _, last)| *last < line) {
                        let bt = body.trim(); anyhow::ensure!(bt.starts_with('"'), "Unsupported non-literal path segment `{seg_t}` in `{expr}` in lakefile.lean"); plain_string_literal(bt)?
                    } else { anyhow::bail!("Unsupported non-literal path segment `{seg_t}` in `{expr}` in lakefile.lean") };
                if idx > 0 && !rel.ends_with('/') && !seg.is_empty() { rel.push('/'); }
                rel.push_str(&seg);
            }
            return Ok(rel);
        }
    }
    anyhow::bail!("Unsupported non-literal path expression `{expr}` in lakefile.lean")
}

pub(super) fn parse_lean_path_literal_with_bindings(field: &str, expr: &str, bindings: Option<(&LakefileBindings, usize)>) -> Result<PathBuf> {
    lake_rel_path(field, &lean_path_join_raw(expr, bindings)?)
}

pub(super) fn parse_lean_path_literal(field: &str, expr: &str) -> Result<PathBuf> { parse_lean_path_literal_with_bindings(field, expr, None) }
/// Parse a static declarative `lakefile.lean` into `PackageConfig`.
pub fn parse_lakefile_lean(pkg_root: &Path, lean_path: &Path, is_root_pkg: bool) -> Result<PackageConfig> {
    parse_lakefile_lean_inner(pkg_root, lean_path, LakefileRole::of(is_root_pkg), true)
}

pub(crate) fn parse_lakefile_lean_without_disk_inputs(pkg_root: &Path, lean_path: &Path, is_root_pkg: bool) -> Result<PackageConfig> {
    parse_lakefile_lean_inner(pkg_root, lean_path, LakefileRole::of(is_root_pkg), false)
}

/// Which package a lakefile is read for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum LakefileRole {
    /// The project root.
    Root,
    /// Any other package directory, read on its own (`is_root_pkg = false`). Callers also read
    /// *root* directories this way (pr-verify's working-tree resolve,
    /// `try_resolve_lean_args_for_path`) and see only the resolved config.
    Standalone,
    /// A dependency that the workspace reached through its manifest or packages directory, never
    /// the root. Only such a package may record a `needs` entry naming another package's target
    /// (`@pkg/target`) instead of failing closed: for a standalone read the named prerequisite
    /// would be one that nothing hashes.
    ///
    /// Only `lakefile.lean` reads this role. `lakefile.toml` is read by `is_root_pkg` alone, and
    /// a TOML `needs` that names a target fails closed for every package
    /// ([`toml_needs_names_a_target`]), so a TOML dependency with `needs = ["@helper/tool"]` still
    /// fails the whole workspace resolve where the same entry in `lakefile.lean` marks only the
    /// needing target unsupported.
    WorkspaceDependency,
}

impl LakefileRole {
    pub(super) fn of(is_root_pkg: bool) -> Self {
        if is_root_pkg {
            Self::Root
        } else {
            Self::Standalone
        }
    }
}
/// #810: blank (keeping line numbers) the root lakefile's commands that never shape what
/// `lake build` compiles: a `script` (Lake runs it only under `lake run` / `lint` / `test`), a
/// helper `def`/`abbrev` nothing outside such blocks names, and `meta if get_config? <k> = some
/// "<v>" then require ...`, which Lake takes only with `-K <k>=<v>` (turbo-lean passes none, and
/// reads packages from `lake-manifest.json` either way). A block is blanked only if it parses like
/// a dependency's hook (`CustomBody`) or `require` (`RequirePhase`), no line past its header
/// starts another command, and it holds no code Lake's elaboration of the lakefile could run
/// (`by`, `%` elaborators, `#` commands, attributes, `«»`, `FORBIDDEN_IDENTS`); otherwise the gate
/// refuses it as before. A `meta if` whose package a source of the package may import fails closed.
pub(super) fn blank_inert_root_commands(raw: &str, pkg_root: &Path, lean_path: &Path) -> Result<String> {
    // Raw strings, char literals holding a quote or `\`, and `«»` names the guard refuses are lexed
    // differently by the line scanners: leave such files to the guard.
    let odd_guil = raw.split('«').skip(1).any(|s| s.split_once('»').is_none_or(|(n, _)| n.contains("--") || !n.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '\'' | '!' | '?'))));
    let raw_str = raw.match_indices('r').any(|(i, _)| matches!(raw[i + 1..].chars().next(), Some('"' | '#')) && !raw[..i].chars().next_back().is_some_and(|c| is_lean_id_rest(c) || c == '.'));
    if odd_guil || raw_str || raw.contains("'\"") || raw.contains("'\\") { return Ok(raw.to_string()); }
    // `lines`: comments blanked; `code`: string bodies blanked too (interpolations stay).
    let (stripped, code_text) = (splitter::strip_lean_comments(raw), splitter::strip_string_literals(raw));
    let (lines, code): (Vec<&str>, Vec<&str>) = (stripped.split('\n').collect(), code_text.split('\n').collect());
    if lines.len() != code.len() || lines.len() != raw.split('\n').count() { return Ok(raw.to_string()); }
    let starts: Vec<usize> = (0..code.len()).filter(|&i| code[i].starts_with(|c: char| !c.is_whitespace() && !matches!(c, ')' | ']' | '}' | '⟩')) && !["++", "|>", "<|"].iter().any(|p| code[i].starts_with(p))).collect();
    let end_of = |k: usize| starts.get(k + 1).copied().unwrap_or(lines.len());
    let words = |i: usize| code[i].split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.' | '#' | '%'))).filter(|w| !w.is_empty()).map(str::to_string).collect::<Vec<_>>();
    // A dependency-hook parse of lines `hdr..e` whose header continues at byte `off` (`CustomBody`).
    let hook_ok = |hdr: usize, off: usize, e: usize, is_script: bool| {
        let Some(mut b) = CustomBody::from_sig_tail(&lines[hdr][off..], char_col(&lines[hdr][..off]), is_script, !is_script, true) else { return false };
        (hdr + 1..e).all(|i| { let t = lines[i].trim(); t.is_empty() || if lines[i].starts_with(char::is_whitespace) { b.advance_indented(t, lead_ws_cols(lines[i])) } else { b.advance_col0_continuation(t) } }) && b.is_complete()
    };
    // (first line, end, header line, name, allowed header commands, `meta if` packages)
    let mut cands: Vec<(usize, usize, usize, String, [&str; 2], Vec<String>)> = Vec::new();
    let (mut k, mut prev_attr) = (0, false);
    while k < starts.len() {
        let (s, h) = (starts[k], lines[starts[k]].trim_end());
        k += 1;
        let after_attr = std::mem::replace(&mut prev_attr, h.starts_with("@["));
        let name_at = |line: &str, off: usize| clean_lake_ident(take_lake_decl_name_token(&line[off..]).trim_end_matches('.'));
        if !after_attr && matches!(h, "@[lint_driver]" | "@[test_driver]") && k < starts.len() && lines[starts[k]].starts_with("script ") {
            let (hdr, e) = (starts[k], end_of(k));
            let off = 7 + scan_lake_hdr_name(&lines[hdr][7..], true).map_or(usize::MAX - 7, str::len);
            if off <= lines[hdr].len() && hook_ok(hdr, off, e, true) { cands.push((s, e, hdr, name_at(lines[hdr], 7), ["script", ""], Vec::new())); }
            (k, prev_attr) = (k + 1, false);
        } else if after_attr {
        } else if let Some(r) = h.strip_prefix("script ") {
            let off = 7 + scan_lake_hdr_name(r, true).map_or(usize::MAX - 7, str::len);
            if off <= h.len() && hook_ok(s, off, end_of(k - 1), true) { cands.push((s, end_of(k - 1), s, name_at(h, 7), ["script", ""], Vec::new())); }
        } else if let Some(t) = h.strip_prefix("meta if ") {
            let t: Vec<&str> = t.split_whitespace().collect();
            let rest = (t.len() >= 6 && t[0] == "get_config?" && is_lake_ident(t[1]) && t[2..4] == ["=", "some"] && t[4].len() > 1 && plain_string_literal(t[4]).is_ok() && t[5] == "then").then(|| &t[6..]);
            let (e, body) = match rest {
                Some([]) if (s + 1..end_of(k - 1)).all(|i| code[i].trim().is_empty()) && k < starts.len() => { k += 1; (end_of(k - 1), starts[k - 1]) }
                Some([r, ..]) if *r == "require" => (end_of(k - 1), s),
                _ => continue,
            };
            // Each `require` (on the header after `then`, or at a line start) parses like the parser's own.
            let (mut phase, mut pkgs, mut ok): (Option<RequirePhase>, Vec<String>, bool) = (None, Vec::new(), true);
            for i in body..e {
                let (t, ind) = (lines[i].trim(), lead_ws_cols(lines[i]));
                let req = if i == s { t.find("then require ").map(|p| p + 5) } else { t.starts_with("require ").then_some(0) };
                if let Some(p) = req {
                    let r = t[p + 8..].trim_start();
                    pkgs.push(clean_lake_ident(if r.starts_with('"') { r.split('"').nth(3).unwrap_or("") } else { take_lake_decl_name_token(r) }));
                    let mut ph = RequirePhase::State(0);
                    ok &= phase.as_ref().is_none_or(RequirePhase::is_complete) && ph.advance(r, ind + char_col(&t[..t.len() - r.len()]), 0);
                    phase = Some(ph);
                } else if !t.is_empty() {
                    ok &= ind > 0 && phase.as_mut().is_some_and(|ph| ph.advance(t, ind, ind));
                }
            }
            ok &= phase.is_some_and(|p| p.is_complete());
            if ok && pkgs.iter().all(|p| !p.is_empty()) { cands.push((s, e, s, String::new(), ["meta", "require"], pkgs)); }
        } else {
            let mut d = h;
            while let Some(r) = ["private ", "protected ", "partial ", "nonrec ", "noncomputable "].iter().find_map(|m| d.strip_prefix(m)) { d = r.trim_start(); }
            let kw = ["def ", "abbrev "].into_iter().find(|kw| d.starts_with(kw));
            if let Some(off) = kw.and_then(|kw| { let r = d[kw.len()..].trim_start(); scan_lean_ident_core(r).map(|n| h.len() - r.len() + n) }) {
                if hook_ok(s, off, end_of(k - 1), false) { cands.push((s, end_of(k - 1), s, name_at(h, h.len() - d.len() + kw.map_or(0, str::len)), ["def", "abbrev"], Vec::new())); }
            }
        }
    }
    let unsafe_word = |w: &str, ok: &[&str; 2]| (w.len() > 1 && w.starts_with('#')) || (w.len() > 1 && w.ends_with('%')) || matches!(w, "by" | "by_elab" | "decreasing_by") || (w == "else" && ok[0] == "meta")
        // The kernel's bridge to compiled code, native implementations and elaboration-time reads.
        || w.split('.').any(|p| matches!(p, "reduceBool" | "reduceNat" | "ofReduceBool" | "ofReduceNat" | "trustCompiler" | "implemented_by" | "extern" | "include_str" | "native_decide" | "evalExpr" | "evalConst"))
        || w.split('.').any(|p| FORBIDDEN_IDENTS.contains(&p)) || (is_lean_command_token(w) && !matches!(w, "module" | "prelude") && !ok.contains(&w));
    cands.retain(|(s, e, hdr, name, ok, pkgs)| (!name.is_empty() || !pkgs.is_empty()) && (*s..*e).all(|i| {
        let hdr_line = i == *hdr || (!pkgs.is_empty() && lines[i].trim_start().starts_with("require "));
        (!code[i].contains('«') || !pkgs.is_empty()) && (!code[i].contains("@[") || (i == *s && i != *hdr)) && words(i).iter().all(|w| !unsafe_word(w, if hdr_line { ok } else { &["", ""] }))
    }));
    // Drop blocks named outside the blanked ones until none is.
    loop {
        let blank = |i: usize| cands.iter().any(|c| (c.0..c.1).contains(&i));
        let refs: HashSet<String> = (0..lines.len()).filter(|&i| !blank(i)).flat_map(|i| words(i)).flat_map(|w| w.split('.').map(str::to_string).collect::<Vec<_>>()).collect();
        let n = cands.len();
        cands.retain(|c| c.3.is_empty() || !refs.contains(c.3.rsplit('.').next().unwrap_or(&c.3)));
        if cands.len() == n { break; }
    }
    let mut imports: Option<SourceImports> = None;
    for (s, _, _, _, _, pkgs) in cands.iter().filter(|c| !c.5.is_empty()) {
        let manifest = parse_lake_manifest(pkg_root, false).map(|m| m.1);
        META_IF_SOURCE_WALKS.with(|c| c.set(c.get() + 1));
        let imports = imports.get_or_insert_with(|| SourceImports::of_packages([pkg_root]));
        for p in pkgs {
            let dir = manifest.as_ref().ok().and_then(|m| m.iter().find(|m| clean_lake_ident(&m.name) == *p)).map_or_else(|| pkg_root.join(".lake/packages").join(p), |m| m.dir.clone());
            if manifest.is_err() || imports.may_import_package(&dir, manifest.as_ref().ok().and_then(|m| m.iter().find(|m| clean_lake_ident(&m.name) == *p)).and_then(|m| m.config_file.as_deref())) {
                let _ = c_abi::verify_static_lake_config(true, true, false, false);
                anyhow::bail!("Conditionally required package `{p}` (`meta if` in {} at line {}) may be imported by a source of the package: fail-closed static Lake config gate", lean_path.display(), s + 1);
            }
        }
    }
    let mut out: Vec<&str> = raw.split('\n').collect();
    for i in cands.iter().flat_map(|c| c.0..c.1) { out[i] = if out[i].ends_with('\r') { "\r" } else { "" }; }
    Ok(out.join("\n"))
}

/// Every lexical-guard error of `src` (at most 16), each with its 1-based line: the guard runs
/// again with each reported line blanked.
pub(super) fn lexical_guard_errors(src: &str, is_root_pkg: bool, first: String) -> String {
    let (mut lines, mut out, mut err) = (src.split('\n').collect::<Vec<_>>(), Vec::new(), first);
    for _ in 0..16 {
        let line = (1..=lines.len()).find(|&k| lakefile_lexical_guard(&lines[..k].join("\n"), is_root_pkg).err().as_ref() == Some(&err));
        out.push(line.map_or_else(|| err.clone(), |n| format!("{err} (line {n})")));
        let Some(n) = line else { break };
        lines[n - 1] = "";
        match lakefile_lexical_guard(&lines.join("\n"), is_root_pkg) { Err(e) => err = e, Ok(_) => break }
    }
    out.join("; ")
}

/// The dynamic Lake constructs (`meta if`, `run_cmd`, `script`, process spawns, ...) of a
/// comment-stripped lakefile, one message per hit; a dependency's hooks may hold some of them.
pub(super) fn dynamic_lake_constructs(clean: &str, is_root_pkg: bool, lean_path: &Path) -> Vec<String> {
    let (mut hits, mut in_hook_body) = (Vec::new(), false);
    for (idx, line) in clean.lines().enumerate() {
        let (ln, t) = (idx + 1, line.trim());
        if t.is_empty() { continue; }
        if !line.starts_with(char::is_whitespace) {
            in_hook_body = ["script ", "lean_script ", "post_update", "extern_lib ", "target ", "def ", "nonrec def "].iter().any(|h| t.starts_with(h));
        }
        for forbidden in ["meta if ", "meta if(", "run_cmd", "run_elab", "run_meta", "#eval", "elab ", "elab_rules", "macro ", "macro_rules", "script ", "lean_script ", "post_update", "IO.Process", "System.Process"] {
            if !is_root_pkg && (matches!(forbidden, "script " | "lean_script " | "post_update") || (in_hook_body && matches!(forbidden, "IO.Process" | "System.Process"))) { continue; }
            if t.starts_with(forbidden) || t.contains(&format!(" {forbidden}")) {
                hits.push(format!("Unsupported dynamic Lake construct `{}` in {} at line {ln}", forbidden.trim(), lean_path.display()));
            }
        }
    }
    hits
}

/// Lake 4.37+ `cache_service <name> := CacheService.downloadService "<url>" "<url>"` (upstream
/// Mathlib `b19a33db`), the `lakefile.lean` form of the passive `[[cache_service]]` the TOML reader
/// accepts: it only declares a remote artifact service, never what `lake build` compiles. Such a
/// block (with a `/-- -/` doc comment directly above it) is blanked, keeping line numbers, only in
/// exactly that shape: a column-0 header outside comments and strings, plain string literals
/// without escapes or braces, and no other line naming `CacheService` (so a lakefile cannot
/// redefine the constructor). Anything else is left to the lexical gate, which refuses it.
pub(super) fn blank_inert_cache_services(raw: &str) -> String {
    if !raw.contains("cache_service") { return raw.to_string(); }
    let (stripped, code_text) = (splitter::strip_lean_comments(raw), splitter::strip_string_literals(raw));
    let lines: Vec<&str> = raw.split('\n').collect();
    let (plain, code): (Vec<&str>, Vec<&str>) = (stripped.split('\n').collect(), code_text.split('\n').collect());
    if plain.len() != lines.len() || code.len() != lines.len() { return raw.to_string(); }
    let lit = |s: &str| s.len() >= 2 && s.starts_with('"') && s.ends_with('"') && !s[1..s.len() - 1].contains(['"', '\\', '{', '}']);
    let mut blank = vec![false; lines.len()];
    let mut i = 0;
    while i < lines.len() {
        let Some(rest) = code[i].strip_prefix("cache_service ") else { i += 1; continue };
        let Some((name, _)) = rest.split_once(":=") else { return raw.to_string() };
        let name = name.trim();
        let plain_name = name.strip_prefix('«').and_then(|n| n.strip_suffix('»')).unwrap_or(name);
        if plain_name.is_empty() || !plain_name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-')) { return raw.to_string(); }
        let mut end = i + 1;
        while end < lines.len() && lines[end].starts_with([' ', '\t']) && !lines[end].trim().is_empty() { end += 1; }
        // No comment on the block itself: its raw and comment-stripped lines agree.
        if (i..end).any(|j| plain[j] != lines[j]) { return raw.to_string(); }
        let rhs = (i..end).map(|j| if j == i { lines[j].split_once(":=").map_or("", |p| p.1) } else { lines[j] }).collect::<Vec<_>>().join(" ");
        let toks: Vec<&str> = rhs.split_whitespace().collect();
        if !(toks.len() == 3 && toks[0] == "CacheService.downloadService" && toks[1..].iter().all(|t| lit(t))) { return raw.to_string(); }
        let mut start = i;
        if i > 0 && lines[i - 1].trim_end().ends_with("-/") {
            let Some(k) = (0..i).rev().find(|&k| lines[k].starts_with("/--")) else { return raw.to_string() };
            let body = lines[k..i].join("\n");
            if body.matches("/-").count() != 1 || body.matches("-/").count() != 1 { return raw.to_string(); }
            start = k;
        }
        blank[start..end].iter_mut().for_each(|b| *b = true);
        i = end;
    }
    if (0..lines.len()).any(|j| !blank[j] && code[j].contains("CacheService")) { return raw.to_string(); }
    lines.iter().zip(&blank).map(|(l, &b)| if b { if l.ends_with('\r') { "\r" } else { "" } } else { l }).collect::<Vec<_>>().join("\n")
}

pub(super) fn parse_lakefile_lean_inner(pkg_root: &Path, lean_path: &Path, role: LakefileRole, hash_inputs_from_disk: bool) -> Result<PackageConfig> {
    let is_root_pkg = role == LakefileRole::Root;
    let raw = fs::read_to_string(lean_path).with_context(|| format!("Failed to read {}", lean_path.display()))?;
    let raw_hash = blake3::hash(raw.as_bytes()).to_hex().to_string();
    let raw = blank_inert_cache_services(&raw);
    let raw = if is_root_pkg { blank_inert_root_commands(&raw, pkg_root, lean_path)? } else { raw };
    let GuardedLakefile(guarded, flat, multiline_lines, reference_lines) = match lakefile_lexical_guard(&raw, is_root_pkg) {
        Ok(g) => g,
        Err(e) => {
            let more = dynamic_lake_constructs(&splitter::strip_string_literals(&raw), is_root_pkg, lean_path);
            anyhow::bail!("Unsupported Lean syntax in {}: {}{}: fail-closed static Lake config gate", lean_path.display(), lexical_guard_errors(&raw, is_root_pkg, e), more.iter().map(|m| format!(";\n  {m}")).collect::<String>());
        }
    };
    if guarded != splitter::strip_lean_comments(&raw) {
        anyhow::bail!("Unsupported Lean syntax in {}: comment/string scanners disagree: fail-closed static Lake config gate", lean_path.display());
    }
    let clean: String = raw.char_indices().map(|(b, c)| if flat.as_bytes()[b] == raw.as_bytes()[b] { c } else { ' ' }).collect();
    let lean_option_bindings = collect_lakefile_abbrevs_with_policy(&clean, is_root_pkg);
    let tokens_per_line = lean_tokens_by_line(&clean);
    // The root reports every dynamic construct at once; a dependency records the first.
    let hits = dynamic_lake_constructs(&clean, is_root_pkg, lean_path);
    if lean_option_bindings.scoped {
        let has_opt_tok = tokens_per_line.iter().any(|l| l.iter().any(|t| matches!(*t, "leanOptions" | "moreLeanArgs" | "weakLeanArgs")));
        if has_opt_tok || (tokens_per_line.iter().any(|l| l.contains(&"needs")) && (is_root_pkg || !lakefile_is_plain_with_policy(&clean, is_root_pkg))) {
            let at = match lakefile_first_non_plain_line(&clean, is_root_pkg) {
                Some(n) => format!(" at line {n} (`{}`)", raw.lines().nth(n - 1).unwrap_or_default().trim()),
                None => " (an `abbrev`/`def` with a dotted or reserved name)".to_string(),
            };
            let more: String = hits.iter().filter(|_| is_root_pkg).map(|m| format!(";\n  {m}")).collect();
            anyhow::bail!("Unsupported `leanOptions` / `needs` in {}: lakefile.lean is not plain{at}: scopes, where, open, `;`, notation or metaprogramming are not resolved statically{more}", lean_path.display());
        }
    }
    let mut pkg_unsupported = None;
    if let Some(first) = hits.first() {
        unsupported_lake_field(&mut pkg_unsupported, is_root_pkg, if is_root_pkg { hits.join(";\n  ") } else { first.clone() })?;
    }
    let default_pkg_name = pkg_root.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_else(|| "lean-pkg".to_string());
    let mut pkg = PackageConfig { recipes_deferred: None,
        base_name: default_pkg_name.clone(), name: default_pkg_name, pkg_root: pkg_root.to_path_buf(), config_file_kind: "lean".to_string(),
        src_dir: PathBuf::new(), build_dir: PathBuf::from(".lake/build"), bin_dir: PathBuf::from("bin"), lean_lib_dir: PathBuf::from("lib/lean"),
        native_lib_dir: PathBuf::from("lib"), ir_dir: PathBuf::from("ir"), packages_dir: PathBuf::from(".lake/packages"),
        more_lean_args: Vec::new(), weak_lean_args: Vec::new(), lean_options: BTreeMap::new(), precompile_modules: false, platform_independent: None,
        default_targets: Vec::new(), libs: Vec::new(), exes: Vec::new(), extern_libs: Vec::new(), custom_targets: Vec::new(), inputs: Vec::new(),
        config_digest: String::new(), pre_recipe_config_digest: String::new(),
        output_ownership_known: pkg_unsupported.is_none() && !tokens_per_line.iter().any(|l| l.contains(&";")),
        output_dirs_known: false,
        unsupported: pkg_unsupported, native_unsupported: None, link_unsupported: None,
    };
    let check_embedded_cmd = |raw_l: &str, l_idx: usize, dsl: bool, pkg: &mut PackageConfig| -> Result<()> {
        let Some(toks) = tokens_per_line.get(l_idx).map(Vec::as_slice) else { return Ok(()) };
        let hidden = if raw_l.starts_with(char::is_whitespace) { toks.iter().copied().find(|t| is_active_lean_cmd(t, dsl)) } else {
            let mut lead = raw_l.trim_start();
            while let Some((r, _, _)) = strip_lake_target_attr_block(lead) { lead = r.trim_start(); }
            let lw = lead.split_whitespace().find(|w| !matches!(*w, "private" | "protected" | "public" | "noncomputable" | "partial" | "unsafe" | "nonrec")).unwrap_or("");
            let mut cmds = toks.iter().copied().filter(|t| is_active_lean_cmd(t, dsl));
            let first = cmds.next(); cmds.next().or(first.filter(|c| *c != lw))
        };
        if let Some(cmd) = hidden { reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported embedded command `{cmd}` in {} at line {}", lean_path.display(), l_idx + 1))?; }
        Ok(())
    };
    let (mut package_count, mut named_package, mut block_col, mut in_attr_prefix) = (0usize, false, 0usize, false);
    let (mut scope, mut current_block, mut pending_default_target, mut empty_roots) = (ScopeTracker::new(), DeclBlock::None, false, BTreeSet::new());
    // Lake keeps only the last assignment of a repeated field; fail closed instead.
    let mut block_keys: BTreeSet<String> = BTreeSet::new();
    // 0-based lines of every library or executable `needs` value read below.
    let mut needs_lines: BTreeSet<usize> = BTreeSet::new();
    let lines: Vec<&str> = clean.lines().collect();
    let mut pending_hdr: Option<(u8, usize, String, bool)> = None;
    let apply_pending_hdr = |pkg: &mut PackageConfig, hdr: &mut Option<(u8, usize, String, bool)>| {
        if let Some((kind, idx, canon, was_def)) = hdr.take() {
            match kind {
                0 => if let Some(inp) = pkg.inputs.get_mut(idx).filter(|x| !x.name.is_empty()) {
                    inp.name = canon.clone();
                    if was_def && !pkg.default_targets.contains(&canon) { pkg.default_targets.push(canon); }
                },
                1 => {
                    let br = pkg.build_root();
                    if let Some(ext) = pkg.extern_libs.get_mut(idx).filter(|x| !x.name.is_empty()) {
                        (ext.static_artifact_path, ext.static_artifact_blake3) = check_extern_lib_artifact(&br, &canon);
                        ext.name = canon.clone();
                        if was_def && !pkg.default_targets.contains(&canon) { pkg.default_targets.push(canon); }
                    }
                }
                2 => if let Some(ct) = pkg.custom_targets.get_mut(idx).filter(|x| !x.is_empty()) {
                    *ct = canon.clone();
                    if was_def {
                        let n = pkg.default_targets.len();
                        if n > 0 && pkg.default_targets[..n - 1].contains(&canon) { pkg.default_targets.pop(); }
                        else if let Some(dt) = pkg.default_targets.last_mut() { *dt = canon; }
                    }
                },
                _ => if !pkg.base_name.is_empty() && pkg.base_name != "where" { pkg.base_name = pkg_base_from_canon(&canon); },
            }
        }
    };
    // Each line's clearing of `output_ownership_known` is observed on its own: inside the body of a
    // recipe command (which cannot set a package field) it keeps the output directories known.
    // A `;` anywhere clears ownership up front; for the directories it counts per line (below).
    let (mut ownership_known, mut dirs_known, mut recipe_ctx) = (pkg.output_ownership_known, pkg.unsupported.is_none(), false);
    pkg.output_ownership_known = true;
    let mut observe = |pkg: &mut PackageConfig, recipe: bool| {
        if !std::mem::replace(&mut pkg.output_ownership_known, true) { ownership_known = false; dirs_known &= recipe; }
    };
    let mut i = 0usize;
    while i < lines.len() {
        let line_no = i + 1;
        let raw_line = lines[i];
        let (mut trimmed, indent) = (raw_line.trim(), raw_line.len() - raw_line.trim_start().len());
        i += 1;
        observe(&mut pkg, recipe_ctx);
        if !trimmed.is_empty() && indent == 0 {
            let has_semi = tokens_per_line.get(line_no - 1).is_some_and(|l| l.contains(&";"));
            if !has_semi { if let DeclBlock::Custom(ref mut body) = current_block { if body.advance_col0_continuation(trimmed) { check_embedded_cmd(raw_line, line_no - 1, scope.dsl_open(), &mut pkg)?; continue; } } }
            if matches!(&current_block, DeclBlock::Require(r) if !r.is_complete()) || matches!(&current_block, DeclBlock::Custom(b) if !b.is_complete()) {
                reject_pkg_decl(&mut pkg, is_root_pkg, format!("Incomplete Lake declaration in {} before line {line_no}", lean_path.display()))?;
            }
            observe(&mut pkg, recipe_ctx && matches!(current_block, DeclBlock::Custom(_) | DeclBlock::Unknown));
            recipe_ctx = !has_semi && is_lake_recipe_header(trimmed);
            let is_braced = matches!(current_block, DeclBlock::Package { braced: true } | DeclBlock::LeanLib { braced: true, .. } | DeclBlock::LeanExe { braced: true, .. });
            if is_braced && trimmed == "}" { check_embedded_cmd(raw_line, line_no - 1, scope.dsl_open(), &mut pkg)?; current_block = DeclBlock::None; block_keys.clear(); continue; }
            anyhow::ensure!(!is_braced, "Unclosed braced Lake declaration before `{trimmed}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
            if matches!(current_block, DeclBlock::Package { .. } | DeclBlock::LeanLib { .. } | DeclBlock::LeanExe { .. } | DeclBlock::Input(_)) && (trimmed.starts_with("++") || trimmed.starts_with("|>") || trimmed.starts_with([']', ')', '}', '⟩'])) {
                anyhow::bail!("Unsupported column-0 continuation `{trimmed}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
            }
            let lead_in = trimmed == "in" || trimmed.starts_with("in ") || trimmed.starts_with("in\t");
            if !in_attr_prefix && !lead_in { scope.on_new_top_cmd(); }
            let prev_dsl = scope.dsl_open();
            if has_semi {
                check_embedded_cmd(raw_line, line_no - 1, prev_dsl, &mut pkg)?;
                (in_attr_prefix, pending_default_target) = (false, false); scope.on_semicolon_line(trimmed);
                reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported `;` in `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
                current_block = DeclBlock::Unknown; continue;
            }
            let mut peek = trimmed;
            if lead_in {
                if in_attr_prefix || !scope.on_leading_in() { pending_default_target = false; reject_pkg_decl(&mut pkg, is_root_pkg, format!("Invalid `in` `{trimmed}` in {} at line {line_no}", lean_path.display()))?; }
                in_attr_prefix = false;
                check_embedded_cmd(raw_line, line_no - 1, prev_dsl || scope.dsl_open(), &mut pkg)?;
                peek = peek[2..].trim_start(); if peek.is_empty() { current_block = DeclBlock::None; continue; }
            }
            while let Some((decl, rem)) = split_open_in(peek) {
                in_attr_prefix = false;
                if !scope.on_open_in(decl) { reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported lakefile open `{trimmed}` in {} at line {line_no}", lean_path.display()))?; }
                peek = rem;
            }
            if peek != trimmed && peek.is_empty() { check_embedded_cmd(raw_line, line_no - 1, prev_dsl || scope.dsl_open(), &mut pkg)?; current_block = DeclBlock::None; continue; }
            let mut after_attr = peek;
            while let Some((r, _, _)) = strip_lake_target_attr_block(after_attr) { after_attr = r.trim(); }
            if !scope.dsl_open() && ((after_attr != peek && after_attr.is_empty()) || is_lake_dsl_scoped_cmd(first_kw_token(after_attr))) {
                check_embedded_cmd(raw_line, line_no - 1, false, &mut pkg)?;
                reject_pkg_decl(&mut pkg, is_root_pkg, format!("Out-of-scope Lake DSL command `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
                (in_attr_prefix, pending_default_target, current_block) = (false, false, DeclBlock::Unknown); continue;
            }
            check_embedded_cmd(raw_line, line_no - 1, prev_dsl || scope.dsl_open(), &mut pkg)?;
            if peek != trimmed { trimmed = peek; }
        }
        if trimmed.is_empty() {
            continue;
        }
        apply_pending_hdr(&mut pkg, &mut pending_hdr);
        if indent == 0 {
            let (mut peek, mut is_def_peek) = (trimmed, pending_default_target);
            while let Some((rest, is_d, _)) = strip_lake_target_attr_block(peek) {
                is_def_peek |= is_d;
                peek = rest.trim();
            }
            for (kw, kind, idx) in [
                ("input_file ", 0u8, pkg.inputs.len()),
                ("input_dir ", 0, pkg.inputs.len()),
                ("extern_lib ", 1, pkg.extern_libs.len()),
                ("target ", 2, pkg.custom_targets.len()),
                ("package ", 3, 0),
            ] {
                if let Some(rest) = peek.strip_prefix(kw).filter(|r| r.split_whitespace().next() != Some("where")) {
                    let np = take_lake_decl_name_token(rest);
                    let canon = if kind == 2 { lake_module_name(np)? } else { lean_target_header(np)? };
                    pending_hdr = Some((kind, idx, canon, is_def_peek));
                }
            }
        }
        let braced = matches!(
            current_block,
            DeclBlock::Package { braced: true }
                | DeclBlock::LeanLib { braced: true, .. }
                | DeclBlock::LeanExe { braced: true, .. }
        );
        if braced && trimmed == "}" { check_embedded_cmd(raw_line, line_no - 1, scope.dsl_open(), &mut pkg)?; current_block = DeclBlock::None; block_keys.clear(); continue; }
        if indent > 0 { check_embedded_cmd(raw_line, line_no - 1, scope.dsl_open(), &mut pkg)?; }
        if indent > 0 && tokens_per_line.get(line_no - 1).and_then(|l| l.first().copied()).or_else(|| trimmed.split_whitespace().next()).is_some_and(|w| (scope.dsl_open() && is_lake_dsl_scoped_cmd(w) && !matches!(w, "post_update" | "module_facet" | "package_facet" | "library_facet" | "script" | "lean_script")) || matches!(w, "private" | "protected" | "public" | "noncomputable" | "partial" | "nonrec")) {
            anyhow::bail!("Unsupported indented declaration `{trimmed}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
        }
        if indent == 0 {
            block_keys.clear();
            let mut after = trimmed;
            while let Some((rest, is_default, _)) = strip_lake_target_attr_block(after) { pending_default_target |= is_default; after = rest.trim(); }
            if after.is_empty() { in_attr_prefix = true; current_block = DeclBlock::None; continue; }
            in_attr_prefix = false; scope.begin_cmd(after); let dsl = scope.dsl_open();
            process_top_level_lake_decl(after, char_col(raw_line.trim_end()) - char_col(after), line_no, lean_path, is_root_pkg, dsl, &mut scope, &mut pkg, &mut current_block, &mut pending_default_target, &mut package_count, &mut named_package)?;
            continue;
        }
        let indent = lead_ws_cols(raw_line);
        match current_block {
            DeclBlock::Unknown => { pkg.output_ownership_known = false; let _ = scope.on_scope_cmd(trimmed); continue; }
            DeclBlock::None => {
                if trimmed == "in" || trimmed.starts_with("in ") || trimmed.starts_with("in\t") { let _ = scope.on_leading_in(); } else { scope.on_new_top_cmd(); let _ = scope.on_scope_cmd(trimmed); }
                reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported indented declaration `{trimmed}` in {} at line {line_no}", lean_path.display()))?; continue;
            }
            DeclBlock::Require(ref mut phase) => {
                if tokens_per_line.get(line_no - 1).is_some_and(|l| l.contains(&";")) || !phase.advance(trimmed, indent, indent) {
                    let _ = scope.on_scope_cmd(trimmed);
                    reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported indented statement `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
                    current_block = DeclBlock::Unknown;
                }
                continue;
            }
            DeclBlock::Custom(ref mut body) => {
                if tokens_per_line.get(line_no - 1).is_some_and(|l| l.contains(&";")) || !body.advance_indented(trimmed, indent) {
                    let _ = scope.on_scope_cmd(trimmed);
                    reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported indented declaration `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
                    current_block = DeclBlock::Unknown;
                }
                continue;
            }
            DeclBlock::Package { .. } | DeclBlock::LeanLib { .. } | DeclBlock::LeanExe { .. } | DeclBlock::Input(_) => {
                let dsl = scope.dsl_open();
                if block_keys.is_empty() { block_col = indent; } else if indent != block_col {
                    let _ = scope.on_scope_cmd(trimmed);
                    reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported statement `{trimmed}` inside declaration block in {} at line {line_no}", lean_path.display()))?;
                    current_block = DeclBlock::Unknown; continue;
                }
                anyhow::ensure!(!tokens_per_line.get(line_no - 1).is_some_and(|l| l.contains(&";")), "Unsupported Lean syntax in {}: `;` inside declaration block at line {line_no}: fail-closed static Lake config gate", lean_path.display());
                let Some((k_raw, v_start)) = trimmed.split_once(":=") else {
                    let _ = scope.on_scope_cmd(trimmed);
                    pkg.output_ownership_known = false;
                    let mut why = None;
                    unsupported_lake_field(&mut why, is_root_pkg, format!("Unsupported statement `{trimmed}` inside declaration block in {} at line {line_no}", lean_path.display()))?;
                    // A statement read after `needs` still marks the target: its `needs` mark
                    // never hides an unread field.
                    match &current_block {
                        &DeclBlock::LeanLib { idx, .. } => { let lib = &mut pkg.libs[idx]; record_unread_field(&mut lib.unsupported, &mut lib.unread_field, why); }
                        &DeclBlock::LeanExe { idx, .. } => { let exe = &mut pkg.exes[idx]; record_unread_field(&mut exe.unsupported, &mut exe.unread_field, why); }
                        _ => mark_unread_field(&mut pkg.unsupported, why),
                    }
                    continue;
                };
                let key = k_raw.trim();
                anyhow::ensure!(!((key.starts_with("to") && key[2..].starts_with(|c: char| c.is_ascii_uppercase())) || key.contains('.')), "Unsupported field `{key}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
                anyhow::ensure!(block_keys.insert(key.to_string()), "Duplicate field `{key}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
                let mut val_accum = v_start.trim().to_string();
                let Some(mut field_es) = ExprState::from_rhs(v_start, indent + char_col(k_raw) + 2, indent, indent, false, dsl) else {
                    reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported field value `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
                    continue;
                };
                loop {
                    let complete = field_es.as_ref().is_some_and(|e| e.is_complete());
                    let open_delim = field_es.as_ref().is_some_and(|e| expr_state(&e.acc).is_none_or(|(d, s)| d > 0 || s));
                    let Some(off) = lines[i..].iter().position(|l| !l.trim().is_empty()) else {
                        anyhow::ensure!(complete, "Unclosed array expression for `{}` in {} starting at line {}", key, lean_path.display(), line_no);
                        break;
                    };
                    let (next_indent, next_t) = (lead_ws_cols(lines[i + off]), lines[i + off].trim());
                    if (braced && next_t == "}" && complete) || next_indent == 0 || (next_indent < indent && complete) || (next_indent == indent && complete && !starts_with_cont_op(next_t)) { break; }
                    check_embedded_cmd(lines[i + off], i + off, dsl, &mut pkg)?;
                    anyhow::ensure!(!tokens_per_line.get(i + off).is_some_and(|l| l.contains(&";")), "Unsupported Lean syntax in {}: `;` inside declaration block at line {}: fail-closed static Lake config gate", lean_path.display(), i + off + 1);
                    let ok = match field_es {
                        None => next_indent > indent && ExprState::from_rhs(next_t, next_indent, indent, indent, false, dsl).flatten().map(|es| field_es = Some(es)).is_some(),
                        Some(ref mut es) => (if open_delim || starts_with_cont_op(next_t) { next_indent >= indent } else { next_indent > indent }) && es.advance_indented(next_t, next_indent),
                    };
                    if !ok { reject_pkg_decl(&mut pkg, is_root_pkg, format!("Unsupported indented statement `{next_t}` in {} at line {}", lean_path.display(), i + off + 1))?; i += off + 1; break; }
                    if !val_accum.is_empty() { val_accum.push(' '); }
                    val_accum.push_str(next_t); i += off + 1;
                }
                if !field_es.as_ref().is_some_and(|e| e.is_complete()) && !lines[i..].iter().find(|l| !l.trim().is_empty()).is_some_and(|l| lead_ws_cols(l) == 0 && (starts_with_cont_op(l.trim()) || l.trim().starts_with([']', ')', '}', '⟩']))) {
                    anyhow::bail!("Unclosed array expression for `{}` in {} starting at line {}", key, lean_path.display(), line_no);
                }
                if (line_no - 1..i).any(|l| multiline_lines.contains(&l)) {
                    anyhow::bail!("Unsupported multi-line string in field `{}` in {} at line {}: fail-closed static Lake config gate", key, lean_path.display(), line_no);
                }
                if key == "needs"
                    && matches!(
                        current_block,
                        DeclBlock::LeanLib { .. } | DeclBlock::LeanExe { .. }
                    )
                {
                    needs_lines.extend(line_no - 1..i);
                }
                let location = || format!("{} at line {}", lean_path.display(), line_no);
                let check_other = |own: &mut bool, u: &mut Option<String>, uf: Option<&mut Option<String>>, nu: &mut Option<String>, lu: &mut Option<String>, sc: LakeScope, k: &str, v: &str| -> Result<()> {
                    let (cw, lw) = classify_native_unsupported_field(sc, k, v, &location);
                    if let Some(w) = cw { nu.get_or_insert(w); }
                    if let Some(w) = lw { lu.get_or_insert(w); }
                    let mut why = None;
                    check_lake_field(own, &mut why, is_root_pkg, sc, k, v, &location)?;
                    match uf {
                        Some(uf) => record_unread_field(u, uf, why),
                        None => mark_unread_field(u, why),
                    }
                    Ok(())
                };
                match &current_block {
                    DeclBlock::Package { .. } => match key {
                        "binDir" => pkg.bin_dir = parse_lean_path_literal(key, &val_accum)?,
                        "nativeLibDir" => pkg.native_lib_dir = parse_lean_path_literal(key, &val_accum)?,
                        "srcDir" => pkg.src_dir = parse_lean_path_literal(key, &val_accum)?,
                        "buildDir" => pkg.build_dir = parse_lean_path_literal(key, &val_accum)?,
                        "leanLibDir" => pkg.lean_lib_dir = parse_lean_path_literal(key, &val_accum)?,
                        "irDir" => pkg.ir_dir = parse_lean_path_literal(key, &val_accum)?,
                        "packagesDir" => pkg.packages_dir = parse_lean_path_literal(key, &val_accum)?,
                        "defaultTargets" => pkg.default_targets = parse_lean_ident_array_expr(&val_accum)?,
                        "moreLeanArgs" => pkg.more_lean_args = parse_lean_string_array_expr(&val_accum)?,
                        "weakLeanArgs" => pkg.weak_lean_args = parse_lean_string_array_expr(&val_accum)?,
                        "precompileModules" => pkg.precompile_modules = lake_precompile(key, &val_accum, &location)?,
                        "platformIndependent" => pkg.platform_independent = parse_lean_option_bool(&val_accum, &location)?,
                        "leanOptions" => pkg.lean_options.extend(resolve_lean_options_expr(&val_accum, &lean_option_bindings, line_no)?),
                        other => check_other(&mut pkg.output_ownership_known, &mut pkg.unsupported, None, &mut pkg.native_unsupported, &mut pkg.link_unsupported, LakeScope::Package, other, &val_accum)?,
                    },
                    &DeclBlock::LeanLib { idx: lib_idx, .. } => {
                        let declared_targets = if !is_root_pkg && key == "needs" { dep_declared_target_names(&pkg) } else { Vec::new() };
                        let lib = &mut pkg.libs[lib_idx];
                        match key {
                            // A plain lakefile's own `def`/`abbrev` bindings resolve a
                            // `srcDir := name` the way Lake evaluates it; a non-plain one
                            // resolves nothing (the `leanOptions` policy).
                            "srcDir" => {
                                let b = (!lean_option_bindings.scoped).then_some((&lean_option_bindings, line_no));
                                // One join feeds both the gate and the refusal record, so a
                                // refused bound-name or `/`-join form records what Lake would
                                // see, not only a plain literal.
                                let (gated, raw) = match lean_path_join_raw(&val_accum, b) {
                                    Ok(raw) => (lake_rel_path(key, &raw), Some(raw)),
                                    Err(e) => (Err(e), None),
                                };
                                lib.src_dir = target_src_dir(gated, &mut lib.unsupported, is_root_pkg, &location)?;
                                lib.src_dir_refused = lib.src_dir.is_none();
                                lib.refused_src_dir = lib.src_dir_refused.then(|| raw.map(PathBuf::from)).flatten();
                            }
                            "roots" => {
                                lib.roots = parse_lean_ident_array_expr(&val_accum)?;
                                if lib.roots.is_empty() { empty_roots.insert(lib_idx); }
                            }
                            "globs" => lib.globs = nonempty(parse_lean_globs_expr(&val_accum)?, "globs")?,
                            "moreLeanArgs" => lib.more_lean_args = parse_lean_string_array_expr(&val_accum)?,
                            "weakLeanArgs" => lib.weak_lean_args = parse_lean_string_array_expr(&val_accum)?,
                            "precompileModules" => lib.precompile_modules = Some(lake_precompile(key, &val_accum, &location)?),
                            "platformIndependent" => lib.platform_independent = parse_lean_option_bool(&val_accum, &location)?,
                            "precompileLibrary" => { lake_precompile(key, &val_accum, &location)?; }
                            "libName" => match plain_string_literal(val_accum.trim()) {
                                Ok(raw) => set_checked_lib_name(lib, &raw, val_accum.trim(), is_root_pkg, &location)?,
                                // A non-literal expression was Passive + `link_unsupported`
                                // before the setter existed; record it the same way.
                                Err(_) => {
                                    lib.link_unsupported.get_or_insert_with(|| format!("Custom `libName` (`{}`) for native precompilation in {}", val_accum.trim(), location()));
                                    lib.lib_name = None;
                                }
                            },
                            "leanOptions" => lib.lean_options.extend(resolve_lean_options_expr(&val_accum, &lean_option_bindings, line_no)?),
                            "needs" => (lib.needs, lib.target_needs) = split_target_needs(parse_lean_needs_array_expr(&val_accum, key)?, &pkg.inputs, &pkg.custom_targets, &pkg.extern_libs, &declared_targets, role, &mut lib.unsupported, ("library", &lib.name), &location)?,
                            "defaultFacets" => {
                                let facets = parse_lean_bare_name_array_expr(&val_accum, key)?;
                                for f in &facets {
                                    if !matches!(f.as_str(), "leanArts" | "LeanLib.leanArtsFacet" | "olean" | "ilean" | "c" | "static" | "LeanLib.staticFacet" | "shared" | "LeanLib.sharedFacet" | "default" | "modules") {
                                        let _ = c_abi::verify_static_lake_config(true, false, false, true);
                                        pkg.output_ownership_known = false;
                                        let mut why = None;
                                        unsupported_lake_field(&mut why, is_root_pkg, format!("Unsupported defaultFacet `{f}` on library `{}` in {}", lib.name, lean_path.display()))?;
                                        record_unread_field(&mut lib.unsupported, &mut lib.unread_field, why);
                                    }
                                }
                                lib.default_facets = facets;
                            }
                            other => check_other(&mut pkg.output_ownership_known, &mut lib.unsupported, Some(&mut lib.unread_field), &mut lib.native_unsupported, &mut lib.link_unsupported, LakeScope::Lib, other, &val_accum)?,
                        }
                    }
                    &DeclBlock::LeanExe { idx: exe_idx, .. } => {
                        let declared_targets = if !is_root_pkg && key == "needs" { dep_declared_target_names(&pkg) } else { Vec::new() };
                        let exe = &mut pkg.exes[exe_idx];
                        match key {
                            "exeName" => exe.exe_name = Some(parse_lean_path_literal(key, &val_accum)?.to_string_lossy().replace('\\', "/")),
                            // Bindings as on the library arm: a bound `srcDir := name`
                            // resolves like Lake; a non-plain lakefile resolves nothing.
                            "srcDir" => {
                                let b = (!lean_option_bindings.scoped).then_some((&lean_option_bindings, line_no));
                                let (gated, raw) = match lean_path_join_raw(&val_accum, b) {
                                    Ok(raw) => (lake_rel_path(key, &raw), Some(raw)),
                                    Err(e) => (Err(e), None),
                                };
                                exe.src_dir = target_src_dir(gated, &mut exe.unsupported, is_root_pkg, &location)?;
                                exe.src_dir_refused = exe.src_dir.is_none();
                                exe.refused_src_dir = exe.src_dir_refused.then(|| raw.map(PathBuf::from)).flatten();
                            }
                            "root" => exe.root = lake_name_literal(&val_accum, "root")?,
                            "supportInterpreter" => exe.support_interpreter = parse_toml_bool(&val_accum)?,
                            "platformIndependent" => exe.platform_independent = parse_lean_option_bool(&val_accum, &location)?,
                            "moreLeanArgs" => exe.more_lean_args = parse_lean_string_array_expr(&val_accum)?,
                            "weakLeanArgs" => exe.weak_lean_args = parse_lean_string_array_expr(&val_accum)?,
                            "leanOptions" => exe.lean_options.extend(resolve_lean_options_expr(&val_accum, &lean_option_bindings, line_no)?),
                            "needs" => (exe.needs, exe.target_needs) = split_target_needs(parse_lean_needs_array_expr(&val_accum, key)?, &pkg.inputs, &pkg.custom_targets, &pkg.extern_libs, &declared_targets, role, &mut exe.unsupported, ("executable", &exe.name), &location)?,
                            other => check_other(&mut pkg.output_ownership_known, &mut exe.unsupported, Some(&mut exe.unread_field), &mut exe.native_unsupported, &mut exe.link_unsupported, LakeScope::Exe, other, &val_accum)?,
                        }
                    }
                    &DeclBlock::Input(input_idx) => {
                        let input = &mut pkg.inputs[input_idx];
                        let ext = (key == "filter" && input.is_dir).then(|| lean_extension_filter(&val_accum)).flatten();
                        match key {
                            "path" => {
                                let b_opt = (!is_root_pkg && !lean_option_bindings.scoped && lakefile_is_plain_with_policy(&clean, false)).then_some((&lean_option_bindings, line_no));
                                input.path = checked_input_path(&parse_lean_path_literal_with_bindings(key, &val_accum, b_opt)?)?;
                            }
                            "text" => input.text = parse_toml_bool(&val_accum)?,
                            "filter" if ext.is_some() => (input.extension, input.extensions) = ext.unwrap(),
                            other => {
                                pkg.output_ownership_known = false;
                                unsupported_lake_field(&mut input.unsupported, is_root_pkg, format!("Unsupported `{}` field `{} := {}` in {} at line {} (only `path`, `text` and `filter := .extension \"<ext>\"`)", if input.is_dir { "input_dir" } else { "input_file" }, other, val_accum, lean_path.display(), line_no))?;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    apply_pending_hdr(&mut pkg, &mut pending_hdr);
    if matches!(
        current_block,
        DeclBlock::Package { braced: true }
            | DeclBlock::LeanLib { braced: true, .. }
            | DeclBlock::LeanExe { braced: true, .. }
    ) {
        anyhow::bail!("Unclosed braced Lake declaration in {}: fail-closed static Lake config gate", lean_path.display());
    }
    // The lexical guard admits a `«»` after the `@`, `/`, `+` or `.` of a `` `@pkg/target ``
    // reference only for the `needs` parser, which validates the whole reference; nothing reads
    // one anywhere else (a helper's value, another field), so it fails closed there. The match is
    // by line. It is sound because a `needs` line holds that value and nothing else: the reader
    // parses every byte after `:=` on each line it adds as one array of names and keys, failing
    // closed on anything else, and a non-plain lakefile with a `needs` token (a `;` outside a
    // dependency's recipe body makes it non-plain) has already failed closed above, in every role.
    if let Some(line) = reference_lines.iter().find(|l| !needs_lines.contains(l)) {
        anyhow::bail!(
            "Unsupported `«»` in a package-qualified target reference outside a `needs` array \
             in {} at line {}: fail-closed static Lake config gate",
            lean_path.display(),
            line + 1
        );
    }
    if in_attr_prefix || scope.in_pending || pending_default_target || matches!(&current_block, DeclBlock::Require(r) if !r.is_complete()) || matches!(&current_block, DeclBlock::Custom(b) if !b.is_complete()) {
        reject_pkg_decl(&mut pkg, is_root_pkg, format!("Incomplete Lake declaration in {}", lean_path.display()))?;
    }
    observe(&mut pkg, recipe_ctx);
    let valid_id = |s: &str| !s.is_empty() && s != "where";
    let all_targets_named = pkg.libs.iter().all(|l| valid_id(&l.name)) && pkg.exes.iter().all(|e| valid_id(&e.name))
        && pkg.inputs.iter().all(|i| valid_id(&i.name)) && pkg.extern_libs.iter().all(|x| valid_id(&x.name)) && pkg.custom_targets.iter().all(|t| valid_id(t));
    let config_complete = package_count == 1 && named_package && all_targets_named && hash_inputs_from_disk;
    (pkg.output_ownership_known, pkg.output_dirs_known) = (ownership_known && config_complete, dirs_known && config_complete);
    check_empty_roots(&pkg, &empty_roots)?;
    if let Some(inp) = pkg.inputs.iter().find(|i| lean_option_bindings.value_decls.contains(&i.name)) {
        if is_root_pkg { let _ = c_abi::verify_static_lake_config(true, true, false, false); }
        anyhow::bail!("Conflicting `abbrev`/`def` and Lake input target `{}` in {}: fail-closed static Lake config gate", inp.name, lean_path.display());
    }
    finalize_package_config(&mut pkg, is_root_pkg, lean_path, &raw_hash, &empty_roots, hash_inputs_from_disk)?;
    Ok(pkg)
}
#[derive(Clone, PartialEq, Eq)]
pub(super) enum DeclBlock {
    None, Package { braced: bool }, Require(RequirePhase), LeanLib { idx: usize, braced: bool },
    LeanExe { idx: usize, braced: bool }, Input(usize), Custom(CustomBody), Unknown,
}
#[allow(clippy::too_many_arguments)]
pub(super) fn process_top_level_lake_decl(
    trimmed: &str, hdr_col: usize, line_no: usize, lean_path: &Path, is_root_pkg: bool, lake_dsl_open: bool, scope: &mut ScopeTracker,
    pkg: &mut PackageConfig, current_block: &mut DeclBlock, pending_default_target: &mut bool, package_count: &mut usize, named_package: &mut bool,
) -> Result<()> {
    let (is_def, has_block) = (*pending_default_target, |s: &str| s.ends_with('{') || s.split_whitespace().last() == Some("where"));
    *pending_default_target = false;
    if let Some(mods) = trimmed.strip_prefix("import ") {
        if mods.trim().is_empty() || mods.split_whitespace().any(|m| m != "Lake") { reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported lakefile import `{trimmed}` in {} at line {line_no}", lean_path.display()))?; }
        *current_block = DeclBlock::None; return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("open ") {
        if !scope.apply_open_cmd(rest) { reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported lakefile open `{trimmed}` in {} at line {line_no}", lean_path.display()))?; }
        *current_block = DeclBlock::None; return Ok(());
    }
    if scope.on_scope_cmd(trimmed).is_some() {
        reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported top-level declaration `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
        *current_block = DeclBlock::None; return Ok(());
    }
    if !lake_dsl_open && is_lake_dsl_scoped_cmd(first_kw_token(trimmed)) {
        reject_pkg_decl(pkg, is_root_pkg, format!("Out-of-scope Lake DSL command `{trimmed}` in {} at line {line_no}", lean_path.display()))?;
        *current_block = DeclBlock::Unknown; return Ok(());
    }
    for kw in ["package", "lean_lib", "lean_exe", "input_file", "input_dir"] {
        let Some(rest) = trimmed.strip_prefix(kw) else { continue };
        if rest.starts_with(|c: char| is_lean_id_rest(c) || c == '.') { continue; }
        if rest.starts_with(char::is_whitespace) && rest.split_whitespace().eq(["where"]) { break; }
        {
            let mut words = rest.split_whitespace();
            let name_ok = rest.starts_with(char::is_whitespace)
                && words.next().is_some_and(|n| {
                    if n == "where" { return false; }
                    // `«name»` or Lake's `"name"` (`lake init` emits `package "demo" where`).
                    let n = n
                        .strip_prefix('"')
                        .and_then(|n| n.strip_suffix('"'))
                        .unwrap_or(n);
                    n.chars().all(|c| {
                        c.is_ascii_alphanumeric()
                            || matches!(c, '_' | '-' | '\'' | '!' | '?' | '.' | '«' | '»')
                    }) && lake_module_ident(n).is_ok()
                });
            let tail = (words.next(), words.next());
            let tail_ok = matches!(tail, (None | Some("where"), None))
                || (!is_root_pkg
                    && matches!(kw, "package" | "lean_lib" | "lean_exe")
                    && tail == (Some("{"), None));
            anyhow::ensure!(name_ok && tail_ok, "Unsupported `{}` header `{}` in {} at line {}: fail-closed static Lake config gate", kw.trim(), trimmed, lean_path.display(), line_no);
        }
    }
    if let Some(rest) = trimmed.strip_prefix("package ") {
        *package_count += 1;
        if rest.split_whitespace().eq(["where"]) { pkg.output_ownership_known = false; } else {
            let n = clean_lake_ident(rest.split_whitespace().next().unwrap_or(""));
            *named_package = !n.is_empty() && n != "where"; pkg.base_name = n.clone(); pkg.name = n;
        }
        *current_block = if has_block(trimmed) { DeclBlock::Package { braced: trimmed.ends_with('{') } } else { DeclBlock::None };
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("require ") {
        let mut phase = RequirePhase::State(0);
        if !phase.advance(rest, hdr_col + 8, 0) { reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported `require` `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; }
        else { *current_block = DeclBlock::Require(phase); }
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("lean_lib ") {
        let name_part = rest.split_whitespace().next().unwrap_or("");
        let lib_name = lean_target_header(name_part)?;
        let idx = pkg.libs.len();
        pkg.libs.push(LeanLibConfig { src_dir_refused: false,
            name: lib_name,
            src_dir: None, roots: Vec::new(), globs: Vec::new(), more_lean_args: Vec::new(), weak_lean_args: Vec::new(),
            lean_options: BTreeMap::new(), precompile_modules: None, platform_independent: None, default_facets: Vec::new(),
            is_default_target: is_def, needs: Vec::new(), target_needs: Vec::new(), unsupported: None, unread_field: None, native_unsupported: None, lib_name: None, link_unsupported: None,
            refused_src_dir: None,
        });
        if trimmed.split_whitespace().eq(["lean_lib", "where"]) { pkg.libs[idx].name.clear(); }
        *current_block = if has_block(trimmed) { DeclBlock::LeanLib { idx, braced: trimmed.ends_with('{') } } else { DeclBlock::None };
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("lean_exe ") {
        let name_part = rest.split_whitespace().next().unwrap_or("");
        let exe_name = lean_target_header(name_part)?;
        let idx = pkg.exes.len();
        pkg.exes.push(LeanExeConfig { src_dir_refused: false,
            name: exe_name.clone(),
            exe_name: None, src_dir: None, root: exe_name, support_interpreter: false, more_lean_args: Vec::new(), weak_lean_args: Vec::new(),
            lean_options: BTreeMap::new(), platform_independent: None, is_default_target: is_def, needs: Vec::new(), target_needs: Vec::new(), unsupported: None, unread_field: None, native_unsupported: None, link_unsupported: None,
            refused_src_dir: None,
        });
        if trimmed.split_whitespace().eq(["lean_exe", "where"]) { pkg.exes[idx].name.clear(); pkg.exes[idx].root.clear(); }
        *current_block = if has_block(trimmed) { DeclBlock::LeanExe { idx, braced: trimmed.ends_with('{') } } else { DeclBlock::None };
        return Ok(());
    }
    for (kw, is_dir) in [("input_file ", false), ("input_dir ", true)] {
        if let Some(rest) = trimmed.strip_prefix(kw) {
            let (name, path) = if rest.split_whitespace().eq(["where"]) { (String::new(), PathBuf::from("[anonymous]")) } else { let n = clean_lake_ident(rest.split_whitespace().next().unwrap_or("")); (n.clone(), PathBuf::from(&n)) };
            pkg.inputs.push(InputTargetConfig { materialized_output: false, path, name, is_dir, extension: None, extensions: None, text: false, blake3: String::new(), lake_hash: String::new(), unsupported: None });
            *current_block = if has_block(trimmed) { DeclBlock::Input(pkg.inputs.len() - 1) } else { DeclBlock::None };
            return Ok(());
        }
    }
    let set_custom_block = |sig_tail: &str, tail_col: usize, hook: bool, allow_ty: bool, root: bool, pkg: &mut PackageConfig, blk: &mut DeclBlock| -> Result<()> {
        if let Some(body) = CustomBody::from_sig_tail(sig_tail, tail_col, hook, allow_ty, lake_dsl_open) { *blk = DeclBlock::Custom(body); }
        else { reject_pkg_decl(pkg, root, format!("Unsupported signature `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *blk = DeclBlock::Unknown; }
        Ok(())
    };
    let valid_hdr_sig = |s: &str| find_depth0(s.split_once(":=").map_or(s, |(h, _)| h), &["=>", "↦"]).is_none();
    if let Some(rest) = trimmed.strip_prefix("extern_lib ") {
        let Some(name_part) = scan_lake_hdr_name(rest, true).filter(|_| valid_hdr_sig(trimmed)) else {
            reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported `extern_lib` `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; return Ok(());
        };
        let ext_name = clean_lake_ident(name_part);
        let (art_path, art_hash) = check_extern_lib_artifact(&pkg.build_root(), &ext_name);
        pkg.extern_libs.push(ExternLibConfig { name: ext_name, is_dynamic_recipe: trimmed.contains(":="), static_artifact_path: art_path, static_artifact_blake3: art_hash });
        let off = 11 + (rest.len() - rest.trim_start().len()) + name_part.len();
        return set_custom_block(&trimmed[off..], hdr_col + char_col(&trimmed[..off]), false, false, is_root_pkg, pkg, current_block);
    }
    if let Some(rest) = trimmed.strip_prefix("target ") {
        let Some(name_part) = scan_lake_hdr_name(rest, false).filter(|_| valid_hdr_sig(trimmed)) else {
            reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported `target` `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; return Ok(());
        };
        let tgt_name = clean_lake_ident(name_part);
        pkg.custom_targets.push(tgt_name.clone()); if is_def { pkg.default_targets.push(tgt_name); }
        let off = 7 + (rest.len() - rest.trim_start().len()) + name_part.len();
        return set_custom_block(&trimmed[off..], hdr_col + char_col(&trimmed[..off]), false, true, is_root_pkg, pkg, current_block);
    }
    let is_post = trimmed == "post_update do" || trimmed.starts_with("post_update\t") || trimmed.starts_with("post_update ");
    let (is_script, def_kw) = (trimmed.starts_with("script "), ["abbrev ", "def ", "nonrec def "].into_iter().find(|kw| trimmed.starts_with(kw)));
    if !(is_post || is_script || def_kw.is_some()) {
        reject_pkg_decl(pkg, is_root_pkg, format!("Unsupported top-level declaration `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; return Ok(());
    } else if is_root_pkg {
        let _ = c_abi::verify_static_lake_config(true, true, false, false);
        anyhow::bail!("Unsupported top-level declaration `{trimmed}` in {} at line {line_no}: fail-closed static Lake config gate", lean_path.display());
    }
    if is_post { return set_custom_block(&trimmed[11..], hdr_col + 11, true, false, false, pkg, current_block); }
    if is_script {
        let rest = &trimmed[7..];
        let Some(name_part) = scan_lake_hdr_name(rest, true) else { reject_pkg_decl(pkg, false, format!("Unsupported signature `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; return Ok(()); };
        let off = 7 + (rest.len() - rest.trim_start().len()) + name_part.len();
        return set_custom_block(&trimmed[off..], hdr_col + char_col(&trimmed[..off]), true, false, false, pkg, current_block);
    }
    let rest = trimmed[def_kw.unwrap().len()..].trim_start();
    let Some(nlen) = scan_lean_ident_core(rest) else { reject_pkg_decl(pkg, false, format!("Unsupported signature `{trimmed}` in {} at line {line_no}", lean_path.display()))?; *current_block = DeclBlock::Unknown; return Ok(()); };
    let off = trimmed.len() - rest.len() + nlen;
    set_custom_block(&trimmed[off..], hdr_col + char_col(&trimmed[..off]), false, true, false, pkg, current_block)
}
pub(super) fn split_open_in(s: &str) -> Option<(&str, &str)> {
    let (rest, mut idx) = (s.strip_prefix("open ")?, 0usize);
    for tok in rest.split_whitespace() {
        let off = rest[idx..].find(tok)? + idx;
        if tok == "in" { return Some((rest[..off].trim(), rest[off + 2..].trim())); }
        idx = off + tok.len();
    }
    None
}
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct ScopeEntry { pub(super) header: String, pub(super) ns: String, pub(super) lake_ns: bool, pub(super) dsl_scoped: bool }
pub(super) struct ScopeTracker { pub(super) scopes: Vec<ScopeEntry>, pub(super) in_active: bool, pub(super) in_pending: bool, pub(super) last_cmd_pre: Option<(ScopeEntry, Option<String>)> }
impl ScopeTracker {
    pub(super) fn new() -> Self { Self { scopes: vec![ScopeEntry::default()], in_active: false, in_pending: false, last_cmd_pre: None } }
    pub(super) fn dsl_open(&self) -> bool { self.scopes.last().is_some_and(|s| s.dsl_scoped) }
    fn cur_mut(&mut self) -> &mut ScopeEntry { self.scopes.last_mut().unwrap() }
    pub(super) fn on_new_top_cmd(&mut self) {
        if self.in_active && !self.in_pending {
            self.in_active = false;
            if self.scopes.len() > 1 && self.scopes.last().is_some_and(|s| s.header.is_empty()) { self.scopes.pop(); } else { for s in &mut self.scopes { s.dsl_scoped = false; } }
        }
    }
    pub(super) fn begin_cmd(&mut self, cmd: &str) { self.in_pending = false; if !cmd.starts_with("open ") { self.last_cmd_pre = Some((self.scopes.last().unwrap().clone(), None)); } }
    pub(super) fn apply_open_cmd(&mut self, rest: &str) -> bool {
        let pre = self.scopes.last().unwrap().clone(); let ok = apply_lakefile_open_decl(rest, self.cur_mut(), false);
        self.last_cmd_pre = Some((pre, ok.then(|| rest.trim().to_string()))); ok
    }
    pub(super) fn on_open_in(&mut self, decl: &str) -> bool {
        if !self.in_active { let mut cur = self.scopes.last().unwrap().clone(); cur.header.clear(); self.scopes.push(cur); self.in_active = true; }
        self.in_pending = true; self.last_cmd_pre = None; apply_lakefile_open_decl(decl, self.cur_mut(), true)
    }
    pub(super) fn on_leading_in(&mut self) -> bool {
        if self.in_pending { return false; }
        let Some((pre, opt_open)) = self.last_cmd_pre.take() else { self.cur_mut().dsl_scoped = false; return false; };
        if !self.in_active { let mut cur = self.scopes.last().unwrap().clone(); cur.header.clear(); *self.cur_mut() = pre.clone(); self.scopes.push(cur); self.in_active = true; }
        if let Some(decl) = opt_open { *self.cur_mut() = pre; self.cur_mut().header.clear(); if !apply_lakefile_open_decl(&decl, self.cur_mut(), true) { return false; } }
        self.in_pending = true; true
    }
    pub(super) fn on_scope_cmd(&mut self, s: &str) -> Option<bool> {
        let mut t = s.trim();
        while let Some(r) = ["public ", "noncomputable ", "meta "].into_iter().find_map(|p| t.strip_prefix(p)) { t = r.trim_start(); }
        if t == "mutual" || t == "section" { let mut c = self.scopes.last().unwrap().clone(); c.header.clear(); self.scopes.push(c); return Some(true); }
        if let Some((is_ns, rest)) = t.strip_prefix("namespace ").map(|r| (true, r.trim())).or_else(|| t.strip_prefix("section ").map(|r| (false, r.trim()))) {
            if !rest.is_empty() && scan_lean_ident_core(rest) == Some(rest.len()) {
                for seg in module_name_to_rel_slash(rest).split('/').filter(|p| !p.is_empty()) {
                    let mut c = self.scopes.last().unwrap().clone(); c.header = seg.to_string();
                    if is_ns { c.ns = if c.ns.is_empty() { seg.to_string() } else { format!("{}/{seg}", c.ns) }; if c.ns == "Lake/DSL" { c.dsl_scoped = true; } }
                    self.scopes.push(c);
                }
                return Some(true);
            }
            self.cur_mut().dsl_scoped = false; return Some(false);
        }
        if s.trim() == "end" { return if self.scopes.len() > 1 && self.scopes.last().unwrap().header.is_empty() { self.scopes.pop(); Some(true) } else { self.cur_mut().dsl_scoped = false; Some(false) }; }
        if let Some(rest) = s.trim().strip_prefix("end ") {
            let id = rest.trim().strip_suffix('.').unwrap_or(rest.trim());
            if !id.is_empty() && scan_lean_ident_core(id) == Some(id.len()) {
                let rel = module_name_to_rel_slash(id);
                let parts: Vec<&str> = rel.split('/').filter(|p| !p.is_empty()).collect();
                let n = parts.len();
                if n > 0 && self.scopes.len() > n && self.scopes[self.scopes.len() - n..].iter().map(|e| e.header.as_str()).eq(parts) { self.scopes.truncate(self.scopes.len() - n); return Some(true); }
            }
            if self.scopes.len() > 1 { self.scopes.pop(); }
            self.cur_mut().dsl_scoped = false; return Some(false);
        }
        None
    }
    pub(super) fn on_semicolon_line(&mut self, trimmed: &str) {
        for mut seg in trimmed.split(';').map(str::trim).filter(|s| !s.is_empty()) {
            self.on_new_top_cmd();
            while let Some((decl, rem)) = split_open_in(seg) { let _ = self.on_open_in(decl); seg = rem; }
            if !seg.is_empty() { self.begin_cmd(seg); if let Some(r) = seg.strip_prefix("open ") { let _ = self.apply_open_cmd(r); } else { let _ = self.on_scope_cmd(seg); } }
        }
    }
}
pub(super) fn apply_lakefile_open_decl(rest: &str, sc: &mut ScopeEntry, is_cmd_in: bool) -> bool {
    let s = rest.trim();
    if s.is_empty() || s.contains(';') { return false; }
    let mut tmp = sc.clone();
    let valid_id = |w: &str, dot: bool, dsl: bool| !w.is_empty() && scan_lean_ident_core(w) == Some(w.len()) && (dot || !w.contains('.')) && (w.contains('«') || (!matches!(w, "in" | "hiding" | "renaming" | "scoped" | "local" | "where" | "section" | "namespace" | "mutual" | "end" | "open" | "import") && !is_active_lean_cmd(w, dsl)));
    let ns_info = |w: &str, cur: &ScopeEntry| -> Option<(bool, bool)> {
        let raw_p = module_name_to_rel_slash(w); let p = raw_p.strip_prefix("_root_/").unwrap_or(&raw_p);
        let in_lake = cur.lake_ns || cur.ns == "Lake" || cur.ns.starts_with("Lake/");
        (!((p == "DSL" || p.starts_with("DSL/")) && !in_lake)).then_some((p == "Lake", p == "Lake/DSL" || (p == "DSL" && in_lake)))
    };
    if let Some(r) = s.strip_prefix("scoped").filter(|r| r.starts_with(char::is_whitespace)) {
        let mut any = false;
        for w in r.split_whitespace() {
            let Some((_, is_dsl)) = valid_id(w, true, tmp.dsl_scoped).then(|| ns_info(w, &tmp)).flatten() else { return false };
            tmp.dsl_scoped |= is_dsl; any = true;
        }
        return any && { *sc = tmp; true };
    }
    if let Some((ns_part, after_lp)) = s.split_once('(') {
        let (ns, inner) = (ns_part.trim(), after_lp.strip_suffix(')').map(str::trim).unwrap_or(""));
        return ns_part.ends_with(char::is_whitespace) && valid_id(ns, true, tmp.dsl_scoped) && !inner.is_empty() && !inner.contains(['(', ')']) && ns_info(ns, &tmp).is_some() && inner.split_whitespace().all(|w| valid_id(w, false, tmp.dsl_scoped));
    }
    if s.contains(')') { return false; }
    let mut ws_it = s.split_whitespace();
    let first = ws_it.next().unwrap_or("");
    if let Some(kw2) = ws_it.next() {
        if kw2 == "hiding" {
            let Some((is_lake, is_dsl)) = valid_id(first, true, tmp.dsl_scoped).then(|| ns_info(first, &tmp)).flatten() else { return false };
            let ids: Vec<&str> = ws_it.collect();
            if ids.is_empty() || !ids.iter().all(|w| valid_id(w, false, tmp.dsl_scoped)) { return false; }
            if !is_cmd_in { tmp.lake_ns |= is_lake; tmp.dsl_scoped |= is_dsl; }
            *sc = tmp; return true;
        }
        if kw2 == "renaming" {
            if !valid_id(first, true, tmp.dsl_scoped) || ns_info(first, &tmp).is_none() { return false; }
            let tail = s.split_once("renaming").unwrap().1.trim();
            return !tail.is_empty() && tail.split(',').all(|it| it.split_once("->").or_else(|| it.split_once('→')).is_some_and(|(a, b)| valid_id(a.trim(), false, tmp.dsl_scoped) && valid_id(b.trim(), false, tmp.dsl_scoped)));
        }
    }
    for w in s.split_whitespace() {
        let Some((is_lake, is_dsl)) = valid_id(w, true, tmp.dsl_scoped).then(|| ns_info(w, &tmp)).flatten() else { return false };
        tmp.dsl_scoped |= is_dsl; tmp.lake_ns |= is_lake;
    }
    *sc = tmp; true
}
pub(super) fn scan_lean_step(stack: &mut Vec<char>, in_str: &mut bool, s: &str) -> Option<Option<usize>> {
    let (entered_open, mut first_zero, mut chars) = (*in_str || !stack.is_empty(), None, s.char_indices());
    while let Some((i, c)) = chars.next() {
        if *in_str { if c == '\\' { chars.next(); } else if c == '"' { *in_str = false; if entered_open && first_zero.is_none() && stack.is_empty() { first_zero = Some(i + 1); } } }
        else if c == '"' { *in_str = true; }
        else if matches!(c, '(' | '[' | '{' | '⟨' | '⦃' | '‹' | '⌜' | '⟦') { stack.push(c); }
        else if matches!(c, ')' | ']' | '}' | '⟩' | '⦄' | '›' | '⌝' | '⟧') {
            if stack.pop() != Some(match c { ')' => '(', ']' => '[', '}' => '{', '⟩' => '⟨', '⦄' => '⦃', '›' => '‹', '⌝' => '⌜', _ => '⟦' }) { return None; }
            if entered_open && first_zero.is_none() && stack.is_empty() { first_zero = Some(i + c.len_utf8()); }
        }
    }
    Some(first_zero)
}
pub(super) fn expr_state(s: &str) -> Option<(usize, bool)> { let (mut st, mut in_str) = (Vec::new(), false); scan_lean_step(&mut st, &mut in_str, s).map(|_| (st.len(), in_str)) }
pub(super) fn find_depth0(s: &str, ops: &[&'static str]) -> Option<(usize, &'static str)> {
    ops.iter().filter_map(|&op| s.match_indices(op).find(|&(i, _)| expr_state(&s[..i]) == Some((0, false))).map(|(i, _)| (i, op))).min_by_key(|&(i, _)| i)
}
const LEAN_POST_OPS: [&str; 3] = ["<...*", "...*", "⁻¹"];
const LEAN_BIN_OPS: [&str; 68] = [
    "<...=", "<...<", "<...", "...=", "...<", "...", "<:+:", "<:+", "<+:", "<&&>", "<||>", "<$>", "<*>", "<|>", "<&>", "<=<", ">=>", "<<<", ">>>",
    "&&&", "|||", "^^^", ">>=", "=<<", "<->", "=/=", "=?=", ":=~", "⊣⊢ₛ", "⊕'", "×'", "*>", "<*", "<+", "++", "|>", "<|", "&&", "||", "==", "!=", "<=", ">=", "->", ">>", "::",
    "/.", "/\\", "\\/", "^^", "=~", "~m", "#'", "→ₑ", "∧ₑ", "→ₚ", "∧ₚ", "⊢ₑ", "⊢ₚ", "⊢ₛ", "→", "↔", "≠", "≤", "≥", "∧", "∨", "×",
];
const LEAN_1C_OPS: [char; 13] = ['+', '-', '*', '/', '%', '<', '>', '=', '$', '^', ':', '\\', '~'];
pub(super) fn is_lean_1c_op(c: char) -> bool {
    LEAN_1C_OPS.contains(&c) || matches!(c, '∘' | '▸' | '∈' | '∉' | '⊆' | '⊇' | '⊂' | '⊃' | '∩' | '∪' | '≈' | '≋' | '≍' | '≼' | '∣' | '⊕' | '•' | '⊑' | '⇨' | '⊓' | '⊔')
}
/// A column-0 command whose body is code Lake runs, never a package field: `def`/`abbrev` helpers
/// (with modifiers), custom `target`s, `extern_lib`s, `script`s and `post_update` hooks.
pub(super) fn is_lake_recipe_header(line: &str) -> bool {
    let mut h = line;
    while let Some((r, _, _)) = strip_lake_target_attr_block(h) { h = r.trim_start(); }
    let kw = h.split_whitespace().find(|w| !matches!(*w, "private" | "protected" | "noncomputable" | "partial" | "unsafe" | "nonrec"));
    matches!(kw, Some("def" | "abbrev" | "target" | "extern_lib" | "script" | "lean_script" | "post_update"))
}
pub(super) fn is_lake_dsl_scoped_cmd(t: &str) -> bool {
    matches!(t, "package" | "post_update" | "require" | "module_facet" | "package_facet" | "library_facet" | "target" | "lean_lib" | "lean_exe" | "input_file" | "input_dir" | "extern_lib" | "script" | "lean_script")
}
pub(super) fn is_active_lean_cmd(t: &str, lake_dsl_open: bool) -> bool { is_lean_command_token(t) && (lake_dsl_open || !is_lake_dsl_scoped_cmd(t)) }
pub(super) fn scan_lake_hdr_name(rest: &str, allow_str: bool) -> Option<&str> {
    let r = rest.trim_start();
    if allow_str && r.starts_with('"') {
        let mut cs = r[1..].char_indices();
        while let Some((i, c)) = cs.next() {
            if c == '\\' { cs.next(); } else if c == '"' {
                let (tok, tail) = (&r[..i + 2], &r[i + 2..]);
                return (!clean_lake_ident(tok).is_empty() && (tail.is_empty() || tail.starts_with(|d: char| d.is_whitespace() || matches!(d, '(' | ':')))).then_some(tok);
            }
        }
        return None;
    }
    let n = scan_lean_ident_core(r)?;
    let (tok, tail) = (&r[..n], &r[n..]);
    let kw = matches!(tok, "where" | "do" | "fun" | "let" | "have" | "if" | "then" | "else" | "match" | "with" | "by" | "in" | "for" | "return" | "try" | "catch" | "finally") || is_active_lean_cmd(tok, false);
    (!kw && !clean_lake_ident(tok).is_empty() && (tail.is_empty() || tail.starts_with(|d: char| d.is_whitespace() || matches!(d, '(' | ':')))).then_some(tok)
}
pub(super) fn strip_bin_op(s: &str) -> Option<&str> {
    if ["|>.", "--", "/-", "=>", "↦", ":=", "<-", "<...*", "...*", "*...", "~~~"].iter().any(|p| s.starts_with(p)) { return None; }
    if let Some(op) = LEAN_BIN_OPS.iter().find(|&&op| s.starts_with(op)) { return Some(&s[op.len()..]); }
    let mut cs = s.chars();
    is_lean_1c_op(cs.next()?).then(|| cs.as_str())
}
pub(super) fn starts_with_cont_op(s: &str) -> bool { s.starts_with("|>.") || LEAN_POST_OPS.iter().any(|p| s.starts_with(p)) || strip_bin_op(s).is_some() }
pub(super) fn scan_lean_backtick_atom(s: &str) -> Option<usize> {
    let end = if let Some(r) = s.strip_prefix("`+").or_else(|| s.strip_prefix("`@")) {
        let mut t = r;
        if s.starts_with("`+") { t = &t[scan_lean_ident_core(t)?..]; } else if let Some(n) = scan_lean_ident_core(t) { t = &t[n..]; }
        if s.starts_with("`@") && t.starts_with('/') { t = t[1..].strip_prefix('+').unwrap_or(&t[1..]); t = &t[scan_lean_ident_core(t)?..]; }
        while let Some((u, n)) = t.strip_prefix(':').and_then(|u| scan_lean_ident_core(u).map(|n| (u, n))) { t = &u[n..]; }
        s.len() - t.len()
    } else {
        let mut n = scan_lean_name_lit(s)?;
        if !s.starts_with("``") { if let Some(g) = s[n..].strip_prefix(".+").or_else(|| s[n..].strip_prefix(".*")) { n = s.len() - g.len(); } }
        n
    };
    (!s[end..].chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«')).then_some(end)
}
pub(super) fn has_trailing_op(s: &str) -> bool {
    let t = s.trim_end();
    let bt_glob = (t.ends_with(".+") || t.ends_with(".*")) && t.rfind('`').is_some_and(|b| (b == 0 || t.as_bytes()[b - 1] != b'`') && expr_state(&t[..b]).is_some_and(|(_, in_s)| !in_s) && scan_lean_backtick_atom(&t[b..]) == Some(t.len() - b));
    let pct_atom = ["decl_name%", "struct_inst_default%", "exact?%", "default_or_ofNonempty%"].iter().any(|k| {
        t.strip_suffix(k).is_some_and(|p| !p.chars().last().is_some_and(|c| is_lean_id_rest(c) || matches!(c, '`' | '»') || (c == '.' && !p.ends_with(".."))))
    });
    if t.ends_with("...*") || bt_glob || pct_atom || expr_state(t).is_some_and(|(_, in_s)| in_s) { return false; }
    LEAN_BIN_OPS.iter().any(|&op| t.strip_suffix(op).is_some_and(|pre| if op.chars().any(is_lean_id_rest) { pre.ends_with(char::is_whitespace) } else { !pre.ends_with('~') }))
        || t.ends_with(":=") || t.ends_with("=>") || t.ends_with('↦') || t.ends_with('←') || t.ends_with("<-") || t.chars().last().is_some_and(|c| matches!(c, ',' | '|') || is_lean_1c_op(c))
}
pub(super) fn open_block_word(s: &str) -> Option<&str> {
    let t = s.trim_end();
    if t.ends_with("=>") || t.ends_with('↦') { return Some("=>"); }
    let (pre, w) = t.rsplit_once(|c: char| !is_lean_id_rest(c)).map_or(("", t), |(p, w)| (&t[..p.len() + t[p.len()..].chars().next().unwrap().len_utf8()], w));
    let in_bt = pre.rfind('`').is_some_and(|lb| {
        let b = if lb > 0 && t.as_bytes()[lb - 1] == b'`' { lb - 1 } else { lb };
        (b == 0 || t.as_bytes()[b - 1] != b'`') && expr_state(&t[..b]).is_some_and(|(_, in_s)| !in_s) && scan_lean_backtick_atom(&t[b..]) == Some(t.len() - b)
    });
    (!in_bt && !pre.ends_with('»') && !(pre.ends_with('.') && !pre.ends_with("..")) && matches!(w, "do" | "then" | "else" | "try" | "finally" | "repeat" | "with" | "where" | "matches" | "in" | "from" | "until")).then_some(w)
}
pub(super) fn has_open_block(s: &str) -> bool { open_block_word(s).is_some() }
pub(super) fn consume_proj_chain(mut s: &str) -> Option<&str> {
    loop {
        if let Some(r) = s.strip_prefix(".{") { let (mut st, mut in_str) = (vec!['{'], false); s = &r[scan_lean_step(&mut st, &mut in_str, r)??..]; }
        else if s.starts_with('.') && !s.starts_with("..") {
            let r = &s[1..];
            let n = if let Some(g) = r.strip_prefix('«') { let k = '«'.len_utf8() + g.find('»')? + '»'.len_utf8(); if r[k..].chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«') { return None; } k }
                else if r.bytes().next().is_some_and(|b| b.is_ascii_digit()) { let k = r.find(|c: char| !c.is_ascii_digit()).unwrap_or(r.len()); if r[k..].chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«') { return None; } k }
                else if r.chars().next().is_some_and(is_lean_id_first) { r.find(|c: char| !is_lean_id_rest(c)).unwrap_or(r.len()) }
                else { return None; };
            if n == 0 { return None; }
            s = &r[n..];
        } else { return Some(s); }
    }
}
pub(super) fn is_pct_kw(w: &str) -> bool {
    is_lean_command_token(w) || matches!(w, "let_mvar%" | "clear%" | "json%" | "value_of%" | "elabToSyntax%" | "html%" | "eval_ver%" | "include_str%" | "satisfies_binder_pred%" | "wait_for_expected_type%" | "no_error_if_unused%" | "contract_eposts%" | "decl_name%" | "struct_inst_default%" | "exact?%" | "default_or_ofNonempty%")
}
pub(super) fn valid_binder_slice(s: &str, lake_dsl_open: bool) -> bool {
    let (mut rem, mut prev_close) = (s, false);
    while !rem.is_empty() {
        let c = rem.chars().next().unwrap();
        if c.is_whitespace() { prev_close = false; rem = rem.trim_start(); continue; }
        if c == ';' { return false; }
        if let Some(p) = ["s!\"", "f!\"", "m!\"", "v!\"", "\""].into_iter().find(|p| rem.starts_with(p)) {
            let Some(opt_z) = (!prev_close).then(|| scan_lean_step(&mut Vec::new(), &mut true, &rem[p.len()..])).flatten() else { return false };
            let Some(z) = opt_z else { return true }; rem = &rem[p.len() + z..]; prev_close = true; continue;
        }
        if rem.starts_with("@[") || (c == '#' && rem[1..].chars().next().is_some_and(|d| d.is_alphabetic() || d == '_')) { return false; }
        if c == '`' {
            if prev_close { return false; }
            if let Some(q) = rem.strip_prefix("``(").or_else(|| rem.strip_prefix("`(")) {
                let Some(opt_z) = scan_lean_step(&mut vec!['('], &mut false, q) else { return false };
                let Some(z) = opt_z else { return true }; rem = &q[z..]; prev_close = true; continue;
            }
            let Some(n) = scan_lean_name_lit(rem).filter(|&n| !rem[n..].chars().next().is_some_and(|d| is_lean_id_first(d) || d == '«')) else { return false };
            rem = &rem[n..]; prev_close = false; continue;
        }
        if c.is_ascii_digit() {
            let Some(n) = (!prev_close).then(|| scan_lean_number(rem)).flatten().filter(|&n| !rem[n..].chars().next().is_some_and(|d| is_lean_id_first(d) || d == '«')) else { return false };
            rem = &rem[n..]; prev_close = false; continue;
        }
        if c == '«' {
            let Some(k) = (!prev_close).then(|| rem['«'.len_utf8()..].find('»')).flatten() else { return false };
            rem = &rem['«'.len_utf8() + k + '»'.len_utf8()..]; if rem.chars().next().is_some_and(|d| is_lean_id_first(d) || d == '«') { return false; }
            prev_close = true; continue;
        }
        if matches!(c, '(' | '[' | '{' | '⟨' | '⦃' | '‹' | '⌜' | '⟦') {
            let Some(opt_z) = scan_lean_step(&mut vec![c], &mut false, &rem[c.len_utf8()..]) else { return false };
            let Some(z) = opt_z else { return true }; rem = &rem[c.len_utf8() + z..]; prev_close = true; continue;
        }
        if is_lean_id_first(c) || matches!(c, '∀' | '∃' | 'λ') {
            if prev_close { return false; }
            let mut k = if matches!(c, '∀' | '∃' | 'λ') { c.len_utf8() } else { rem.find(|d: char| !is_lean_id_rest(d)).unwrap_or(rem.len()) };
            if rem[k..].starts_with('%') && is_pct_kw(&rem[..k + 1]) { k += 1; }
            let w = &rem[..k];
            if matches!(w, "html%" | "let" | "letI" | "let_fun" | "let_λ" | "let_delayed" | "let_tmp" | "let_expr" | "let_mvar%" | "have" | "haveI" | "do" | "by" | "by?" | "by_elab" | "fun" | "λ" | "match" | "match_expr" | "if" | "bif" | "forall" | "∀" | "show" | "suffices" | "return") || is_active_lean_cmd(w, lake_dsl_open) { return false; }
            rem = &rem[k..]; if rem.starts_with('.') && rem[1..].chars().next().is_some_and(|d| is_lean_id_first(d) || d == '«' || d.is_ascii_digit()) { rem = &rem[1..]; prev_close = false; }
            continue;
        }
        if matches!(c, ')' | ']' | '}' | '⟩' | '⦄' | '›' | '⌝' | '⟧') { return false; }
        prev_close = false; rem = &rem[c.len_utf8()..];
    }
    true
}
pub(super) fn step_until_closed(stack: &mut Vec<char>, in_str: &mut bool, s: &str) -> Option<Option<usize>> {
    let mut chars = s.char_indices();
    while let Some((i, c)) = chars.next() {
        if *in_str { if c == '\\' { chars.next(); } else if c == '"' { *in_str = false; if stack.is_empty() { return Some(Some(i + 1)); } } }
        else if c == '"' { *in_str = true; }
        else if matches!(c, '(' | '[' | '{' | '⟨' | '⦃' | '‹' | '⌜' | '⟦') { stack.push(c); }
        else if matches!(c, ')' | ']' | '}' | '⟩' | '⦄' | '›' | '⌝' | '⟧') {
            if stack.pop() != Some(match c { ')' => '(', ']' => '[', '}' => '{', '⟩' => '⟨', '⦄' => '⦃', '›' => '‹', '⌝' => '⌜', _ => '⟦' }) { return None; }
            if stack.is_empty() { return Some(Some(i + c.len_utf8())); }
        }
    }
    Some(None)
}
pub(super) fn find_let_sep(s: &str, allow_arrow: bool, allow_eqns: bool) -> Option<(usize, &'static str)> {
    let mut in_guil = false;
    for (i, c) in s.char_indices() {
        if c == '«' { in_guil = true; continue; } else if c == '»' { in_guil = false; continue; }
        if in_guil || expr_state(&s[..i]) != Some((0, false)) { continue; }
        let r = &s[i..];
        if r.starts_with(":=") && !r.starts_with(":=~") { return Some((i, ":=")); }
        if allow_arrow && (r.starts_with('←') || (r.starts_with("<-") && !r.starts_with("<--"))) { return Some((i, if r.starts_with('←') { "←" } else { "<-" })); }
        if c == ':' && !r.starts_with("::") && (i == 0 || s.as_bytes()[i - 1] != b':') { return Some((i, ":")); }
        if allow_eqns && c == '|' && is_arm_lead(r) && (i == 0 || !matches!(s.as_bytes()[i - 1], b'|' | b'<')) { return Some((i, "|")); }
    }
    None
}
pub(super) fn is_do_let_ident(s: &str) -> bool {
    let mut t = s.trim();
    if let Some(r) = t.strip_prefix("mut").filter(|r| r.starts_with(char::is_whitespace)) { t = r.trim_start(); }
    if let Some(r) = ["(nondep)", "(+nondep)", "(-nondep)"].into_iter().find_map(|p| t.strip_prefix(p)) { t = r.trim_start(); }
    !t.is_empty() && t != "_" && scan_lean_ident_core(t) == Some(t.len())
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Frame {
    DoSeq { col: Option<usize>, bar_col: Option<usize> }, TermIf { has_then: bool }, DoIf { col: usize, has_then: bool },
    Match { is_do: bool, with_seen: bool, arm_col: Option<usize>, has_arm: bool }, OptSemi { col: usize },
    AwaitingAssign { is_decl: bool, allow_arrow: bool, do_arrow: bool, allow_eqns: bool, bar_col: Option<usize> },
    ExactTerm, LetRec, LetExprBar { is_do: bool }, Forall { seen_colon: bool }, ShowRhs, For { has_in: bool }, LoopDo, Try { in_finally: bool }, Repeat,
}
impl Frame {
    fn auto_close(self) -> bool { matches!(self, Self::DoSeq { col: Some(_), .. } | Self::DoIf { has_then: true, .. } | Self::Match { with_seen: true, has_arm: true, .. } | Self::LetRec | Self::Try { .. } | Self::Repeat) }
}
#[derive(Clone, Copy, PartialEq, Eq)] pub(super) enum ExprMode { Need, CanArg, NoArg }
#[derive(Clone, Copy, PartialEq, Eq)] pub(super) enum DelimKind { Atom, IdxSfx, DoBrace { top_decl_do: bool }, Hdr }
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Hdr {
    Fun { saw_tok: bool }, Arm { saw_tok: bool }, Catch { saw_tok: bool }, By,
    Let { allow_arrow: bool, req_lhs: bool, do_arrow: bool, allow_eqns: bool, bar_col: Option<usize>, saw_tok: bool, non_id: bool },
}
#[derive(Clone, PartialEq, Eq)]
pub(super) struct ExprState {
    pub(super) decl_val_do: bool, pub(super) pending_do: bool, pub(super) lake_dsl_open: bool, pub(super) min_col: usize, pub(super) stmt_col: usize, pub(super) mode: ExprMode, pub(super) can_end: bool,
    pub(super) bare_return: bool, pub(super) capped: bool, pub(super) do_lead: bool, pub(super) can_reassign_arrow: bool, pub(super) reassign_pat: bool, pub(super) after_if: bool, pub(super) pre_args: u8,
    pub(super) one_atom: bool, pub(super) hdr: Option<Hdr>, pub(super) delim_stack: Vec<char>, pub(super) in_str: bool, pub(super) delim_kind: DelimKind, pub(super) frames: Vec<Frame>, pub(super) acc: String,
}
pub(super) fn is_arm_lead(x: &str) -> bool { x == "|" || x.starts_with("| ") || x.starts_with("|\t") }
pub(super) fn first_kw_token(s: &str) -> &str { s.split(|c: char| !is_lean_id_rest(c)).next().unwrap_or("") }
#[cfg(test)]
pub(super) fn scan_top_expr(s: &str, decl_val_do: bool, allow_lead_op: bool) -> Option<bool> {
    let rem = s.trim(); if rem.is_empty() { return Some(false); }
    let mut es = ExprState::empty(0, 0, decl_val_do, true);
    if let Some(r) = rem.strip_prefix("do").filter(|r| r.is_empty() || r.starts_with(|c: char| c.is_whitespace() || c == '{')) {
        let b = r.trim_start(); if b.is_empty() { return Some(false); }
        es.frames.push(Frame::DoSeq { col: None, bar_col: None }); es.do_lead = true; es.can_reassign_arrow = true;
        return es.scan_tokens(b, 0, b, false, true).then_some(false);
    }
    (!decl_val_do && es.scan_tokens(rem, 0, rem, allow_lead_op, true)).then(|| es.can_app())
}
impl ExprState {
    fn empty(min_col: usize, stmt_col: usize, decl_val_do: bool, lake_dsl_open: bool) -> Self {
        Self { decl_val_do, pending_do: false, lake_dsl_open, min_col, stmt_col, mode: ExprMode::Need, can_end: false, bare_return: false, capped: false, do_lead: false, can_reassign_arrow: false, reassign_pat: false, after_if: false, pre_args: 0, one_atom: false, hdr: None, delim_stack: Vec::new(), in_str: false, delim_kind: DelimKind::Atom, frames: Vec::new(), acc: String::new() }
    }
    fn can_app(&self) -> bool { !self.capped && self.mode == ExprMode::CanArg }
    fn in_do_scope(&self) -> bool { self.frames.iter().any(|f| matches!(f, Frame::DoSeq { .. })) }
    fn innermost_do_col(&self) -> Option<usize> { self.frames.iter().rev().find_map(|f| if let Frame::DoSeq { col: Some(c), .. } = *f { Some(c) } else { None }) }
    fn set_enclosing_do_bar(&mut self, bc: Option<usize>) {
        if let Some(Frame::DoSeq { bar_col, .. }) = self.frames.iter_mut().rev().find(|f| matches!(f, Frame::DoSeq { .. })) { *bar_col = bc; }
    }
    fn finish_atom(&mut self, can_call: bool) {
        if matches!(self.frames.last(), Some(Frame::ExactTerm)) { self.frames.pop(); }
        if self.pre_args > 0 { self.pre_args -= 1; self.mode = ExprMode::Need; self.can_end = false; }
        else if self.one_atom { self.one_atom = false; self.mode = ExprMode::NoArg; }
        else if self.mode == ExprMode::Need { self.mode = if can_call { ExprMode::CanArg } else { ExprMode::NoArg }; }
    }
    fn pop_auto_to(&mut self, mut pred: impl FnMut(Frame) -> bool) -> bool {
        self.frames.iter().rposition(|&f| pred(f) || !f.auto_close()).is_some_and(|p| pred(self.frames[p]) && { self.frames.truncate(p + 1); true })
    }
    fn peek_auto_to(&self, mut pred: impl FnMut(Frame) -> bool) -> bool { self.frames.iter().rposition(|&f| pred(f) || !f.auto_close()).is_some_and(|p| pred(self.frames[p])) }
    fn is_op_cont_expected(&self, rem: &str, tok_col: usize) -> bool {
        if rem.starts_with(',') { return self.peek_auto_to(|f| matches!(f, Frame::Match { with_seen: false, .. } | Frame::For { has_in: true } | Frame::LetRec | Frame::Forall { .. })); }
        if rem.starts_with(":=") { return (self.can_reassign_arrow && matches!(self.frames.last(), Some(Frame::DoSeq { col: Some(_), .. }))) || self.peek_auto_to(|f| matches!(f, Frame::AwaitingAssign { .. })); }
        if rem.starts_with('←') || (rem.starts_with("<-") && !rem.starts_with("<--")) { return (self.can_reassign_arrow && matches!(self.frames.last(), Some(Frame::DoSeq { col: Some(_), .. }))) || self.peek_auto_to(|f| matches!(f, Frame::AwaitingAssign { allow_arrow: true, .. })); }
        is_arm_lead(rem) && self.peek_auto_to(|f| matches!(f, Frame::AwaitingAssign { allow_eqns: true, .. } | Frame::LetExprBar { .. }) || matches!(f, Frame::DoSeq { col: Some(_), bar_col: Some(bc) } if tok_col >= bc))
    }
    fn frame_expects_kw(&self, rem: &str, tok_col: usize) -> bool {
        if self.is_op_cont_expected(rem, tok_col) { return true; }
        let kw = first_kw_token(rem);
        self.peek_auto_to(|f| match kw {
            "then" => matches!(f, Frame::TermIf { has_then: false } | Frame::DoIf { has_then: false, .. }),
            "else" => matches!(f, Frame::TermIf { has_then: true }) || matches!(f, Frame::DoIf { col, has_then: true } if tok_col >= col),
            "with" => matches!(f, Frame::Match { with_seen: false, .. }), "in" => matches!(f, Frame::For { has_in: false } | Frame::OptSemi { .. }),
            "do" => matches!(f, Frame::For { has_in: true } | Frame::LoopDo), "from" | "by" => matches!(f, Frame::ShowRhs),
            "until" => matches!(f, Frame::Repeat), "catch" | "finally" => matches!(f, Frame::Try { in_finally: false }), _ => false,
        })
    }
    fn open_delim(&mut self, ch: Option<char>, kind: DelimKind, s: &str) -> Option<Option<usize>> {
        if matches!(self.frames.last(), Some(Frame::ExactTerm)) && matches!(kind, DelimKind::Atom) { self.frames.pop(); }
        self.delim_stack.clear(); if let Some(c) = ch { self.delim_stack.push(c); }
        self.in_str = ch.is_none(); self.delim_kind = kind; step_until_closed(&mut self.delim_stack, &mut self.in_str, s)
    }
    fn enter_let_rhs(&mut self, is_decl: bool, do_arrow: bool, op_is_assign: bool, bar_col: Option<usize>) {
        self.mode = ExprMode::Need; self.can_end = true; self.bare_return = false; self.after_if = false; self.can_reassign_arrow = false;
        if let Some(bc) = bar_col { self.set_enclosing_do_bar(Some(bc)); }
        if is_decl { self.do_lead = false; self.capped = false; }
        else if do_arrow && !op_is_assign { self.do_lead = true; self.capped = true; }
        else {
            self.do_lead = false; let n = self.frames.len();
            self.capped = !(matches!(self.frames.last(), Some(Frame::OptSemi { .. })) || (n >= 2 && matches!(self.frames[n - 1], Frame::LetRec) && matches!(self.frames[n - 2], Frame::OptSemi { .. })));
        }
    }
    fn scan_hdr(&mut self, rem: &str, base_col: usize, orig: &str) -> bool {
        let Some(mut h) = self.hdr.take() else { return false };
        if matches!(h, Hdr::By) {
            let t = rem.trim_start();
            if t.is_empty() { self.hdr = Some(Hdr::By); return true; }
            let kw = first_kw_token(t); let after = &t[kw.len()..];
            if matches!(kw, "trivial" | "rfl" | "omega" | "decide" | "assumption" | "contradiction" | "exfalso" | "constructor" | "left" | "right" | "done" | "skip" | "sorry" | "admit" | "simp" | "dsimp" | "aesop" | "grind") && after.trim().is_empty() {
                self.capped = true; self.mode = ExprMode::NoArg; self.can_end = false; return true;
            }
            if matches!(kw, "exact" | "apply" | "refine" | "refine'") && (after.is_empty() || after.starts_with(char::is_whitespace)) {
                self.frames.push(Frame::ExactTerm); self.capped = true; self.mode = ExprMode::Need; self.can_end = true; self.do_lead = false; self.can_reassign_arrow = false;
                return self.scan_tokens(after, base_col, orig, false, false);
            }
            return false;
        }
        if let Hdr::Let { allow_arrow, req_lhs, do_arrow, allow_eqns, bar_col, saw_tok, non_id } = h {
            if let Some((p, op)) = find_let_sep(rem, allow_arrow, allow_eqns) {
                let pre = &rem[..p];
                if !valid_binder_slice(pre, self.lake_dsl_open) || ((req_lhs || op == "|") && !saw_tok && pre.trim().is_empty()) { return false; }
                let is_id = !non_id && (if saw_tok { pre.trim().is_empty() } else { is_do_let_ident(pre) });
                return match op {
                    ":" => { self.frames.push(Frame::AwaitingAssign { is_decl: false, allow_arrow, do_arrow, allow_eqns, bar_col: bar_col.filter(|_| !is_id) }); self.mode = ExprMode::Need; self.can_end = true; self.bare_return = false; self.capped = true; self.do_lead = false; self.can_reassign_arrow = false; self.scan_tokens(&rem[p + 1..], base_col, orig, false, false) }
                    "|" => { self.frames.push(Frame::Match { is_do: false, with_seen: true, arm_col: None, has_arm: false }); self.mode = ExprMode::Need; self.can_end = false; self.bare_return = false; self.capped = true; self.do_lead = false; self.can_reassign_arrow = false; self.scan_tokens(&rem[p..], base_col, orig, false, false) }
                    _ => { self.enter_let_rhs(false, do_arrow, op == ":=", if op == ":=" { bar_col } else { bar_col.filter(|_| !is_id) }); self.scan_tokens(&rem[p + op.len()..], base_col, orig, false, false) }
                };
            }
            if !valid_binder_slice(rem, self.lake_dsl_open) { return false; }
            let (mut st, mut in_s) = (Vec::new(), false); if scan_lean_step(&mut st, &mut in_s, rem).is_none() { return false; }
            let rt = rem.trim();
            let (next_saw, next_non_id) = if rt.is_empty() || (!saw_tok && rt == "mut") { (saw_tok, non_id) } else { (true, non_id || saw_tok || !is_do_let_ident(rt)) };
            self.delim_stack = st; self.in_str = in_s; if !self.delim_stack.is_empty() || self.in_str { self.delim_kind = DelimKind::Hdr; }
            self.hdr = Some(Hdr::Let { allow_arrow, req_lhs, do_arrow, allow_eqns, bar_col, saw_tok: next_saw, non_id: next_non_id }); return true;
        }
        if let Some((p, op)) = find_depth0(rem, &["=>", "↦"]) {
            let pre = &rem[..p];
            if !valid_binder_slice(pre, self.lake_dsl_open) || (matches!(h, Hdr::Fun { saw_tok: false } | Hdr::Arm { saw_tok: false } | Hdr::Catch { saw_tok: false }) && pre.trim().is_empty()) { return false; }
            self.mode = ExprMode::Need; self.can_end = true; self.bare_return = false; self.capped = true; self.after_if = false; self.can_reassign_arrow = false;
            match h {
                Hdr::Fun { .. } => { self.do_lead = false; }
                Hdr::Arm { .. } => { let d = matches!(self.frames.last(), Some(Frame::Match { is_do: true, .. })); if d { self.frames.push(Frame::DoSeq { col: None, bar_col: None }); } self.do_lead = d; self.can_reassign_arrow = d; }
                Hdr::Catch { .. } => { self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; }
                _ => unreachable!(),
            }
            return self.scan_tokens(&rem[p + op.len()..], base_col, orig, false, false);
        }
        if !valid_binder_slice(rem, self.lake_dsl_open) { return false; }
        let (mut st, mut in_s) = (Vec::new(), false); if scan_lean_step(&mut st, &mut in_s, rem).is_none() { return false; }
        match &mut h { Hdr::Fun { saw_tok } | Hdr::Arm { saw_tok } | Hdr::Catch { saw_tok } => *saw_tok |= !rem.trim().is_empty(), _ => {} }
        self.delim_stack = st; self.in_str = in_s; if !self.delim_stack.is_empty() || self.in_str { self.delim_kind = DelimKind::Hdr; }
        self.hdr = Some(h); true
    }
    fn scan_tokens(&mut self, mut rem: &str, base_col: usize, orig: &str, mut allow_lead_op: bool, mut at_line_start: bool) -> bool {
        if self.hdr.is_some() { return self.scan_hdr(rem, base_col, orig); }
        while !rem.is_empty() {
            let ws_len = rem.len() - rem.trim_start().len(); rem = &rem[ws_len..]; if rem.is_empty() { break; }
            let (tok_col, had_ws) = (base_col + char_col(&orig[..orig.len() - rem.len()]), ws_len > 0 || at_line_start);
            if matches!(self.frames.last(), Some(Frame::DoSeq { col: None, .. })) {
                if rem.starts_with('{') {
                    self.frames.pop(); let top_decl = self.decl_val_do && self.frames.is_empty();
                    self.do_lead = false; self.can_reassign_arrow = false; self.capped = true; self.bare_return = false; at_line_start = false; allow_lead_op = false;
                    let Some(opt_z) = self.open_delim(Some('{'), DelimKind::DoBrace { top_decl_do: top_decl }, &rem[1..]) else { return false };
                    let Some(z) = opt_z else { return true };
                    rem = &rem[1 + z..]; if top_decl && !rem.trim().is_empty() { return false; }
                    self.finish_atom(false); continue;
                }
                if rem.starts_with(';') || is_arm_lead(rem) { return false; }
                if let Some(Frame::DoSeq { col, bar_col }) = self.frames.last_mut() { *col = Some(tok_col); *bar_col = None; }
                self.stmt_col = tok_col;
            }
            if is_arm_lead(rem) {
                if self.mode == ExprMode::Need && matches!(self.frames.last(), Some(Frame::Match { with_seen: true, has_arm: false, .. })) {
                    if let Some(Frame::Match { arm_col, has_arm, .. }) = self.frames.last_mut() { if arm_col.is_none() { *arm_col = Some(tok_col); } *has_arm = true; }
                    self.capped = true; self.bare_return = false; self.hdr = Some(Hdr::Arm { saw_tok: false }); return self.scan_hdr(&rem[1..], base_col, orig);
                }
                let ls = at_line_start;
                if self.mode != ExprMode::Need && !self.one_atom && self.pre_args == 0 && self.pop_auto_to(|f| match f {
                    Frame::AwaitingAssign { allow_eqns: true, .. } | Frame::LetExprBar { .. } => true,
                    Frame::DoSeq { col: Some(_), bar_col: Some(bc) } => tok_col >= bc,
                    Frame::Match { with_seen: true, has_arm: true, arm_col, .. } => arm_col.is_none_or(|ac| !ls || tok_col == ac),
                    _ => false,
                }) {
                    match *self.frames.last().unwrap() {
                        Frame::AwaitingAssign { .. } => { self.frames.pop(); self.frames.push(Frame::Match { is_do: false, with_seen: true, arm_col: Some(tok_col), has_arm: true }); self.capped = true; self.bare_return = false; self.hdr = Some(Hdr::Arm { saw_tok: false }); return self.scan_hdr(&rem[1..], base_col, orig); }
                        Frame::Match { .. } => { self.capped = true; self.bare_return = false; self.hdr = Some(Hdr::Arm { saw_tok: false }); return self.scan_hdr(&rem[1..], base_col, orig); }
                        Frame::LetExprBar { is_do } => { self.frames.pop(); if is_do { self.frames.push(Frame::DoSeq { col: None, bar_col: None }); } self.do_lead = is_do; self.can_reassign_arrow = is_do; }
                        Frame::DoSeq { .. } => { if let Some(Frame::DoSeq { bar_col, .. }) = self.frames.last_mut() { *bar_col = None; } self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; }
                        _ => unreachable!(),
                    }
                    self.capped = true; self.mode = ExprMode::Need; self.can_end = true; self.bare_return = false; at_line_start = false; allow_lead_op = false; rem = &rem[1..]; continue;
                }
                return false;
            }
            if rem.starts_with(';') {
                if self.mode == ExprMode::Need || self.one_atom || self.pre_args > 0 || !self.pop_auto_to(|f| matches!(f, Frame::OptSemi { .. } | Frame::DoSeq { col: Some(_), .. })) { return false; }
                let is_opt = matches!(self.frames.last(), Some(Frame::OptSemi { .. }));
                if is_opt { self.frames.pop(); } else if let Some(Frame::DoSeq { bar_col, .. }) = self.frames.last_mut() { *bar_col = None; }
                self.do_lead = !is_opt; self.can_reassign_arrow = !is_opt; self.can_end = !is_opt;
                self.capped = true; self.mode = ExprMode::Need; self.bare_return = false; self.after_if = false; at_line_start = false; allow_lead_op = false; rem = &rem[1..]; continue;
            }
            if self.mode == ExprMode::Need && at_line_start && allow_lead_op {
                if rem.starts_with("|>.") { let Some(r) = consume_proj_chain(&rem[2..]) else { return false }; rem = r; self.capped = true; self.mode = ExprMode::CanArg; at_line_start = false; self.do_lead = false; continue; }
                if let Some(op) = LEAN_POST_OPS.iter().find(|&&op| rem.starts_with(op)) { rem = &rem[op.len()..]; self.capped |= *op != "⁻¹"; self.mode = ExprMode::NoArg; at_line_start = false; self.do_lead = false; continue; }
                if let Some(r) = rem.strip_prefix(',').or_else(|| strip_bin_op(rem)) { rem = r; self.capped = true; self.mode = ExprMode::Need; self.can_end = true; at_line_start = false; self.do_lead = false; continue; }
            }
            let arg_ok = self.mode == ExprMode::Need || (self.mode == ExprMode::CanArg && had_ws);
            let (was_start, was_if, was_do_lead) = (std::mem::replace(&mut at_line_start, false), std::mem::replace(&mut self.after_if, false), std::mem::replace(&mut self.do_lead, false));
            self.bare_return = false;
            if rem.starts_with("..") && !rem.starts_with("...") {
                if !((self.mode == ExprMode::CanArg && had_ws) || (was_start && allow_lead_op)) { return false; }
                self.can_reassign_arrow = false; rem = &rem[2..]; self.mode = ExprMode::CanArg; continue;
            }
            if let Some(p) = ["s!\"", "f!\"", "m!\"", "v!\"", "\""].into_iter().find(|p| rem.starts_with(p)) {
                let Some(opt_z) = arg_ok.then(|| { self.can_reassign_arrow = false; self.open_delim(None, DelimKind::Atom, &rem[p.len()..]) }).flatten() else { return false };
                let Some(z) = opt_z else { return true };
                let Some(r) = consume_proj_chain(&rem[p.len() + z..]) else { return false }; rem = r; self.finish_atom(false); continue;
            }
            if let Some(sym) = ["()", "*...*", "∅", "∎", "◾", "⊤", "⊥", "✓", "⋯"].into_iter().find(|p| rem.starts_with(p)) {
                let Some(r) = arg_ok.then(|| consume_proj_chain(&rem[sym.len()..])).flatten() else { return false };
                self.can_reassign_arrow = false; rem = r; self.finish_atom(false); continue;
            }
            if let Some((q, ch)) = [("#[", '['), ("#v[", '['), ("%[", '['), ("-[", '['), ("(", '('), ("[", '['), ("{", '{'), ("⟨", '⟨'), ("⦃", '⦃'), ("‹", '‹'), ("⌜", '⌜'), ("⟦", '⟦')].into_iter().find_map(|(p, ch)| rem.starts_with(p).then_some((p.len(), ch))) {
                let idx_sfx = q == 1 && ch == '[' && !had_ws && self.mode != ExprMode::Need;
                if !idx_sfx && !arg_ok { return false; }
                if q == 1 && ch == '(' && self.mode == ExprMode::Need { if self.can_reassign_arrow { self.reassign_pat = true; } }
                else if !idx_sfx { self.can_reassign_arrow = false; self.reassign_pat = false; }
                let can_call = ch == '(' || (matches!(self.frames.last(), Some(Frame::Forall { seen_colon: false })) && matches!(ch, '{' | '[' | '⦃'));
                let Some(opt_z) = self.open_delim(Some(ch), if idx_sfx { DelimKind::IdxSfx } else { DelimKind::Atom }, &rem[q..]) else { return false };
                let Some(z) = opt_z else { return true };
                rem = &rem[q + z..]; if idx_sfx && (rem.starts_with('?') || (rem.starts_with('!') && !rem.starts_with("!="))) { rem = &rem[1..]; }
                let Some(r) = consume_proj_chain(rem) else { return false }; rem = r; if !idx_sfx { self.finish_atom(can_call); } continue;
            }
            if rem.starts_with('`') {
                if !arg_ok { return false; }
                self.can_reassign_arrow = false;
                if let Some(q) = rem.strip_prefix("``(").or_else(|| rem.strip_prefix("`(")) {
                    let Some(opt_z) = self.open_delim(Some('('), DelimKind::Atom, q) else { return false };
                    let Some(z) = opt_z else { return true }; let Some(r) = consume_proj_chain(&q[z..]) else { return false }; rem = r;
                } else { let Some(n) = scan_lean_backtick_atom(rem) else { return false }; rem = if rem[..n].ends_with(['+', '*']) { &rem[n..] } else { let Some(r) = consume_proj_chain(&rem[n..]) else { return false }; r }; }
                self.finish_atom(false); continue;
            }
            if rem.bytes().next().is_some_and(|b| b.is_ascii_digit()) {
                let Some(n) = arg_ok.then(|| scan_lean_number(rem)).flatten().filter(|&n| !rem[n..].chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«')) else { return false };
                self.can_reassign_arrow = false; rem = &rem[n..]; self.finish_atom(false); continue;
            }
            if rem.starts_with('.') && !rem.starts_with("..") {
                if !arg_ok { return false; }
                self.can_reassign_arrow = false;
                if rem.starts_with(".(") { let Some(opt_z) = self.open_delim(Some('('), DelimKind::Atom, &rem[2..]) else { return false }; let Some(z) = opt_z else { return true }; let Some(r) = consume_proj_chain(&rem[2 + z..]) else { return false }; rem = r; self.finish_atom(false); }
                else { let Some(r) = consume_proj_chain(rem) else { return false }; rem = r; self.finish_atom(true); }
                continue;
            }
            let first_c = rem.chars().next().unwrap();
            if first_c == '«' || matches!(first_c, '∀' | '∃' | '⨅' | '⨆' | 'λ' | 'Σ') || is_lean_id_first(first_c) {
                let mut end = if first_c == '«' { let Some(k) = rem['«'.len_utf8()..].find('»') else { return false }; '«'.len_utf8() + k + '»'.len_utf8() }
                    else if matches!(first_c, '∀' | '∃' | '⨅' | '⨆' | 'λ' | 'Σ') { first_c.len_utf8() + usize::from(first_c == 'Σ' && rem['Σ'.len_utf8()..].starts_with('\'')) }
                    else { let mut k = rem.find(|c: char| !is_lean_id_rest(c)).unwrap_or(rem.len()); if rem[k..].starts_with('%') && is_pct_kw(&rem[..k + 1]) { k += 1; } k };
                if matches!(self.frames.last(), Some(Frame::ExactTerm)) { self.frames.pop(); }
                if &rem[..end] == "Macro" && rem[end..].starts_with(".trace[") {
                    if self.mode != ExprMode::Need || self.one_atom { return false; }
                    self.can_reassign_arrow = false; self.capped = true; self.pre_args = 1; self.one_atom = true; self.mode = ExprMode::Need; self.can_end = false; rem = &rem["Macro.trace".len()..]; continue;
                }
                let kw = &rem[..end];
                if matches!(kw, "trace" | "trace_goal") && rem[end..].starts_with('[') {
                    if self.mode != ExprMode::Need || self.one_atom { return false; }
                    self.can_reassign_arrow = false; self.capped = true; self.pre_args = 1; self.mode = ExprMode::Need; self.can_end = false; rem = &rem[end..]; continue;
                }
                let is_kw = !kw.starts_with('«') && matches!(kw, "then" | "else" | "with" | "in" | "do" | "catch" | "finally" | "until" | "matches" | "from" | "fun" | "λ" | "let" | "letI" | "let_fun" | "let_λ" | "let_delayed" | "let_tmp" | "let_expr" | "let_mvar%" | "have" | "haveI" | "clear%" | "if" | "bif" | "match" | "match_expr" | "for" | "while" | "unless" | "try" | "repeat" | "return" | "get_config?" | "nat_lit" | "eval_prec" | "eval_prio" | "json%" | "value_of%" | "elabToSyntax%" | "html%" | "println!" | "throwError" | "throwErrorAt" | "reportIssue!" | "reportDbgIssue!" | "reportEMatchIssue!" | "throwNamedError" | "logNamedError" | "logNamedWarning" | "throwNamedErrorAt" | "logNamedErrorAt" | "logNamedWarningAt" | "with_annotate_term" | "panic!" | "dbg_trace" | "idbg" | "assert!" | "debug_assert!" | "assert" | "nomatch" | "show" | "show_term" | "show_term_elab" | "suffices" | "leading_parser" | "trailing_parser" | "eval_ver%" | "include_str" | "include_str%" | "mod_cast" | "without_expected_type" | "calc" | "satisfies_binder_pred%" | "wait_for_expected_type%" | "no_error_if_unused%" | "contract_eposts%" | "no_index" | "unsafe" | "run_io" | "by" | "by?" | "by_elab" | "forall" | "∀" | "exists" | "∃" | "Σ" | "Σ'" | "⨅" | "⨆" | "unreachable!" | "break" | "continue" | "skip" | "sorry" | "nofun" | "decl_name%" | "struct_inst_default%" | "exact?%" | "default_or_ofNonempty%");
                if !is_kw { let Some(r) = consume_proj_chain(&rem[end..]) else { return false }; end = rem.len() - r.len(); }
                let after = &rem[end..];
                if was_start && allow_lead_op && self.frames.is_empty() && matches!(kw, "then" | "else" | "with" | "from" | "by" | "do" | "in" | "catch" | "finally" | "until") {
                    if kw == "with" { self.frames.push(Frame::Match { is_do: false, with_seen: true, arm_col: None, has_arm: false }); }
                    else if kw == "do" { self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; }
                    else if kw == "by" { self.capped = true; self.hdr = Some(Hdr::By); return self.scan_hdr(after, base_col, orig); }
                    else if matches!(kw, "catch" | "finally") {
                        self.frames.push(Frame::Try { in_finally: kw == "finally" });
                        if kw == "catch" { self.hdr = Some(Hdr::Catch { saw_tok: false }); return self.scan_hdr(after, base_col, orig); }
                        self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true;
                    }
                    self.capped = true; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                }
                if self.mode != ExprMode::Need {
                    match kw {
                        "then" if self.pop_auto_to(|f| matches!(f, Frame::TermIf { has_then: false } | Frame::DoIf { has_then: false, .. })) => {
                            self.can_reassign_arrow = false;
                            if let Some(Frame::DoIf { has_then, .. }) = self.frames.last_mut() { *has_then = true; self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; }
                            else if let Some(Frame::TermIf { has_then }) = self.frames.last_mut() { *has_then = true; self.do_lead = false; }
                            rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "else" if self.pop_auto_to(|f| matches!(f, Frame::TermIf { has_then: true }) || matches!(f, Frame::DoIf { col, has_then: true } if tok_col >= col)) => {
                            self.can_reassign_arrow = false;
                            if let Frame::DoIf { col: ic, .. } = *self.frames.last().unwrap() {
                                if let Some(a_if) = after.trim_start().strip_prefix("if").filter(|r| r.is_empty() || !r.chars().next().is_some_and(is_lean_id_rest)) {
                                    *self.frames.last_mut().unwrap() = Frame::DoIf { col: ic, has_then: false }; self.do_lead = false; self.after_if = true; rem = a_if; self.mode = ExprMode::Need; self.can_end = false; continue;
                                }
                                self.frames.pop(); self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true;
                            } else { self.frames.pop(); self.do_lead = false; }
                            rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "with" if self.pop_auto_to(|f| matches!(f, Frame::Match { with_seen: false, .. })) => {
                            if !after.trim_start().is_empty() && !is_arm_lead(after.trim_start()) { return false; }
                            if let Some(Frame::Match { with_seen, .. }) = self.frames.last_mut() { *with_seen = true; }
                            self.can_reassign_arrow = false; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "in" if self.pop_auto_to(|f| matches!(f, Frame::For { has_in: false } | Frame::OptSemi { .. })) => {
                            if let Some(Frame::For { has_in }) = self.frames.last_mut() { *has_in = true; } else { self.frames.pop(); }
                            self.capped = true; self.do_lead = false; self.can_reassign_arrow = false; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "do" if self.pop_auto_to(|f| matches!(f, Frame::For { has_in: true } | Frame::LoopDo)) => {
                            self.frames.pop(); self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; self.capped = true; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "from" | "by" if self.pop_auto_to(|f| matches!(f, Frame::ShowRhs)) => {
                            self.frames.pop(); self.capped = true; self.do_lead = false; self.can_reassign_arrow = false;
                            if kw == "by" { self.hdr = Some(Hdr::By); return self.scan_hdr(after, base_col, orig); }
                            rem = after; self.mode = ExprMode::Need; self.can_end = true; continue;
                        }
                        "until" if self.pop_auto_to(|f| matches!(f, Frame::Repeat)) => { self.frames.pop(); self.capped = true; self.do_lead = false; self.can_reassign_arrow = false; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue; }
                        "catch" | "finally" if self.pop_auto_to(|f| matches!(f, Frame::Try { in_finally: false })) => {
                            self.capped = true; self.can_reassign_arrow = false;
                            if kw == "finally" { if let Some(Frame::Try { in_finally }) = self.frames.last_mut() { *in_finally = true; } self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue; }
                            if is_arm_lead(after.trim_start()) { self.frames.push(Frame::Match { is_do: true, with_seen: true, arm_col: None, has_arm: false }); rem = after; self.mode = ExprMode::Need; self.can_end = false; continue; }
                            self.hdr = Some(Hdr::Catch { saw_tok: false }); return self.scan_hdr(after, base_col, orig);
                        }
                        "matches" => { self.capped = true; self.can_reassign_arrow = false; rem = after; self.mode = ExprMode::Need; self.can_end = true; continue; }
                        _ if !arg_ok => return false,
                        _ => {}
                    }
                }
                if is_kw { self.can_reassign_arrow = false; }
                match kw {
                    "html%" | "then" | "else" | "with" | "in" | "catch" | "finally" | "until" | "matches" | "from" => return false,
                    "by" | "by?" | "by_elab" => {
                        if self.mode != ExprMode::Need || self.one_atom { return false; }
                        self.capped = true; self.hdr = Some(Hdr::By); return self.scan_hdr(after, base_col, orig);
                    }
                    "do" => {
                        if self.one_atom { return false; }
                        let b = after.trim_start(); rem = b.strip_prefix("<-").or_else(|| b.strip_prefix('←')).map_or(b, str::trim_start);
                        self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; self.capped = true; self.mode = ExprMode::Need; self.can_end = true;
                    }
                    "fun" | "λ" => {
                        if self.one_atom { return false; }
                        self.capped = true; let at = after.trim_start();
                        if is_arm_lead(at) { self.frames.push(Frame::Match { is_do: false, with_seen: true, arm_col: None, has_arm: false }); rem = at; self.mode = ExprMode::Need; self.can_end = false; continue; }
                        self.hdr = Some(Hdr::Fun { saw_tok: false }); return self.scan_hdr(after, base_col, orig);
                    }
                    "let" | "letI" | "let_fun" | "let_λ" | "let_delayed" | "let_tmp" | "let_expr" | "let_mvar%" | "have" | "haveI" => {
                        if self.mode != ExprMode::Need || self.one_atom { return false; }
                        self.capped = true; let (is_if_let, at) = (kw == "let" && was_if, after.trim_start());
                        if !is_if_let && !was_do_lead && kw == "let" && at.strip_prefix("mut").is_some_and(|r| r.is_empty() || r.starts_with(char::is_whitespace)) { return false; }
                        if !is_if_let && kw == "let" {
                            if let Some(a_rec) = at.strip_prefix("rec").filter(|r| r.is_empty() || r.starts_with(char::is_whitespace)) {
                                if !was_do_lead { self.frames.push(Frame::OptSemi { col: tok_col }); }
                                self.frames.push(Frame::LetRec); self.hdr = Some(Hdr::Let { allow_arrow: false, req_lhs: true, do_arrow: false, allow_eqns: true, bar_col: None, saw_tok: false, non_id: false }); return self.scan_hdr(a_rec, base_col, orig);
                            }
                        }
                        if !is_if_let && !(was_do_lead && matches!(kw, "let" | "have" | "let_expr")) { self.frames.push(Frame::OptSemi { col: tok_col }); }
                        if kw == "let_expr" { self.frames.push(Frame::LetExprBar { is_do: was_do_lead }); }
                        let bar_col = (!is_if_let && was_do_lead && kw == "let").then_some(tok_col);
                        let allow_eqns = !is_if_let && !matches!(kw, "let_expr" | "let_mvar%");
                        self.hdr = Some(Hdr::Let { allow_arrow: is_if_let || matches!(kw, "let" | "let_expr"), req_lhs: is_if_let || !matches!(kw, "let" | "have"), do_arrow: !is_if_let && was_do_lead && kw == "let", allow_eqns, bar_col, saw_tok: false, non_id: false });
                        return self.scan_hdr(after, base_col, orig);
                    }
                    "get_config?" | "nat_lit" | "eval_prec" | "eval_prio" | "json%" | "value_of%" | "elabToSyntax%" | "println!" | "include_str" | "include_str%" | "clear%" => {
                        if self.mode != ExprMode::Need || self.one_atom { return false; }
                        if kw == "clear%" { self.frames.push(Frame::OptSemi { col: tok_col }); }
                        self.capped = true; self.one_atom = true; rem = after; self.mode = ExprMode::Need; self.can_end = false;
                    }
                    "throwErrorAt" | "with_annotate_term" | "throwNamedError" | "logNamedError" | "logNamedWarning" | "throwNamedErrorAt" | "logNamedErrorAt" | "logNamedWarningAt" => {
                        if self.mode != ExprMode::Need || self.one_atom { return false; }
                        self.capped = true; self.pre_args = if matches!(kw, "throwNamedErrorAt" | "logNamedErrorAt" | "logNamedWarningAt") { 2 } else { 1 }; rem = after; self.mode = ExprMode::Need; self.can_end = false;
                    }
                    "sorry" | "nofun" | "decl_name%" | "struct_inst_default%" | "exact?%" | "default_or_ofNonempty%" => {
                        let rest = if kw == "default_or_ofNonempty%" { after.trim_start().strip_prefix("unsafe").filter(|r| r.is_empty() || r.starts_with(char::is_whitespace)).unwrap_or(after) } else { after };
                        if self.mode == ExprMode::Need && !self.one_atom && self.pre_args == 0 { self.capped = true; }
                        let Some(r) = consume_proj_chain(rest) else { return false }; rem = r; self.finish_atom(false);
                    }
                    _ if is_kw => {
                        if (self.mode != ExprMode::Need && !matches!(kw, "run_io" | "no_index")) || self.one_atom { return false; }
                        match kw {
                            "if" => { self.frames.push(if was_do_lead { Frame::DoIf { col: tok_col, has_then: false } } else { Frame::TermIf { has_then: false } }); self.after_if = true; }
                            "bif" => self.frames.push(Frame::TermIf { has_then: false }), "match" | "match_expr" => self.frames.push(Frame::Match { is_do: was_do_lead, with_seen: false, arm_col: None, has_arm: false }),
                            "for" => self.frames.push(Frame::For { has_in: false }),
                            "while" => { self.frames.push(Frame::LoopDo); self.after_if = true; }
                            "unless" => self.frames.push(Frame::LoopDo),
                            "forall" | "∀" | "exists" | "∃" | "Σ" | "Σ'" | "⨅" | "⨆" => self.frames.push(Frame::Forall { seen_colon: false }),
                            "dbg_trace" | "idbg" | "assert!" | "debug_assert!" if !was_do_lead => self.frames.push(Frame::OptSemi { col: tok_col }),
                            "suffices" => { self.frames.push(Frame::OptSemi { col: tok_col }); self.frames.push(Frame::ShowRhs); } "show" => self.frames.push(Frame::ShowRhs),
                            "try" | "repeat" => { self.frames.push(if kw == "try" { Frame::Try { in_finally: false } } else { Frame::Repeat }); self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; }
                            "return" => self.bare_return = true, _ => {}
                        }
                        self.capped = true; rem = after;
                        if matches!(kw, "unreachable!" | "break" | "continue" | "skip") { self.mode = ExprMode::NoArg; }
                        else { self.mode = ExprMode::Need; self.can_end = matches!(kw, "return" | "try" | "repeat" | "forall" | "∀" | "exists" | "∃" | "Σ" | "Σ'" | "⨅" | "⨆" | "suffices" | "show"); }
                    }
                    _ if end == kw.len() && is_active_lean_cmd(kw, self.lake_dsl_open) => return false,
                    _ => {
                        if rem[..end].ends_with('»') && after.chars().next().is_some_and(|c| is_lean_id_first(c) || c == '«') { return false; }
                        if self.mode == ExprMode::Need && self.can_reassign_arrow { self.reassign_pat = kw == "_"; }
                        else { self.can_reassign_arrow = false; self.reassign_pat = false; }
                        rem = after; self.finish_atom(!matches!(kw, "true" | "false" | "__dir__" | "__name__" | "max_prec" | "Prop"));
                    }
                }
                continue;
            }
            if matches!(first_c, '?' | '·') {
                if !arg_ok { return false; }
                self.can_reassign_arrow = false; rem = &rem[first_c.len_utf8() + rem[first_c.len_utf8()..].find(|c: char| !is_lean_id_rest(c)).unwrap_or(rem.len() - first_c.len_utf8())..];
                self.finish_atom(false); continue;
            }
            if arg_ok && !self.one_atom {
                if let Some(p) = ["*...<", "*...=", "*..."].into_iter().find(|p| rem.starts_with(p)) { if self.mode == ExprMode::Need { self.capped = true; } self.can_reassign_arrow = false; rem = &rem[p.len()..]; self.mode = ExprMode::Need; self.can_end = false; continue; }
                if !rem.starts_with("!=") {
                    if let Some(p) = ["!", "↑", "⇑", "↥"].into_iter().find(|p| rem.starts_with(p)) { self.can_reassign_arrow = false; rem = &rem[p.len()..]; self.mode = ExprMode::Need; self.can_end = false; continue; }
                    if self.mode == ExprMode::Need { if let Some(p) = ["~~~", "@&"].into_iter().find(|p| rem.starts_with(p)) { self.can_reassign_arrow = false; self.capped = true; rem = &rem[p.len()..]; self.mode = ExprMode::Need; self.can_end = false; continue; } }
                }
                if rem.starts_with('@') && !rem.starts_with("@[") && !rem.starts_with("@&") { self.can_reassign_arrow = false; rem = &rem[1..]; self.mode = ExprMode::Need; self.can_end = false; continue; }
            }
            if self.mode == ExprMode::Need {
                let Some(p) = (!self.one_atom).then(|| ["←", "<-", "¬", "-", "⊢ₛ"].into_iter().find(|p| rem.starts_with(p) && !(*p == "-" && rem.starts_with("->")))).flatten() else { return false };
                if matches!(self.frames.last(), Some(Frame::ExactTerm)) { self.frames.pop(); }
                if self.in_do_scope() && matches!(p, "←" | "<-") { self.do_lead = true; }
                self.can_reassign_arrow = false; self.capped = true; rem = &rem[p.len()..]; self.can_end = false; continue;
            }
            if rem.starts_with("|>.") { let Some(r) = consume_proj_chain(&rem[2..]) else { return false }; self.can_reassign_arrow = false; rem = r; self.capped = true; self.mode = ExprMode::CanArg; continue; }
            if let Some(op) = LEAN_POST_OPS.iter().find(|&&op| rem.starts_with(op)) { self.can_reassign_arrow = false; rem = &rem[op.len()..]; self.capped |= *op != "⁻¹"; self.mode = ExprMode::NoArg; continue; }
            if rem.starts_with(',') {
                if !self.pop_auto_to(|f| matches!(f, Frame::Match { with_seen: false, .. } | Frame::For { has_in: true } | Frame::LetRec | Frame::Forall { .. })) { return false; }
                self.can_reassign_arrow = false;
                match *self.frames.last().unwrap() {
                    Frame::Match { .. } => { rem = &rem[1..]; self.mode = ExprMode::Need; self.can_end = true; continue; }
                    Frame::For { .. } => { if let Some(Frame::For { has_in }) = self.frames.last_mut() { *has_in = false; } rem = &rem[1..]; self.mode = ExprMode::Need; self.can_end = true; continue; }
                    Frame::LetRec => { self.hdr = Some(Hdr::Let { allow_arrow: false, req_lhs: true, do_arrow: false, allow_eqns: true, bar_col: None, saw_tok: false, non_id: false }); return self.scan_hdr(&rem[1..], base_col, orig); }
                    Frame::Forall { .. } => { self.frames.pop(); self.capped = true; rem = &rem[1..]; self.mode = ExprMode::Need; self.can_end = true; continue; }
                    _ => unreachable!(),
                }
            }
            if rem.starts_with(":=") {
                if self.one_atom || self.pre_args > 0 { return false; }
                if self.pop_auto_to(|f| matches!(f, Frame::AwaitingAssign { .. })) {
                    let Some(Frame::AwaitingAssign { is_decl, do_arrow, .. }) = self.frames.pop() else { unreachable!() };
                    if is_decl && self.stmt_col == 0 && !rem[2..].trim().is_empty() { self.stmt_col = tok_col + 2 + lead_ws_cols(&rem[2..]); }
                    self.enter_let_rhs(is_decl, do_arrow, true, None);
                    rem = &rem[2..]; continue;
                }
                if self.can_reassign_arrow && matches!(self.frames.last(), Some(Frame::DoSeq { col: Some(_), .. })) {
                    self.can_reassign_arrow = false; self.reassign_pat = false; self.do_lead = false; self.capped = true; rem = &rem[2..]; self.mode = ExprMode::Need; self.can_end = true; continue;
                }
                return false;
            }
            if let Some(r) = rem.strip_prefix("<-").filter(|r| !r.starts_with('-')).or_else(|| rem.strip_prefix('←')) {
                if self.one_atom || self.pre_args > 0 { return false; }
                if self.pop_auto_to(|f| matches!(f, Frame::AwaitingAssign { allow_arrow: true, .. })) {
                    let Some(Frame::AwaitingAssign { is_decl, do_arrow, bar_col, .. }) = self.frames.pop() else { unreachable!() };
                    self.enter_let_rhs(is_decl, do_arrow, false, bar_col);
                    rem = r; continue;
                }
                let Some(&Frame::DoSeq { col: Some(sc), .. }) = self.frames.last().filter(|_| self.can_reassign_arrow) else { return false };
                let pat = std::mem::replace(&mut self.reassign_pat, false);
                self.can_reassign_arrow = false; if pat { self.set_enclosing_do_bar(Some(sc)); } self.do_lead = true; self.capped = true; rem = r; self.mode = ExprMode::Need; self.can_end = true; continue;
            }
            if let Some(r) = strip_bin_op(rem).filter(|_| !rem.starts_with("~m") || had_ws) {
                if rem.starts_with(':') && !rem.starts_with("::") {
                    if let Some(Frame::Forall { seen_colon }) = self.frames.last_mut() { *seen_colon = true; }
                } else {
                    self.can_reassign_arrow = false;
                }
                self.capped = true; rem = r; self.mode = ExprMode::Need; self.can_end = true; continue;
            }
            return false;
        }
        !(self.pre_args > 0 || self.one_atom || (self.mode == ExprMode::Need && !self.can_end)) && { if self.mode == ExprMode::Need && self.bare_return { self.mode = ExprMode::NoArg; self.bare_return = false; } true }
    }
    pub(super) fn is_complete(&self) -> bool {
        !self.pending_do && !self.acc.is_empty() && self.delim_stack.is_empty() && !self.in_str && self.hdr.is_none() && self.pre_args == 0 && !self.one_atom && self.mode != ExprMode::Need && self.frames.iter().all(|f| f.auto_close()) && !has_open_block(&self.acc) && !has_trailing_op(&self.acc)
    }
    pub(super) fn from_rhs(rhs_raw: &str, lead_col: usize, line_indent: usize, min_col: usize, decl_val_do: bool, lake_dsl_open: bool) -> Option<Option<Self>> {
        let (ws, rhs) = (lead_ws_cols(rhs_raw), rhs_raw.trim()); if rhs.is_empty() { return (!decl_val_do).then_some(None); }
        let (tok_col, scol) = (lead_col + ws, if line_indent > 0 { line_indent } else { lead_col + ws });
        let mut es = Self::empty(min_col, scol, decl_val_do, lake_dsl_open);
        if rhs == "do" { es.pending_do = true; es.stmt_col = tok_col; return Some(Some(es)); }
        if let Some(rest) = rhs.strip_prefix("do").filter(|r| r.starts_with(|c: char| c.is_whitespace() || c == '{')) {
            let (r_ws, body) = (lead_ws_cols(rest), rest.trim_start());
            es.frames.push(Frame::DoSeq { col: None, bar_col: None }); es.do_lead = true; es.can_reassign_arrow = true; es.capped = true;
            return es.scan_tokens(body, tok_col + 2 + r_ws, body, false, true).then(|| { es.acc = body.to_string(); Some(es) });
        }
        (!decl_val_do && es.scan_tokens(rhs, tok_col, rhs, false, true)).then(|| { es.acc = rhs.to_string(); Some(es) })
    }
    fn push_acc(&mut self, chunk: &str) {
        if !self.acc.is_empty() { self.acc.push(' '); }
        self.acc.push_str(chunk);
    }
    fn step_open_delim_line(&mut self, chunk: &str, indent: usize) -> bool {
        if self.in_str && !chunk.starts_with('"') { return false; }
        let Some(opt_z) = step_until_closed(&mut self.delim_stack, &mut self.in_str, chunk) else { return false };
        let Some(z) = opt_z else { self.push_acc(chunk); return true; };
        let (rest, mut tail) = (&chunk[z..], &chunk[z..]);
        match self.delim_kind {
            DelimKind::Hdr => return self.scan_hdr(rest, indent + char_col(&chunk[..z]), rest) && { self.push_acc(chunk); true },
            DelimKind::DoBrace { top_decl_do } => { if top_decl_do && !rest.trim().is_empty() { return false; } self.finish_atom(false); if top_decl_do { self.push_acc(chunk); return true; } }
            DelimKind::IdxSfx => { let r = if rest.starts_with('?') || (rest.starts_with('!') && !rest.starts_with("!=")) { &rest[1..] } else { rest }; let Some(rp) = consume_proj_chain(r) else { return false }; tail = rp; }
            DelimKind::Atom => { let Some(rp) = consume_proj_chain(rest) else { return false }; if !self.in_do_scope() { self.stmt_col = indent; } self.finish_atom(false); tail = rp; }
        }
        let rem = tail.trim_start(); if rem.is_empty() { self.push_acc(chunk); return true; }
        let tcol = indent + (char_col(chunk) - char_col(rem));
        !self.decl_val_do && (starts_with_cont_op(rem) || self.frame_expects_kw(rem, tcol))
            && self.scan_tokens(rem, tcol, rem, false, false) && { self.push_acc(chunk); true }
    }
    pub(super) fn advance_col0(&mut self, trimmed: &str) -> bool { self.try_advance(trimmed, 0) }
    pub(super) fn advance_indented(&mut self, chunk: &str, indent: usize) -> bool { indent > 0 && self.try_advance(chunk, indent) }
    fn try_advance(&mut self, chunk: &str, indent: usize) -> bool { let mut next = self.clone(); next.advance_line(chunk, indent) && { *self = next; true } }
    fn advance_line(&mut self, chunk: &str, indent: usize) -> bool {
        if self.pending_do {
            if indent == 0 || indent <= self.min_col { return false; }
            self.pending_do = false; self.frames.push(Frame::DoSeq { col: None, bar_col: None }); self.do_lead = true; self.can_reassign_arrow = true; self.capped = true; self.stmt_col = indent;
            return self.scan_tokens(chunk, indent, chunk, false, true) && { self.acc = chunk.to_string(); true };
        }
        if !self.delim_stack.is_empty() || self.in_str { return (indent == 0 || indent >= self.min_col) && self.step_open_delim_line(chunk, indent); }
        if if indent == 0 { self.acc.is_empty() || self.decl_val_do || chunk.starts_with([']', ')', '}', '⟩']) } else { indent < self.min_col || (indent == self.min_col && !starts_with_cont_op(chunk)) } { return false; }
        let (is_bar, first_w) = (is_arm_lead(chunk), first_kw_token(chunk));
        if self.hdr.is_some() {
            if matches!(self.hdr, Some(Hdr::By)) && indent == 0 { return false; }
            if indent > 0 {
                if !matches!(self.hdr, Some(Hdr::By)) && self.innermost_do_col().is_some_and(|sc| indent < sc) { return false; }
                if matches!(self.hdr, Some(Hdr::Fun { saw_tok: false })) && is_bar {
                    self.hdr = None; self.frames.push(Frame::Match { is_do: false, with_seen: true, arm_col: Some(indent), has_arm: false });
                    self.mode = ExprMode::Need; self.can_end = false; self.stmt_col = indent;
                    return self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true };
                }
            }
            return self.scan_hdr(chunk, indent, chunk) && { self.push_acc(chunk); true };
        }
        if indent == 0 && !matches!(self.frames.last(), Some(Frame::ExactTerm)) && (has_trailing_op(&self.acc) || has_open_block(&self.acc)) { return false; }
        if self.mode == ExprMode::Need {
            if indent == 0 { if !matches!(self.frames.last(), Some(Frame::Forall { seen_colon: false } | Frame::ShowRhs | Frame::ExactTerm)) { return false; } }
            else {
                if !matches!(self.frames.last(), Some(Frame::DoSeq { col: None, .. })) && self.innermost_do_col().is_some_and(|sc| indent < sc) { return false; }
                let n = self.frames.len();
                if let Some(&Frame::Match { with_seen: true, has_arm, arm_col, .. }) = self.frames.last() { if (!has_arm && !is_bar) || (has_arm && arm_col.is_some_and(|ac| indent < ac)) { return false; } }
                else if n >= 2 && matches!(self.frames[n - 1], Frame::DoSeq { col: None, .. }) && matches!(self.frames[n - 2], Frame::Match { arm_col: Some(ac), has_arm: true, .. } if indent < ac) { return false; }
                if !self.in_do_scope() { self.stmt_col = indent; }
            }
            return self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true };
        }
        let assign_or_arrow_cont = (chunk.starts_with(":=") || chunk.starts_with('←') || (chunk.starts_with("<-") && !chunk.starts_with("<--")))
            && self.is_op_cont_expected(chunk, indent)
            && (!matches!(self.frames.last(), Some(Frame::DoSeq { col: Some(_), .. })) || (indent > 0 && indent > self.stmt_col));
        if starts_with_cont_op(chunk) || assign_or_arrow_cont || (chunk.starts_with(',') && self.is_op_cont_expected(chunk, indent)) || (indent > 0 && is_bar && self.is_op_cont_expected(chunk, indent)) {
            while matches!(self.frames.last(), Some(Frame::DoSeq { col: Some(sc), .. }) if indent < *sc || indent == 0) { self.frames.pop(); }
            return self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true };
        }
        if matches!(self.frames.last(), Some(Frame::Forall { seen_colon: false })) && !chunk.starts_with(',') {
            return (indent == 0 || !self.innermost_do_col().is_some_and(|sc| indent < sc)) && self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true };
        }
        if indent > 0 && self.can_app() && !is_bar && !self.frame_expects_kw(chunk, indent) && indent > self.stmt_col && !matches!(self.frames.last(), Some(Frame::OptSemi { col: oc }) if indent <= *oc) && self.innermost_do_col().is_none_or(|sc| indent > sc) {
            return self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true };
        }
        loop {
            let Some(&top) = self.frames.last() else { return false };
            match top {
                Frame::LetRec => { self.frames.pop(); }
                Frame::DoSeq { col: Some(sc), .. } => {
                    if indent == 0 || indent < sc { self.frames.pop(); continue; }
                    if indent > sc { return false; }
                    let n = self.frames.len();
                    if n >= 2 && (match self.frames[n - 2] { Frame::DoIf { col: ic, has_then: true } => first_w == "else" && indent >= ic, Frame::Try { in_finally: false } => matches!(first_w, "catch" | "finally"), Frame::Repeat => first_w == "until", Frame::Match { with_seen: true, arm_col: Some(ac), .. } => is_bar && indent == ac, _ => false } || (first_w == "in" && self.peek_auto_to(|f| matches!(f, Frame::OptSemi { .. })))) { self.frames.pop(); continue; }
                    if let Some(Frame::DoSeq { bar_col, .. }) = self.frames.last_mut() { *bar_col = None; }
                    self.stmt_col = indent; self.mode = ExprMode::Need; self.can_end = false; self.capped = false; self.do_lead = true; self.can_reassign_arrow = true; self.reassign_pat = false; break;
                }
                Frame::DoIf { col: ic, has_then } => if !has_then { if indent > 0 && first_w == "then" { break; } return false; } else if indent > 0 && first_w == "else" && indent >= ic { break; } else { self.frames.pop(); },
                Frame::TermIf { has_then } => if first_w == (if has_then { "else" } else { "then" }) { break; } else { return false; },
                Frame::Match { with_seen, arm_col, has_arm, .. } => {
                    if !with_seen { if first_w == "with" { break; } return false; }
                    if indent > 0 && is_bar {
                        match arm_col {
                            None => { if let Some(Frame::Match { arm_col: s, .. }) = self.frames.last_mut() { *s = Some(indent); } self.mode = ExprMode::Need; self.can_end = false; self.stmt_col = indent; break; }
                            Some(ac) if indent == ac => { self.stmt_col = indent; break; }
                            Some(ac) if indent < ac && has_arm => { self.frames.pop(); continue; }
                            _ => return false,
                        }
                    }
                    if !is_bar && has_arm { self.frames.pop(); continue; } else { return false; }
                }
                Frame::Try { in_finally } => if !in_finally && matches!(first_w, "catch" | "finally") { break; } else { self.frames.pop(); },
                Frame::Repeat => if first_w == "until" { break; } else { self.frames.pop(); },
                Frame::OptSemi { col: oc } => {
                    if first_w == "in" {
                        self.frames.pop(); self.capped = true; self.do_lead = false; self.can_reassign_arrow = false;
                        if chunk == "in" { self.mode = ExprMode::Need; self.can_end = true; self.push_acc("in"); return true; }
                        let (body, bcol) = (chunk[2..].trim_start(), indent + 2 + lead_ws_cols(&chunk[2..])); self.stmt_col = indent; self.mode = ExprMode::Need; self.can_end = false;
                        return self.scan_tokens(body, bcol, body, false, true) && { self.push_acc(chunk); true };
                    }
                    if indent <= oc && !is_bar && !matches!(first_w, "then" | "else" | "with" | "catch" | "finally" | "until" | "from") {
                        self.frames.pop(); self.capped = true; self.mode = ExprMode::Need; self.can_end = false; self.do_lead = false; self.can_reassign_arrow = false; self.stmt_col = indent; break;
                    }
                    return false;
                }
                Frame::ShowRhs if matches!(first_w, "from" | "by") => break, Frame::For { has_in: false } if first_w == "in" => break, Frame::For { has_in: true } | Frame::LoopDo if first_w == "do" => break, _ => return false,
            }
        }
        self.scan_tokens(chunk, indent, chunk, false, true) && { self.push_acc(chunk); true }
    }
}
#[derive(Clone, PartialEq, Eq)]
pub(super) enum RequirePhase { State(u8), InWith(Option<ExprState>) }
impl RequirePhase {
    pub(super) fn is_complete(&self) -> bool { match self { Self::State(s) => matches!(*s, 1 | 2 | 4 | 7 | 11 | 13 | 15), Self::InWith(Some(e)) => e.is_complete(), Self::InWith(None) => false } }
    pub(super) fn advance(&mut self, chunk: &str, base_col: usize, indent: usize) -> bool {
        let Self::State(mut st) = (match self { Self::InWith(Some(es)) => return es.advance_indented(chunk, indent), Self::InWith(slot @ None) => return indent > 0 && ExprState::from_rhs(chunk, indent, indent, 0, false, true).flatten().map(|es| *slot = Some(es)).is_some(), Self::State(s) => Self::State(*s) }) else { unreachable!() };
        let (bytes, mut pos) = (chunk.as_bytes(), 0usize);
        while pos < bytes.len() {
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() { pos += 1; }
            if pos >= bytes.len() { break; }
            let b = bytes[pos];
            if b == b'/' { pos += 1; st = match st { 1 => 3, 11 | 13 | 15 => 14, _ => return false }; }
            else if b == b'@' { pos += 1; st = match st { 1 | 2 | 4 => 5, 11 => 12, _ => return false }; }
            else if b == b'"' || chunk[pos..].starts_with("v!\"") || chunk[pos..].starts_with('«') || matches!(b, b'(' | b'[' | b'{') || chunk[pos..].starts_with("#[") {
                let kind = if b == b'"' { 0 } else if chunk[pos..].starts_with("v!\"") { 1 } else if chunk[pos..].starts_with('«') { 2 } else { 3 };
                let end = match kind {
                    0 | 1 => { let mut p = pos + if kind == 1 { 3 } else { 1 }; while p < bytes.len() && bytes[p] != b'"' { p += if bytes[p] == b'\\' { 2 } else { 1 }; } (p < bytes.len()).then(|| p + 1) }
                    2 => chunk[pos + '«'.len_utf8()..].find('»').map(|e| pos + '«'.len_utf8() + e + '»'.len_utf8()),
                    _ => chunk[pos..].char_indices().find_map(|(o, ch)| (matches!(ch, ')' | ']' | '}' | '⟩') && expr_state(&chunk[pos..pos + o + ch.len_utf8()]) == Some((0, false))).then_some(pos + o + ch.len_utf8())),
                };
                let Some(e) = end else { return false };
                pos = e;
                st = match (st, kind) { (0, 0) => 1, (0, 2) => 2, (3, 0 | 2) => 4, (5 | 6, _) => 7, (9, _) if kind != 1 => 11, (8 | 10 | 14, _) if kind != 1 => 15, (12, _) if kind != 1 => 13, _ => return false };
            } else if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'\'' | b'.' | b'`') {
                let start = pos;
                while pos < bytes.len() && (bytes[pos].is_ascii_alphanumeric() || matches!(bytes[pos], b'_' | b'-' | b'\'' | b'.' | b'`')) { pos += 1; }
                let w = &chunk[start..pos];
                if w == "where" { return false; }
                if w == "with" && matches!(st, 1 | 2 | 4 | 7 | 11 | 13 | 15) {
                    let Some(opt_es) = ExprState::from_rhs(&chunk[pos..], base_col + char_col(&chunk[..pos]), indent, 0, false, true) else { return false };
                    *self = Self::InWith(opt_es); return true;
                }
                st = match (st, w) { (1 | 2 | 4 | 7, "from") => 8, (5, "git") => 6, (8, "git") => 9, (8, "copy") => 10, (0, _) => 2, (3, _) => 4, (5 | 6, _) => 7, (9, _) => 11, (8 | 10 | 14, _) => 15, (12, _) => 13, _ => return false };
            } else { return false; }
        }
        *self = Self::State(st); true
    }
}
#[derive(Clone, PartialEq, Eq)]
pub(super) enum CustomBody { Sig { delim: Vec<char>, in_str: bool, is_hook: bool, allow_type: bool, dsl: bool }, Expr(Option<ExprState>, bool) }
impl CustomBody {
    pub(super) fn is_complete(&self) -> bool { matches!(self, Self::Expr(Some(e), _) if e.is_complete()) }
    fn scan_sig_step(chunk: &str, base_col: usize, line_indent: usize, delim: &mut Vec<char>, in_str: &mut bool, is_hook: bool, allow_type: bool, dsl: bool, allow_univ: bool) -> Option<Option<Self>> {
        let mut rem = chunk;
        if !delim.is_empty() || *in_str {
            if *in_str && !chunk.starts_with('"') { return None; }
            let Some(z) = step_until_closed(delim, in_str, chunk)? else { return Some(None) };
            rem = &chunk[z..];
        }
        let mut first_tok = allow_univ;
        while !rem.is_empty() {
            rem = rem.trim_start(); if rem.is_empty() { break; }
            let tok_col = base_col + char_col(&chunk[..chunk.len() - rem.len()]);
            if first_tok && rem.starts_with(".{") {
                first_tok = false; delim.push('{');
                let Some(z) = step_until_closed(delim, in_str, &rem[2..])? else { return Some(None) };
                rem = &rem[2 + z..]; continue;
            }
            first_tok = false;
            if rem.starts_with(":=") { return ExprState::from_rhs(&rem[2..], tok_col + 2, line_indent, 0, false, dsl).map(|e| Some(Self::Expr(e, dsl))); }
            if allow_type && rem.starts_with(':') && !rem.starts_with("::") {
                let mut es = ExprState::empty(0, line_indent, false, dsl);
                es.frames.push(Frame::AwaitingAssign { is_decl: true, allow_arrow: false, do_arrow: false, allow_eqns: false, bar_col: None });
                es.can_end = true; let (r_ws, rt) = (lead_ws_cols(&rem[1..]), rem[1..].trim_start());
                if !rt.is_empty() { if !es.scan_tokens(rt, tok_col + 1 + r_ws, rt, false, true) { return None; } es.acc = rt.to_string(); }
                return Some(Some(Self::Expr(Some(es), dsl)));
            }
            if is_hook && rem.strip_prefix("do").is_some_and(|r| r.is_empty() || r.starts_with(|c: char| c.is_whitespace() || c == '{')) {
                return ExprState::from_rhs(rem, tok_col, line_indent, 0, true, dsl).map(|e| Some(Self::Expr(e, dsl)));
            }
            let c = rem.chars().next().unwrap();
            if matches!(c, '(' | '[' | '{' | '⦃') {
                delim.push(c); let Some(z) = step_until_closed(delim, in_str, &rem[c.len_utf8()..])? else { return Some(None) };
                rem = &rem[c.len_utf8() + z..]; continue;
            }
            if c == '?' { rem = &rem[1 + rem[1..].find(|d: char| !is_lean_id_rest(d)).unwrap_or(rem.len() - 1)..]; continue; }
            let n = scan_lean_ident_core(rem)?; let tok = &rem[..n];
            if tok.contains('.') || (!tok.contains('«') && (matches!(tok, "where" | "let" | "have" | "fun" | "if" | "then" | "else" | "match" | "with" | "by" | "do" | "in" | "for" | "return" | "try" | "catch" | "finally") || is_active_lean_cmd(tok, dsl))) { return None; }
            rem = &rem[n..];
        }
        Some(None)
    }
    pub(super) fn from_sig_tail(sig_tail: &str, tail_col: usize, is_hook: bool, allow_type: bool, dsl: bool) -> Option<Self> {
        let (mut delim, mut in_str) = (Vec::new(), false);
        Some(Self::scan_sig_step(sig_tail, tail_col, 0, &mut delim, &mut in_str, is_hook, allow_type, dsl, true)?.unwrap_or(Self::Sig { delim, in_str, is_hook, allow_type, dsl }))
    }
    pub(super) fn advance_col0_continuation(&mut self, trimmed: &str) -> bool { if let Self::Expr(Some(e), _) = self { e.advance_col0(trimmed) } else { false } }
    pub(super) fn advance_indented(&mut self, trimmed: &str, indent: usize) -> bool {
        match self {
            Self::Sig { delim, in_str, is_hook, allow_type, dsl } => {
                let (hook, allow_ty, d, mut nd, mut ns) = (*is_hook, *allow_type, *dsl, delim.clone(), *in_str);
                let sig_ok = |s: &str| { let r = s.trim_start(); r.is_empty() || r.starts_with(['(', '[', '{', '⦃', ':']) || (hook && r.strip_prefix("do").is_some_and(|x| x.is_empty() || x.starts_with(|c: char| c.is_whitespace() || c == '{'))) };
                if nd.is_empty() && !ns && !sig_ok(trimmed) { return false; }
                if (!nd.is_empty() || ns) && ((ns && !trimmed.starts_with('"')) || step_until_closed(&mut nd.clone(), &mut { ns }, trimmed).is_none_or(|fz| fz.is_some_and(|z| !sig_ok(&trimmed[z..])))) { return false; }
                let Some(res) = Self::scan_sig_step(trimmed, indent, indent, &mut nd, &mut ns, hook, allow_ty, d, false) else { return false };
                if let Some(done) = res { *self = done; } else { *delim = nd; *in_str = ns; }
                true
            }
            Self::Expr(slot @ None, dsl) => { let d = *dsl; indent > 0 && ExprState::from_rhs(trimmed, indent, indent, 0, false, d).flatten().map(|es| *slot = Some(es)).is_some() }
            Self::Expr(Some(es), _) => es.advance_indented(trimmed, indent),
        }
    }
}
/// Option keys a package may set (with or without the `weak.` prefix), via `leanOptions` or
/// `-D` flags. An allowlist, so no lakefile, however it is parsed, can reach options that weaken
/// checking (`debug.skipKernelTC`, `debug.*AsSorry`), run programs (`sat.solver`) or write
/// files (`trace.profiler.output`). `warn.sorry` may only be `true` and `debug.skipKernelTC`
/// only `false`; both are forced on every compile anyway.
pub(super) fn is_allowed_lean_option(key: &LeanName, value: &LeanOptionValue) -> bool {
    if key.0.is_empty()
        || key.is_inaccessible_user_name()
        || key.has_macro_scopes()
        || key.maybe_pseudo_syntax()
        || key.0.iter().any(|p| match p {
            LeanNamePart::Str(s) => {
                s.is_empty() || s.contains('»') || s.chars().any(char::is_control)
            }
            LeanNamePart::Num(_) => false,
        })
    {
        return false;
    }
    if let LeanOptionValue::Str(s) = value {
        if s.is_empty() || s.chars().any(char::is_control) {
            return false;
        }
    }
    let rem = match key.0.as_slice() {
        [LeanNamePart::Str(w), rest @ ..] if w == "weak" && !rest.is_empty() => rest,
        other => other,
    };
    let str_parts: Option<Vec<&str>> = rem
        .iter()
        .map(|p| match p {
            LeanNamePart::Str(s) => Some(s.as_str()),
            LeanNamePart::Num(_) => None,
        })
        .collect();
    if let Some(sp) = str_parts.as_deref() {
        match sp {
            ["warn", "sorry"] => return matches!(value, LeanOptionValue::Bool(true)),
            ["debug", "skipKernelTC"] => return matches!(value, LeanOptionValue::Bool(false)),
            // Selects the docstring format (Verso vs Markdown): elaboration of docstrings only,
            // never what the kernel checks or the `sorry` warning (teorth/analysis, Lean templates).
            ["doc", "verso"] => return matches!(value, LeanOptionValue::Bool(_)),
            // Not `pp.*` in general: `pp.all`, `pp.raw`, `pp.maxSteps`, ... change how the
            // `declaration uses 'sorry'` warning prints.
            ["pp", "unicode", "fun"]
            | ["pp", "mvars", "anonymous"]
            | ["autoImplicit"]
            | ["relaxedAutoImplicit"]
            | ["maxHeartbeats"]
            | ["maxRecDepth"]
            | ["maxSynthPendingDepth"]
            | ["synthInstance", "maxHeartbeats"]
            | ["synthInstance", "maxSize"]
            | ["warningAsError"]
            | ["exponentiation", "threshold"] => return true,
            _ => {}
        }
    }
    matches!(
        rem,
        [LeanNamePart::Str(ns), _, ..]
            if matches!(ns.as_str(), "linter" | "backward" | "experimental")
    )
}

/// Strict allowlist check for Lean compiler flags configured in `moreLeanArgs` / `weakLeanArgs`.
/// Rejects attached short flags (`-ofoo`, `-cfoo`, `-Rfoo`, `-ifoo`), long-option prefixes (`--plug`,
/// `--load-dyn`), `--run`, `--bc`, `--stdin`, and positional arguments.
pub fn is_allowed_lean_arg(arg: &str) -> bool {
    // Checked exactly as passed on: callers hand `arg` itself to Lean and setup.json.
    let t = arg;
    if t.is_empty() || t != t.trim() || !t.starts_with('-') || t.chars().any(char::is_control) {
        return false;
    }
    if let Some(kv) = t.strip_prefix("-D") {
        let Some((k, v)) = kv.split_once('=') else {
            return false;
        };
        if k.is_empty() || v.is_empty() || v.chars().any(char::is_control) {
            return false;
        }
        let Ok(name) = LeanName::from_str_to_name(k) else {
            return false;
        };
        if name.to_lean_string() != k {
            return false;
        }
        let val = if v == "true" {
            LeanOptionValue::Bool(true)
        } else if v == "false" {
            LeanOptionValue::Bool(false)
        } else if is_canonical_nat(v) {
            let Ok(n) = v.parse::<u64>() else {
                return false;
            };
            LeanOptionValue::Nat(n)
        } else if v.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        } else {
            LeanOptionValue::Str(v.to_string())
        };
        return is_allowed_lean_option(&name, &val);
    }
    if let Some(num) = t
        .strip_prefix("-j")
        .or_else(|| t.strip_prefix("--threads="))
    {
        return num
            .parse::<u32>()
            .map(|n| (1..=64).contains(&n))
            .unwrap_or(false);
    }
    if let Some(num) = t.strip_prefix("--tstack=") {
        return num
            .parse::<u64>()
            .map(|n| (1..=1_048_576).contains(&n))
            .unwrap_or(false);
    }
    matches!(t, "--json" | "-q" | "--quiet")
}

/// Fail closed at request/process boundaries using the static Lake argument policy.
/// Validate before filtering output-format flags or looking up cached verification results.
pub fn validate_lean_args(args: impl IntoIterator<Item = impl AsRef<str>>) -> Result<()> {
    let args: Vec<String> = args
        .into_iter()
        .map(|arg| arg.as_ref().to_string())
        .collect();
    validate_effective_lean_args(&args)
        .map(drop)
        .map_err(|error| anyhow::anyhow!("{error:#}: fail-closed static Lake config gate"))
}

/// Filter and normalize Lean compiler flags via `is_allowed_lean_arg`, dropping output-format
/// flags (`--json`, `-q`, `--quiet`): they never change elaboration, and callers that parse
/// plain-text `lean` output (`#print axioms`, determinism checks) must not receive them.
pub fn filter_allowed_lean_args<I, S>(args: I) -> Vec<String>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    args.into_iter()
        .map(|s| s.as_ref().trim().to_string())
        .filter(|s| is_allowed_lean_arg(s) && !matches!(s.as_str(), "--json" | "-q" | "--quiet"))
        .collect()
}

/// Validate effective compiler options before any cache lookup or verification.
/// Output-format flags are not effective options: silently dropping them would alias an
/// invalid request with the legacy empty-option namespace.
pub fn validate_effective_lean_args(args: &[String]) -> Result<Vec<String>> {
    args.iter()
        .map(|arg| {
            let arg = arg.as_str();
            anyhow::ensure!(
                is_allowed_lean_arg(arg) && !matches!(arg, "--json" | "-q" | "--quiet"),
                "Unsupported effective Lean compiler flag `{arg}`"
            );
            Ok(arg.to_string())
        })
        .collect()
}

/// Validate and digest effective options; only truly empty input has the legacy identity.
pub fn compute_lean_args_digest(args: &[String]) -> Result<Option<String>> {
    Ok(effective_lean_args_digest(&validate_effective_lean_args(
        args,
    )?))
}

/// Hash an already validated effective option list without filtering. Infallible key
/// constructors use this after boundary validation; no nonempty list aliases empty options.
pub(crate) fn effective_lean_args_digest(args: &[String]) -> Option<String> {
    if args.is_empty() {
        return None;
    }
    let mut h = blake3::Hasher::new();
    h.update(b"lean-args-v1:");
    for (idx, a) in args.iter().enumerate() {
        if idx > 0 {
            h.update(b"\n");
        }
        h.update(a.as_bytes());
    }
    Some(h.finalize().to_hex()[..24].to_string())
}

/// Flatten weak-then-strong Lake args into filtered CLI argv order (matching Lean's setup/CLI
/// precedence where strong args come after weak args and override matching `-D` keys).
pub fn compose_flat_filtered_args(weak_args: &[String], strong_args: &[String]) -> Vec<String> {
    filter_allowed_lean_args(
        weak_args
            .iter()
            .chain(strong_args)
            .map(|a| verification_lake_arg(a)),
    )
}

// Preserve Lake's raw configuration for trace comparison; strengthen only compiler inputs.
pub(super) fn verification_lake_arg(arg: &str) -> &str {
    match arg {
        "-Dwarn.sorry=false" => "-Dwarn.sorry=true",
        "-Dweak.warn.sorry=false" => "-Dweak.warn.sorry=true",
        _ => arg,
    }
}

pub(super) fn verification_lake_option(key: &LeanName, value: &LeanOptionValue) -> LeanOptionValue {
    if matches!(
        key.to_lean_string().as_str(),
        "warn.sorry" | "weak.warn.sorry"
    ) && matches!(value, LeanOptionValue::Bool(false))
    {
        LeanOptionValue::Bool(true)
    } else {
        value.clone()
    }
}

pub(super) fn compose_flat_filtered_args_with_options(
    weak_args: &[String],
    strong_args: &[String],
    lean_options: &LeanOptionsMap,
) -> Vec<String> {
    let opt_flags: Vec<String> = lean_options
        .iter()
        .map(|(k, v)| {
            format!(
                "-D{}={}",
                k.to_lean_string(),
                verification_lake_option(k, v).raw_cli_value()
            )
        })
        .collect();
    filter_allowed_lean_args(
        weak_args
            .iter()
            .chain(strong_args)
            .chain(&opt_flags)
            .map(|a| verification_lake_arg(a)),
    )
}

/// Resolve filtered package-level Lean compiler flags from `pkg`.
pub fn package_default_lean_args(pkg: &PackageConfig) -> Vec<String> {
    let (opts, strong, weak) = compose_effective_args(pkg, &LeanOptionsMap::new(), &[], &[]);
    compose_flat_filtered_args_with_options(&weak, &strong, &opts)
}

/// Resolve filtered effective Lean compiler flags for a specific `.lean` file in `pkg`: the
/// target Lake would build it with (`resolve_module_in_package`, i.e. Lake's `findModule?`),
/// falling back to package-level flags for files no target owns.
pub fn resolve_file_lean_args_in_package(pkg: &PackageConfig, file_path: &Path) -> Vec<String> {
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let canon_root = canon(&pkg.pkg_root);
    let canon_file = canon(&canon_root.join(file_path));
    let pkg_src_base = canon_root.join(&pkg.src_dir);
    let src_roots = pkg
        .libs
        .iter()
        .map(|l| l.src_dir.as_ref())
        .chain(pkg.exes.iter().map(|e| e.src_dir.as_ref()))
        .map(|sd| canon(&sd.map_or_else(|| pkg_src_base.clone(), |sd| pkg_src_base.join(sd))));
    for src_root in src_roots {
        let Ok(rel) = canon_file.strip_prefix(&src_root) else {
            continue;
        };
        let mod_name = format_lean_module_name_from_parts(
            rel.with_extension("")
                .components()
                .filter_map(|c| c.as_os_str().to_str()),
        );
        if let Some(spec) = resolve_module_in_package(pkg, true, &mod_name) {
            if canon(&spec.src_path) == canon_file {
                return compose_flat_filtered_args_with_options(
                    &spec.weak_args,
                    &spec.strong_args,
                    &spec.lean_options,
                );
            }
        }
    }
    package_default_lean_args(pkg)
}

/// The workspace root package, parsed as the root like `resolve_project_config` does (#819: in
/// dependency mode the root-only relaxations of #810 did not apply). Absence of a Lake config is
/// allowed for standalone files; invalid configs are errors.
pub(crate) fn optional_package_config(project_dir: &Path) -> Result<Option<PackageConfig>> {
    if !project_dir.join("lakefile.toml").try_exists()?
        && !project_dir.join("lakefile.lean").try_exists()?
    {
        return Ok(None);
    }
    resolve_package_config(project_dir, true)
        .with_context(|| {
            format!(
                "Failed to resolve Lean options in {}",
                project_dir.display()
            )
        })
        .map(Some)
}

/// Resolve effective Lake options, propagating configuration errors before cache lookup.
/// A directory without Lake configuration has genuinely empty options.
pub fn try_resolve_lean_args_for_path(
    project_dir: &Path,
    file_path: Option<&Path>,
) -> Result<Vec<String>> {
    let Some(pkg) = optional_package_config(project_dir)? else {
        return Ok(Vec::new());
    };
    Ok(match file_path {
        Some(fp) => resolve_file_lean_args_in_package(&pkg, fp),
        None => package_default_lean_args(&pkg),
    })
}

/// An explicit empty `globs` selects no modules in Lake, but an empty list here means "use the
/// default", so it fails closed.
pub(super) fn nonempty<T>(v: Vec<T>, field: &str) -> Result<Vec<T>> {
    if v.is_empty() {
        anyhow::bail!("Unsupported empty `{}` (selects no modules in Lake)", field);
    }
    Ok(v)
}

/// `roots = []` is fine next to explicit `globs` (Lake builds the globs); without them Lake
/// selects no modules while the defaults here would pick the library name, so it fails closed.
pub(super) fn check_empty_roots(pkg: &PackageConfig, empty_roots: &BTreeSet<usize>) -> Result<()> {
    for &i in empty_roots {
        if pkg.libs.get(i).is_some_and(|lib| lib.globs.is_empty()) {
            anyhow::bail!(
                "Unsupported empty `roots` without `globs` on `{}` (selects no modules in Lake)",
                pkg.libs[i].name
            );
        }
    }
    Ok(())
}

/// A Lake file input may only read inside its own package: an absolute path or a `..` component
/// would let a lakefile hash (and claim as a build input) files outside the checkout.
pub(super) fn checked_input_path(path: &Path) -> Result<PathBuf> {
    anyhow::ensure!(
        path.is_relative()
            && !path
                .components()
                .any(|c| c == std::path::Component::ParentDir),
        "Unsupported Lake input path `{}` (must be relative to the package root, without `..`): fail-closed static Lake config gate",
        path.display()
    );
    Ok(path.to_path_buf())
}

/// Fail closed on anything under an input path that is not a plain file inside the package.
///
/// Two host-side gates, both applied before any sandbox is entered, because both are ways for a
/// declared "input" to name bytes that no longer behave like a tracked file in the checkout:
///
/// - **Escaping symlinks.** `checked_input_path` rejects an escaping *declaration* (`..`, absolute),
///   but a symlink *inside* the tree can point anywhere. Lake would follow it; following it here
///   would hash bytes that no diff of the repository can report as changed, so the pr-verify
///   classifier could call a changed input "unchanged". Resolving to outside `pkg_root` is refused
///   rather than silently trusted. Every path is canonicalized, not just one whose leaf is a
///   symlink: a symlinked *directory* above the leaf escapes just as effectively, and `follow_links`
///   descent hides it, because the entry's own file type is then an ordinary file.
/// - **Non-regular files.** A FIFO, socket, or device node matching the filter cannot be hashed
///   reproducibly, and `fs::read` on a FIFO blocks forever. Lake quietly skips them, which would
///   let an input "contain" a file whose bytes are never in any digest. They are refused instead.
///
/// Both are deliberately stricter than Lake: they can only reject a configuration, never accept one
/// Lake would reject, and neither can trigger for an input made of ordinary files.
pub(crate) fn check_input_file_is_contained_regular_file(canon_pkg_root: &Path, path: &Path) -> Result<()> {
    let target = fs::canonicalize(path).with_context(|| {
        format!(
            "Lake input `{}` does not resolve: fail-closed static Lake config gate",
            path.display()
        )
    })?;
    anyhow::ensure!(
        target.starts_with(canon_pkg_root),
        "Lake input `{}` resolves to `{}`, outside the package root `{}`: fail-closed static Lake config gate",
        path.display(),
        target.display(),
        canon_pkg_root.display()
    );
    let meta =
        fs::metadata(&target).with_context(|| format!("Failed to stat {}", target.display()))?;
    anyhow::ensure!(
        meta.file_type().is_file(),
        "Lake input `{}` is not a regular file: fail-closed static Lake config gate",
        path.display()
    );
    Ok(())
}

/// BLAKE3 and Lake file hash of the files an `input_file` / `input_dir` selects, read like Lake's
/// `inputFile` / `inputDir`: a recursive walk of regular files kept by the extension filter,
/// ordered by full path like Lake's `qsort (toString · < toString ·)` -- compared as raw bytes,
/// which agrees with Lake's `String` order on every valid UTF-8 path and, unlike
/// `to_string_lossy`, cannot map two distinct paths onto one sort key.
/// `text := true` normalizes `\r\n` as Lake's `computeTextFileHash` does. The Lake hash of an
/// `input_dir` folds its files left-to-right from `Hash.nil`, matching `Job.collectArray`.
///
/// Unlike Lake, a symlink that leaves the package root and any non-regular file fail closed; see
/// [`check_input_file_is_contained_regular_file`].
///
/// Deliberately **not** memoized by `(path, len, mtime)`. One command resolves the project config
/// several times, so a cache would save real work, but these digests gate `.olean` reuse and a
/// stats-keyed cache is only sound here if it can be bypassed for untrusted input -- which is what
/// `load_project_stat_summary_cached` does, and why `ci-verify` re-reads sources in untrusted mode.
/// Trust is not plumbed through `resolve_package_config`, so there is nothing to bypass on, and a
/// same-length write with a restored mtime -- the poisoning the untrusted `ci-verify` test
/// simulates with `utimensat` -- would be served the cached hash inside one long-lived `serve` or
/// zygote process.
///
/// The repeated-work problem is solved one level up instead, by [`project_lake_inputs_tag`]'s
/// per-command memo: it is keyed on the project directory alone, with no `(len, mtime)` for a
/// restored timestamp to fool, and it is cleared at every command and request boundary. Nothing
/// that gates an `.olean` on a *stat* was reintroduced; this function still re-reads every byte
/// every time it runs.
pub(crate) fn hash_input_target(pkg_root: &Path, input: &InputTargetConfig) -> Result<(String, String)> {
    let root = pkg_root.join(checked_input_path(&input.path)?);
    let canon_pkg_root =
        canonicalize_dir_cached(pkg_root).unwrap_or_else(|| pkg_root.to_path_buf());
    let mut files = vec![root.clone()];
    if input.is_dir {
        anyhow::ensure!(root.is_dir(), "`{}` is not a directory", root.display());
        files.clear();
        for e in WalkDir::new(&root).follow_links(true) {
            let e = e?;
            let ext = e.path().extension();
            if !input.matches_extension(ext) {
                continue;
            }
            // A directory never carries bytes, so it is neither hashed nor refused; everything
            // else the filter selects must be a plain file inside the package.
            if e.file_type().is_dir() {
                continue;
            }
            check_input_file_is_contained_regular_file(&canon_pkg_root, e.path())?;
            files.push(e.into_path());
        }
        files.sort_by(|a, b| {
            a.as_os_str()
                .as_encoded_bytes()
                .cmp(b.as_os_str().as_encoded_bytes())
        });
    } else {
        check_input_file_is_contained_regular_file(&canon_pkg_root, &root)?;
    }
    let mut file_entries = Vec::with_capacity(files.len());
    for f in &files {
        let bytes = fs::read(f).with_context(|| format!("Failed to read {}", f.display()))?;
        let rel = f
            .strip_prefix(pkg_root)
            .unwrap_or(f)
            .as_os_str()
            .as_encoded_bytes();
        file_entries.push((rel, bytes));
    }
    hash_input_target_entries(
        input,
        file_entries
            .iter()
            .map(|(rel, bytes)| (*rel, bytes.as_slice())),
    )
}

pub(crate) fn hash_input_target_entries<'a, I>(
    input: &InputTargetConfig,
    entries: I,
) -> Result<(String, String)>
where
    I: IntoIterator<Item = (&'a [u8], &'a [u8])>,
{
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-lake-input-v1\n");
    let mut lake = LAKE_NIL_HASH;
    for (rel_path, bytes) in entries {
        let file_hash = if input.text {
            // Lake reads a text input with `IO.FS.readFile`, which rejects non-UTF-8 bytes.
            lake_hash_text(std::str::from_utf8(bytes).with_context(|| {
                format!(
                    "`{}` is not the UTF-8 text Lake expects",
                    String::from_utf8_lossy(rel_path)
                )
            })?)
        } else {
            lake_hash_bytes(bytes)
        };
        lake = if input.is_dir {
            lake_mix_hash(lake, file_hash)
        } else {
            file_hash
        };
        update_hasher_lp(&mut h, rel_path);
        update_hasher_lp(&mut h, bytes);
    }
    Ok((h.finalize().to_hex().to_string(), format!("{lake:016x}")))
}

/// A declared Lake input that cannot be hashed. Workspace-wide input digests fold every
/// package's inputs, so this never counts as an unimported dependency's refused config.
#[derive(Debug)]
pub(super) struct UnreadableLakeInput(String);
impl std::fmt::Display for UnreadableLakeInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(&self.0) }
}
impl std::error::Error for UnreadableLakeInput {}
pub(super) fn finalize_package_config(
    pkg: &mut PackageConfig,
    is_root_pkg: bool,
    config_path: &Path,
    raw_hash: &str,
    explicit_empty_roots: &BTreeSet<usize>,
    hash_inputs_from_disk: bool,
) -> Result<()> {
    let mut names = BTreeSet::new();
    for name in pkg.libs.iter().map(|l| l.name.clone())
        .chain(pkg.exes.iter().map(|e| e.name.clone()))
        .chain(pkg.extern_libs.iter().filter(|e| !e.name.is_empty()).flat_map(|e| [e.name.clone(), format!("{}.static", e.name)]))
        .chain(pkg.custom_targets.iter().cloned())
    {
        anyhow::ensure!(name.is_empty() || names.insert(name.clone()), "Duplicate Lake target `{name}` in {}", config_path.display());
    }
    for input in &pkg.inputs {
        if !input.name.is_empty() && !names.insert(input.name.clone()) {
            if is_root_pkg { let _ = c_abi::verify_static_lake_config(true, true, false, false); }
            anyhow::bail!("Duplicate Lake input target `{}` in {}: fail-closed static Lake config gate", input.name, config_path.display());
        }
    }
    // Two `lean_exe`s may share a `root` module in Lake (same module, different `exeName` or
    // link arguments), but turbo-lean resolves an executable by its root module, so the pair is
    // ambiguous here. The root package keeps the hard error; a dependency records the ambiguity
    // on both executables instead, so only building one of them fails closed rather than the
    // whole workspace resolve.
    let mut exe_roots: BTreeMap<String, usize> = BTreeMap::new();
    for i in 0..pkg.exes.len() {
        let root = if pkg.exes[i].root.is_empty() { pkg.exes[i].name.clone() } else { pkg.exes[i].root.clone() };
        if root.is_empty() {
            continue;
        }
        if let Some(&first) = exe_roots.get(&root) {
            let why = format!("Duplicate Lake executable root `{root}` in {}", config_path.display());
            anyhow::ensure!(!is_root_pkg, "{why}");
            unsupported_lake_field(&mut pkg.exes[first].unsupported, false, why.clone())?;
            unsupported_lake_field(&mut pkg.exes[i].unsupported, false, why)?;
        } else {
            exe_roots.insert(root, i);
        }
    }
    for (i, lib) in pkg.libs.iter_mut().enumerate() {
        // Lake's default `roots` is `#[name]`; an explicit `roots = []` stays empty.
        if lib.roots.is_empty() && !lib.name.is_empty() && !explicit_empty_roots.contains(&i) {
            lib.roots.push(lib.name.clone());
        }
        if lib.globs.is_empty() {
            lib.globs = lib.roots.iter().map(|r| GlobSpec::One(r.clone())).collect();
        }
        if lib.is_default_target && !pkg.default_targets.contains(&lib.name) {
            pkg.default_targets.push(lib.name.clone());
        }
    }
    for exe in &mut pkg.exes {
        if exe.root.is_empty() && !exe.name.is_empty() {
            exe.root = exe.name.clone();
        }
        if exe.is_default_target && !pkg.default_targets.contains(&exe.name) {
            pkg.default_targets.push(exe.name.clone());
        }
    }
    // A root target refused by `target_src_dir` fails closed once it is selected by default.
    // Checked after BOTH default-target loops above: with only `@[default_target] lean_exe`
    // entries, `default_targets` would otherwise still be empty here and a non-default refused
    // library would read as selected. Keyed on `src_dir_refused`, not the broader `unsupported`
    // record: this check backs exactly the `target_src_dir` tolerance, and any other recorded
    // field keeps its own gate.
    if is_root_pkg {
        let selected = |name: &str, is_def: bool| is_def || pkg.default_targets.is_empty() || pkg.default_targets.iter().any(|t| t == name);
        let libs = pkg.libs.iter().filter(|l| l.src_dir_refused).map(|l| (l.unsupported.as_ref(), selected(&l.name, l.is_default_target)));
        if let Some(why) = libs.chain(pkg.exes.iter().filter(|e| e.src_dir_refused).map(|e| (e.unsupported.as_ref(), selected(&e.name, e.is_default_target)))).find_map(|(w, sel)| w.filter(|_| sel)) {
            let _ = c_abi::verify_static_lake_config(true, true, false, false);
            anyhow::bail!("{why} (a default target): fail-closed static Lake config gate");
        }
    }
    // `needs` may only name the package's declarative file inputs; anything else (other
    // targets, modules, facets, other packages) would need Lake's build graph. A dependency's
    // other entries never reach `needs`: the reader keeps them in `target_needs` and marks the
    // target unsupported, so only building one of its modules fails closed.
    //
    // The three input gates below hold for dependency packages too, not only the root. Their
    // declarations are hashed into cache keys for every package now, and `resolve_package_config`
    // is called with `is_root_pkg = false` on *root* directories as well (pr-verify's working-tree
    // resolve, `try_resolve_lean_args_for_path`). Gating them on the root would let that resolve
    // silently keep a `needs` that names nothing, or pick the first of two same-named inputs, and
    // hand the result to code that decides whether an input changed.
    let unknown_need = pkg
        .libs
        .iter()
        .find_map(|l| {
            let need = l.needs.iter().find(|n| {
                !pkg.inputs.iter().any(|i| &i.name == *n)
                    && (is_root_pkg || !dep_declares_target(&pkg, n))
            })?;
            Some(("library", l.name.clone(), need.clone()))
        })
        .or_else(|| {
            pkg.exes.iter().find_map(|e| {
                let need = e.needs.iter().find(|n| {
                    !pkg.inputs.iter().any(|i| &i.name == *n)
                        && (is_root_pkg || !dep_declares_target(&pkg, n))
                })?;
                Some(("executable", e.name.clone(), need.clone()))
            })
        });
    if let Some((kind, target_name, need)) = unknown_need {
        if is_root_pkg {
            let _ = c_abi::verify_static_lake_config(true, true, false, false);
        }
        anyhow::bail!(
            "Unsupported `needs` entry `{}` on {} `{}` in {} (not an `input_file` / `input_dir` of the package): fail-closed static Lake config gate",
            need,
            kind,
            target_name,
            config_path.display()
        );
    }
    // An input this parser could not read like Lake makes every module of the package
    // unbuildable, not just the libraries that `needs` it: an input's `filter` or an unknown field
    // decides which bytes elaboration sees, and `workspace_lake_inputs_digest` folds the package's
    // inputs into keys that modules of *other* packages use too. The root package already failed
    // closed at parse time; this is the dependency half of the same gate, routed through the slot
    // `build_module_dag` already checks before it publishes a Lake trace for any module.
    if let Some(why) = pkg.inputs.iter().find_map(|i| i.unsupported.clone()) {
        (pkg.output_ownership_known, pkg.output_dirs_known) = (false, false);
        pkg.unsupported.get_or_insert(why);
    }
    let pkg_root = pkg.pkg_root.clone();
    for input in &mut pkg.inputs {
        if !hash_inputs_from_disk {
            checked_input_path(&input.path).map_err(|e| {
                if is_root_pkg {
                    let _ = c_abi::verify_static_lake_config(true, true, false, false);
                }
                anyhow::Error::new(UnreadableLakeInput(format!(
                    "Unreadable Lake input `{}` in {}: {:#}: fail-closed static Lake config gate",
                    input.name,
                    config_path.display(),
                    e
                )))
            })?;
            continue;
        }
        // Dependency packages fail closed here too. A constant placeholder would make every
        // consumer of this digest -- `module_lake_input_digest`, the manifest guard, the
        // `build` / `ci-verify` action keys -- compare equal across two different sets of input
        // bytes, which is exactly the stale-`.olean` hit this gate exists to prevent. A package
        // whose declared input cannot be read is one Lake could not build either.
        let (blake3, lake_hash) = hash_input_target(&pkg_root, input).map_err(|e| {
            if is_root_pkg {
                let _ = c_abi::verify_static_lake_config(true, true, false, false);
            }
            anyhow::Error::new(UnreadableLakeInput(format!(
                "Unreadable Lake input `{}` in {}: {:#}: fail-closed static Lake config gate",
                input.name,
                config_path.display(),
                e
            )))
        })?;
        (input.blake3, input.lake_hash) = (blake3, lake_hash);
    }
    let build_root = pkg.build_root();
    for ext in &mut pkg.extern_libs {
        if ext.static_artifact_path.is_none() {
            let (p, h) = check_extern_lib_artifact(&build_root, &ext.name);
            ext.static_artifact_path = p;
            ext.static_artifact_blake3 = h;
        }
    }
    let check_allowed_args = |args: &[String], scope: &str| -> Result<()> {
        validate_lean_args(args.iter().map(|a| verification_lake_arg(a))).map_err(|error| {
            anyhow::anyhow!(
                "{} of {} ({}): {error:#}",
                scope,
                pkg.name,
                config_path.display()
            )
        })
    };
    let check_allowed_opts = |opts: &LeanOptionsMap, scope: &str| -> Result<()> {
        for (k, v) in opts {
            let allowed = is_allowed_lean_option(k, &verification_lake_option(k, v));
            if !c_abi::verify_static_lake_config(true, !allowed, false, false) {
                // A quoted TOML key (`"pp.unicode.fun" = true`) is one name component, as in Lake.
                let hint = match k.0.as_slice() {
                    [LeanNamePart::Str(s)] if s.contains('.') && LeanName::from_str_to_name(s).is_ok_and(|n| n.0.len() > 1 && is_allowed_lean_option(&n, &verification_lake_option(&n, v))) => {
                        format!(" (`«{s}»` is one name component: write `{s} = {}` without quotes)", v.raw_cli_value())
                    }
                    _ => String::new(),
                };
                anyhow::bail!(
                    "Unsupported or unsafe Lean option `{}={}` in {} of {} ({}){hint}: fail-closed static Lake config gate",
                    k.to_lean_string(),
                    v.raw_cli_value(),
                    scope,
                    pkg.name,
                    config_path.display()
                );
            }
        }
        Ok(())
    };
    let scopes = std::iter::once((
        "package".to_string(),
        &pkg.more_lean_args,
        &pkg.weak_lean_args,
        &pkg.lean_options,
    ))
    .chain(pkg.libs.iter().map(|l| {
        (
            format!("lean_lib[{}]", l.name),
            &l.more_lean_args,
            &l.weak_lean_args,
            &l.lean_options,
        )
    }))
    .chain(pkg.exes.iter().map(|e| {
        (
            format!("lean_exe[{}]", e.name),
            &e.more_lean_args,
            &e.weak_lean_args,
            &e.lean_options,
        )
    }));
    for (scope, more, weak, opts) in scopes {
        check_allowed_args(more, &format!("{scope}.moreLeanArgs"))?;
        check_allowed_args(weak, &format!("{scope}.weakLeanArgs"))?;
        check_allowed_opts(opts, &format!("{scope}.leanOptions"))?;
    }
    pkg.config_digest = compute_package_config_digest(pkg, raw_hash);
    pkg.pre_recipe_config_digest = pkg.config_digest.clone();
    Ok(())
}

/// Resolve a single package's static configuration (`lakefile.toml` or `lakefile.lean`).
pub fn resolve_package_config(pkg_root: &Path, is_root_pkg: bool) -> Result<PackageConfig> {
    resolve_package_config_file(pkg_root, is_root_pkg, None)
}
/// The configuration file Lake loads for a package: `config_file` (a manifest `configFile`,
/// default `lakefile`) as given if it has an extension, else its `.lean` before its `.toml`.
pub(crate) fn package_config_path(
    pkg_root: &Path,
    config_file: Option<&str>,
) -> Result<Option<PathBuf>> {
    let rel = lake_rel_path("configFile", config_file.unwrap_or("lakefile"))?;
    if rel.extension().is_some() {
        return Ok(Some(pkg_root.join(rel)).filter(|p| p.is_file()));
    }
    Ok(["lean", "toml"]
        .iter()
        .map(|ext| pkg_root.join(&rel).with_extension(ext))
        .find(|p| p.is_file()))
}
/// The `.olean` directory of a package that the workspace rooted at `root` reached through its
/// manifest or packages directory, read as `resolve_project_config` reads it
/// ([`resolve_reached_package_config_file`]): a dependency whose `needs` names another package's
/// target keeps its own `buildDir` / `leanLibDir`. A config that does not resolve falls back to
/// Lake's default directory.
pub(crate) fn resolve_package_lean_lib_dir(
    root: &Path,
    pkg_root: &Path,
    config_file: Option<&str>,
) -> PathBuf {
    resolve_reached_package_config_file(root, pkg_root, config_file)
        .map(|cfg| cfg.build_root().join(cfg.lean_lib_dir))
        .unwrap_or_else(|_| pkg_root.join(".lake/build/lib/lean"))
}
pub(super) fn resolve_package_config_file(
    pkg_root: &Path,
    is_root_pkg: bool,
    config_file: Option<&str>,
) -> Result<PackageConfig> {
    resolve_package_config_file_as(pkg_root, LakefileRole::of(is_root_pkg), config_file)
}

/// [`resolve_package_config_file`] for a package directory `dir` that the workspace rooted at
/// `root` reached through its manifest or packages directory. It is read as a dependency
/// ([`LakefileRole::WorkspaceDependency`]) only when both directories canonicalize and differ;
/// anything else fails closed. Where the directory sits is not checked: a `path` dependency
/// outside the root (`../lib`, which Lake allows) is a dependency because the workspace reached
/// it.
pub(super) fn resolve_reached_package_config_file(
    root: &Path,
    dir: &Path,
    config_file: Option<&str>,
) -> Result<PackageConfig> {
    // Fail closed rather than fall back to a standalone read: an entry that aliases the root
    // (`.`, an absolute path, a symlinked packages directory) read as `Standalone` would push a
    // second `PackageConfig` whose `pkg_root` is the root's and shadow the root package, and a
    // directory that cannot be canonicalized cannot be told apart from one.
    let (canon_dir, canon_root) = match (fs::canonicalize(dir), fs::canonicalize(root)) {
        (Ok(d), Ok(r)) => (d, r),
        _ => anyhow::bail!(
            "Unresolvable package directory `{}` reached from workspace root `{}`: fail-closed static Lake config gate",
            dir.display(),
            root.display()
        ),
    };
    anyhow::ensure!(
        canon_dir != canon_root,
        "Package directory `{}` aliases the workspace root `{}`: fail-closed static Lake config gate",
        dir.display(),
        root.display()
    );
    resolve_package_config_file_as(dir, LakefileRole::WorkspaceDependency, config_file)
}

fn resolve_package_config_file_as(
    pkg_root: &Path,
    role: LakefileRole,
    config_file: Option<&str>,
) -> Result<PackageConfig> {
    let is_root_pkg = role == LakefileRole::Root;
    let path = package_config_path(pkg_root, config_file)?;
    match path
        .as_ref()
        .and_then(|p| p.extension())
        .and_then(|e| e.to_str())
    {
        Some("lean") => {
            return parse_lakefile_lean_inner(pkg_root, path.as_ref().unwrap(), role, true)
        }
        Some("toml") => return parse_lakefile_toml(pkg_root, path.as_ref().unwrap(), is_root_pkg),
        _ => {}
    }
    let _ = c_abi::verify_static_lake_config(false, false, false, false);
    anyhow::bail!(
        "No static Lake configuration (`{}.lean` or `.toml`) found in {}: fail-closed static Lake config gate",
        config_file.unwrap_or("lakefile"),
        pkg_root.display()
    )
}
/// Resolve the full workspace `ProjectConfig` (`lean-toolchain`, root lakefile, `lake-manifest.json`,
/// and dependency packages in `.lake/packages/*`).
pub fn resolve_project_config(project_dir: &Path) -> Result<ProjectConfig> {
    resolve_project_config_with_trust(project_dir, false)
}

pub(crate) fn compute_canonical_project_config_digest(
    toolchain: &str,
    lean_githash: &str,
    root_pkg: &PackageConfig,
    manifest_hash_opt: Option<&str>,
    manifest_packages: &[ManifestPackageEntry],
    dep_pkgs: &[PackageConfig],
) -> String {
    let mut ch = blake3::Hasher::new();
    ch.update(b"turbo-lean-project-config-v3\n");
    update_hasher_lp(&mut ch, crate::TURBO_LEAN_BUILD_EPOCH.as_bytes());
    update_hasher_lp(&mut ch, toolchain.as_bytes());
    update_hasher_lp(&mut ch, lean_githash.as_bytes());
    update_hasher_lp(&mut ch, root_pkg.config_digest.as_bytes());
    match manifest_hash_opt {
        Some(mh) => {
            ch.update(&[1]);
            update_hasher_lp(&mut ch, mh.as_bytes());
        }
        None => {
            ch.update(&[0]);
        }
    }
    ch.update(&(manifest_packages.len() as u64).to_le_bytes());
    for mp in manifest_packages {
        update_hasher_lp(&mut ch, mp.name.as_bytes());
        match mp.rev {
            Some(ref rev) => {
                ch.update(&[1]);
                update_hasher_lp(&mut ch, rev.as_bytes());
            }
            None => {
                ch.update(&[0]);
            }
        }
    }
    ch.update(&(dep_pkgs.len() as u64).to_le_bytes());
    for dp in dep_pkgs {
        update_hasher_lp(&mut ch, dp.name.as_bytes());
        update_hasher_lp(&mut ch, dp.base_name.as_bytes());
        update_hasher_lp(&mut ch, dp.config_digest.as_bytes());
    }
    ch.finalize().to_hex().to_string()
}

/// Fold materialized Lake recipe bytes into the workspace digest and the package digests.
///
/// The returned workspace digest binds every recipe the workspace builds, including extern_lib
/// archives that are only linked into executables: whole-project actions and `pr-verify` compare
/// it. Package config digests feed module keys, so they bind only recipes that can reach module
/// elaboration (see `pkg_extern_libs_reach_elaboration`).
pub(crate) fn fold_materialized_recipe_config_digests<'a>(
    root_pkg_root: &Path,
    base_canonical_config_digest: &str,
    pkgs: impl Iterator<Item = &'a mut PackageConfig>,
    is_untrusted: bool,
) -> String {
    let pkgs: Vec<&mut PackageConfig> = pkgs.collect();
    let mut workspace_view: Vec<PackageConfig> = pkgs.iter().map(|p| (**p).clone()).collect();
    let canonical = fold_recipe_digests(
        root_pkg_root,
        base_canonical_config_digest,
        workspace_view.iter_mut().collect(),
        is_untrusted,
        true,
    );
    fold_recipe_digests(root_pkg_root, base_canonical_config_digest, pkgs, is_untrusted, false);
    canonical
}

fn fold_recipe_digests(
    root_pkg_root: &Path,
    base_canonical_config_digest: &str,
    mut pkgs: Vec<&mut PackageConfig>,
    is_untrusted: bool,
    include_link_time_archives: bool,
) -> String {
    let folds_externs =
        |p: &PackageConfig| include_link_time_archives || pkg_extern_libs_reach_elaboration(p);
    if is_untrusted {
        let has_dynamic_extern = pkgs
            .iter()
            .any(|p| folds_externs(p) && p.extern_libs.iter().any(|e| e.is_dynamic_recipe));
        if !has_dynamic_extern {
            return base_canonical_config_digest.to_string();
        }
        let mut workspace = blake3::Hasher::new();
        workspace.update(b"turbo-lean-untrusted-extern-libs-v1\n");
        for pkg in pkgs.iter_mut() {
            let fold = folds_externs(pkg);
            let dyn_exts: Vec<(&str, Option<&str>)> = pkg
                .extern_libs
                .iter()
                .filter(|e| fold && e.is_dynamic_recipe)
                .map(|e| (e.name.as_str(), e.static_artifact_blake3.as_deref()))
                .collect();
            if dyn_exts.is_empty() {
                continue;
            }
            let mut digest = blake3::Hasher::new();
            update_hasher_lp(&mut digest, pkg.pre_recipe_config_digest.as_bytes());
            for (name, hash_opt) in dyn_exts {
                update_hasher_lp(&mut digest, name.as_bytes());
                match hash_opt {
                    Some(bh) => {
                        digest.update(&[1]);
                        update_hasher_lp(&mut digest, bh.as_bytes());
                    }
                    None => {
                        digest.update(&[0]);
                    }
                }
            }
            pkg.config_digest = digest.finalize().to_hex().to_string();
            update_hasher_lp(&mut workspace, pkg.config_digest.as_bytes());
        }
        let native_digest = workspace.finalize();
        let mut canonical = blake3::Hasher::new();
        update_hasher_lp(&mut canonical, base_canonical_config_digest.as_bytes());
        update_hasher_lp(&mut canonical, native_digest.as_bytes());
        let out_canonical = canonical.finalize().to_hex().to_string();
        for pkg in pkgs.iter_mut() {
            let mut digest = blake3::Hasher::new();
            update_hasher_lp(&mut digest, pkg.config_digest.as_bytes());
            update_hasher_lp(&mut digest, native_digest.as_bytes());
            pkg.config_digest = digest.finalize().to_hex().to_string();
        }
        return out_canonical;
    }
    if pkgs
        .iter()
        .all(|p| {
            folded_lake_recipe_names(root_pkg_root, p, is_untrusted, folds_externs(p)).is_empty()
        })
    {
        return base_canonical_config_digest.to_string();
    }
    let mut workspace = blake3::Hasher::new();
    workspace.update(b"turbo-lean-lake-recipes-v1\n");
    for pkg in pkgs.iter_mut() {
        let fold = folds_externs(pkg);
        let names = folded_lake_recipe_names(root_pkg_root, pkg, is_untrusted, fold);
        if names.is_empty() {
            continue;
        }
        let mut digest = blake3::Hasher::new();
        update_hasher_lp(&mut digest, pkg.pre_recipe_config_digest.as_bytes());
        for name in &names {
            if let Some(inp) = pkg.inputs.iter().find(|i| &i.name == name) {
                update_hasher_lp(&mut digest, name.as_bytes());
                update_hasher_lp(&mut digest, inp.path.as_os_str().as_encoded_bytes());
                update_hasher_lp(&mut digest, inp.blake3.as_bytes());
            }
        }
        pkg.config_digest = digest.finalize().to_hex().to_string();
        update_hasher_lp(&mut workspace, pkg.config_digest.as_bytes());
    }
    let native_digest = workspace.finalize();
    let mut canonical = blake3::Hasher::new();
    update_hasher_lp(&mut canonical, base_canonical_config_digest.as_bytes());
    update_hasher_lp(&mut canonical, native_digest.as_bytes());
    let out_canonical = canonical.finalize().to_hex().to_string();
    for pkg in pkgs.iter_mut() {
        let mut digest = blake3::Hasher::new();
        update_hasher_lp(&mut digest, pkg.config_digest.as_bytes());
        update_hasher_lp(&mut digest, native_digest.as_bytes());
        pkg.config_digest = digest.finalize().to_hex().to_string();
    }
    out_canonical
}

pub(crate) fn assign_manifest_dep_base_name(
    dep_cfg: &mut PackageConfig,
    manifest_name: &str,
    raw_cfg_bytes: &[u8],
) {
    let assigned = lake_module_ident(manifest_name)
        .map(|c| pkg_base_from_canon(&c))
        .unwrap_or_else(|_| clean_lake_ident(manifest_name));
    if !assigned.is_empty() && assigned != dep_cfg.base_name {
        dep_cfg.base_name = assigned;
        let raw_hash = blake3::hash(raw_cfg_bytes).to_hex().to_string();
        dep_cfg.config_digest = compute_package_config_digest(dep_cfg, &raw_hash);
        dep_cfg.pre_recipe_config_digest = dep_cfg.config_digest.clone();
    }
}

struct CachedProjectConfigEntry {
    window: u64,
    env_fingerprint: [u8; 32],
    watched_files: Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)>,
    cfg: ProjectConfig,
}

static PROJECT_CONFIG_MEMO: OnceLock<Mutex<HashMap<(PathBuf, bool), CachedProjectConfigEntry>>> =
    OnceLock::new();

#[allow(clippy::type_complexity)]
static VALIDATED_INPUT_FILE_MEMO: OnceLock<
    Mutex<HashMap<Vec<u8>, (u64, crate::zygote::OleanFileStatSig, bool, Vec<u8>, String)>>,
> = OnceLock::new();

pub(crate) fn clear_project_config_memo() {
    if let Some(m) = PROJECT_CONFIG_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
    if let Some(m) = VALIDATED_INPUT_FILE_MEMO.get() {
        if let Ok(mut g) = m.lock() {
            g.clear();
        }
    }
}

fn project_config_env_fingerprint() -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"project-cfg-env-v1\n");
    for var in [
        "PATH",
        "LEAN_PATH",
        "ELAN_HOME",
        "ELAN_TOOLCHAIN",
        "TURBO_LEAN_STRICT_TOOLCHAIN",
        "TURBO_LEAN_TOOLCHAIN",
        "TURBO_LEAN_LEAN",
        "TURBO_LEAN_LAKE",
        "TURBO_LEAN_LEANC",
        "TURBO_LEAN_GIT",
        "TURBO_LEAN_EMIT_C",
        "TURBO_LEAN_ALLOW_UNTRUSTED_LAKE_CONFIG",
        "TURBO_LEAN_HOME",
        "TURBO_LEAN_CACHE_DIR",
    ] {
        h.update(var.as_bytes());
        h.update(&[0u8]);
        if let Some(v) = std::env::var_os(var) {
            h.update(&[1u8]);
            h.update(v.as_encoded_bytes());
        } else {
            h.update(&[0u8]);
        }
        h.update(&[0xffu8]);
    }
    *h.finalize().as_bytes()
}

fn collect_project_config_watched_files(
    canon_dir: &Path,
    cfg: &ProjectConfig,
    now_ns: i128,
) -> Option<Vec<(PathBuf, Option<crate::zygote::OleanFileStatSig>)>> {
    let mut paths: Vec<PathBuf> = vec![
        canon_dir.join("lean-toolchain"),
        canon_dir.join("lakefile.lean"),
        canon_dir.join("lakefile.toml"),
        canon_dir.join("lake-manifest.json"),
    ];
    if !cfg.lean_bin.as_os_str().is_empty() {
        paths.push(cfg.lean_bin.clone());
    }
    for pkg in std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter()) {
        if pkg.pkg_root != canon_dir {
            paths.push(pkg.pkg_root.join("lakefile.lean"));
            paths.push(pkg.pkg_root.join("lakefile.toml"));
        }
        for inp in &pkg.inputs {
            if inp.is_dir {
                return None;
            }
            paths.push(pkg.pkg_root.join(&inp.path));
        }
        for ext in &pkg.extern_libs {
            if let Some(ref p) = ext.static_artifact_path {
                paths.push(p.clone());
            }
        }
    }
    paths.sort();
    paths.dedup();
    let mut watched = Vec::with_capacity(paths.len());
    for p in paths {
        match fs::symlink_metadata(&p) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                    return None;
                }
                let sig = crate::zygote::OleanFileStatSig::from_meta(&meta);
                if !olean_stat_sig_trusted_at(&sig, now_ns) {
                    return None;
                }
                watched.push((p, Some(sig)));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                watched.push((p, None));
            }
            Err(_) => return None,
        }
    }
    Some(watched)
}

/// Resolve the full workspace `ProjectConfig` with explicit `is_untrusted` policy.
pub fn resolve_project_config_with_trust(
    project_dir: &Path,
    is_untrusted: bool,
) -> Result<ProjectConfig> {
    resolve_project_config_impl(project_dir, is_untrusted, false)
}

/// Validate output ownership statically, before any recipe runs, then resolve.
pub(crate) fn resolve_output_config(project_dir: &Path, is_untrusted: bool, targets: &[String]) -> Result<ProjectConfig> {
    lake_build::validate_output_layout(&resolve_project_config_impl(project_dir, is_untrusted, true)?, targets)?;
    resolve_project_config_with_trust(project_dir, is_untrusted)
}

/// Static dependency discovery for an incomplete statement snapshot. Do not
/// execute recipes until all dependencies are present or cache a partial graph.
pub(crate) fn snapshot_import_config(project_dir: &Path) -> Result<ProjectConfig> {
    resolve_project_config_impl(project_dir, false, true)
}

/// Calls `f(file, names)` for every `.lean`/`.olean` file under `dir` (following symlinks, skipping
/// `.git` and `.lake/packages`), with `names` the file stem and every directory between. Returns
/// false if a directory could not be read (a missing `dir` reads as empty).
pub(super) fn walk_lean_names(dir: &Path, f: &mut dyn FnMut(&Path, &[String])) -> bool {
    walk_lean_names_watched(dir, f, &mut None, false)
}

/// `walk_lean_names`, also recording every directory it reads, and every entry it skipped as a
/// confirmed absence (a dangling symlink), into `dirs`: they are the caller's watch inputs, and
/// an absent entry's signature reads `None` so nothing memoizes over it. `skip_lake_build`
/// leaves the package's own `.lake/build` tree out: `of_packages` watches every directory it
/// reads, and a build writes artifact directories there that hold no source, so watching them
/// invalidates its memo on every build; `may_name_module_under` keeps the tree, since a
/// prebuilt `.olean` under it may be the module an import names.
pub(super) fn walk_lean_names_watched(dir: &Path, f: &mut dyn FnMut(&Path, &[String]), dirs: &mut Option<&mut Vec<PathBuf>>, skip_lake_build: bool) -> bool {
    fn go(d: &Path, names: &mut Vec<String>, seen: &mut HashSet<PathBuf>, f: &mut dyn FnMut(&Path, &[String]), dirs: &mut Option<&mut Vec<PathBuf>>, skip_lake_build: bool) -> bool {
        // Only a confirmed absence reads as "nothing here" (B02-02); any other canonicalization,
        // listing or inspection failure makes the walk incomplete. Cycle detection is separate.
        let not_found = |e: &std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
        match fs::canonicalize(d) {
            Ok(c) => if !seen.insert(c) { return true; },
            Err(e) => return not_found(&e),
        }
        if let Some(dirs) = dirs { dirs.push(d.to_path_buf()); }
        let rd = match fs::read_dir(d) { Ok(rd) => rd, Err(e) => return not_found(&e) };
        let mut ok = true;
        for p in rd.map(|e| e.map(|e| e.path())) {
            let Ok(p) = p else { ok = false; continue };
            let n = p.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
            if n == ".git" || ((n == "packages" || (skip_lake_build && n == "build")) && names.last().is_some_and(|l| l == ".lake")) { continue; }
            // A dangling symlink is a confirmed absence (`fs::metadata` follows it to a target
            // that is not there), like a missing directory above: a stale `.venv/bin/python3` or
            // an editor's lock link must not read the whole walk as incomplete. It is still a
            // watch input: its signature reads `None` while it dangles, so a caller's memo
            // never stores a result that saw it, and a target that appears later is re-read
            // instead of served stale. Any other failure (race, permission, I/O) leaves the
            // walk unknown.
            let meta = match fs::metadata(&p) {
                Ok(meta) => meta,
                Err(e) if not_found(&e) => {
                    if let Some(dirs) = dirs { dirs.push(p); }
                    continue;
                }
                Err(_) => { ok = false; continue }
            };
            let is_dir = meta.is_dir();
            if is_dir { names.push(n); ok &= go(&p, names, seen, f, dirs, skip_lake_build); names.pop(); }
            else if p.extension().is_some_and(|e| e == "lean" || e == "olean") {
                names.push(p.file_stem().map(|s| s.to_string_lossy().to_string()).unwrap_or_default());
                f(&p, names); names.pop();
            }
        }
        ok
    }
    go(dir, &mut Vec::new(), &mut HashSet::new(), f, dirs, skip_lake_build)
}

/// Whether some identifier piece (split at anything but a letter, digit, `_`, `'`, `!`, `?`) of
/// `names` is in `heads`: `«a-b»` imports and file stems compare piece by piece.
pub(super) fn names_meet_import_heads(names: &[String], heads: &HashSet<String>) -> bool {
    names.iter().any(|n| n.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?'))).any(|p| heads.contains(p)))
}

/// The modules the `import`s of some package sources name: exact module paths (`A/B/C`) from each
/// parsed header and, for a source whose header does not parse, the legacy over-approximation (the
/// first name component of the 3 identifiers after every `import` token). `read_all` is false if a
/// directory or source could not be read.
#[derive(Default, Clone)]
pub(super) struct SourceImports {
    rels: HashSet<String>,
    heads: HashSet<String>,
    read_all: bool,
}

impl SourceImports {
    /// Memoized per process (H-B3: a warm `check --decl` parsed cedar's root lakefile 7 times, and
    /// each `meta if` gate re-read every root source). A hit requires every directory the walk read
    /// and every source it parsed to keep its stat signature (dev, inode, size, mtime, ctime: an
    /// added, removed, renamed or rewritten file changes one of them). A result whose inputs are
    /// newer than the stat trust window, or on a filesystem without subsecond timestamps, or that
    /// could not read everything, is never memoized.
    pub(super) fn of_packages<'a>(roots: impl IntoIterator<Item = &'a Path>) -> Self {
        type Memo = HashMap<Vec<PathBuf>, (Vec<(PathBuf, crate::zygote::OleanFileStatSig)>, SourceImports)>;
        static MEMO: std::sync::OnceLock<std::sync::Mutex<Memo>> = std::sync::OnceLock::new();
        let sig = |p: &Path| fs::metadata(p).ok().map(|m| crate::zygote::OleanFileStatSig::from_meta(&m));
        let roots: Vec<PathBuf> = roots.into_iter().map(Path::to_path_buf).collect();
        let memo = MEMO.get_or_init(Default::default);
        if let Some((watch, hit)) = memo.lock().ok().and_then(|m| m.get(&roots).cloned()) {
            if watch.iter().all(|(p, s)| sig(p) == Some(*s)) { return hit; }
        }
        #[cfg(test)]
        SOURCE_IMPORT_WALKS.with(|c| c.set(c.get() + 1));
        let (mut out, mut watched) = (SourceImports { read_all: true, ..Default::default() }, Vec::new());
        let started = crate::zygote::wall_clock_ns();
        for root in &roots {
            let (mut ok, mut dirs, mut files) = (true, Vec::new(), Vec::new());
            // `.lake/build` holds no sources, and its artifact churn would re-read the memo
            // after every build; `may_name_module_under` still probes it for prebuilt modules.
            ok &= walk_lean_names_watched(root, &mut |f, _| { ok &= out.add_file(f); if f.extension().is_some_and(|e| e == "lean") { files.push(f.to_path_buf()); } }, &mut Some(&mut dirs), true);
            out.read_all &= ok;
            watched.extend(dirs.into_iter().chain(files));
        }
        let watch: Option<Vec<_>> = watched.into_iter().map(|p| sig(&p).map(|s| (p, s))).collect();
        if let Some(watch) = watch.filter(|w| out.read_all && w.iter().all(|(_, s)| crate::module_builder::olean_stat_sig_trusted_at(s, started))) {
            if let Ok(mut m) = memo.lock() { if m.len() >= 64 { m.clear(); } m.insert(roots, (watch, out.clone())); }
        }
        out
    }

    fn add_file(&mut self, file: &Path) -> bool {
        if file.extension().is_none_or(|e| e != "lean") { return true; }
        let Ok(src) = fs::read_to_string(file) else { return false };
        let header = parse_header_info(&src);
        if header.header_error.is_none() {
            self.rels.extend(header.imports.iter().map(|m| module_name_to_rel_slash(m)));
            return true;
        }
        let norm: String = splitter::strip_lean_comments(&src).chars().map(|c| if c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.') { c } else { ' ' }).collect();
        let toks: Vec<&str> = norm.split_whitespace().collect();
        for (i, _) in toks.iter().enumerate().filter(|(_, t)| **t == "import") {
            self.heads.extend(toks.iter().skip(i + 1).take(3).filter_map(|t| t.split('.').find(|h| !h.is_empty())).map(str::to_string));
        }
        true
    }

    /// Whether a `.lean`/`.olean` under `dir`, a package whose configuration is unknown (so every
    /// path suffix of a file may be its module name), can be a module these imports name. A file
    /// that itself imports a module cannot be that module, since Lake refuses the import cycle:
    /// verso's `Verso/Parser/Lean.lean` (#819) is never `Lean`. An unreadable `dir`, file or
    /// `.olean` header counts as a hit.
    pub(super) fn may_name_module_under(&self, dir: &Path) -> bool {
        if !self.read_all { return true; }
        let mut hit = false;
        let read = walk_lean_names(dir, &mut |f, names| {
            hit = hit || names_meet_import_heads(names, &self.heads) || (0..names.len()).any(|i| {
                let rel = names[i..].join("/");
                self.rels.contains(&rel) && !file_imports_rel(f, &rel)
            });
        });
        hit || !read
    }

    /// Whether any of these imports names a module `claims` covers (a header that did not parse
    /// counts by its first name component).
    pub(super) fn names_any(&self, claims: &[NamespaceClaim]) -> bool {
        let comps = |rel: &str| rel.split('/').map(str::to_string).collect::<Vec<_>>();
        self.rels.iter().any(|r| { let m = comps(r); claims.iter().any(|c| c.claims(&m)) })
            || self.heads.iter().any(|h| claims.iter().any(|c| c.head() == Some(h.as_str())))
    }

    /// Whether these imports may name a module of the package at `dir` whose configuration the
    /// gate refused (#819 H-B9). Lake resolves a workspace import only through a registered
    /// library's names (`LeanLib.isLocalModule`: a root is a name prefix, or a glob matches), so
    /// when `lakefile_lean_import_namespaces` can enumerate them, only an import inside them (or a
    /// prebuilt `.olean` at an imported path under the package's default build tree, which Lake
    /// puts on `LEAN_PATH`) is a hit: verso's `Verso/Parser/Lean.lean` is `Verso.Parser.Lean`,
    /// never `Lean`. Otherwise every path suffix counts (`may_name_module_under`). A source whose
    /// header does not parse leaves only import head pieces; those get two targeted reads the
    /// exact head compare misses (the default build tree's top level, each entry's stem compared
    /// piece by piece, and a guillemet claim's identifier pieces), never the whole-tree fallback,
    /// which would reintroduce the #819 false positive the claims rule out.
    pub(super) fn may_import_package(&self, dir: &Path, config_file: Option<&str>) -> bool {
        if !self.read_all { return true; }
        let claims = package_config_path(dir, config_file).ok().flatten()
            .filter(|p| p.extension().is_some_and(|e| e == "lean"))
            .and_then(|p| lakefile_lean_import_namespaces(&p));
        let Some(claims) = claims else { return self.may_name_module_under(dir) };
        let comps = |rel: &str| rel.split('/').map(str::to_string).collect::<Vec<_>>();
        let claimed = |rel: &str| { let m = comps(rel); claims.iter().any(|c| c.claims(&m)) };
        // Present, or not provably absent (B02-02), counts as a prebuilt module.
        let prebuilt = |rel: &str| match fs::symlink_metadata(dir.join(".lake/build/lib/lean").join(format!("{rel}.olean"))) {
            Ok(_) => true,
            Err(e) => e.kind() != std::io::ErrorKind::NotFound,
        };
        self.rels.iter().any(|r| claimed(r) || prebuilt(r))
            || self.heads.iter().any(|h| claims.iter().any(|c| c.head() == Some(h.as_str())))
            // Heads come from headers that did not parse, and the exact compare above misses
            // two reads. A whole-tree fallback is not one of them: matching heads against
            // every path component would reintroduce #819's false positive (any `Lean`-headed
            // import meeting verso's `Verso/Parser/Lean.lean`), which the claims exist to
            // rule out. First targeted read: the TOP LEVEL of the default build tree, one
            // `read_dir` with no recursion, each entry's file stem compared piece by piece
            // against the heads, so a stale prebuilt under a directory stem the heads meet
            // only piece-wise (`Dep-Extra/X.olean` against heads {Dep, Extra}, the claim gone
            // with a renamed library) still counts, while a deep `Verso/Parser/Lean.olean`
            // never meets a bare `Lean` head. An unreadable directory or entry is not
            // provably absent and counts (B02-02).
            || (!self.heads.is_empty()
                && match fs::read_dir(dir.join(".lake/build/lib/lean")) {
                    Err(e) => e.kind() != std::io::ErrorKind::NotFound,
                    Ok(entries) => entries.into_iter().any(|ent| match ent {
                        Err(_) => true,
                        Ok(ent) => {
                            let name = ent.file_name();
                            let stem = Path::new(&name).file_stem().unwrap_or_else(|| name.as_os_str());
                            names_meet_import_heads(&[stem.to_string_lossy().into_owned()], &self.heads)
                        }
                    }),
                })
            // Second: a guillemet claim («Dep-Extra») whose identifier pieces meet a head,
            // which no exact head compare can.
            || claims.iter().any(|c| c.head().is_some_and(|ch| names_meet_import_heads(&[ch.to_string()], &self.heads)))
    }
}

thread_local! {
    /// How many config decisions on this thread consulted workspace source imports (root `meta if
    /// ... require` gates, B02-05; unimported dependencies' recipes, H-B10): a project config that
    /// depended on them is not memoized by `PROJECT_CONFIG_MEMO`,
    /// whose watch list does not cover every source; `SourceImports`' own stat-guarded memo still
    /// makes the repeat cheap.
    pub(super) static META_IF_SOURCE_WALKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
thread_local! {
    /// How many `of_packages` calls on this thread walked (no memo hit). Per thread, so a
    /// test's exact-delta assertions never count sibling tests walking on their own threads.
    pub(super) static SOURCE_IMPORT_WALKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// One library name claim of `LeanLib.isLocalModule`, by module path components.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum NamespaceClaim {
    /// A root, or `Glob.andSubmodules`: the name and everything below it.
    Prefix(Vec<String>),
    /// `Glob.one`.
    Exact(Vec<String>),
    /// `Glob.submodules`: strictly below the name.
    Below(Vec<String>),
}

impl NamespaceClaim {
    fn claims(&self, m: &[String]) -> bool {
        match self {
            Self::Prefix(p) => m.starts_with(p),
            Self::Exact(p) => m == p.as_slice(),
            Self::Below(p) => m.len() > p.len() && m.starts_with(p),
        }
    }
    #[cfg(test)]
    pub(crate) fn claims_for_test(&self, m: &[String]) -> bool { self.claims(m) }
    fn head(&self) -> Option<&str> {
        let (Self::Prefix(p) | Self::Exact(p) | Self::Below(p)) = self;
        p.first().map(String::as_str)
    }
}

/// The module names an accepted package makes importable (`LeanLib.isLocalModule`: each library's
/// roots as name prefixes, its globs), read from its parsed configuration.
pub(super) fn pkg_import_claims(pkg: &PackageConfig) -> Vec<NamespaceClaim> {
    let path_of = |name: &str| module_name_to_rel_slash(name).split('/').map(str::to_string).collect::<Vec<_>>();
    pkg.libs.iter().flat_map(|l| {
        let roots = if l.roots.is_empty() { vec![l.name.clone()] } else { l.roots.clone() };
        roots.into_iter().map(|r| NamespaceClaim::Prefix(path_of(&r))).chain(l.globs.iter().map(|g| match g {
            GlobSpec::One(n) => NamespaceClaim::Exact(path_of(n)),
            GlobSpec::Submodules(n) => NamespaceClaim::Below(path_of(n)),
            GlobSpec::AndSubmodules(n) => NamespaceClaim::Prefix(path_of(n)),
        })).collect::<Vec<_>>()
    }).collect()
}

/// The workspace packages whose modules what turbo-lean builds can import (H-B10): the root, then
/// every dependency one of whose library modules a source of an already-needed package imports,
/// to a fixpoint. `None` (all needed) when a source walk is incomplete. teorth/analysis: verso is
/// deferred because nothing imports it, and so are the dependencies only verso uses (`MD4Lean`,
/// `leansqlite`, `UnicodeBasic`, whose native recipes would otherwise make turbo-lean run Lake,
/// which would elaborate verso's refused lakefile).
pub(super) fn packages_imported_from_root(cfg: &ProjectConfig) -> Option<HashSet<PathBuf>> {
    META_IF_SOURCE_WALKS.with(|c| c.set(c.get() + 1));
    let mut needed: HashSet<PathBuf> = HashSet::from([cfg.root_pkg.pkg_root.clone()]);
    loop {
        let mut roots: Vec<&Path> = needed.iter().map(PathBuf::as_path).collect();
        roots.sort();
        let imports = SourceImports::of_packages(roots);
        if !imports.read_all { return None; }
        let newly: Vec<PathBuf> = cfg.dep_pkgs.iter()
            .filter(|p| !needed.contains(&p.pkg_root))
            .filter(|p| imports.names_any(&pkg_import_claims(p)))
            .map(|p| p.pkg_root.clone()).collect();
        if newly.is_empty() { return Some(needed); }
        needed.extend(newly);
    }
}

/// The module names a `lakefile.lean` can make importable, read from its literal `lean_lib` /
/// `lean_exe` declarations (`roots` default to the target name; `globs`; an executable's `root`),
/// even when the static gate refuses the file for its recipe code. `None` (fail closed) unless
/// every construct in the file is one this reader knows cannot declare or alter a library: no
/// command that can register one (`macro`, `syntax`, `elab`, `notation`, `attribute`, `run_cmd`,
/// `initialize`, `meta`, `#eval`, ...), no other use of `lean_lib`/`lean_exe`, no
/// `LeanLibConfig`/`LeanExeConfig` qualified or not, no attribute outside Lake's target tags and
/// `noinline`, no column-0 line outside the commands pass 1 lists (Lake reads `where` fields by
/// indentation, so an unknown column-0 line may be configuration, not code), no `package`
/// `buildDir`/`leanLibDir`, no import beyond `Lake`/`Lean`/`Std`/`Init` (read as tokens, the
/// whole module list on the line), and every header and `roots`/`globs`/`root` field literal
/// and on one line.
pub(super) fn lakefile_lean_import_namespaces(path: &Path) -> Option<Vec<NamespaceClaim>> {
    const FORBIDDEN: [&str; 24] = [
        "macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules", "notation", "infix", "infixl",
        "infixr", "prefix", "postfix", "attribute", "run_cmd", "run_elab", "run_meta", "initialize",
        "builtin_initialize", "meta", "#eval", "#eval!", "#exit", "LeanLibConfig", "LeanExeConfig",
    ];
    let raw = fs::read_to_string(path).ok()?;
    let code = splitter::strip_string_literals(&splitter::strip_lean_comments(&raw)).into_owned();
    let lines: Vec<&str> = code.split('\n').collect();
    let path_of = |name: &str| module_name_to_rel_slash(name).split('/').map(str::to_string).collect::<Vec<_>>();
    let is_id = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '#');
    let words = |line: &str| -> Vec<(usize, String)> {
        let (mut out, mut start) = (Vec::new(), None);
        for (k, c) in line.char_indices().chain(std::iter::once((line.len(), ' '))) {
            match (is_id(c), start) {
                (true, None) => start = Some(k),
                (false, Some(s)) => { out.push((s, line[s..k].to_string())); start = None; }
                _ => {}
            }
        }
        out
    };
    // Pass 1, every line: nothing may declare or alter a library except a column-0 header.
    let mut headers = Vec::new();
    for (n, line) in lines.iter().enumerate() {
        let ws = words(line);
        // `x.prefix` is a projection, not the `prefix` command; the two config types stay
        // forbidden even qualified (`Lake.LeanLibConfig` builds the same value).
        if ws.iter().any(|(at, w)| FORBIDDEN.contains(&w.as_str())
            && (!line[..*at].ends_with('.') || matches!(w.as_str(), "LeanLibConfig" | "LeanExeConfig"))) { return None; }
        // Every `@[...]` must hold only names this reader knows cannot register machinery
        // (`@[command_elab x] def c ...` runs at elaboration and can declare a library):
        // Lake's target tags, or `noinline` (a compiler hint; verso's lakefile carries it).
        let mut attrs = *line;
        while let Some(k) = attrs.find("@[") {
            let after = &attrs[k + 2..];
            let end = after.find(']')?; // unclosed on this line: fail closed
            if after[..end].split(',').any(|a| { let a = a.trim(); !(LAKE_TARGET_ATTRS.contains(&a) || a == "noinline") }) { return None; }
            attrs = &after[end + 1..];
        }
        // A column-0 line is a command, and only commands this reader knows cannot register a
        // library elsewhere are admitted: Lake reads `where` fields by indentation, so an
        // unknown column-0 line (`roots := #[`X]` continuing a block, say) may be configuration.
        if !line.starts_with(char::is_whitespace) && !line.trim().is_empty() {
            const COMMANDS: [&str; 20] = [
                "import", "open", "package", "require", "lean_lib", "lean_exe", "input_dir",
                "input_file", "def", "private", "structure", "abbrev", "namespace", "end",
                "section", "variable", "script", "package_facet", "module_facet", "library_facet",
            ];
            let mut head = *line;
            while let Some(r) = head.strip_prefix("@[").and_then(|a| a.find(']').map(|e| a[e + 1..].trim_start())) { head = r; }
            let first: String = head.chars().take_while(|c| is_id(*c)).collect();
            if !head.is_empty() && !COMMANDS.contains(&first.as_str()) { return None; }
        }
        // `import` is read as a token: Lean takes any whitespace after the keyword, so an
        // `"import "` prefix test lets `import<TAB>M` or a lone `import` (module on the next
        // line) through. Only a column-0 import whose whole module list is on the line is
        // checkable at all; `x.import` is a projection.
        if let Some((at, _)) = ws.iter().find(|(at, w)| w == "import" && !line[..*at].ends_with('.')) {
            let m = &line[*at + "import".len()..];
            if *at != 0 || m.trim().is_empty()
                || !m.split_whitespace().all(|m| ["Lake", "Lean", "Std", "Init"].iter().any(|r| m == *r || m.starts_with(&format!("{r}.")))) { return None; }
        }
        // The `package` block must keep the default build tree, which the prebuilt check reads.
        // Triggered on the token: `package«x» where` (no space) is a valid header too.
        if ws.first().is_some_and(|(at, w)| *at == 0 && w == "package") {
            let Some(rest) = line.strip_prefix("package ") else { return None };
            if rest.contains(['{', ':']) || !(rest.trim_end().ends_with("where") || words(rest).len() == 1) { return None; }
            if lakefile_block_fields(&lines[n + 1..])?.iter().any(|(k, _)| matches!(k.as_str(), "buildDir" | "leanLibDir")) { return None; }
        }
        if !ws.iter().any(|(_, w)| w == "lean_lib" || w == "lean_exe") { continue; }
        let mut head = *line;
        while let Some((rest, _, _)) = strip_lake_target_attr_block(head) { head = rest.trim_start(); }
        let (is_lib, rest) = match (head.strip_prefix("lean_lib "), head.strip_prefix("lean_exe ")) {
            (Some(r), _) => (true, r),
            (_, Some(r)) => (false, r),
            _ => return None,
        };
        if rest.contains(['{', '}', ':', '(']) || words(rest).iter().filter(|(_, w)| w == "lean_lib" || w == "lean_exe").count() > 0 { return None; }
        let name = take_lake_decl_name_token(rest).trim();
        let after = rest.trim_start().get(name.len()..).unwrap_or("").trim();
        if name.is_empty() || !(after.is_empty() || after == "where") { return None; }
        headers.push((n, is_lib, name.to_string()));
    }
    // Pass 2: each header's indented body (up to the next column-0 line) holds its name fields.
    let mut claims = Vec::new();
    for (n, is_lib, name) in headers {
        let (mut roots, mut globs, mut exe_root) = (None, Vec::new(), None);
        for (key, val) in lakefile_block_fields(&lines[n + 1..])? {
            // A name field must be one complete line (B02-01: Lake reads `roots\n  := #[`Hidden]`).
            let single = |v: Option<String>| v.filter(|v| !v.trim().is_empty());
            match key.as_str() {
                "roots" if is_lib => roots = Some(parse_lean_ident_array_expr(single(val)?.trim()).ok()?),
                "globs" if is_lib => globs = parse_lean_globs_expr(single(val)?.trim()).ok()?,
                "root" if !is_lib => { let v = single(val)?; exe_root = Some(lake_name_literal(v.trim(), &v).ok()?) }
                _ => {}
            }
        }
        let roots = if is_lib { roots.unwrap_or_else(|| vec![name.clone()]) } else { vec![exe_root.unwrap_or(name)] };
        claims.extend(roots.iter().map(|r| NamespaceClaim::Prefix(path_of(r))));
        claims.extend(globs.iter().map(|g| match g {
            GlobSpec::One(n) => NamespaceClaim::Exact(path_of(n)),
            GlobSpec::Submodules(n) => NamespaceClaim::Below(path_of(n)),
            GlobSpec::AndSubmodules(n) => NamespaceClaim::Prefix(path_of(n)),
        }));
    }
    Some(claims)
}

/// H-B10b: whether a `lakefile.lean` the full static reader refuses (left out of the workspace because
/// nothing imports it: verso in teorth/analysis) provably keeps Lake's default output directories
/// (`.lake/build` with `lib/lean`, `lib`, `bin`, `ir`), so the output-ownership preflight can place
/// it. Only the package declaration sets those directories, so `false` (fail closed) unless, after
/// stripping comments and strings: there is exactly one column-0 `package <name>` (bare or `where`)
/// and no other `package` word; its `where` body reads strictly (B02-01) with only known fields that
/// cannot move outputs and none of `buildDir`/`leanLibDir`/`nativeLibDir`/`binDir`/`irDir`; no
/// command can declare or alter a package (`macro`, `syntax`, `elab`, `notation`, `attribute`,
/// `run_cmd`, `initialize`, `meta`, `local`, `scoped`, any `#` command, ...); every `@[...]`
/// attribute is a known non-declaring one; no import beyond `Lake`/`Lean`/`Std`/`Init`; and no `;`
/// outside brackets on a column-0 line (#819 `semi-top`). Reading never runs Lake or the lakefile.
///
/// C04 scope: this establishes only the values of Lake's five package output directories
/// (`buildDir`, `leanLibDir`, `nativeLibDir`, `binDir`, `irDir`) of a left-out package, so the
/// ownership preflight can confine them. It says nothing about the filesystem effects of the
/// package's recipes or other Lake facets (`buildArchiveFile`, custom targets, scripts): turbo-lean
/// never builds such a package or lets Lake load the workspace (`recipes_deferred`,
/// `ensure_no_deferred_recipe_nodes`, `ensure_lake_may_load_workspace` enforce that independently).
pub(crate) fn lakefile_lean_keeps_default_output_dirs(path: &Path) -> bool {
    const FORBIDDEN: [&str; 21] = [
        "macro", "macro_rules", "syntax", "declare_syntax_cat", "elab", "elab_rules", "notation", "infix", "infixl",
        "infixr", "prefix", "postfix", "attribute", "run_cmd", "run_elab", "run_meta", "initialize",
        "builtin_initialize", "meta", "local", "scoped",
    ];
    const ATTRS: [&str; 12] = [
        "default_target", "test_driver", "lint_driver", "noinline", "inline", "always_inline", "specialize",
        "reducible", "irreducible", "instance", "simp", "deprecated",
    ];
    const OUTPUT_FIELDS: [&str; 5] = ["buildDir", "leanLibDir", "nativeLibDir", "binDir", "irDir"];
    // Package fields turbo-lean reads itself and that do not place outputs.
    const READ_FIELDS: [&str; 9] = ["srcDir", "packagesDir", "moreLeanArgs", "weakLeanArgs", "leanOptions",
        "precompileModules", "platformIndependent", "defaultTargets", "name"];
    let Ok(raw) = fs::read_to_string(path) else { return false };
    let code = splitter::strip_string_literals(&splitter::strip_lean_comments(&raw)).into_owned();
    let lines: Vec<&str> = code.split('\n').collect();
    let is_id = |c: char| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '#');
    let words = |line: &str| -> Vec<(usize, String)> {
        let (mut out, mut start) = (Vec::new(), None);
        for (k, c) in line.char_indices().chain(std::iter::once((line.len(), ' '))) {
            match (is_id(c), start) {
                (true, None) => start = Some(k),
                (false, Some(s)) => { out.push((s, line[s..k].to_string())); start = None; }
                _ => {}
            }
        }
        out
    };
    let (mut packages, mut depth) = (0usize, 0i64);
    for (n, line) in lines.iter().enumerate() {
        for (at, w) in words(line) {
            // `x.prefix` is a field projection only after a lowercase receiver that is not `_root_`;
            // `_root_.initialize`, `Lake.DSL.package` and the like are the commands themselves.
            let receiver: String = line[..at].strip_suffix('.').map(|r| r.chars().rev().take_while(|c| is_id(*c)).collect::<Vec<_>>().into_iter().rev().collect()).unwrap_or_default();
            let projection = !receiver.is_empty() && receiver != "_root_" && receiver.starts_with(|c: char| c.is_lowercase())
                && !matches!(w.as_str(), "package" | "initialize" | "builtin_initialize" | "run_cmd" | "run_elab" | "run_meta");
            if FORBIDDEN.contains(&w.as_str()) && !projection { return false; }
            // `#[` is an array literal (the word is a bare `#`); any `#name` is a command.
            if w.starts_with('#') && w.len() > 1 { return false; }
            if w == "package" && !projection {
                if at != 0 { return false; }
                packages += 1;
                let rest = &line["package".len()..];
                let rw = words(rest);
                let bare = rw.len() == 1 && rest.trim() == rw[0].1;
                let with_where = rw.len() == 2 && rw[1].1 == "where" && rest.trim_end().ends_with("where");
                if !(bare || with_where) || rest.contains(['{', ':', '(']) { return false; }
                // A bare `package <name>` must end there: an indented continuation (`where`, `{ ... }`,
                // `with`, ...) on a following line could set an output directory.
                if bare && lines[n + 1..].iter().find(|l| !l.trim().is_empty()).is_some_and(|l| l.starts_with(char::is_whitespace)) { return false; }
                if with_where {
                    let Some(fields) = lakefile_block_fields(&lines[n + 1..]) else { return false };
                    for (key, val) in fields {
                        if OUTPUT_FIELDS.contains(&key.as_str()) { return false; }
                        let known = READ_FIELDS.contains(&key.as_str())
                            || !matches!(classify_lake_field(LakeScope::Package, &key, val.as_deref().unwrap_or("")), LakeField::Unknown);
                        if !known { return false; }
                    }
                }
            }
        }
        if let Some(m) = line.strip_prefix("import ") {
            if !m.split_whitespace().all(|m| ["Lake", "Lean", "Std", "Init"].iter().any(|r| m == *r || m.starts_with(&format!("{r}.")))) { return false; }
        } else if words(line).iter().any(|(_, w)| w == "import") {
            return false;
        }
        // Attributes: every name in every `@[...]` must be a known non-declaring attribute.
        let mut rest = *line;
        while let Some(i) = rest.find("@[") {
            let Some(j) = rest[i..].find(']') else { return false };
            for item in rest[i + 2..i + j].split(',') {
                let Some(name) = item.split_whitespace().next() else { return false };
                if !ATTRS.contains(&name) { return false; }
            }
            rest = &rest[i + j + 1..];
        }
        // #819 `semi-top`: a `;` outside brackets on a column-0 line (an indented one continues a
        // command body, and every word of it was checked above).
        let column0 = line.starts_with(|c: char| !c.is_whitespace());
        for c in line.chars() {
            match c {
                '(' | '[' | '{' | '⟨' => depth += 1,
                ')' | ']' | '}' | '⟩' => depth -= 1,
                ';' if depth == 0 && column0 => return false,
                _ => {}
            }
            if depth < 0 { return false; }
        }
    }
    packages == 1 && depth == 0
}

/// H-B10b: the output directories (build root first) of a manifest package that configuration
/// resolution left out, when they are known the way Lake reads them: a `lakefile.toml` the
/// dependency-mode reader parses with its output directories known, or a `lakefile.lean` that
/// [`lakefile_lean_keeps_default_output_dirs`]. `None` (fail closed) otherwise. Same C04 scope: the
/// five output directories only, for a package turbo-lean never builds or loads through Lake.
pub(crate) fn left_out_package_output_dirs(root: &Path, config_file: Option<&str>) -> Option<Vec<PathBuf>> {
    let path = package_config_path(root, config_file).ok().flatten()?;
    let dirs = |b: PathBuf, sub: [&Path; 4]| -> Vec<PathBuf> { std::iter::once(b.clone()).chain(sub.iter().map(|s| b.join(s))).collect() };
    if path.extension().is_some_and(|e| e == "toml") {
        let pkg = parse_lakefile_toml(root, &path, false).ok()?;
        return pkg.output_dirs_known.then(|| dirs(pkg.build_root(), [&pkg.lean_lib_dir, &pkg.native_lib_dir, &pkg.bin_dir, &pkg.ir_dir]));
    }
    lakefile_lean_keeps_default_output_dirs(&path)
        .then(|| dirs(root.join(".lake/build"), [Path::new("lib/lean"), Path::new("lib"), Path::new("bin"), Path::new("ir")]))
}

/// The fields of a `where` declaration body (comment- and string-stripped lines after its header,
/// up to the next column-0 line): `(key, Some(value))` for a field whose value ends on its line,
/// `(key, None)` for one continued on later lines. `None` (fail closed, B02-01) unless every
/// top-level line is positively a `key := ...` field with an identifier key and brackets balance:
/// a split `roots\n  := ...`, a bare continuation or a stray statement is never "absent", and a
/// `;` at bracket depth 0 (Lake separates fields with `sepByIndentSemicolon`) is a second field
/// on the line, not part of the first one's value.
pub(super) fn lakefile_block_fields(body: &[&str]) -> Option<Vec<(String, Option<String>)>> {
    // Bracket depth after `l`, starting from `start`; `None` for a depth-0 `;` (B02-07:
    // `srcDir := "s"; roots := #[`X]` holds a second field this one-field-per-line read
    // would otherwise fold into the first field's value).
    let scan = |l: &str, start: i64| -> Option<i64> {
        let mut depth = start;
        for c in l.chars() {
            match c {
                '(' | '[' | '{' | '⟨' => depth += 1,
                ')' | ']' | '}' | '⟩' => depth -= 1,
                ';' if depth <= 0 => return None,
                _ => {}
            }
        }
        Some(depth)
    };
    let (mut fields, mut depth): (Vec<(String, Option<String>)>, i64) = (Vec::new(), 0);
    for line in body.iter().take_while(|l| l.starts_with(char::is_whitespace) || l.trim().is_empty()) {
        let t = line.trim();
        if t.is_empty() { continue; }
        if depth == 0 {
            let (key, val) = t.split_once(":=")?;
            let key = key.trim();
            if key.is_empty() || !key.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '!' | '?')) { return None; }
            depth = scan(val, 0)?;
            fields.push((key.to_string(), (depth == 0).then(|| val.to_string())));
        } else {
            depth = scan(t, depth)?;
        }
        if depth < 0 { return None; }
    }
    (depth == 0).then_some(fields)
}

/// Whether the `.lean` or `.olean` `file` imports the module at `rel` (false if unreadable).
fn file_imports_rel(file: &Path, rel: &str) -> bool {
    if file.extension().is_some_and(|e| e == "olean") {
        return fs::read(file).ok().and_then(|b| parse_olean_binary_imports(&b))
            .is_some_and(|(imps, _)| imps.iter().any(|i| module_name_to_rel_slash(&i.module) == rel));
    }
    fs::read_to_string(file).ok().map(|s| parse_header_info(&s))
        .is_some_and(|h| h.header_error.is_none() && h.imports.iter().any(|m| module_name_to_rel_slash(m) == rel))
}

/// Lake loads every package of a workspace, so turbo-lean runs it only when
/// `resolve_project_config_impl` left no dependency out (a refused, unimported lakefile, #810).
pub(crate) fn ensure_lake_may_load_workspace(cfg: &ProjectConfig) -> Result<()> {
    let roots: HashSet<&Path> = cfg.dep_pkgs.iter().map(|p| p.pkg_root.as_path()).collect();
    for mp in &cfg.manifest_packages {
        let d = canonicalize_dir_cached(&mp.dir).unwrap_or_else(|| mp.dir.clone());
        if d.is_dir() && !roots.contains(d.as_path()) && package_config_path(&d, mp.config_file.as_deref()).ok().flatten().is_some() {
            let _ = c_abi::verify_static_lake_config(true, true, false, false);
            anyhow::bail!("Lake would load dependency `{}`, whose Lake config the gate refuses (left out because nothing imports it): fail-closed static Lake config gate", mp.name);
        }
    }
    Ok(())
}

fn resolve_project_config_impl(
    project_dir: &Path,
    is_untrusted: bool,
    imports_only: bool,
) -> Result<ProjectConfig> {
    let _untrusted_shm_guard = is_untrusted.then(crate::shm_cache::enter_untrusted_shm_bypass);
    let canon_dir = canonicalize_dir_cached(project_dir)
        .unwrap_or_else(|| project_dir.to_path_buf());
    let allow_memo = !imports_only && !is_untrusted && !crate::shm_cache::is_untrusted_shm_bypass_active();
    let window = current_memo_window();
    let meta_if_walks_before = META_IF_SOURCE_WALKS.with(|c| c.get());
    let env_fp = project_config_env_fingerprint();
    let read_started_ns = crate::zygote::wall_clock_ns();
    if allow_memo {
        let memo = PROJECT_CONFIG_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
        let hit_opt = memo.lock().ok().and_then(|g| {
            g.get(&(canon_dir.clone(), is_untrusted)).and_then(|e| {
                if e.window == window && e.env_fingerprint == env_fp {
                    Some((e.watched_files.clone(), e.cfg.clone()))
                } else {
                    None
                }
            })
        });
        if let Some((watched, cached_cfg)) = hit_opt {
            let still_valid = watched.iter().all(|(p, expected_sig)| match expected_sig {
                Some(es) => {
                    olean_stat_sig_trusted_at(es, read_started_ns)
                        && path_regular_stat_sig_nofollow(p) == Some(*es)
                }
                None => fs::symlink_metadata(p).is_err(),
            });
            if still_valid {
                return Ok(cached_cfg);
            }
        }
    }
    let toolchain = lake_build::detect_toolchain(&canon_dir);
    let (lean_bin, lean_githash, toolchain_lib_lean, toolchain_lib) =
        match resolve_toolchain_compiler_with_trust(&canon_dir, &toolchain, is_untrusted) {
            Ok(resolved) => resolved,
            Err(e) => {
                let strict_tc = is_untrusted
                    || std::env::var("TURBO_LEAN_STRICT_TOOLCHAIN")
                        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
                        .unwrap_or(false);
                if strict_tc {
                    return Err(e);
                }
                // Lazy / zero-compiler mode: allow DAG construction & CAS/olean lookups to proceed
                // without Lean 4 installed on the host. Only fail if a dirty module actually needs `lean`.
                (
                    PathBuf::new(),
                    "lean-not-installed".to_string(),
                    PathBuf::new(),
                    PathBuf::new(),
                )
            }
        };
    if lean_bin.is_absolute() {
        ToolchainExecutables::from_lean(&lean_bin)?;
    }
    let root_pkg = resolve_package_config(&canon_dir, true)?;
    let (manifest_pkgs_dir, manifest_packages, manifest_hash_opt) =
        parse_lake_manifest(&canon_dir, is_untrusted)?;
    let mut dep_dirs: Vec<(PathBuf, Option<&str>, Option<&str>)> = Vec::new();
    let mut seen_dep_dirs: HashSet<PathBuf> = HashSet::new();
    for mp in &manifest_packages {
        let d = canonicalize_dir_cached(&mp.dir).unwrap_or_else(|| mp.dir.clone());
        if d.is_dir() && seen_dep_dirs.insert(d.clone()) {
            let alias = clean_lake_ident(&mp.name);
            dep_dirs.push((
                d,
                mp.config_file.as_deref(),
                (!alias.is_empty()).then_some(mp.name.as_str()),
            ));
        }
    }
    if manifest_hash_opt.is_none() {
        for pkgs_rel in [&root_pkg.packages_dir, &manifest_pkgs_dir] {
            let pkgs_abs = canon_dir.join(pkgs_rel);
            if let Ok(entries) = fs::read_dir(&pkgs_abs) {
                let mut extra: Vec<PathBuf> = entries
                    .flatten()
                    .map(|e| e.path())
                    .filter(|p| p.is_dir())
                    .collect();
                extra.sort();
                for p in extra {
                    let d = canonicalize_dir_cached(&p).unwrap_or(p);
                    if seen_dep_dirs.insert(d.clone()) {
                        dep_dirs.push((d, None, None));
                    }
                }
            }
        }
    }
    let mut dep_pkgs = Vec::new();
    // An untrusted workspace must not adopt (and later publish into) a package elsewhere on
    // the host, whether through the manifest or a symlink.
    let package_roots = untrusted_package_roots(&canon_dir);
    let mut deferred = Vec::new();
    for (dep_dir, config_file, manifest_name) in dep_dirs {
        if is_untrusted && !package_roots.iter().any(|r| dep_dir.starts_with(r)) {
            anyhow::bail!(
                "Dependency package `{}` resolves outside the workspace `{}`: fail-closed build path gate",
                dep_dir.display(),
                canon_dir.display()
            );
        }
        if let Some(cfg_path) = package_config_path(&dep_dir, config_file)? {
            // The collected paths may be memoized or kept as spelled, so an entry that leads back
            // to the project root is told apart only after both are canonicalized afresh. Such an
            // entry is never a skippable dependency: deferring it like an unreadable checkout
            // would resolve the workspace while Lake still reads the aliased config file.
            let aliases_root = fs::canonicalize(&dep_dir).is_ok_and(|d| d == canon_dir);
            let mut dep_cfg = match resolve_reached_package_config_file(&canon_dir, &dep_dir, config_file) {
                Ok(c) => c,
                Err(e) if !aliases_root && !is_untrusted && manifest_hash_opt.is_some() && e.downcast_ref::<UnreadableLakeInput>().is_none() => { deferred.push((dep_dir, config_file, e)); continue; }
                Err(e) => return Err(e),
            };
            if let Some(mn) = manifest_name {
                if let Ok(raw_bytes) = fs::read(&cfg_path) {
                    assign_manifest_dep_base_name(&mut dep_cfg, mn, &raw_bytes);
                }
            }
            dep_pkgs.push(dep_cfg);
        }
    }
    // A trusted run leaves out a dependency whose config the gate refuses (teorth/analysis' Verso)
    // only if no `import` in any other package's sources can name one of its modules.
    let skipped_dep = !deferred.is_empty();
    if skipped_dep {
        let imports = SourceImports::of_packages(std::iter::once(&root_pkg).chain(&dep_pkgs).map(|p| p.pkg_root.as_path()));
        for (dir, config_file, e) in deferred {
            if imports.may_import_package(&dir, config_file) { return Err(e.context(format!("Dependency `{}` may be imported by the workspace", dir.display()))); }
        }
    }
    if is_untrusted {
        for pkg in std::iter::once(&root_pkg).chain(dep_pkgs.iter()) {
            let pkg_has_precompile = pkg.precompile_modules
                || pkg.libs.iter().any(|l| l.precompile_modules == Some(true));
            let has_unbuilt_recipe = (!pkg.custom_targets.is_empty()
                && (pkg.pkg_root == root_pkg.pkg_root || pkg_has_precompile))
                || pkg
                    .extern_libs
                    .iter()
                    .any(|e| e.static_artifact_blake3.is_none());
            anyhow::ensure!(
                !has_unbuilt_recipe,
                "Untrusted verification rejects dynamic Lake recipes in package `{}`",
                pkg.name
            );
            let pkg_has_precompile = pkg.precompile_modules
                || pkg.libs.iter().any(|l| l.precompile_modules == Some(true));
            if !c_abi::verify_static_lake_config(true, pkg_has_precompile, false, false) {
                anyhow::bail!(
                    "Untrusted verification rejects `precompileModules = true` in package `{}`: native code execution and dlopen plugins are forbidden in untrusted mode: fail-closed static Lake config gate",
                    pkg.name
                );
            }
            for lib in &pkg.libs {
                for f in &lib.default_facets {
                    if matches!(f.as_str(), "shared" | "LeanLib.sharedFacet") {
                        let _ = c_abi::verify_static_lake_config(true, false, false, true);
                        anyhow::bail!(
                            "Untrusted verification rejects native `defaultFacets` entry `{}` on library `{}` in `{}`: fail-closed static Lake config gate",
                            f,
                            lib.name,
                            pkg.name
                        );
                    }
                }
            }
        }
    }
    let canonical_config_digest = compute_canonical_project_config_digest(
        &toolchain,
        &lean_githash,
        &root_pkg,
        manifest_hash_opt.as_deref(),
        &manifest_packages,
        &dep_pkgs,
    );
    let cfg = ProjectConfig {
        toolchain,
        lean_bin,
        lean_githash,
        toolchain_lib_lean,
        toolchain_lib,
        root_pkg,
        manifest_packages,
        dep_pkgs,
        canonical_config_digest,
        is_untrusted,
    };
    if imports_only {
        return Ok(cfg);
    }
    let final_cfg = materialize_lake_recipes(&cfg, is_untrusted)?;
    // Not memoized: a later `import` of the skipped dependency, or of a `meta if` package, must
    // re-run its check (B02-05).
    let read_meta_if_sources = META_IF_SOURCE_WALKS.with(|c| c.get()) != meta_if_walks_before;
    if allow_memo && !skipped_dep && !read_meta_if_sources && current_memo_window() == window {
        if let Some(watched_files) =
            collect_project_config_watched_files(&canon_dir, &final_cfg, read_started_ns)
        {
            let memo = PROJECT_CONFIG_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
            if let Ok(mut g) = memo.lock() {
                if current_memo_window() == window {
                    if g.len() >= 32 {
                        g.clear();
                    }
                    g.insert(
                        (canon_dir, is_untrusted),
                        CachedProjectConfigEntry {
                            window,
                            env_fingerprint: env_fp,
                            watched_files,
                            cfg: final_cfg.clone(),
                        },
                    );
                }
            }
        }
    }
    Ok(final_cfg)
}
#[derive(Clone)]
pub(crate) struct DiscoveredModuleSpec {
    pub(crate) module_name: String,
    pub(super) pkg_name: String,
    pub(super) pkg_base_name: String,
    /// The target Lake attributes the module to: the *last* `lean_lib` that can build it.
    pub(crate) target_name: String,
    pub(super) is_root_pkg: bool,
    pub(crate) pkg_root: PathBuf,
    pub(super) src_root: PathBuf,
    pub(crate) src_path: PathBuf,
    pub(crate) build_lib_lean_dir: PathBuf,
    pub(super) build_native_lib_dir: PathBuf,
    pub(crate) build_ir_dir: PathBuf,
    pub(crate) precompile_modules: bool,
    pub(crate) emit_c_default: bool,
    pub(crate) is_exe_target: bool,
    pub(super) platform_independent: Option<bool>,
    pub(super) lean_options: LeanOptionsMap,
    pub(super) strong_args: Vec<String>,
    pub(super) weak_args: Vec<String>,
    pub(super) extern_lib_digests: Vec<String>,
    /// The target's `target_needs`; this struct is in-memory only (not serialized).
    pub(crate) target_needs: Vec<String>,
    pub(crate) pkg_config_digest: String,
    /// Set when turbo-lean cannot build the module like Lake (`PackageConfig::unsupported`).
    pub(super) unsupported: Option<String>,
    pub(super) native_unsupported: Option<String>,
    pub(super) link_unsupported: Option<String>,
}
pub(super) fn compose_effective_args(
    pkg: &PackageConfig,
    target_options: &LeanOptionsMap,
    target_more_args: &[String],
    target_weak_args: &[String],
) -> (LeanOptionsMap, Vec<String>, Vec<String>) {
    let mut merged_opts = pkg.lean_options.clone();
    for (k, v) in target_options {
        merged_opts.insert(k.clone(), v.clone());
    }
    let mut strong = Vec::with_capacity(pkg.more_lean_args.len() + target_more_args.len());
    for a in &pkg.more_lean_args {
        strong.push(a.clone());
    }
    for a in target_more_args {
        strong.push(a.clone());
    }
    let mut weak = Vec::with_capacity(pkg.weak_lean_args.len() + target_weak_args.len());
    for a in &pkg.weak_lean_args {
        weak.push(a.clone());
    }
    for a in target_weak_args {
        weak.push(a.clone());
    }
    (merged_opts, strong, weak)
}
pub(super) fn for_each_module_in_dir(
    dir: &Path,
    src_root: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if path.is_dir() {
            for_each_module_in_dir(&path, src_root, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            if let Ok(rel) = path.strip_prefix(src_root) {
                let mod_name = format_lean_module_name_from_parts(
                    rel.with_extension("")
                        .components()
                        .filter_map(|c| c.as_os_str().to_str()),
                );
                if !mod_name.is_empty() {
                    out.push((mod_name, path));
                }
            }
        }
    }
    Ok(())
}
/// Whether every configured glob (and declared root) of `lib` is a `.one` root whose source file
/// is missing, with at least one such root and no other globs (e.g. a single generated,
/// gitignored root module like `PrintAxioms`).
///
/// Only completely absent libraries may be skipped as re-check seeds: Lake cannot build them
/// ("some modules have bad imports") and no existing root module is hidden. If a library mixes a
/// missing root with an existing root or another glob (e.g. `roots := #[`Gen, `Smoke.C]` where
/// `Smoke/C.lean` exists), this returns `false` so re-checking fails closed instead of silently
/// dropping broken existing modules.
pub(crate) fn lib_all_roots_missing(pkg: &PackageConfig, lib: &LeanLibConfig) -> bool {
    let mut lib_src = pkg.pkg_root.join(&pkg.src_dir);
    if let Some(sd) = &lib.src_dir {
        lib_src = lib_src.join(sd);
    }
    let globs_cow: Vec<GlobSpec> = if lib.globs.is_empty() {
        lib.roots.iter().cloned().map(GlobSpec::One).collect()
    } else {
        lib.globs.clone()
    };
    !globs_cow.is_empty()
        && globs_cow.iter().all(|g| {
            matches!(g, GlobSpec::One(m) if lake_module_name(m).is_ok())
                && expand_glob_in_dir(&lib_src, g, true).is_err()
        })
        && lib
            .roots
            .iter()
            .all(|r| expand_glob_in_dir(&lib_src, &GlobSpec::One(r.clone()), true).is_err())
}

pub(crate) fn expand_glob_in_dir(
    src_root: &Path,
    glob: &GlobSpec,
    require_exists: bool,
) -> Result<Vec<(String, PathBuf)>> {
    let target = match glob {
        GlobSpec::One(m) | GlobSpec::Submodules(m) | GlobSpec::AndSubmodules(m) => m.as_str(),
    };
    if lake_module_name(target).is_err() {
        anyhow::bail!("Non-module Lake glob `{target}` cannot map to a file path");
    }
    let mut out = Vec::new();
    match glob {
        GlobSpec::One(mod_name) => {
            let rel_slash = module_name_to_rel_slash(mod_name);
            let file_path = src_root.join(format!("{}.lean", rel_slash));
            if file_path.is_file() {
                out.push((mod_name.clone(), file_path));
            } else if require_exists {
                anyhow::bail!(
                    "Root module `{}` not found at expected path `{}`",
                    mod_name,
                    file_path.display()
                );
            }
        }
        GlobSpec::Submodules(prefix) => {
            let rel_slash = module_name_to_rel_slash(prefix);
            let sub_dir = src_root.join(&rel_slash);
            if sub_dir.is_dir() {
                for_each_module_in_dir(&sub_dir, src_root, &mut out)?;
            } else if require_exists {
                anyhow::bail!(
                    "Submodules directory for glob `{}.+` not found at `{}`",
                    prefix,
                    sub_dir.display()
                );
            }
        }
        GlobSpec::AndSubmodules(prefix) => {
            let rel_slash = module_name_to_rel_slash(prefix);
            let root_file = src_root.join(format!("{}.lean", rel_slash));
            let sub_dir = src_root.join(&rel_slash);
            if root_file.is_file() {
                out.push((prefix.clone(), root_file));
            }
            if sub_dir.is_dir() {
                for_each_module_in_dir(&sub_dir, src_root, &mut out)?;
            }
            if out.is_empty() && require_exists {
                anyhow::bail!(
                    "No modules matched glob `{}.*` under `{}`",
                    prefix,
                    src_root.display()
                );
            }
        }
    }
    Ok(out)
}
/// Root-package libraries that declare a non-empty `needs` and can build `mod_name`.
///
/// Used to pick what to hand `lake build`. Lake attributes a module to the **last** `lean_lib` that
/// can build it (`Package.findModule? = leanLibs.findSomeRev?`), and `lake build <Mod>` builds it
/// under that attribution's `extraDep` -- which, for a module that a *different* library `needs` an
/// input for, carries no input trace at all. The input edit then moves nothing Lake compares, and
/// Lake reports the module up to date. Naming the library instead makes Lake build that library's
/// module list with that library's `extraDep`, so the changed input is in the trace it checks.
///
/// Every such library is returned, not just the last one, for the same reason
/// [`module_lake_input_digest`] folds the union: either attribution has to be covered, and building
/// one library too many only costs time.
pub(crate) fn pkg_target_base_name(pkg: &PackageConfig) -> &str {
    if pkg.base_name.is_empty() {
        &pkg.name
    } else {
        &pkg.base_name
    }
}

pub(crate) fn input_bearing_libs_for_module(cfg: &ProjectConfig, mod_name: &str) -> Vec<String> {
    let mut out = Vec::new();
    if !cfg.root_pkg.inputs.is_empty() {
        for lib in &cfg.root_pkg.libs {
            if !lib.needs.is_empty() && lib_can_build_module(lib, mod_name) {
                out.push(lib.name.clone());
            }
        }
    }
    for dp in &cfg.dep_pkgs {
        if dp.inputs.is_empty() {
            continue;
        }
        let dp_base = pkg_target_base_name(dp);
        for lib in &dp.libs {
            if !lib.needs.is_empty() && lib_can_build_module(lib, mod_name) {
                out.push(format!("{}/{}", dp_base, lib.name));
            }
        }
    }
    out
}

/// The Lake build key that evaluates and links `exe` of `pkg`: `@<pkg>/<exe>:exe`. The one place
/// the key's spelling is decided, so every caller and every comparison between their outputs
/// agrees: the executable keeps its canonicalized name (`«check-yaml»` stays `«check-yaml»`, as
/// `resolve_requested_exe_link_targets` has always spelled it), where dropping the `«»` for a
/// name that is no plain identifier would give the same target two spellings.
pub(crate) fn exe_lake_build_spec(pkg: &PackageConfig, exe: &LeanExeConfig) -> String {
    format!("{}:exe", exe_lake_target_base(pkg, exe))
}

/// The Lake build key of `exe`'s package-default facet: `@<pkg>/<exe>:default`, on the same
/// `@<pkg>/<exe>` spelling as [`exe_lake_build_spec`].
pub(crate) fn exe_lake_default_spec(pkg: &PackageConfig, exe: &LeanExeConfig) -> String {
    format!("{}:default", exe_lake_target_base(pkg, exe))
}

fn exe_lake_target_base(pkg: &PackageConfig, exe: &LeanExeConfig) -> String {
    format!("@{}/{}", pkg_target_base_name(pkg), exe.name)
}

/// The reader's refusal record for `exe`, when it has one: the one reason string behind
/// [`exe_has_lake_build_spec`] (the predicate is `reason.is_none()`), read by the link
/// resolver's bail sites and the seed plan's deferral complements alike, so a refusal class
/// added here reaches the admission test, the errors and the deferral reasons at once.
pub(crate) fn exe_refusal_reason(exe: &LeanExeConfig) -> Option<&str> {
    exe.unsupported.as_deref()
}

/// Whether the reader took `exe`'s configuration like Lake would
/// ([`exe_refusal_reason`] is empty): the one admission predicate behind
/// [`pkg_exe_lake_build_specs`]. A caller that needs the refused complement partitions on
/// `!exe_has_lake_build_spec(..)`, which names exactly the executables that iterator drops.
/// A future refusal class belongs in `exe_refusal_reason`, never in a caller's own filter,
/// or a seed list and its deferral complement drift apart.
pub(crate) fn exe_has_lake_build_spec(exe: &LeanExeConfig) -> bool {
    exe_refusal_reason(exe).is_none()
}

/// The `(:exe, :default)` Lake build keys of every executable of `pkg` that `filter` admits,
/// in declaration order, skipping executables whose configuration the reader could not fully
/// read ([`exe_has_lake_build_spec`]; e.g. a duplicate root in a dependency): their keys would
/// have Lake evaluate what the reader refused. The one spec source for every seed and refresh
/// list, so no caller hand-rolls the spelling or forgets the filter.
pub(crate) fn pkg_exe_lake_build_specs<'a>(
    pkg: &'a PackageConfig,
    filter: impl Fn(&LeanExeConfig) -> bool + 'a,
) -> impl Iterator<Item = (String, String)> + 'a {
    pkg.exes
        .iter()
        .filter(move |e| exe_has_lake_build_spec(e) && filter(e))
        .map(move |e| (exe_lake_build_spec(pkg, e), exe_lake_default_spec(pkg, e)))
}

/// Every `lean_exe` target (formatted as `@<pkg>/<exe>:exe`) whose root module is `mod_name`.
///
/// Passing `<Mod>` directly to `lake build` only refreshes `<Mod>.olean` and never relinks
/// `.lake/build/bin/<exe>` (`+<Mod>:olean` does not link either, and `@<pkg>/<exe>:olean` is not a
/// valid `lean_exe` facet). Returning `@<pkg>/<exe>:exe` ensures Lake both evaluates `<exe>`'s own
/// `extraDep` (`needs`) trace and relinks the executable binary.
///
/// An executable whose configuration the reader could not fully read (`unsupported`, e.g. a
/// duplicate root in a dependency) is never returned: its build key would have Lake evaluate
/// the very configuration the reader refused.
pub(crate) fn exe_targets_for_module(cfg: &ProjectConfig, mod_name: &str) -> Vec<String> {
    // Built on the one spec source, so the unsupported filter cannot drift from it.
    let mut out: Vec<String> = pkg_exe_lake_build_specs(&cfg.root_pkg, |e| e.root == mod_name)
        .map(|(exe, _)| exe)
        .collect();
    for dp in &cfg.dep_pkgs {
        out.extend(pkg_exe_lake_build_specs(dp, |e| e.root == mod_name).map(|(exe, _)| exe));
    }
    out
}

/// Every input-bearing `lean_exe` target (`!exe.needs.is_empty()`, formatted as `@<pkg>/<exe>:exe`)
/// whose root module is `mod_name`; an `unsupported` executable is left out, as in
/// [`exe_targets_for_module`].
pub(crate) fn input_bearing_exes_for_module(cfg: &ProjectConfig, mod_name: &str) -> Vec<String> {
    // Built on the one spec source, like [`exe_targets_for_module`].
    let mut out = Vec::new();
    if !cfg.root_pkg.inputs.is_empty() {
        out.extend(
            pkg_exe_lake_build_specs(&cfg.root_pkg, |e| !e.needs.is_empty() && e.root == mod_name)
                .map(|(exe, _)| exe),
        );
    }
    for dp in &cfg.dep_pkgs {
        if dp.inputs.is_empty() {
            continue;
        }
        out.extend(
            pkg_exe_lake_build_specs(dp, |e| !e.needs.is_empty() && e.root == mod_name)
                .map(|(exe, _)| exe),
        );
    }
    out
}

/// Lake's `LeanLib.isBuildableModule`: one of the library's globs matches the module, or the
/// module lies under a root that one of the globs selects.
pub(crate) fn lib_can_build_module(lib: &LeanLibConfig, mod_name: &str) -> bool {
    let under = |m: &str, p: &str| {
        m.len() > p.len() && m.as_bytes()[p.len()] == b'.' && m.starts_with(p)
    };
    let matches = |m: &str| {
        lib.globs.iter().any(|g| match g {
            GlobSpec::One(x) => m == x,
            GlobSpec::Submodules(p) => under(m, p),
            GlobSpec::AndSubmodules(p) => m == p || under(m, p),
        })
    };
    matches(mod_name)
        || lib
            .roots
            .iter()
            .any(|r| (mod_name == r || under(mod_name, r)) && matches(r))
}

/// Prefix under which `collect_project_lean_files(pkg_root, _, None)` matches exclude patterns,
/// or `None` when excludes do not apply to `pkg_root` (e.g. inside `.lake` / `packages`, or
/// when `EXCLUDE_ROOT_ENV` is set to a directory that is not an ancestor of `pkg_root`).
fn exclude_prefix_for_pkg(pkg_root: &Path, has_patterns: bool) -> Option<PathBuf> {
    if !has_patterns {
        return None;
    }
    let canon_root = pkg_root
        .canonicalize()
        .unwrap_or_else(|_| pkg_root.to_path_buf());
    if canon_root
        .components()
        .any(|c| c.as_os_str() == "packages" || c.as_os_str() == ".lake")
    {
        return None;
    }
    match std::env::var(crate::splitter::EXCLUDE_ROOT_ENV) {
        Ok(er) if !er.trim().is_empty() => {
            let canon_er = Path::new(er.trim())
                .canonicalize()
                .unwrap_or_else(|_| PathBuf::from(er.trim()));
            canon_root
                .strip_prefix(&canon_er)
                .ok()
                .map(Path::to_path_buf)
        }
        _ => Some(PathBuf::new()),
    }
}

fn join_exclude_prefix(prefix: &Path, rel: &Path) -> String {
    if prefix.as_os_str().is_empty() {
        rel.to_string_lossy().replace('\\', "/")
    } else {
        prefix.join(rel).to_string_lossy().replace('\\', "/")
    }
}

/// Fail-closed check that `rel_path` (relative to `pkg.pkg_root`) contains only `Normal`/`CurDir`
/// components (no `..` or absolute segments), traverses no existing symlinks from `pkg.pkg_root`
/// down to the leaf, and matches `is_excluded` (under `prefix`) on both its normalized lexical
/// path and (when present on disk) its canonical path inside `pkg.pkg_root`.
fn pkg_file_rel_path_strictly_excluded(
    pkg: &PackageConfig,
    prefix: &Path,
    rel_path: &Path,
    is_excluded: &impl Fn(&str) -> bool,
) -> bool {
    let mut norm = PathBuf::new();
    for comp in rel_path.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::Normal(seg) => norm.push(seg),
            std::path::Component::ParentDir
            | std::path::Component::RootDir
            | std::path::Component::Prefix(_) => return false,
        }
    }
    if norm.as_os_str().is_empty() {
        return false;
    }
    let norm_full = join_exclude_prefix(prefix, &norm);
    if !is_excluded(&norm_full) {
        return false;
    }
    let mut cur = pkg.pkg_root.clone();
    let mut all_exist = true;
    for comp in norm.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return false;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                all_exist = false;
                break;
            }
            Err(_) => return false,
        }
    }
    if all_exist {
        let Ok(canon_root) = fs::canonicalize(&pkg.pkg_root) else {
            return false;
        };
        let Ok(canon_leaf) = fs::canonicalize(&cur) else {
            return false;
        };
        let Ok(canon_rel) = canon_leaf.strip_prefix(&canon_root) else {
            return false;
        };
        let canon_full = join_exclude_prefix(prefix, canon_rel);
        if !is_excluded(&canon_full) {
            return false;
        }
    }
    true
}

/// Fail-closed check for a `GlobSpec::Submodules` / `AndSubmodules` directory `dir_rel` (relative
/// to `pkg.pkg_root`). Evaluates actual `.lean` files on disk (rejecting any ancestor, leaf, or
/// nested symlinks), rather than matching bare directory names against wildcard file globs (e.g.
/// `*Tests` must not falsely exclude `Tests/Soundness.lean`, while `scripts/*.lean` excludes
/// `scripts/Sub/Fixture.lean`). When the directory is absent or has no `.lean` files yet, checks
/// synthetic child `.lean` probes at depth 1 and depth 2.
fn pkg_submodules_dir_strictly_excluded(
    pkg: &PackageConfig,
    prefix: &Path,
    dir_rel: &Path,
    is_excluded: &impl Fn(&str) -> bool,
) -> bool {
    let mut norm = PathBuf::new();
    for comp in dir_rel.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::Normal(seg) => norm.push(seg),
            std::path::Component::ParentDir
            | std::path::Component::RootDir
            | std::path::Component::Prefix(_) => return false,
        }
    }
    if norm.as_os_str().is_empty() {
        return false;
    }
    let mut cur = pkg.pkg_root.clone();
    let mut all_exist = true;
    for comp in norm.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return false;
                }
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                all_exist = false;
                break;
            }
            Err(_) => return false,
        }
    }
    if all_exist {
        if !cur.is_dir() {
            return false;
        }
        let Ok(canon_root) = fs::canonicalize(&pkg.pkg_root) else {
            return false;
        };
        let Ok(canon_dir) = fs::canonicalize(&cur) else {
            return false;
        };
        if !canon_dir.starts_with(&canon_root) {
            return false;
        }
        let mut lean_count = 0usize;
        for entry in WalkDir::new(&cur).follow_links(false) {
            let Ok(e) = entry else {
                return false;
            };
            if e.path_is_symlink() {
                return false;
            }
            if e.file_type().is_file()
                && e.path().extension() == Some(std::ffi::OsStr::new("lean"))
            {
                let Ok(rel_in_pkg) = e.path().strip_prefix(&pkg.pkg_root) else {
                    return false;
                };
                let lex_full = join_exclude_prefix(prefix, rel_in_pkg);
                if !is_excluded(&lex_full) {
                    return false;
                }
                let Ok(canon_entry) = fs::canonicalize(e.path()) else {
                    return false;
                };
                let Ok(canon_rel) = canon_entry.strip_prefix(&canon_root) else {
                    return false;
                };
                let canon_full = join_exclude_prefix(prefix, canon_rel);
                if !is_excluded(&canon_full) {
                    return false;
                }
                lean_count += 1;
            }
        }
        if lean_count > 0 {
            return true;
        }
    }
    let probe1 = join_exclude_prefix(prefix, &norm.join("__turbo_lean_probe__.lean"));
    let probe2 = join_exclude_prefix(
        prefix,
        &norm.join("__turbo_lean_sub__/__turbo_lean_probe__.lean"),
    );
    is_excluded(&probe1) && is_excluded(&probe2)
}

fn lib_sources_all_excluded_with(
    pkg: &PackageConfig,
    lib: &LeanLibConfig,
    prefix: &Path,
    is_excluded: &impl Fn(&str) -> bool,
) -> bool {
    let globs: Vec<GlobSpec> = if lib.globs.is_empty() {
        lib.roots.iter().cloned().map(GlobSpec::One).collect()
    } else {
        lib.globs.clone()
    };
    if globs.is_empty() {
        return false;
    }
    let mut lib_src = pkg.src_dir.clone();
    if let Some(sd) = &lib.src_dir {
        lib_src = lib_src.join(sd);
    }
    globs.iter().all(|g| match g {
        GlobSpec::One(m) => pkg_file_rel_path_strictly_excluded(
            pkg,
            prefix,
            &lib_src.join(format!("{}.lean", module_name_to_rel_slash(m))),
            is_excluded,
        ),
        GlobSpec::Submodules(p) => pkg_submodules_dir_strictly_excluded(
            pkg,
            prefix,
            &lib_src.join(module_name_to_rel_slash(p)),
            is_excluded,
        ),
        GlobSpec::AndSubmodules(p) => {
            pkg_file_rel_path_strictly_excluded(
                pkg,
                prefix,
                &lib_src.join(format!("{}.lean", module_name_to_rel_slash(p))),
                is_excluded,
            ) && pkg_submodules_dir_strictly_excluded(
                pkg,
                prefix,
                &lib_src.join(module_name_to_rel_slash(p)),
                is_excluded,
            )
        }
    })
}

/// Whether every source `lib` can build lies under a `[project] exclude` pattern (root file and,
/// for `.submodules` / `.andSubmodules` globs, the submodule directory). Such a lib is outside
/// the project's verification scope, like the files `collect_project_lean_files` skips.
pub(crate) fn lib_sources_all_excluded(pkg: &PackageConfig, lib: &LeanLibConfig) -> bool {
    let Some(prefix) = exclude_prefix_for_pkg(
        &pkg.pkg_root,
        !crate::splitter::active_exclude_patterns().is_empty(),
    ) else {
        return false;
    };
    lib_sources_all_excluded_with(pkg, lib, &prefix, &crate::splitter::rel_path_excluded)
}

/// `@<base>/+Module` DAG seeds for the configured modules of `lib` outside `[project] exclude`, when
/// some but not all of them are excluded (H-B8, verity's `Assurance`: root `UnionAxiomsControls`
/// imports deliberately unsound negative-control fixtures, so seeding the whole library failed the
/// DAG's hygiene gate and fell back to every project file). `None` when no module is excluded
/// or the modules cannot be listed (the caller then seeds the whole library and fails closed);
/// a fully excluded library reads `Some(vec![])`, the exclude's intent (build nothing in
/// scope), said on stderr rather than silently.
pub(crate) fn lib_kept_module_seeds(pkg: &PackageConfig, lib: &LeanLibConfig, base: &str) -> Option<Vec<String>> {
    let prefix = exclude_prefix_for_pkg(&pkg.pkg_root, !crate::splitter::active_exclude_patterns().is_empty())?;
    let excluded = |p: &Path| p.strip_prefix(&pkg.pkg_root).is_ok_and(|rel| pkg_file_rel_path_strictly_excluded(pkg, &prefix, rel, &crate::splitter::rel_path_excluded));
    let (dropped, kept): (Vec<_>, Vec<_>) = expand_lib_configured_modules(pkg, lib).ok()?.into_iter().partition(|(_, p)| excluded(p));
    if dropped.is_empty() {
        return None;
    }
    if kept.is_empty() {
        // Every configured module is excluded: an empty seed list is the exclude's intent,
        // said like a fully excluded library. `None` would have the caller seed the whole
        // library, re-adding exactly what the exclude removed wherever this per-module read
        // and `lib_sources_all_excluded` (root file and glob submodule directory) disagree:
        // a glob library whose every expanded file is excluded while its directory is not.
        eprintln!(
            "[turbo-lean] every configured module of library `{}` is excluded; seeding none of it",
            lib.name
        );
    }
    Some(kept.into_iter().map(|(m, _)| format!("@{base}/+{m}")).collect())
}

/// Whether every source `lib` can build lies strictly under an operator CLI `--exclude` pattern
/// (`CLI_EXCLUDE_ENV`). Never honors `EXCLUDE_ENV` / `turbo-lean.toml` config excludes, respects
/// `EXCLUDE_ROOT_ENV`, and fails closed on path traversal (`..`), absolute paths, or symlinks.
pub(crate) fn lib_sources_all_excluded_by_cli(pkg: &PackageConfig, lib: &LeanLibConfig) -> bool {
    let Some(prefix) = exclude_prefix_for_pkg(
        &pkg.pkg_root,
        !crate::splitter::cli_exclude_patterns().is_empty(),
    ) else {
        return false;
    };
    lib_sources_all_excluded_with(pkg, lib, &prefix, &crate::splitter::rel_path_excluded_by_cli)
}

/// Whether `exe`'s root module lies strictly under an operator CLI `--exclude` pattern
/// (`CLI_EXCLUDE_ENV`). Never honors `EXCLUDE_ENV` / `turbo-lean.toml` config excludes, respects
/// `EXCLUDE_ROOT_ENV`, and fails closed on path traversal (`..`), absolute paths, or symlinks.
pub(crate) fn exe_source_excluded_by_cli(pkg: &PackageConfig, exe: &LeanExeConfig) -> bool {
    if exe.root.is_empty() {
        return false;
    }
    let Some(prefix) = exclude_prefix_for_pkg(
        &pkg.pkg_root,
        !crate::splitter::cli_exclude_patterns().is_empty(),
    ) else {
        return false;
    };
    let mut exe_src = pkg.src_dir.clone();
    if let Some(sd) = &exe.src_dir {
        exe_src = exe_src.join(sd);
    }
    pkg_file_rel_path_strictly_excluded(
        pkg,
        &prefix,
        &exe_src.join(format!("{}.lean", module_name_to_rel_slash(&exe.root))),
        &crate::splitter::rel_path_excluded_by_cli,
    )
}

/// Whether a `default_targets` entry `dt` names a target or module excluded strictly by operator
/// CLI `--exclude` (`CLI_EXCLUDE_ENV`). Handles library names, executable names, module-named
/// `defaultTargets` (e.g. `defaultTargets := #[Verity, Evil]`), and defense-in-depth forms
/// (`@<pkg>/Target`, `+Mod`, `:facet`). Never honors `EXCLUDE_ENV` / `turbo-lean.toml` config
/// excludes, respects `EXCLUDE_ROOT_ENV`, and fails closed on symlinks / path traversal.
pub(crate) fn default_target_entry_excluded_by_cli(pkg: &PackageConfig, dt: &str) -> bool {
    let Some(prefix) = exclude_prefix_for_pkg(
        &pkg.pkg_root,
        !crate::splitter::cli_exclude_patterns().is_empty(),
    ) else {
        return false;
    };
    let mut s = dt.trim();
    if s.is_empty() || s.starts_with('-') {
        return false;
    }
    if let Some(after_at) = s.strip_prefix('@') {
        let Some((pkg_part, rest)) = after_at.split_once('/') else {
            return false;
        };
        if !pkg_matches_cli_spec(pkg, pkg_part) {
            return false;
        }
        s = rest.trim();
    }
    let had_plus = s.starts_with('+');
    if let Some(after_plus) = s.strip_prefix('+') {
        s = after_plus.trim();
    }
    if let Some((base, _facet)) = s.split_once(':') {
        s = base.trim();
    }
    let Ok(bare) = (if had_plus {
        lake_module_name(s)
    } else {
        lake_module_ident(s)
    }) else {
        return false;
    };
    if bare.is_empty() {
        return false;
    }
    if !had_plus {
        if let Some(lib) = pkg.libs.iter().find(|l| l.name == bare) {
            return lib_sources_all_excluded_by_cli(pkg, lib);
        }
        if let Some(exe) = pkg.exes.iter().find(|e| e.name == bare) {
            return exe_source_excluded_by_cli(pkg, exe);
        }
    }
    let mod_rel_file = format!("{}.lean", module_name_to_rel_slash(&bare));
    let mut matched_any_owner = false;
    for lib in &pkg.libs {
        if lib_can_build_module(lib, &bare) {
            matched_any_owner = true;
            let mut lib_src = pkg.src_dir.clone();
            if let Some(sd) = &lib.src_dir {
                lib_src = lib_src.join(sd);
            }
            if !pkg_file_rel_path_strictly_excluded(
                pkg,
                &prefix,
                &lib_src.join(&mod_rel_file),
                &crate::splitter::rel_path_excluded_by_cli,
            ) {
                return false;
            }
        }
    }
    for exe in &pkg.exes {
        if exe.root == bare {
            matched_any_owner = true;
            let mut exe_src = pkg.src_dir.clone();
            if let Some(sd) = &exe.src_dir {
                exe_src = exe_src.join(sd);
            }
            if !pkg_file_rel_path_strictly_excluded(
                pkg,
                &prefix,
                &exe_src.join(&mod_rel_file),
                &crate::splitter::rel_path_excluded_by_cli,
            ) {
                return false;
            }
        }
    }
    if matched_any_owner {
        return true;
    }
    if let Some(spec) = resolve_module_in_package(pkg, true, &bare) {
        if let Ok(rel) = spec.src_path.strip_prefix(&pkg.pkg_root) {
            return pkg_file_rel_path_strictly_excluded(
                pkg,
                &prefix,
                rel,
                &crate::splitter::rel_path_excluded_by_cli,
            );
        }
        return false;
    }
    pkg_file_rel_path_strictly_excluded(
        pkg,
        &prefix,
        &pkg.src_dir.join(&mod_rel_file),
        &crate::splitter::rel_path_excluded_by_cli,
    )
}

/// Default root-package build targets (or all root `libs` + `exes` when `default_targets` is
/// empty), filtering out any library, executable, or module target excluded strictly by operator
/// CLI `--exclude` (`CLI_EXCLUDE_ENV`). Never honors `EXCLUDE_ENV` / `turbo-lean.toml` config
/// excludes.
pub(crate) fn default_targets_excluding_cli(root_pkg: &PackageConfig) -> Vec<String> {
    let filter_cli = !crate::splitter::cli_exclude_patterns().is_empty();
    if !root_pkg.default_targets.is_empty() {
        root_pkg
            .default_targets
            .iter()
            .filter(|dt| !filter_cli || !default_target_entry_excluded_by_cli(root_pkg, dt))
            .cloned()
            .collect()
    } else {
        let mut all = Vec::new();
        for l in &root_pkg.libs {
            if !filter_cli || !lib_sources_all_excluded_by_cli(root_pkg, l) {
                all.push(l.name.clone());
            }
        }
        for e in &root_pkg.exes {
            if !filter_cli || !exe_source_excluded_by_cli(root_pkg, e) {
                all.push(e.name.clone());
            }
        }
        all
    }
}

pub(crate) fn resolve_module_in_package(
    pkg: &PackageConfig,
    is_root_pkg: bool,
    mod_name: &str,
) -> Option<DiscoveredModuleSpec> {
    resolve_module_in_package_mode(pkg, is_root_pkg, mod_name, true)
}

pub(crate) fn resolve_importable_module_in_package(
    pkg: &PackageConfig,
    is_root_pkg: bool,
    mod_name: &str,
) -> Option<DiscoveredModuleSpec> {
    resolve_module_in_package_mode(pkg, is_root_pkg, mod_name, false)
}

pub(super) fn resolve_module_in_package_mode(
    pkg: &PackageConfig,
    is_root_pkg: bool,
    mod_name: &str,
    include_exe_roots: bool,
) -> Option<DiscoveredModuleSpec> {
    let rel_slash = module_name_to_rel_slash(mod_name);
    let pkg_src_base = pkg.pkg_root.join(&pkg.src_dir);
    let build_base = pkg.build_root();
    let build_lib_lean_dir = build_base.join(&pkg.lean_lib_dir);
    let build_native_lib_dir = build_base.join(&pkg.native_lib_dir);
    let build_ir_dir = build_base.join(&pkg.ir_dir);
    let extern_digests: Vec<String> = pkg
        .extern_libs
        .iter()
        .filter_map(|e| {
            e.static_artifact_blake3
                .as_ref()
                .map(|h| format!("{}:{}", e.name, h))
        })
        .collect();
    // 1. An executable whose root is the module (`findTargetModule?`; skipped for `findModule?`).
    if include_exe_roots {
        for exe in pkg.exes.iter().rev() {
            if exe.root == mod_name {
                let exe_src = match &exe.src_dir {
                    Some(sd) => pkg_src_base.join(sd),
                    None => pkg_src_base.clone(),
                };
                let exe_rel = module_name_to_rel_slash(&exe.root);
                let cand = exe_src.join(format!("{}.lean", exe_rel));
                // A root target whose `srcDir` was refused (`target_src_dir`) keeps its modules,
                // as in Lake: keyed on `src_dir_refused`, not the broader `unsupported` record,
                // which any other tolerated field could have set.
                if cand.is_file() || (is_root_pkg && exe.src_dir_refused) {
                    let (lean_options, strong_args, weak_args) = compose_effective_args(
                        pkg,
                        &exe.lean_options,
                        &exe.more_lean_args,
                        &exe.weak_lean_args,
                    );
                    return Some(DiscoveredModuleSpec {
                        module_name: exe.root.clone(),
                        pkg_name: pkg.name.clone(),
                        pkg_base_name: pkg.base_name.clone(),
                        target_name: exe.name.clone(),
                        is_root_pkg,
                        pkg_root: pkg.pkg_root.clone(),
                        src_root: exe_src,
                        src_path: cand,
                        build_lib_lean_dir,
                        build_native_lib_dir,
                        build_ir_dir,
                        precompile_modules: pkg.precompile_modules,
                        emit_c_default: pkg.precompile_modules,
                        is_exe_target: true,
                        platform_independent: exe.platform_independent.or(pkg.platform_independent),
                        lean_options,
                        strong_args,
                        weak_args,
                        extern_lib_digests: extern_digests,
                        target_needs: exe.target_needs.clone(),
                        pkg_config_digest: pkg.config_digest.clone(),
                        unsupported: pkg.unsupported.clone().or_else(|| exe.unsupported.clone()),
                        native_unsupported: pkg
                            .native_unsupported
                            .clone()
                            .or_else(|| exe.native_unsupported.clone()),
                        link_unsupported: pkg
                            .link_unsupported
                            .clone()
                            .or_else(|| exe.link_unsupported.clone()),
                    });
                }
            }
        }
    }
    // 2. Like Lake's `findTargetModule?`: the last library that can build the module, i.e.
    //    one of its globs matches it or it lies under one of its roots.
    for lib in pkg.libs.iter().rev() {
        let lib_src = match &lib.src_dir {
            Some(sd) => pkg_src_base.join(sd),
            None => pkg_src_base.clone(),
        };
        // Lake's `isBuildableModule`: a glob matches the module, or the module lies under a
        // root that one of the globs selects.
        if lib_can_build_module(lib, mod_name) {
            let cand = lib_src.join(format!("{}.lean", rel_slash));
            // Same `src_dir_refused` keying as the executable arm above.
            if cand.is_file() || (is_root_pkg && lib.src_dir_refused) {
                let (lean_options, strong_args, weak_args) = compose_effective_args(
                    pkg,
                    &lib.lean_options,
                    &lib.more_lean_args,
                    &lib.weak_lean_args,
                );
                let precompile = pkg.precompile_modules || lib.precompile_modules.unwrap_or(false);
                let emit_c_default = precompile
                    || lib.default_facets.iter().any(|f| {
                        matches!(
                            f.as_str(),
                            "c" | "static"
                                | "LeanLib.staticFacet"
                                | "shared"
                                | "LeanLib.sharedFacet"
                        )
                    });
                return Some(DiscoveredModuleSpec {
                    module_name: mod_name.to_string(),
                    pkg_name: pkg.name.clone(),
                    pkg_base_name: pkg.base_name.clone(),
                    target_name: lib.name.clone(),
                    is_root_pkg,
                    pkg_root: pkg.pkg_root.clone(),
                    src_root: lib_src,
                    src_path: cand,
                    build_lib_lean_dir,
                    build_native_lib_dir,
                    build_ir_dir,
                    precompile_modules: precompile,
                    emit_c_default,
                    is_exe_target: false,
                    platform_independent: lib.platform_independent.or(pkg.platform_independent),
                    lean_options,
                    strong_args,
                    weak_args,
                    extern_lib_digests: extern_digests,
                    target_needs: lib.target_needs.clone(),
                    pkg_config_digest: pkg.config_digest.clone(),
                    unsupported: pkg.unsupported.clone().or_else(|| lib.unsupported.clone()),
                    native_unsupported: pkg
                        .native_unsupported
                        .clone()
                        .or_else(|| lib.native_unsupported.clone()),
                    link_unsupported: pkg
                        .link_unsupported
                        .clone()
                        .or_else(|| lib.link_unsupported.clone()),
                });
            }
        }
    }
    // 3. A package without targets: its source directory (Lake has no target to ask).
    let cand = pkg_src_base.join(format!("{}.lean", rel_slash));
    if pkg.libs.is_empty() && pkg.exes.is_empty() && cand.is_file() {
        let (lean_options, strong_args, weak_args) =
            compose_effective_args(pkg, &LeanOptionsMap::new(), &[], &[]);
        return Some(DiscoveredModuleSpec {
            module_name: mod_name.to_string(),
            pkg_name: pkg.name.clone(),
            pkg_base_name: pkg.base_name.clone(),
            target_name: pkg.name.clone(),
            is_root_pkg,
            pkg_root: pkg.pkg_root.clone(),
            src_root: pkg_src_base,
            src_path: cand,
            build_lib_lean_dir,
            build_native_lib_dir,
            build_ir_dir,
            precompile_modules: pkg.precompile_modules,
            emit_c_default: pkg.precompile_modules,
            is_exe_target: false,
            platform_independent: pkg.platform_independent,
            lean_options,
            strong_args,
            weak_args,
            extern_lib_digests: extern_digests,
            target_needs: Vec::new(),
            pkg_config_digest: pkg.config_digest.clone(),
            unsupported: pkg.unsupported.clone(),
            native_unsupported: pkg.native_unsupported.clone(),
            link_unsupported: pkg.link_unsupported.clone(),
        });
    }
    None
}
pub(crate) fn lean_githash_for_bin(lean_bin: &Path) -> Option<String> {
    let canon_bin = lean_bin.canonicalize().ok()?;
    let githash_key = compute_lean_githash_key(&canon_bin);
    let cache = LEAN_INFO_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some((gh, _, _)) = guard.get(&(canon_bin.clone(), githash_key.clone())) {
            return Some(gh.clone());
        }
    }
    let (gh, _) = query_lean_githash_cached(&canon_bin, "/usr/bin:/bin").ok()?;
    let prefix_root = canon_bin
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .filter(|p| p.join("lib/lean").is_dir());
    if let Some(root) = prefix_root {
        if let Ok(mut guard) = cache.lock() {
            guard.insert(
                (canon_bin, githash_key),
                (gh.clone(), root.join("lib/lean"), root.join("lib")),
            );
        }
    }
    Some(gh)
}

pub(crate) fn discover_host_installed_lean_githashes() -> HashSet<String> {
    let mut githashes = HashSet::new();
    let mut elan_roots: Vec<PathBuf> = Vec::new();
    if let Ok(extra_roots) = std::env::var("TURBO_LEAN_ELAN_ROOTS") {
        for r in std::env::split_paths(&extra_roots) {
            if r.is_dir() && !elan_roots.contains(&r) {
                elan_roots.push(r);
            }
        }
    }
    if let Ok(eh) = std::env::var("ELAN_HOME") {
        let p = PathBuf::from(eh);
        if p.is_dir() && !elan_roots.contains(&p) {
            elan_roots.push(p);
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let home_path = PathBuf::from(&home);
        let p = home_path.join(".elan");
        if p.is_dir() && !elan_roots.contains(&p) {
            elan_roots.push(p);
        }
        let mut anc = home_path.parent();
        for _ in 0..3 {
            if let Some(a) = anc {
                for cand in [a.join(".elan"), a.join("caches/elan")] {
                    if cand.is_dir() && !elan_roots.contains(&cand) {
                        elan_roots.push(cand);
                    }
                }
                anc = a.parent();
            }
        }
    }
    for sys_elan in FLEET_SYSTEM_ELAN_ROOTS {
        let p = PathBuf::from(sys_elan);
        if p.is_dir() && !elan_roots.contains(&p) {
            elan_roots.push(p);
        }
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            for bin_name in ["lean", "lean.exe"] {
                let cand = dir.join(bin_name);
                if cand.is_file() {
                    if let Some(gh) = lean_githash_for_bin(&cand) {
                        githashes.insert(gh);
                    }
                }
            }
            if let Some(parent) = dir.parent() {
                if parent.join("toolchains").is_dir() && !elan_roots.contains(&parent.to_path_buf())
                {
                    elan_roots.push(parent.to_path_buf());
                } else if let Some(gp) = parent.parent().and_then(|p| p.parent()) {
                    if gp.join("toolchains").is_dir() && !elan_roots.contains(&gp.to_path_buf()) {
                        elan_roots.push(gp.to_path_buf());
                    }
                }
            }
        }
    }
    for root in elan_roots {
        let tc_dir = root.join("toolchains");
        let Ok(entries) = fs::read_dir(&tc_dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            for bin_rel in ["bin/lean", "bin/lean.exe"] {
                let cand = p.join(bin_rel);
                if cand.is_file() {
                    if let Some(gh) = lean_githash_for_bin(&cand) {
                        githashes.insert(gh);
                    }
                }
            }
        }
    }
    githashes
}

pub(crate) fn lean_githash_for_sysroot_lib_lean(dir: &Path) -> Option<String> {
    let check_root = |p: &Path| -> Option<PathBuf> {
        if !p.ends_with("lib/lean") {
            return None;
        }
        let tc = p.parent()?.parent()?;
        [tc.join("bin/lean"), tc.join("bin/lean.exe")]
            .into_iter()
            .find(|cand| cand.is_file())
    };
    let lean_bin =
        check_root(dir).or_else(|| fs::canonicalize(dir).ok().and_then(|c| check_root(&c)))?;
    lean_githash_for_bin(&lean_bin)
}

pub(crate) fn is_verified_toolchain_olean_file(
    toolchain_lib_lean: &Path,
    lean_githash: Option<&str>,
    olean_path: &Path,
) -> bool {
    if toolchain_lib_lean.as_os_str().is_empty() {
        return false;
    }
    let Some(expected_gh) = lean_githash
        .map(str::trim)
        .filter(|s| !s.is_empty() && *s != "lean-not-installed")
    else {
        return false;
    };
    let Some(canon_tc) = canonicalize_dir_cached(toolchain_lib_lean) else {
        return false;
    };
    let rel_from_tc = if let Ok(rel) = olean_path.strip_prefix(toolchain_lib_lean) {
        rel.to_path_buf()
    } else if let Ok(rel) = olean_path.strip_prefix(&canon_tc) {
        rel.to_path_buf()
    } else {
        return false;
    };
    if rel_from_tc.as_os_str().is_empty() {
        return false;
    }
    let mut cur = canon_tc.clone();
    let comps: Vec<_> = rel_from_tc.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        let std::path::Component::Normal(seg) = comp else {
            return false;
        };
        cur.push(seg);
        let Ok(meta) = fs::symlink_metadata(&cur) else {
            return false;
        };
        if meta.file_type().is_symlink() {
            return false;
        }
        if idx + 1 == comps.len() {
            if !meta.is_file() {
                return false;
            }
        } else if !meta.is_dir() {
            return false;
        }
    }
    let Some((_, hdr_gh)) = read_olean_header_version_and_githash(&cur) else {
        return false;
    };
    hdr_gh.eq_ignore_ascii_case(expected_gh)
}

pub(crate) fn is_builtin_toolchain_prefix_name(mod_name: &str) -> bool {
    mod_name == "Init"
        || mod_name.starts_with("Init.")
        || mod_name == "Std"
        || mod_name.starts_with("Std.")
        || mod_name == "Lean"
        || mod_name.starts_with("Lean.")
        || mod_name == "Lake"
        || mod_name.starts_with("Lake.")
}

pub(crate) fn is_builtin_toolchain_module(
    toolchain_lib_lean: &Path,
    lean_githash: Option<&str>,
    mod_name: &str,
) -> bool {
    if toolchain_lib_lean.as_os_str().is_empty() {
        let is_zero_compiler = lean_githash
            .map(str::trim)
            .is_none_or(|s| s.is_empty() || s == "lean-not-installed");
        return is_zero_compiler && is_builtin_toolchain_prefix_name(mod_name);
    }
    let rel_slash = module_name_to_rel_slash(mod_name);
    let cand = toolchain_lib_lean.join(format!("{}.olean", rel_slash));
    is_verified_toolchain_olean_file(toolchain_lib_lean, lean_githash, &cand)
}

pub(crate) fn is_unshadowed_toolchain_olean_import(
    cfg: &ProjectConfig,
    search_dirs: &[PathBuf],
    mod_name: &str,
    is_untrusted: bool,
) -> bool {
    if resolve_module_in_package(&cfg.root_pkg, true, mod_name).is_some()
        || cfg
            .dep_pkgs
            .iter()
            .any(|dp| resolve_module_in_package(dp, false, mod_name).is_some())
        || earlier_pkg_lib_shadows(cfg, None, mod_name).is_some()
    {
        return false;
    }
    let mut all_dirs: Vec<PathBuf> = search_dirs.to_vec();
    if !cfg.toolchain_lib_lean.as_os_str().is_empty() && !all_dirs.contains(&cfg.toolchain_lib_lean)
    {
        all_dirs.push(cfg.toolchain_lib_lean.clone());
    }
    let Some(first_hit) = resolve_olean_along_search_dirs(&all_dirs, mod_name) else {
        return !is_untrusted
            && cfg.toolchain_lib_lean.as_os_str().is_empty()
            && is_builtin_toolchain_module(
                &cfg.toolchain_lib_lean,
                Some(&cfg.lean_githash),
                mod_name,
            );
    };
    is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &first_hit)
}
pub fn lean_string_mangle(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for ch in s.chars() {
        let code = ch as u32;
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
        } else if ch == '_' {
            out.push_str("__");
        } else if code < 0x100 {
            out.push_str(&format!("_x{:02x}", code));
        } else if code < 0x10000 {
            out.push_str(&format!("_u{:04x}", code));
        } else {
            out.push_str(&format!("_U{:08x}", code));
        }
    }
    out
}

pub(super) fn check_lower_hex_prefix(s: &str, n: usize) -> bool {
    let bytes = s.as_bytes();
    bytes.len() >= n
        && bytes[..n]
            .iter()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
}

pub(super) fn lean_check_disambiguation(mangled: &str) -> bool {
    let rest = mangled.trim_start_matches('_');
    match rest.as_bytes().first().copied() {
        None => true,
        Some(b'x') => check_lower_hex_prefix(&rest[1..], 2),
        Some(b'u') => check_lower_hex_prefix(&rest[1..], 4),
        Some(b'U') => check_lower_hex_prefix(&rest[1..], 8),
        Some(b) => b.is_ascii_digit(),
    }
}

pub fn lean_name_mangle(name: &LeanName, pre: &str) -> String {
    let mut out = String::from(pre);
    let mut prev_part: Option<&LeanNamePart> = None;
    for part in &name.0 {
        match part {
            LeanNamePart::Str(s) => {
                let m = lean_string_mangle(s);
                match prev_part {
                    None => {
                        if lean_check_disambiguation(&m) {
                            out.push_str("00");
                        }
                        out.push_str(&m);
                    }
                    Some(prev) => {
                        let prev_ends_underscore =
                            matches!(prev, LeanNamePart::Str(ps) if ps.ends_with('_'));
                        if prev_ends_underscore || lean_check_disambiguation(&m) {
                            out.push_str("_00");
                        } else {
                            out.push('_');
                        }
                        out.push_str(&m);
                    }
                }
            }
            LeanNamePart::Num(n) => {
                if prev_part.is_some() {
                    out.push('_');
                }
                out.push_str(&n.to_string());
                out.push('_');
            }
        }
        prev_part = Some(part);
    }
    out
}

pub fn lean_mk_module_initialization_stem(mod_or_lib_name: &str, pkg_name: Option<&str>) -> String {
    let parsed = LeanName::from_str_to_name(mod_or_lib_name).unwrap_or_else(|_| {
        LeanName::from_strs(module_name_to_rel_slash(mod_or_lib_name).split('/'))
    });
    let pre = match pkg_name {
        Some(pkg) if !pkg.is_empty() => format!("{}_", lean_string_mangle(pkg)),
        _ => String::new(),
    };
    lean_name_mangle(&parsed, &pre)
}

pub(crate) fn expand_lib_configured_modules(
    pkg: &PackageConfig,
    lib: &LeanLibConfig,
) -> Result<Vec<(String, PathBuf)>> {
    let pkg_src_base = pkg.pkg_root.join(&pkg.src_dir);
    let lib_src = match &lib.src_dir {
        Some(sd) => pkg_src_base.join(sd),
        None => pkg_src_base,
    };
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    let globs_cow: Vec<GlobSpec> = if lib.globs.is_empty() {
        lib.roots.iter().cloned().map(GlobSpec::One).collect()
    } else {
        lib.globs.clone()
    };
    for g in &globs_cow {
        for (m_name, m_path) in expand_glob_in_dir(&lib_src, g, true)? {
            if seen.insert(m_name.clone()) {
                out.push((m_name, m_path));
            }
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, Default)]
pub(crate) struct TrustedAssuranceSurface {
    pub mod_names: HashSet<String>,
    pub canon_paths: HashSet<PathBuf>,
    pub lib_names: HashSet<String>,
    pub exe_names: HashSet<String>,
}

pub(crate) fn discover_trusted_assurance_surface(
    project: &Path,
    pkg: &PackageConfig,
    allowed_axioms: &[String],
) -> TrustedAssuranceSurface {
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let canon_proj = canon(project);
    let mut dep_roots: Vec<PathBuf> = parse_lake_manifest(project, false)
        .map(|(_, pkgs, _)| {
            pkgs.into_iter()
                .filter_map(|mp| {
                    let c = canon(&mp.dir);
                    (c != canon_proj && mp.dir != project).then_some(c)
                })
                .collect()
        })
        .unwrap_or_default();
    dep_roots.sort();
    dep_roots.dedup();
    let pkg_base = project.join(&pkg.src_dir);
    let mut roots = vec![canon(&pkg_base)];
    for dir in pkg
        .libs
        .iter()
        .filter_map(|l| l.src_dir.as_ref())
        .chain(pkg.exes.iter().filter_map(|e| e.src_dir.as_ref()))
    {
        roots.push(canon(&pkg_base.join(dir)));
    }
    if !roots.contains(&canon_proj) {
        roots.push(canon_proj.clone());
    }
    roots.sort_by_key(|r| std::cmp::Reverse(r.components().count()));
    roots.dedup();

    struct ModInfo {
        canon_path: PathBuf,
        imports: Vec<String>,
        is_dot_fixture: bool,
        is_zero_shard_meta_audit: bool,
    }
    let mut all_mods: HashMap<String, ModInfo> = HashMap::new();
    let mut lib_mods: Vec<(String, Vec<String>)> = Vec::new();
    let mut exe_mods: Vec<(String, String)> = Vec::new();

    let mut register_mod = |m_name: String, src: PathBuf| {
        if m_name.is_empty() || all_mods.contains_key(&m_name) {
            return;
        }
        let canon_src = canon(&src);
        if dep_roots.iter().any(|dr| canon_src.starts_with(dr)) {
            return;
        }
        let is_dot_fixture = canon_src.strip_prefix(&canon_proj).ok().is_some_and(|rel| {
            rel.components().any(|c| {
                c.as_os_str()
                    .to_str()
                    .is_some_and(|s| s.starts_with('.') && s != "." && s != "..")
            })
        });
        let Ok(raw) = fs::read_to_string(&src) else {
            return;
        };
        let hdr = parse_header_info(&raw);
        if hdr.header_error.is_some() {
            return;
        }
        let split = splitter::split_lean_source(&raw, &[]);
        let is_zero_shard_meta_audit = split.shards.is_empty()
            && split.hygiene.effective_has_checking_weakening()
            && !split.hygiene.has_checking_weakening_option
            && !split.hygiene.has_sorry
            && !split.hygiene.has_axiom
            && !split.hygiene.has_trust_compiler
            && !split.hygiene.native_violation_under(allowed_axioms);
        all_mods.insert(
            m_name,
            ModInfo {
                canon_path: canon_src,
                imports: hdr.imports,
                is_dot_fixture,
                is_zero_shard_meta_audit,
            },
        );
    };

    for lib in &pkg.libs {
        if let Ok(pairs) = expand_lib_configured_modules(pkg, lib) {
            let mut names = Vec::with_capacity(pairs.len());
            for (m_name, m_path) in pairs {
                names.push(m_name.clone());
                register_mod(m_name, m_path);
            }
            lib_mods.push((lib.name.clone(), names));
        }
    }
    for exe in &pkg.exes {
        if !exe.root.is_empty() {
            if let Some(spec) = resolve_module_in_package(pkg, true, &exe.root) {
                exe_mods.push((exe.name.clone(), exe.root.clone()));
                register_mod(exe.root.clone(), spec.src_path);
            }
        }
    }
    for source in crate::lake_build::collect_project_lean_files(project, false, None) {
        let canon_src = canon(&source);
        if dep_roots.iter().any(|dr| canon_src.starts_with(dr)) {
            continue;
        }
        let Some(root) = roots.iter().find(|r| canon_src.starts_with(r)) else {
            continue;
        };
        let Ok(rel) = canon_src.strip_prefix(root) else {
            continue;
        };
        let m_name = format_lean_module_name_from_parts(
            rel.with_extension("")
                .components()
                .filter_map(|c| c.as_os_str().to_str()),
        );
        register_mod(m_name, source);
    }

    let mut cand: HashSet<String> = all_mods
        .iter()
        .filter(|(_, info)| info.is_dot_fixture || info.is_zero_shard_meta_audit)
        .map(|(m, _)| m.clone())
        .collect();

    // Closed sink-cone pruning: remove any candidate imported by a module outside `cand`.
    let mut changed = !cand.is_empty();
    while changed {
        changed = false;
        let mut to_remove = Vec::new();
        for (importer, info) in &all_mods {
            if cand.contains(importer) {
                continue;
            }
            for imp in &info.imports {
                if cand.contains(imp) {
                    to_remove.push(imp.clone());
                }
            }
        }
        for bad in to_remove {
            if cand.remove(&bad) {
                changed = true;
            }
        }
    }
    if cand.is_empty() {
        return TrustedAssuranceSurface::default();
    }

    let canon_paths: HashSet<PathBuf> = cand
        .iter()
        .filter_map(|m| all_mods.get(m).map(|i| i.canon_path.clone()))
        .collect();
    let lib_names: HashSet<String> = lib_mods
        .into_iter()
        .filter(|(_, names)| !names.is_empty() && names.iter().any(|m| cand.contains(m)))
        .map(|(l, _)| l)
        .collect();
    let exe_names: HashSet<String> = exe_mods
        .into_iter()
        .filter(|(_, root)| cand.contains(root))
        .map(|(e, _)| e)
        .collect();
    TrustedAssuranceSurface {
        mod_names: cand,
        canon_paths,
        lib_names,
        exe_names,
    }
}

/// Build the deterministic module dependency DAG for `cfg` and requested `targets` (trusted mode).
pub fn build_module_dag(cfg: &ProjectConfig, targets: &[String]) -> Result<ModuleDag> {
    build_module_dag_with_trust(cfg, targets, false)
}

/// Build the deterministic module dependency DAG for `cfg` and requested `targets` with explicit `is_untrusted` policy.
/// When `is_untrusted` is true, pre-existing `.olean` artifacts in dependency packages or `LEAN_PATH`
/// are never trusted from the checkout; all dependency package modules become DAG nodes verified/restored
/// via the host `TurboStore` CAS or compiled inside the sandbox.
pub(crate) fn global_emit_c_enabled() -> bool {
    ["TURBO_LEAN_EMIT_C", "TURBO_LEAN_LAKE_COMPAT"]
        .into_iter()
        .any(|k| {
            std::env::var(k)
                .map(|v| v.trim() == "1" || v.eq_ignore_ascii_case("true"))
                .unwrap_or(false)
        })
}

pub(crate) fn resolve_lean_file_to_workspace_target(
    cfg: &ProjectConfig,
    file_path: &Path,
) -> Option<(String, DiscoveredModuleSpec)> {
    let mut candidate_files: Vec<PathBuf> = Vec::new();
    if file_path.is_absolute() {
        candidate_files.push(file_path.to_path_buf());
    } else {
        candidate_files.push(cfg.root_pkg.pkg_root.join(file_path));
        if let Ok(cwd) = std::env::current_dir() {
            let cwd_cand = cwd.join(file_path);
            if !candidate_files.contains(&cwd_cand) {
                candidate_files.push(cwd_cand);
            }
        }
    }
    let resolved_file = candidate_files
        .into_iter()
        .find(|p| p.is_file())
        .and_then(|p| p.canonicalize().ok())?;
    if resolved_file.extension().and_then(|s| s.to_str()) != Some("lean") {
        return None;
    }

    for (is_root, pkg) in
        std::iter::once((true, &cfg.root_pkg)).chain(cfg.dep_pkgs.iter().map(|dp| (false, dp)))
    {
        let pkg_src_base = pkg.pkg_root.join(&pkg.src_dir);
        let mut src_roots: Vec<PathBuf> = Vec::new();
        for lib in pkg.libs.iter().rev() {
            let lr = match &lib.src_dir {
                Some(sd) => pkg_src_base.join(sd),
                None => pkg_src_base.clone(),
            };
            if let Ok(c) = lr.canonicalize() {
                if !src_roots.contains(&c) {
                    src_roots.push(c);
                }
            }
        }
        for exe in pkg.exes.iter().rev() {
            let er = match &exe.src_dir {
                Some(sd) => pkg_src_base.join(sd),
                None => pkg_src_base.clone(),
            };
            if let Ok(c) = er.canonicalize() {
                if !src_roots.contains(&c) {
                    src_roots.push(c);
                }
            }
        }
        if let Ok(c) = pkg_src_base.canonicalize() {
            if !src_roots.contains(&c) {
                src_roots.push(c);
            }
        }
        for sr in src_roots {
            if let Ok(rel) = resolved_file.strip_prefix(&sr) {
                let mod_name = rel_slash_to_module_name(&rel.with_extension("").to_string_lossy());
                if mod_name.is_empty() {
                    continue;
                }
                if let Some(spec) = resolve_module_in_package(pkg, is_root, &mod_name) {
                    let spec_canon = spec
                        .src_path
                        .canonicalize()
                        .unwrap_or_else(|_| spec.src_path.clone());
                    if spec_canon == resolved_file {
                        let target_str = if is_root {
                            format!("+{mod_name}")
                        } else {
                            let pkg_base = if pkg.base_name.is_empty() {
                                &pkg.name
                            } else {
                                &pkg.base_name
                            };
                            format!("{pkg_base}/+{mod_name}")
                        };
                        return Some((target_str, spec));
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn normalize_build_target_spec(cfg: &ProjectConfig, raw_target: &str) -> String {
    let trimmed = raw_target.trim();
    if trimmed.is_empty() || trimmed.starts_with('@') || trimmed.starts_with('+') {
        return trimmed.to_string();
    }
    let (base, facet_opt) = match trimmed.rsplit_once(':') {
        Some((b, f)) if b.ends_with(".lean") => (b.trim(), Some(f.trim())),
        _ => (trimmed, None),
    };
    if !base.ends_with(".lean") {
        return trimmed.to_string();
    }
    if let Some((mod_target, _)) = resolve_lean_file_to_workspace_target(cfg, Path::new(base)) {
        match facet_opt {
            Some(f) if !f.is_empty() => format!("{mod_target}:{f}"),
            _ => mod_target,
        }
    } else {
        trimmed.to_string()
    }
}

pub(crate) fn normalize_build_targets(cfg: &ProjectConfig, targets: &[String]) -> Vec<String> {
    targets
        .iter()
        .map(|t| normalize_build_target_spec(cfg, t))
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedExeLinkTarget {
    pub pkg_root: PathBuf,
    pub lake_spec: String,
    pub binary_path: PathBuf,
}

fn pkg_declares_target(p: &PackageConfig, name: &str) -> bool {
    p.libs.iter().any(|l| l.name == name)
        || p.exes.iter().any(|e| e.name == name)
        || p.inputs.iter().any(|i| i.name == name)
        || p.custom_targets.iter().any(|c| c == name)
        || p.extern_libs
            .iter()
            .any(|e| e.name == name || (!e.name.is_empty() && format!("{}.static", e.name) == name))
}

/// Resolve all `lean_exe` binary targets selected by `targets` (or by root package `defaultTargets`
/// when `targets.is_empty()`), returning `(exe_targets, module_prep_targets)` where any `:exe` facet
/// on a matched `lean_exe` is normalized to `:default` for `build_project_modules_native`.
pub(crate) fn resolve_requested_exe_link_targets(
    cfg: &ProjectConfig,
    targets: &[String],
) -> Result<(Vec<ResolvedExeLinkTarget>, Vec<String>)> {
    let normalized = normalize_build_targets(cfg, targets);
    let root_pkg = &cfg.root_pkg;
    let ws_pkgs = || std::iter::once(root_pkg).chain(cfg.dep_pkgs.iter());
    let mut exe_targets: Vec<ResolvedExeLinkTarget> = Vec::new();
    let mut seen_specs: BTreeSet<String> = BTreeSet::new();
    let mut push_exe = |pkg: &PackageConfig, exe: &LeanExeConfig| {
        // An executable whose configuration the reader could not fully read
        // ([`exe_has_lake_build_spec`], e.g. a duplicate root in a dependency) is never
        // handed to Lake as a link target.
        if !exe_has_lake_build_spec(exe) { return; }
        let lake_spec = exe_lake_build_spec(pkg, exe);
        if seen_specs.insert(lake_spec.clone()) {
            exe_targets.push(ResolvedExeLinkTarget {
                pkg_root: pkg.pkg_root.clone(),
                lake_spec,
                binary_path: pkg.exe_binary_path(exe),
            });
        }
    };
    let push_default_pkg_exes =
        |pkg: &PackageConfig, push: &mut dyn FnMut(&PackageConfig, &LeanExeConfig)| -> Result<()> {
            if !pkg.default_targets.is_empty() {
                for dt in &pkg.default_targets {
                    if let Some(exe) = pkg.exes.iter().find(|e| e.name == *dt) {
                        // A default-target entry naming an executable the reader refused gets
                        // the same error as an explicit request: Lake would build and link it
                        // for this request, and a silent drop would report success without
                        // the binary.
                        if let Some(why) = exe_refusal_reason(exe) {
                            anyhow::bail!(
                                "cannot build `{}` (a default target of `{}`): {why}",
                                exe.name,
                                pkg_target_base_name(pkg)
                            );
                        }
                        push(pkg, exe);
                    }
                }
            } else {
                // No `defaultTargets` means every target is selected - turbo-lean's OWN model
                // (`finalize_package_config` reads an empty list the same way), and a
                // DELIBERATE divergence from Lake: Lake v4.36.0 builds NOTHING for an
                // empty-defaults package (`resolveDefaultPackageTarget` flat-maps the empty
                // list, Lake/CLI/Build.lean:115-118, and the no-argument path goes through it
                // too). The checker's posture is to take the whole selection, so an
                // executable the reader refused errors exactly like a named default target
                // above: handing out only part of a selection it could not fully read would
                // report a verified state nothing verified.
                for exe in &pkg.exes {
                    if let Some(why) = exe_refusal_reason(exe) {
                        anyhow::bail!(
                            "cannot build `{}` (selected by `{}`, which declares no default targets): {why}",
                            exe.name,
                            pkg_target_base_name(pkg)
                        );
                    }
                    push(pkg, exe);
                }
            }
            Ok(())
        };
    if normalized.is_empty() {
        let mut push_non_excluded = |pkg: &PackageConfig, exe: &LeanExeConfig| {
            if !exe_source_excluded_by_cli(pkg, exe) {
                push_exe(pkg, exe);
            }
        };
        push_default_pkg_exes(root_pkg, &mut push_non_excluded)?;
        return Ok((exe_targets, Vec::new()));
    }
    let mut module_prep_targets = Vec::with_capacity(normalized.len());
    for raw_target in &normalized {
        let raw_trimmed = raw_target.trim();
        let explicit_pkg = raw_trimmed.starts_with('@');
        let explicit_workspace_module = !explicit_pkg && raw_trimmed.starts_with('+');
        let t = raw_trimmed.strip_prefix('@').unwrap_or(raw_trimmed);
        if t.matches(':').count() > 1 {
            module_prep_targets.push(raw_target.clone());
            continue;
        }
        let (target_base, facet_opt) = match t.split_once(':') {
            Some((b, f)) => (b.trim(), Some(f.trim())),
            None => (t.trim(), None),
        };
        if facet_opt.is_some_and(|f| !matches!(f, "default" | "exe")) {
            module_prep_targets.push(raw_target.clone());
            continue;
        }
        let slash_parts: Vec<&str> = target_base.split('/').collect();
        let (pkg_filter, item_raw, explicit_pkg_item_mod) = match slash_parts.as_slice() {
            [only] => (None, *only, false),
            [pkg, item] => (
                Some((*pkg).trim()),
                (*item).trim(),
                (*item).trim().starts_with('+'),
            ),
            _ => {
                module_prep_targets.push(raw_target.clone());
                continue;
            }
        };
        if explicit_workspace_module || explicit_pkg_item_mod {
            module_prep_targets.push(raw_target.clone());
            continue;
        }
        let find_pkg = |spec: &str| -> Option<&PackageConfig> {
            if spec.is_empty() {
                Some(root_pkg)
            } else {
                ws_pkgs().find(|p| pkg_matches_cli_spec(p, spec))
            }
        };
        let item_body = item_raw.strip_prefix('+').unwrap_or(item_raw);
        let item_name = if item_raw.is_empty() || (explicit_pkg && pkg_filter.is_none()) {
            String::new()
        } else if let Ok(name) = lake_module_ident(item_body) {
            name
        } else {
            module_prep_targets.push(raw_target.clone());
            continue;
        };
        let mut matched_exe_with_exe_facet = false;
        if let Some(pf) = pkg_filter {
            if let Some(pkg) = find_pkg(pf.strip_prefix('@').unwrap_or(pf)) {
                if item_raw.is_empty() && facet_opt.is_none() {
                    push_default_pkg_exes(pkg, &mut push_exe)?;
                } else if !item_raw.is_empty() {
                    let lib_shadows = pkg.libs.iter().any(|l| l.name == item_name);
                    if !lib_shadows {
                        if let Some(exe) = pkg.exes.iter().find(|e| e.name == item_name) {
                            // An explicit request for an executable the reader refused is an
                            // error carrying the reader's reason, never a silent skip.
                            if let Some(why) = exe_refusal_reason(exe) {
                                anyhow::bail!("cannot build `{raw_trimmed}`: {why}");
                            }
                            push_exe(pkg, exe);
                            if facet_opt == Some("exe") {
                                matched_exe_with_exe_facet = true;
                            }
                        }
                    }
                }
            }
        } else if explicit_pkg {
            if facet_opt.is_none() {
                if let Some(pkg) = find_pkg(item_raw) {
                    push_default_pkg_exes(pkg, &mut push_exe)?;
                }
            }
        } else if item_raw.is_empty() {
            if facet_opt.is_none() {
                push_default_pkg_exes(root_pkg, &mut push_exe)?;
            }
        } else if let Some(pkg) = ws_pkgs().find(|p| pkg_declares_target(p, &item_name)) {
            let lib_shadows = pkg.libs.iter().any(|l| l.name == item_name);
            if !lib_shadows {
                if let Some(exe) = pkg.exes.iter().find(|e| e.name == item_name) {
                    // An explicit request for an executable the reader refused is an error
                    // carrying the reader's reason, never a silent skip.
                    if let Some(why) = exe_refusal_reason(exe) {
                        anyhow::bail!("cannot build `{raw_trimmed}`: {why}");
                    }
                    push_exe(pkg, exe);
                    if facet_opt == Some("exe") {
                        matched_exe_with_exe_facet = true;
                    }
                }
            }
        } else if facet_opt.is_none() {
            if let Some(pkg) = find_pkg(item_body) {
                push_default_pkg_exes(pkg, &mut push_exe)?;
            }
        }
        if matched_exe_with_exe_facet {
            let prefix = if explicit_pkg { "@" } else { "" };
            module_prep_targets.push(format!("{prefix}{target_base}:default"));
        } else {
            module_prep_targets.push(raw_target.clone());
        }
    }
    Ok((exe_targets, module_prep_targets))
}

/// First module, in import order from `spec`, of a clean git-pinned dependency in `spec`'s
/// dependency-package import closure whose host reads keep turbo-lean from reusing its Lake-built
/// `.olean` (`source_ineligible_for_stamp_reuse`); `[host_effects] trust` can admit such a module.
/// Diagnostic only: names why a dependency module fell through to a DAG node.
fn untrusted_host_reader_in_dep_closure(
    cfg: &ProjectConfig,
    spec: &DiscoveredModuleSpec,
    memo: &mut DepClosureMemo,
) -> Option<String> {
    let mut visited: HashSet<(PathBuf, String)> = HashSet::new();
    let mut queue: VecDeque<DiscoveredModuleSpec> = VecDeque::from([spec.clone()]);
    while let Some(cur) = queue.pop_front() {
        if cur.is_root_pkg || !visited.insert((cur.pkg_root.clone(), cur.module_name.clone())) {
            continue;
        }
        if let Ok(an) = load_source_analysis_cached(&cur.src_path) {
            let clean_pinned = canonicalize_dir_cached(&cur.pkg_root)
                .is_some_and(|root| pkg_root_is_clean_git_pinned_dep(cfg, &root));
            if clean_pinned
                && source_ineligible_for_stamp_reuse_from_analysis(
                    cfg,
                    &cur.pkg_root,
                    &cur.module_name,
                    &cur.src_path,
                    &an,
                )
            {
                return Some(cur.module_name);
            }
            for imp in &an.header.imports {
                if let [sub] = memo.resolve_dep_pkg_matches(cfg, imp) {
                    queue.push_back(sub.clone());
                }
            }
            continue;
        }
        let Some((src_arc, _, hdr)) =
            crate::lake_build::read_source_text_blake3_and_header_cached(&cur.src_path)
        else {
            continue;
        };
        let src: &str = src_arc.as_ref();
        let clean_pinned = canonicalize_dir_cached(&cur.pkg_root)
            .is_some_and(|root| pkg_root_is_clean_git_pinned_dep(cfg, &root));
        if clean_pinned
            && source_ineligible_for_stamp_reuse(
                cfg,
                &cur.pkg_root,
                &cur.module_name,
                &cur.src_path,
                src,
            )
        {
            return Some(cur.module_name);
        }
        for imp in hdr.imports {
            if let [sub] = memo.resolve_dep_pkg_matches(cfg, &imp) {
                queue.push_back(sub.clone());
            }
        }
    }
    None
}

pub(super) fn collect_prebuilt_dep_pkg_closure_for_statement(
    cfg: &ProjectConfig,
    initial_spec: &DiscoveredModuleSpec,
    importer_needs_import_dynlibs: bool,
    importer_needs_c: bool,
    require_git_pinned_pkgs: bool,
    memo: &mut DepClosureMemo,
) -> Result<Option<Vec<(String, PathBuf)>>> {
    if initial_spec.precompile_modules || importer_needs_import_dynlibs {
        return Ok(None);
    }
    let memo_key = (
        initial_spec.pkg_root.clone(),
        initial_spec.module_name.clone(),
        importer_needs_c,
        require_git_pinned_pkgs,
    );
    if let Some(cached) = memo.prebuilt_closure.get(&memo_key) {
        return match cached {
            Ok(v) => Ok(v.clone()),
            Err(msg) => anyhow::bail!("{msg}"),
        };
    }
    let res: Result<Option<Vec<(String, PathBuf)>>> = (|| {
        let mut visited: HashSet<(PathBuf, String)> = HashSet::new();
        let mut queue: VecDeque<DiscoveredModuleSpec> = VecDeque::new();
        let mut olean_pairs = Vec::new();
        visited.insert((
            initial_spec.pkg_root.clone(),
            initial_spec.module_name.clone(),
        ));
        queue.push_back(initial_spec.clone());
        while let Some(cur) = queue.pop_front() {
            if cur.pkg_root != initial_spec.pkg_root || cur.module_name != initial_spec.module_name
            {
                let sub_key = (
                    cur.pkg_root.clone(),
                    cur.module_name.clone(),
                    importer_needs_c,
                    require_git_pinned_pkgs,
                );
                if let Some(sub_cached) = memo.prebuilt_closure.get(&sub_key) {
                    match sub_cached {
                        Ok(Some(sub_pairs)) => {
                            olean_pairs.extend(sub_pairs.iter().cloned());
                            continue;
                        }
                        Ok(None) => return Ok(None),
                        Err(msg) => anyhow::bail!("{msg}"),
                    }
                }
            }
            let unit_key = (
                cur.pkg_root.clone(),
                cur.module_name.clone(),
                importer_needs_c,
                require_git_pinned_pkgs,
            );
            let unit_res = if let Some(cached_unit) = memo.prebuilt_unit_memo.get(&unit_key) {
                cached_unit.clone()
            } else {
                let computed_unit: Result<Option<(PathBuf, Vec<String>)>, String> = (|| {
                    let is_git_pinned =
                        !cur.is_root_pkg && is_git_pinned_manifest_package(cfg, &cur);
                    if require_git_pinned_pkgs && !is_git_pinned {
                        return Ok(None);
                    }
                    let (cur_hdr, disallowed_host, cur_src_lake_h) =
                        if let Ok(an) = load_source_analysis_cached(&cur.src_path) {
                            if is_git_pinned {
                                if an.hygiene.has_checking_weakening_option {
                                    let raw = fs::read_to_string(&cur.src_path).unwrap_or_default();
                                    splitter::reject_git_pinned_dep_checking_weakening(&raw)
                                        .with_context(|| {
                                            format!(
                                                "Module {} ({})",
                                                cur.module_name,
                                                cur.src_path.display()
                                            )
                                        })
                                        .map_err(|e| format!("{e:#}"))?;
                                }
                            } else if an.hygiene.checking_weakening_for_module(&cur.module_name) {
                                let raw = fs::read_to_string(&cur.src_path).unwrap_or_default();
                                splitter::reject_checking_weakening_for_module(&cur.module_name, &raw)
                                    .with_context(|| {
                                        format!(
                                            "Module {} ({})",
                                            cur.module_name,
                                            cur.src_path.display()
                                        )
                                    })
                                    .map_err(|e| format!("{e:#}"))?;
                            }
                            let dis = spec_source_has_disallowed_elab_host_effects_from_analysis(
                                cfg, &cur, &an,
                            );
                            (an.header.clone(), dis, an.lake_text_hash)
                        } else {
                            let (src_arc, _, cached_hdr_opt) = if let Some((s, _, h)) =
                                crate::lake_build::read_source_text_blake3_and_header_cached(
                                    &cur.src_path,
                                )
                            {
                                (s, (), Some(h))
                            } else if let Ok(s) = fs::read_to_string(&cur.src_path) {
                                (std::sync::Arc::from(s), (), None)
                            } else {
                                return Ok(None);
                            };
                            let src: &str = src_arc.as_ref();
                            if is_git_pinned {
                                splitter::reject_git_pinned_dep_checking_weakening(src)
                                    .with_context(|| {
                                        format!(
                                            "Module {} ({})",
                                            cur.module_name,
                                            cur.src_path.display()
                                        )
                                    })
                                    .map_err(|e| format!("{e:#}"))?;
                            } else {
                                splitter::reject_checking_weakening_for_module(&cur.module_name, src)
                                    .with_context(|| {
                                        format!(
                                            "Module {} ({})",
                                            cur.module_name,
                                            cur.src_path.display()
                                        )
                                    })
                                    .map_err(|e| format!("{e:#}"))?;
                            }
                            let dis = spec_source_has_disallowed_elab_host_effects(cfg, &cur, src);
                            let h = cached_hdr_opt.unwrap_or_else(|| parse_header_info(src));
                            (h, dis, lake_hash_text(src))
                        };
                    if disallowed_host {
                        return Ok(None);
                    }
                    let hdr = cur_hdr;
                    if hdr.header_error.is_some() {
                        return Ok(None);
                    }
                    let rel_slash = module_name_to_rel_slash(&cur.module_name);
                    let olean_path = cur.build_lib_lean_dir.join(format!("{}.olean", rel_slash));
                    if !is_regular_nonempty_file(&olean_path) {
                        return Ok(None);
                    }
                    let c_path = cur.build_ir_dir.join(format!("{}.c", rel_slash));
                    let Ok(tv) = verify_trace_outputs_against_artifacts_ext(
                        &olean_path,
                        hdr.is_module,
                        Some((c_path.as_path(), importer_needs_c)),
                        true,
                    ) else {
                        return Ok(None);
                    };
                    if lake_trace_inputs(&tv).is_some() {
                        let expected_src_h = format!("{:016x}", cur_src_lake_h);
                        let src_matched = trace_recorded_src_hash(&tv)
                            == Some(expected_src_h.as_str())
                            || tv
                                .pointer("/inputs/3/1")
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s == expected_src_h)
                            || tv
                                .pointer("/inputs/4/1")
                                .and_then(|v| v.as_str())
                                .is_some_and(|s| s == expected_src_h);
                        if !src_matched {
                            return Ok(None);
                        }
                    }
                    let mut lc_visiting = HashSet::new();
                    if lake_closure_export_info(
                        cfg,
                        &cur,
                        false,
                        &mut memo.lake_closure_cache,
                        &mut lc_visiting,
                    )
                    .is_none()
                    {
                        return Ok(None);
                    }
                    Ok(Some((olean_path, hdr.imports)))
                })(
                );
                memo.prebuilt_unit_memo
                    .insert(unit_key, computed_unit.clone());
                computed_unit
            };
            let (olean_path, unit_imports) = match unit_res {
                Ok(Some(pair)) => pair,
                Ok(None) => return Ok(None),
                Err(msg) => anyhow::bail!("{msg}"),
            };
            olean_pairs.push((cur.module_name.clone(), olean_path));
            for imp in unit_imports {
                let matches = memo.resolve_dep_pkg_matches(cfg, &imp);
                if matches.len() > 1 {
                    let pkg_names: Vec<String> =
                        matches.iter().map(|m| m.pkg_name.clone()).collect();
                    anyhow::bail!(
                        "Ambiguous module import `{}` (imported by `{}`) resolved in multiple dependency packages: {:?}",
                        imp,
                        cur.module_name,
                        pkg_names
                    );
                }
                if let Some(sub_spec) = matches.first().cloned() {
                    if sub_spec.precompile_modules
                        || earlier_pkg_lib_shadows(cfg, Some(&sub_spec.build_lib_lean_dir), &imp)
                            .is_some()
                    {
                        return Ok(None);
                    }
                    let key = (sub_spec.pkg_root.clone(), sub_spec.module_name.clone());
                    if visited.insert(key) {
                        queue.push_back(sub_spec);
                    }
                    continue;
                }
                if memo.resolve_root_pkg_importable(cfg, &imp).is_some() {
                    return Ok(None);
                }
                match resolve_import_site(cfg, &imp) {
                    ImportSite::Toolchain if memo.is_unshadowed_toolchain(cfg, &imp) => {
                        continue;
                    }
                    ImportSite::Prebuilt(pb_path) => {
                        if let Some(pb_closure) =
                            memo.collect_prebuilt_olean_closure(cfg, &imp, &pb_path)
                        {
                            olean_pairs.extend(pb_closure);
                            continue;
                        }
                    }
                    _ => {}
                }
                return Ok(None);
            }
        }
        olean_pairs.sort_by(|a, b| a.0.cmp(&b.0));
        olean_pairs.dedup_by(|a, b| a.0 == b.0);
        Ok(Some(olean_pairs))
    })();
    memo.prebuilt_closure.insert(
        memo_key,
        match &res {
            Ok(v) => Ok(v.clone()),
            Err(e) => Err(format!("{e:#}")),
        },
    );
    res
}

pub(super) type LakeRecipeMemoKey = (PathBuf, String, PathBuf, String, Vec<String>, String);
pub(super) type LakeRecipeMemoVal = Vec<(String, PathBuf, String)>;
pub(super) static LAKE_RECIPE_MEMO: OnceLock<Mutex<HashMap<LakeRecipeMemoKey, LakeRecipeMemoVal>>> =
    OnceLock::new();
pub(super) static LAKE_MAT_PERSISTENT_MEMO: OnceLock<Mutex<HashMap<String, LakeRecipeMemoVal>>> =
    OnceLock::new();

pub(super) fn pkg_non_lake_tree_digest(pkg: &PackageConfig) -> Option<String> {
    let root = canonicalize_dir_cached(&pkg.pkg_root)?;
    let build_abs = if pkg.build_dir.is_absolute() {
        pkg.build_dir.clone()
    } else {
        root.join(&pkg.build_dir)
    };
    let mut entries: Vec<(Vec<u8>, [u8; 32])> = Vec::new();
    let iter = walkdir::WalkDir::new(&root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            if e.depth() == 0 {
                return true;
            }
            let name = e.file_name();
            if name == ".lake" || name == ".git" {
                return false;
            }
            e.path() != build_abs
        });
    for entry in iter {
        let entry = entry.ok()?;
        if entry.path_is_symlink() {
            return None;
        }
        if entry.file_type().is_dir() {
            continue;
        }
        if !entry.file_type().is_file() {
            return None;
        }
        let rel = entry.path().strip_prefix(&root).ok()?;
        let digest = crate::lake_build::compute_cached_source_blake3_bytes(entry.path())?;
        entries.push((rel.as_os_str().as_encoded_bytes().to_vec(), digest));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut h = blake3::Hasher::new();
    h.update(b"turbo-lean-pkg-recipe-tree-v1\n");
    for (rel, digest) in &entries {
        update_hasher_lp(&mut h, rel);
        h.update(digest);
    }
    Some(h.finalize().to_hex().to_string())
}

pub(crate) fn seed_materialized_lake_recipes_into_snapshot_pkg(
    cfg: &ProjectConfig,
    src_pkg: &PackageConfig,
    dst_pkg_root: &Path,
) -> Result<()> {
    let names = required_lake_recipe_names(&cfg.root_pkg.pkg_root, src_pkg, cfg.is_untrusted);
    if names.is_empty() {
        return Ok(());
    }
    let src_root = src_pkg.pkg_root.canonicalize()?;
    let mut raw_hashes: HashMap<String, String> = HashMap::with_capacity(names.len());
    for name in &names {
        let Some(inp) = src_pkg.inputs.iter().find(|i| &i.name == name) else {
            continue;
        };
        let src_art = src_root.join(&inp.path).canonicalize()?;
        anyhow::ensure!(
            src_art.starts_with(&src_root) && src_art.is_file(),
            "Materialized Lake artifact `{}/{name}` escaped package root",
            src_pkg.name
        );
        let (actual_input_hash, _) = hash_input_target(&src_pkg.pkg_root, inp)?;
        anyhow::ensure!(
            actual_input_hash == inp.blake3,
            "Materialized Lake artifact `{}/{name}` changed on disk",
            src_pkg.name
        );
        let bytes = fs::read(&src_art)?;
        let raw_hash = blake3::hash(&bytes).to_hex().to_string();
        if let Some(ext) = src_pkg.extern_libs.iter().find(|e| &e.name == name) {
            anyhow::ensure!(
                ext.static_artifact_blake3.as_ref() == Some(&raw_hash),
                "Materialized extern library `{}/{name}` changed on disk",
                src_pkg.name
            );
        }
        let dst_art = dst_pkg_root.join(&inp.path);
        if let Some(parent) = dst_art.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&dst_art, &bytes)?;
        raw_hashes.insert(name.clone(), raw_hash);
    }
    let dst_canon = dst_pkg_root.canonicalize()?;
    let mut dummy_pkg = src_pkg.clone();
    dummy_pkg.pkg_root = dst_canon.clone();
    if let (Some(td), Ok(raw_dst_cfg)) = (
        pkg_non_lake_tree_digest(&dummy_pkg),
        resolve_package_config(&dst_canon, false),
    ) {
        let mut items = Vec::with_capacity(names.len());
        for name in &names {
            if let (Some(inp), Some(raw_h)) = (
                src_pkg.inputs.iter().find(|i| &i.name == name),
                raw_hashes.get(name),
            ) {
                let dst_art = dst_canon.join(&inp.path).canonicalize()?;
                items.push((name.clone(), dst_art, raw_h.clone()));
            }
        }
        if items.len() == names.len() {
            let key = (
                cfg.lean_bin.clone(),
                cfg.lean_githash.clone(),
                dst_canon,
                raw_dst_cfg.config_digest,
                names,
                td,
            );
            let memo = LAKE_RECIPE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
            if let Ok(mut g) = memo.lock() {
                if g.len() >= 256 {
                    g.clear();
                }
                g.insert(key, items);
            }
        }
    }
    Ok(())
}

/// Lean loads a package's `extern_lib` archives only through `precompileModules` shared
/// libraries. Otherwise the archive is linked into executables and cannot change an `.olean`,
/// `.ilean` or `.c`, so module keys must not depend on its bytes: they differ between C
/// compilers, and between a trusted Lake recipe build and an untrusted prebuilt archive.
pub(crate) fn pkg_extern_libs_reach_elaboration(pkg: &PackageConfig) -> bool {
    pkg.precompile_modules || pkg.libs.iter().any(|l| l.precompile_modules == Some(true))
}

/// The materialized recipes folded into a package digest; extern_lib archives only when
/// `fold_externs`.
fn folded_lake_recipe_names(
    root_pkg_root: &Path,
    pkg: &PackageConfig,
    is_untrusted: bool,
    fold_externs: bool,
) -> Vec<String> {
    let mut names = required_lake_recipe_names(root_pkg_root, pkg, is_untrusted);
    if !fold_externs {
        names.retain(|n| !pkg.extern_libs.iter().any(|e| &e.name == n));
    }
    names
}

pub(crate) fn required_lake_recipe_names(
    root_pkg_root: &Path,
    pkg: &PackageConfig,
    is_untrusted: bool,
) -> Vec<String> {
    if is_untrusted {
        return Vec::new();
    }
    let pkg_has_precompile = pkg_extern_libs_reach_elaboration(pkg);
    let materialize_custom_targets = pkg.pkg_root == root_pkg_root || pkg_has_precompile;
    pkg.custom_targets
        .iter()
        .filter(|_| materialize_custom_targets)
        .cloned()
        .chain(
            pkg.extern_libs
                .iter()
                .filter(|e| e.is_dynamic_recipe)
                .map(|e| e.name.clone()),
        )
        .collect()
}

fn hash_optional_file_bytes(h: &mut blake3::Hasher, label: &str, path: &Path) -> Option<()> {
    update_hasher_lp(h, label.as_bytes());
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return None;
            }
            let bytes = fs::read(path).ok()?;
            h.update(b"present\n");
            h.update(blake3::hash(&bytes).as_bytes());
            Some(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            h.update(b"absent\n");
            Some(())
        }
        Err(_) => None,
    }
}

/// Resolve a git repository's HEAD commit SHA directly from `.git` files without executing `git`.
/// Returns:
/// - `Some(None)` if `pkg_root` has no `.git` entry;
/// - `Some(Some(sha))` if `.git` exists and HEAD cleanly resolves to a hex commit SHA;
/// - `None` if `.git` exists but cannot be resolved cleanly (fail-closed cache miss).
pub(crate) fn read_git_head_sha_no_exec(pkg_root: &Path) -> Option<Option<String>> {
    let dot_git = pkg_root.join(".git");
    let meta = match fs::symlink_metadata(&dot_git) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Some(None),
        Err(_) => return None,
    };
    let gitdir = if meta.file_type().is_dir() {
        dot_git.canonicalize().ok()?
    } else if meta.file_type().is_file() {
        let txt = fs::read_to_string(&dot_git).ok()?;
        let rest = txt.trim().strip_prefix("gitdir:")?.trim();
        let p = PathBuf::from(rest);
        let abs = if p.is_absolute() {
            p
        } else {
            pkg_root.join(p)
        };
        abs.canonicalize().ok()?
    } else {
        return None;
    };
    let commondir = {
        let cd_file = gitdir.join("commondir");
        if cd_file.is_file() {
            let rel = fs::read_to_string(&cd_file).ok()?;
            let p = PathBuf::from(rel.trim());
            let abs = if p.is_absolute() { p } else { gitdir.join(p) };
            abs.canonicalize().ok()?
        } else {
            gitdir.clone()
        }
    };
    let head_txt = fs::read_to_string(gitdir.join("HEAD")).ok()?;
    let head_trimmed = head_txt.trim();
    let is_hex_sha = |s: &str| {
        (s.len() == 40 || s.len() == 64) && s.bytes().all(|b| b.is_ascii_hexdigit())
    };
    if let Some(ref_name) = head_trimmed.strip_prefix("ref:") {
        let ref_name = ref_name.trim();
        if ref_name.is_empty() || ref_name.contains("..") || ref_name.starts_with('/') {
            return None;
        }
        for base in [&gitdir, &commondir] {
            let ref_path = base.join(ref_name);
            if let Ok(s) = fs::read_to_string(&ref_path) {
                let sha = s.trim();
                if is_hex_sha(sha) {
                    return Some(Some(sha.to_ascii_lowercase()));
                }
            }
        }
        // Fallback: packed-refs in commondir
        let packed = fs::read_to_string(commondir.join("packed-refs")).ok()?;
        for line in packed.lines() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') || line.starts_with('^') {
                continue;
            }
            if let Some((sha, name)) = line.split_once(' ') {
                if name.trim() == ref_name && is_hex_sha(sha) {
                    return Some(Some(sha.to_ascii_lowercase()));
                }
            }
        }
        None
    } else if is_hex_sha(head_trimmed) {
        Some(Some(head_trimmed.to_ascii_lowercase()))
    } else {
        None
    }
}

/// Read the pinned `rev` (if any) for `pkg` from `<root_pkg_root>/lake-manifest.json`.
/// Returns `None` if `lake-manifest.json` exists but fails to parse (fail-closed miss).
fn manifest_pinned_rev_for_pkg(
    root_pkg_root: &Path,
    pkg: &PackageConfig,
    packages_dir_abs: &Path,
) -> Option<Option<String>> {
    let manifest_path = root_pkg_root.join("lake-manifest.json");
    let raw = match fs::read(&manifest_path) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Some(None),
        Err(_) => return None,
    };
    let val: serde_json::Value = serde_json::from_slice(&raw).ok()?;
    let Some(pkgs) = val.get("packages").and_then(|v| v.as_array()) else {
        return Some(None);
    };
    let pkg_canon = pkg.pkg_root.canonicalize().ok()?;
    for entry in pkgs {
        let name = entry.get("name").and_then(|v| v.as_str()).unwrap_or("");
        let dir_matches = entry
            .get("dir")
            .and_then(|v| v.as_str())
            .and_then(|d| {
                let p = Path::new(d);
                let cand = if p.is_absolute() {
                    p.to_path_buf()
                } else {
                    packages_dir_abs.join(p)
                };
                cand.canonicalize().ok()
            })
            .is_some_and(|c| c == pkg_canon);
        let dir_name = module_name_to_rel_slash(name).replace('/', ".");
        let default_dir_matches = !dir_name.is_empty()
            && packages_dir_abs
                .join(&dir_name)
                .canonicalize()
                .ok()
                .is_some_and(|c| c == pkg_canon);
        if dir_matches
            || default_dir_matches
            || (!name.is_empty()
                && (name == pkg.base_name || dir_name == pkg.base_name || dir_name == pkg.name))
        {
            if let Some(rev) = entry.get("rev").and_then(|v| v.as_str()) {
                if !rev.is_empty() {
                    return Some(Some(rev.to_ascii_lowercase()));
                }
            }
            return Some(None);
        }
    }
    Some(None)
}

fn lake_mat_entry_digest(
    schema: &str,
    key_hash: &str,
    artifacts: &[LakeMatCacheArtifact],
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"lake_mat_v1_entry\n");
    update_hasher_lp(&mut h, schema.as_bytes());
    update_hasher_lp(&mut h, key_hash.as_bytes());
    h.update(&(artifacts.len() as u64).to_le_bytes());
    for a in artifacts {
        update_hasher_lp(&mut h, a.name.as_bytes());
        update_hasher_lp(&mut h, a.path.as_bytes());
        update_hasher_lp(&mut h, a.blake3.as_bytes());
    }
    h.finalize().to_hex().to_string()
}

fn is_lake_relevant_env_var(k: &str) -> bool {
    k.starts_with("LEAN_")
        || k.starts_with("LEANC_")
        || k.starts_with("LAKE_")
        || k.starts_with("ELAN_")
        || matches!(
            k,
            "CC" | "CXX" | "LEAN_CC" | "CFLAGS" | "CXXFLAGS" | "LDFLAGS" | "CPPFLAGS"
        )
}

/// Validate every cached materialized artifact on disk: regular file, NOT a symlink,
/// canonical path stays inside `pkg_canon_root`, no symlink components under `pkg_canon_root`,
/// and exact blake3 content hash match (reading with `O_NOFOLLOW` on Unix).
fn validate_cached_lake_artifacts(
    pkg_canon_root: &Path,
    expected_names: &[String],
    items: &[(String, PathBuf, String)],
) -> Option<Vec<(String, PathBuf, String)>> {
    if items.len() != expected_names.len() {
        return None;
    }
    for (exp_name, (name, path, expected_hash)) in expected_names.iter().zip(items.iter()) {
        if name != exp_name {
            return None;
        }
        let sym = fs::symlink_metadata(path).ok()?;
        if sym.file_type().is_symlink() || !sym.file_type().is_file() {
            return None;
        }
        let canon = path.canonicalize().ok()?;
        if !canon.starts_with(pkg_canon_root) || !canon.is_file() {
            return None;
        }
        // Verify no path component inside `pkg_canon_root` is a symlink (defeats dir-symlink escape L10).
        let rel = path.strip_prefix(pkg_canon_root).ok()?;
        let mut cur = pkg_canon_root.to_path_buf();
        for comp in rel.components() {
            cur.push(comp);
            let cm = fs::symlink_metadata(&cur).ok()?;
            if cm.file_type().is_symlink() {
                return None;
            }
        }
        #[cfg(unix)]
        let bytes = {
            use std::io::Read;
            use std::os::unix::fs::OpenOptionsExt;
            let mut opts = fs::OpenOptions::new();
            opts.read(true).custom_flags(libc::O_NOFOLLOW);
            let mut f = opts.open(&canon).ok()?;
            let mut buf = Vec::new();
            f.read_to_end(&mut buf).ok()?;
            buf
        };
        #[cfg(not(unix))]
        let bytes = fs::read(&canon).ok()?;
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if &actual != expected_hash {
            return None;
        }
    }
    Some(items.to_vec())
}

/// Compute the full fail-closed `lake_mat_v1` cache key for `pkg` inside `cfg`.
/// Returns `None` in untrusted mode or if any required input cannot be verified cleanly.
pub(crate) fn compute_lake_mat_cache_key(
    cfg: &ProjectConfig,
    pkg: &PackageConfig,
    names: &[String],
    tools: &ToolchainExecutables,
    is_untrusted: bool,
) -> Option<String> {
    if is_untrusted {
        return None;
    }
    let root_canon = canonicalize_dir_cached(&cfg.root_pkg.pkg_root)?;
    let pkg_canon = canonicalize_dir_cached(&pkg.pkg_root)?;
    let lean_canon = cfg.lean_bin.canonicalize().ok()?;
    let githash_key = compute_lean_githash_key(&lean_canon);

    let packages_dir_abs = if cfg.root_pkg.packages_dir.is_absolute() {
        cfg.root_pkg.packages_dir.clone()
    } else {
        root_canon.join(&cfg.root_pkg.packages_dir)
    };

    // Check manifest pinned rev vs dep `.git` HEAD before doing tree walk (kills L14).
    let git_head = read_git_head_sha_no_exec(&pkg_canon)?;
    let pinned_rev = manifest_pinned_rev_for_pkg(&root_canon, pkg, &packages_dir_abs)?;
    if let Some(ref exp_rev) = pinned_rev {
        let Some(ref actual_head) = git_head else {
            return None;
        };
        if !actual_head.eq_ignore_ascii_case(exp_rev) {
            return None;
        }
    }

    let mut h = blake3::Hasher::new();
    h.update(b"lake_mat_v1\n");
    update_hasher_lp(&mut h, githash_key.as_bytes());
    update_hasher_lp(&mut h, cfg.lean_githash.as_bytes());
    update_hasher_lp(&mut h, root_canon.as_os_str().as_encoded_bytes());
    update_hasher_lp(&mut h, pkg_canon.as_os_str().as_encoded_bytes());
    update_hasher_lp(&mut h, pkg.base_name.as_bytes());
    h.update(&(names.len() as u64).to_le_bytes());
    for n in names {
        update_hasher_lp(&mut h, n.as_bytes());
    }
    h.update(&[
        u8::from(crate::lake_build::worktree_auto_link_disabled(&root_canon)),
        u8::from(crate::lake_build::worktree_auto_link_disabled(&pkg_canon)),
    ]);

    // Root project files (recording exact existence + blake3 of raw bytes; kills L1–L4).
    hash_optional_file_bytes(&mut h, "root/lakefile.lean", &root_canon.join("lakefile.lean"))?;
    hash_optional_file_bytes(&mut h, "root/lakefile.toml", &root_canon.join("lakefile.toml"))?;
    hash_optional_file_bytes(
        &mut h,
        "root/lake-manifest.json",
        &root_canon.join("lake-manifest.json"),
    )?;
    hash_optional_file_bytes(
        &mut h,
        "root/lean-toolchain",
        &root_canon.join("lean-toolchain"),
    )?;
    update_hasher_lp(&mut h, packages_dir_abs.as_os_str().as_encoded_bytes());

    // Every workspace package raw lakefile/config digest (kills L5; excludes output extern_lib
    // artifact hashes so cold->warm transition hits on the very next call).
    let mut ws_pkgs: Vec<(PathBuf, &PackageConfig)> = std::iter::once(&cfg.root_pkg)
        .chain(cfg.dep_pkgs.iter())
        .filter_map(|p| Some((canonicalize_dir_cached(&p.pkg_root)?, p)))
        .collect();
    ws_pkgs.sort_by(|a, b| a.0.cmp(&b.0));
    h.update(&(ws_pkgs.len() as u64).to_le_bytes());
    for (p_canon, p) in &ws_pkgs {
        update_hasher_lp(&mut h, p_canon.as_os_str().as_encoded_bytes());
        update_hasher_lp(&mut h, p.name.as_bytes());
        update_hasher_lp(&mut h, p.base_name.as_bytes());
        update_hasher_lp(&mut h, p.config_file_kind.as_bytes());
        hash_optional_file_bytes(&mut h, "ws/lakefile.lean", &p_canon.join("lakefile.lean"))?;
        hash_optional_file_bytes(&mut h, "ws/lakefile.toml", &p_canon.join("lakefile.toml"))?;
        if let Some(mp) = cfg.manifest_packages.iter().find(|m| {
            m.dir
                .canonicalize()
                .ok()
                .is_some_and(|c| c == *p_canon)
        }) {
            if let Some(ref cf) = mp.config_file {
                let rel = lake_rel_path("configFile", cf).ok()?;
                let custom = p_canon.join(&rel);
                hash_optional_file_bytes(&mut h, "ws/custom_config", &custom)?;
                if rel.extension().is_none() {
                    hash_optional_file_bytes(
                        &mut h,
                        "ws/custom_config.lean",
                        &custom.with_extension("lean"),
                    )?;
                    hash_optional_file_bytes(
                        &mut h,
                        "ws/custom_config.toml",
                        &custom.with_extension("toml"),
                    )?;
                }
            }
        }
    }

    // Sorted directory entries in `.lake/packages/` (kills L13).
    let mut pkg_dir_entries: Vec<(Vec<u8>, u8)> = Vec::new();
    match fs::read_dir(&packages_dir_abs) {
        Ok(rd) => {
            h.update(b"packages_dir_present\n");
            for ent in rd {
                let ent = ent.ok()?;
                let ft = ent.file_type().ok()?;
                let kind: u8 = if ft.is_symlink() {
                    3
                } else if ft.is_dir() {
                    1
                } else if ft.is_file() {
                    2
                } else {
                    4
                };
                pkg_dir_entries.push((ent.file_name().as_encoded_bytes().to_vec(), kind));
            }
            pkg_dir_entries.sort();
            h.update(&(pkg_dir_entries.len() as u64).to_le_bytes());
            for (name, kind) in &pkg_dir_entries {
                update_hasher_lp(&mut h, name);
                h.update(&[*kind]);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            h.update(b"packages_dir_absent\n");
        }
        Err(_) => return None,
    }

    // Recipe package git HEAD (already verified against manifest rev above).
    match &git_head {
        Some(sha) => {
            h.update(b"git_head_present\n");
            update_hasher_lp(&mut h, sha.as_bytes());
        }
        None => {
            h.update(b"git_head_absent\n");
        }
    }

    // Inherited env vars Lake / C compiler read + exact PATH passed to Lake (kills L12).
    let lake_path = tools.lake_build_path(&root_canon);
    update_hasher_lp(&mut h, b"LAKE_EXEC_PATH");
    update_hasher_lp(&mut h, lake_path.as_bytes());
    let mut env_pairs: Vec<(String, Vec<u8>)> = std::env::vars_os()
        .filter_map(|(k, v)| {
            let ks = k.to_str()?.to_string();
            if is_lake_relevant_env_var(&ks) {
                Some((ks, v.as_encoded_bytes().to_vec()))
            } else {
                None
            }
        })
        .collect();
    env_pairs.sort_by(|a, b| a.0.cmp(&b.0));
    h.update(&(env_pairs.len() as u64).to_le_bytes());
    for (k, v) in &env_pairs {
        update_hasher_lp(&mut h, k.as_bytes());
        update_hasher_lp(&mut h, v);
    }

    // Recipe package source tree digest (unbounded regular-file hash, rejects symlinks).
    let tree_digest = pkg_non_lake_tree_digest(pkg)?;
    update_hasher_lp(&mut h, tree_digest.as_bytes());

    Some(h.finalize().to_hex().to_string())
}

fn read_persistent_lake_mat(
    key_hash: &str,
    pkg_canon_root: &Path,
    expected_names: &[String],
    is_untrusted: bool,
) -> Option<Vec<(String, PathBuf, String)>> {
    if is_untrusted {
        return None;
    }
    let fname = format!("{key_hash}.json");
    let bytes = crate::shm_cache::read_verified_private_store_file(LAKE_MAT_CACHE_SCHEMA, &fname)?;
    let entry: LakeMatCacheEntry = serde_json::from_slice(&bytes).ok()?;
    if entry.schema != LAKE_MAT_CACHE_SCHEMA || entry.key_hash != key_hash {
        return None;
    }
    let expected = lake_mat_entry_digest(&entry.schema, &entry.key_hash, &entry.artifacts);
    if entry.entry_blake3 != expected {
        return None;
    }
    let items: Vec<(String, PathBuf, String)> = entry
        .artifacts
        .into_iter()
        .map(|a| (a.name, PathBuf::from(a.path), a.blake3))
        .collect();
    validate_cached_lake_artifacts(pkg_canon_root, expected_names, &items)
}

fn write_persistent_lake_mat(
    key_hash: &str,
    items: &[(String, PathBuf, String)],
    is_untrusted: bool,
) {
    if is_untrusted {
        return;
    }
    let artifacts: Vec<LakeMatCacheArtifact> = items
        .iter()
        .map(|(n, p, b)| LakeMatCacheArtifact {
            name: n.clone(),
            path: p.to_string_lossy().into_owned(),
            blake3: b.clone(),
        })
        .collect();
    let entry = LakeMatCacheEntry {
        schema: LAKE_MAT_CACHE_SCHEMA.to_string(),
        key_hash: key_hash.to_string(),
        entry_blake3: lake_mat_entry_digest(LAKE_MAT_CACHE_SCHEMA, key_hash, &artifacts),
        artifacts,
    };
    if let Ok(bytes) = serde_json::to_vec(&entry) {
        let fname = format!("{key_hash}.json");
        let _ = crate::shm_cache::write_verified_private_store_file(
            LAKE_MAT_CACHE_SCHEMA,
            &fname,
            &bytes,
        );
    }
}

pub(super) fn materialize_lake_recipes(cfg: &ProjectConfig, is_untrusted: bool) -> Result<ProjectConfig> {
    let root_pkg_root = cfg.root_pkg.pkg_root.clone();
    let needs_untrusted_extern_fold = is_untrusted
        && std::iter::once(&cfg.root_pkg)
            .chain(&cfg.dep_pkgs)
            .any(|p| p.extern_libs.iter().any(|e| e.is_dynamic_recipe));
    if !needs_untrusted_extern_fold
        && std::iter::once(&cfg.root_pkg)
            .chain(&cfg.dep_pkgs)
            .all(|p| required_lake_recipe_names(&root_pkg_root, p, is_untrusted).is_empty())
    {
        return Ok(cfg.clone());
    }
    let mut resolved = cfg.clone();
    // H-B10: when the gate refuses to let Lake load this workspace at all (a dependency config it
    // refused was left out), a dependency the root cannot import contributes none of its recipes
    // instead of failing the whole resolution. A workspace Lake may load materializes every
    // recipe exactly as before (links, input digests and `pr-verify` consume them).
    let lake_refused = !is_untrusted && ensure_lake_may_load_workspace(cfg).is_err();
    let mut needed: Option<Option<HashSet<PathBuf>>> = None;
    for pkg in std::iter::once(&mut resolved.root_pkg).chain(&mut resolved.dep_pkgs) {
        let names = required_lake_recipe_names(&root_pkg_root, pkg, is_untrusted);
        if names.is_empty() {
            continue;
        }
        if lake_refused && pkg.pkg_root != root_pkg_root
            && needed.get_or_insert_with(|| packages_imported_from_root(cfg)).as_ref().is_some_and(|n| !n.contains(&pkg.pkg_root))
        {
            pkg.recipes_deferred = Some(format!(
                "Lake recipes of dependency `{}` ({}) were not materialized: Lake may not load this workspace and nothing the root imports reaches the package",
                pkg.name, names.join(", ")));
            continue;
        }
        anyhow::ensure!(
            !is_untrusted,
            "Untrusted verification rejects dynamic Lake recipes in package `{}`",
            pkg.name
        );
        anyhow::ensure!(
            !crate::lake_build::worktree_auto_link_disabled(&pkg.pkg_root),
            "Lake materialization requires a writable package `{}`",
            pkg.name
        );
        for name in &names {
            anyhow::ensure!(
                !pkg.inputs.iter().any(|i| &i.name == name),
                "Duplicate Lake materialization target `{name}`"
            );
        }
        let root = canonicalize_dir_cached(&pkg.pkg_root)
            .ok_or_else(|| anyhow::anyhow!("Missing package root `{}`", pkg.pkg_root.display()))?;
        let tools = ToolchainExecutables::from_lean(&cfg.lean_bin)?;
        let persistent_key = compute_lake_mat_cache_key(cfg, pkg, &names, &tools, is_untrusted);
        let cached_artifacts: Option<Vec<(String, PathBuf, String)>> =
            persistent_key
                .as_deref()
                .and_then(|pk| {
                    let memo = LAKE_MAT_PERSISTENT_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                    let items = memo.lock().ok()?.get(pk)?.clone();
                    validate_cached_lake_artifacts(&root, &names, &items)
                })
                .or_else(|| {
                    let pk = persistent_key.as_deref()?;
                    let items = read_persistent_lake_mat(pk, &root, &names, is_untrusted)?;
                    let memo = LAKE_MAT_PERSISTENT_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                    if let Ok(mut g) = memo.lock() {
                        if g.len() >= 256 {
                            g.clear();
                        }
                        g.insert(pk.to_string(), items.clone());
                    }
                    Some(items)
                })
                .or_else(|| {
                    let td = pkg_non_lake_tree_digest(pkg)?;
                    let sk = (
                        cfg.lean_bin.clone(),
                        cfg.lean_githash.clone(),
                        root.clone(),
                        pkg.config_digest.clone(),
                        names.clone(),
                        td,
                    );
                    let memo = LAKE_RECIPE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                    let items = memo.lock().ok()?.get(&sk)?.clone();
                    validate_cached_lake_artifacts(&root, &names, &items)
                });
        let artifacts = if let Some(items) = cached_artifacts {
            items
        } else {
            let mut queried = Vec::with_capacity(names.len());
            for name in &names {
                let target = format!("@{}/{}", pkg.base_name, name);
                ensure_lake_may_load_workspace(cfg)?;
                let mut query_cmd = Command::new(&tools.lake);
                scrub_untrusted_env(&mut query_cmd);
                let output = query_cmd
                    .current_dir(&cfg.root_pkg.pkg_root)
                    .env("PATH", tools.lake_build_path(&cfg.root_pkg.pkg_root))
                    .env("LEAN", &tools.lean)
                    .env("LAKE", &tools.lake)
                    .env("LEANC", &tools.leanc)
                    .env("GIT_CONFIG_NOSYSTEM", "1")
                    .env("GIT_CONFIG_GLOBAL", "/dev/null")
                    .env("GIT_ATTR_NOSYSTEM", "1")
                    .env("GIT_TERMINAL_PROMPT", "0")
                    .env("GIT_NO_LAZY_FETCH", "1")
                    .env("GIT_ALLOW_PROTOCOL", "")
                    .env(
                        "GIT_CONFIG_PARAMETERS",
                        "'core.fsmonitor=' 'core.hooksPath=/dev/null' 'core.sshCommand=false' 'core.askPass=' 'credential.helper=' 'protocol.allow=never' 'diff.external=' 'core.attributesFile=/dev/null' 'submodule.recurse=false'",
                    )
                    .args(["query", "--json", &target])
                    .output()
                    .context("Failed to execute Lake materialization")?;
                // Foreign code (Lakefile) just executed: invalidate per-process git filter memo (G7).
                crate::trusted_tools::invalidate_git_filter_memo();
                anyhow::ensure!(
                    output.status.success(),
                    "Lake materialization of `{target}` failed: {}",
                    String::from_utf8_lossy(&output.stderr)
                );
                let path: String = serde_json::from_slice(&output.stdout).with_context(|| {
                    format!("Lake target `{target}` must return a single FilePath")
                })?;
                let path = PathBuf::from(path);
                let path = if path.is_absolute() {
                    path
                } else {
                    cfg.root_pkg.pkg_root.join(path)
                };
                let canonical = path
                    .canonicalize()
                    .with_context(|| format!("Missing Lake artifact for `{target}`"))?;
                anyhow::ensure!(
                    canonical.starts_with(&root) && canonical.is_file(),
                    "Lake target `{target}` must return a regular artifact inside its package"
                );
                let bytes = fs::read(&canonical)?;
                let hash = blake3::hash(&bytes).to_hex().to_string();
                queried.push((name.clone(), canonical, hash));
            }
            if let Some(ref pk) = persistent_key {
                let memo = LAKE_MAT_PERSISTENT_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                if let Ok(mut g) = memo.lock() {
                    if g.len() >= 256 {
                        g.clear();
                    }
                    g.insert(pk.clone(), queried.clone());
                }
                write_persistent_lake_mat(pk, &queried, is_untrusted);
            }
            queried
        };
        for (name, canonical, hash) in artifacts {
            let target = format!("@{}/{}", pkg.base_name, name);
            let mut input = InputTargetConfig {
                materialized_output: true,
                name: name.clone(),
                path: canonical.strip_prefix(&root)?.to_path_buf(),
                is_dir: false,
                extension: None,
                extensions: None,
                text: false,
                blake3: String::new(),
                lake_hash: String::new(),
                unsupported: None,
            };
            (input.blake3, input.lake_hash) = hash_input_target(&pkg.pkg_root, &input)?;
            pkg.inputs.push(input);
            if let Some(ext) = pkg.extern_libs.iter_mut().find(|e| e.name == name) {
                anyhow::ensure!(
                    canonical
                        .extension()
                        .and_then(|s| s.to_str())
                        .is_some_and(|s| matches!(s, "a" | "lib")),
                    "Extern library `{target}` did not return a static archive"
                );
                ext.static_artifact_path = Some(canonical);
                ext.static_artifact_blake3 = Some(hash);
            }
        }
    }
    resolved.canonical_config_digest = fold_materialized_recipe_config_digests(
        &root_pkg_root,
        &cfg.canonical_config_digest,
        std::iter::once(&mut resolved.root_pkg).chain(resolved.dep_pkgs.iter_mut()),
        is_untrusted,
    );
    Ok(resolved)
}

pub fn build_module_dag_with_trust(
    cfg: &ProjectConfig,
    targets: &[String],
    is_untrusted: bool,
) -> Result<ModuleDag> {
    let _untrusted_shm_guard = is_untrusted.then(crate::shm_cache::enter_untrusted_shm_bypass);
    let dag = build_module_dag_inner(cfg, targets, is_untrusted, false, false)?;
    ensure_no_deferred_recipe_nodes(cfg, &dag)?;
    Ok(dag)
}

pub(crate) fn build_module_dag_for_trusted_statement(
    cfg: &ProjectConfig,
    targets: &[String],
) -> Result<ModuleDag> {
    let dag = build_module_dag_inner(cfg, targets, false, true, false)?;
    ensure_no_deferred_recipe_nodes(cfg, &dag)?;
    Ok(dag)
}

/// The DAG `export --cone` selects trusted actions from: dependency-package modules are expanded
/// into explicit nodes, as in an untrusted build, so the cone carries their `module_unit`
/// actions to a cold consumer.
///
/// Unlike an untrusted build, it admits packages with dynamic Lake recipes (root custom targets,
/// those of precompiling packages, dynamic `extern_lib`s), but only from a trusted configuration:
/// resolving one ran those recipes (`materialize_lake_recipes`), folded the outputs that can reach
/// a module into its config digest and so into every module key, and
/// `validate_materialized_artifacts`, which every DAG build runs, fails closed on a recipe that is
/// not materialized or an archive that changed since. The export then only selects actions the
/// store holds as `trusted` under keys computed from that configuration, the ones its trusted
/// producer built and stored; every consumer recomputes keys from its own configuration before
/// it reuses one.
pub(crate) fn build_module_dag_for_cone_export(
    cfg: &ProjectConfig,
    targets: &[String],
) -> Result<ModuleDag> {
    anyhow::ensure!(
        !cfg.is_untrusted,
        "Cone export needs a trusted configuration with materialized Lake recipes"
    );
    let _untrusted_shm_guard = crate::shm_cache::enter_untrusted_shm_bypass();
    let dag = build_module_dag_inner(cfg, targets, true, false, true)?;
    ensure_no_deferred_recipe_nodes(cfg, &dag)?;
    Ok(dag)
}

/// H-B10's backstop: a DAG may not reach a package whose Lake recipes were deferred (one of its
/// modules as a node, or as a prebuilt import), whether through an import or a requested target.
fn ensure_no_deferred_recipe_nodes(cfg: &ProjectConfig, dag: &ModuleDag) -> Result<()> {
    for pkg in cfg.dep_pkgs.iter().filter(|p| p.recipes_deferred.is_some()) {
        let reached = dag.nodes.values().find(|n| n.pkg_root == pkg.pkg_root).map(|n| n.module_name.clone()).or_else(|| {
            dag.nodes.values().flat_map(|n| n.external_olean_deps.iter()).find(|(_, p)| p.starts_with(&pkg.pkg_root)).map(|(m, _)| m.clone())
        });
        if let Some(module) = reached {
            anyhow::bail!("{} (module `{module}` needs it): fail-closed static Lake config gate", pkg.recipes_deferred.as_deref().unwrap_or_default());
        }
    }
    Ok(())
}

pub(super) fn build_module_dag_inner(
    cfg: &ProjectConfig,
    targets: &[String],
    is_untrusted: bool,
    allow_prebuilt_dep_pkgs: bool,
    admit_materialized_recipes: bool,
) -> Result<ModuleDag> {
    let dag = build_module_dag_inner_unchecked(
        cfg,
        targets,
        is_untrusted,
        allow_prebuilt_dep_pkgs,
        admit_materialized_recipes,
        false,
    )?;
    reject_non_test_importers_of_waived_modules(&dag)?;
    Ok(dag)
}

/// `[hygiene] test_modules` / `negative_control_modules`: a waived test module may only be
/// imported by listed test or negative-control modules, and a `negative_control_module` may only
/// be imported by other `negative_control_modules`.
fn reject_non_test_importers_of_waived_modules(dag: &ModuleDag) -> Result<()> {
    let has_test = splitter::has_nonempty_policy_env(splitter::HYGIENE_TEST_MODULES_ENV);
    let has_neg =
        splitter::has_nonempty_policy_env(splitter::HYGIENE_NEGATIVE_CONTROL_MODULES_ENV);
    if !has_test && !has_neg {
        return Ok(());
    }
    let waived_test = |name: &str| {
        has_test
            && splitter::hygiene_test_module(name)
            && dag.nodes.get(name).is_some_and(|n| {
                load_source_analysis_cached(&n.src_path)
                    .map(|an| an.hygiene.waived_as_test_module(name))
                    .unwrap_or(true)
            })
    };
    let is_neg = |name: &str| has_neg && splitter::hygiene_negative_control_module(name);
    for (name, node) in &dag.nodes {
        if !is_neg(name) {
            if let Some(dep) = node.direct_dag_deps.iter().find(|d| is_neg(d)) {
                anyhow::bail!(
                    "Module `{name}` imports `{dep}`, which is listed in `[hygiene] negative_control_modules`; only other listed negative_control_modules may import it"
                );
            }
        }
        if splitter::hygiene_test_module(name) || is_neg(name) {
            continue;
        }
        if let Some(dep) = node.direct_dag_deps.iter().find(|d| waived_test(d)) {
            anyhow::bail!(
                "Module `{name}` imports `{dep}`, whose `run_cmd` is waived by `[hygiene] test_modules`; only listed test modules may import it"
            );
        }
    }
    Ok(())
}

/// Keep trusted native planning, including shared-library scheduling, but
/// require a source node for every non-toolchain import.
pub(super) fn build_posture_source_dag(cfg: &ProjectConfig) -> Result<ModuleDag> {
    let dag = build_module_dag_inner_unchecked(cfg, &[], false, false, false, true)?;
    reject_non_test_importers_of_waived_modules(&dag)?;
    Ok(dag)
}

fn build_module_dag_inner_unchecked(
    cfg: &ProjectConfig,
    targets: &[String],
    is_untrusted: bool,
    allow_prebuilt_dep_pkgs: bool,
    admit_materialized_recipes: bool,
    source_only: bool,
) -> Result<ModuleDag> {
    if is_untrusted && !(admit_materialized_recipes && !cfg.is_untrusted) {
        anyhow::ensure!(
            std::iter::once(&cfg.root_pkg)
                .chain(&cfg.dep_pkgs)
                .all(|p| {
                    let pkg_has_precompile = p.precompile_modules
                        || p.libs.iter().any(|l| l.precompile_modules == Some(true));
                    (p.custom_targets.is_empty()
                        || (p.pkg_root != cfg.root_pkg.pkg_root && !pkg_has_precompile))
                        && p.extern_libs
                            .iter()
                            .all(|e| e.static_artifact_blake3.is_some())
                }),
            "Untrusted verification rejects dynamic Lake recipes"
        );
    }
    validate_materialized_artifacts(cfg)?;
    let root_pkg = &cfg.root_pkg;
    let mut initial_specs: Vec<(DiscoveredModuleSpec, bool)> = Vec::new();
    // Shared-library identity is `(pkg_root, lib_name)`, never `origName`, so two dependencies
    // whose directories share a name cannot collide.
    let mut requested_shared_libs: BTreeSet<(PathBuf, String)> = BTreeSet::new();
    let mut explicit_co_export_mods: HashSet<String> = HashSet::new();
    let mut explicit_dynlib_mods: HashSet<String> = HashSet::new();
    let mut exe_cone_roots: HashSet<String> = HashSet::new();
    let global_emit_c = global_emit_c_enabled();
    let is_default_empty_targets = targets.is_empty();
    let mut effective_targets: Vec<String> = if is_default_empty_targets {
        default_targets_excluding_cli(root_pkg)
    } else {
        normalize_build_targets(cfg, targets)
    };
    effective_targets.dedup();
    let push_lib_specs = |target_pkg: &PackageConfig,
                          lib: &LeanLibConfig,
                          target_is_root: bool,
                          force_c_for_target: bool,
                          force_co_export_for_target: bool,
                          force_dynlib_for_target: bool,
                          force_shared_for_target: bool,
                          is_default_lib_facet: bool,
                          req_shared: &mut BTreeSet<(PathBuf, String)>,
                          co_mods: &mut HashSet<String>,
                          dy_mods: &mut HashSet<String>,
                          specs_out: &mut Vec<(DiscoveredModuleSpec, bool)>|
     -> Result<()> {
        let pkg_src_base = target_pkg.pkg_root.join(&target_pkg.src_dir);
        let lib_src = match &lib.src_dir {
            Some(sd) => pkg_src_base.join(sd),
            None => pkg_src_base,
        };
        let build_base = target_pkg.build_root();
        let build_lib_lean_dir = build_base.join(&target_pkg.lean_lib_dir);
        let build_native_lib_dir = build_base.join(&target_pkg.native_lib_dir);
        let build_ir_dir = build_base.join(&target_pkg.ir_dir);
        // A library target compiles the modules its globs expand under that library's own
        // settings, even when another library globs the same module, and the first request of a
        // module keeps it (Lake 5.0.0 on Lean 4.36.0). Only a module request or an import goes
        // to the last library that can build the module (`findModule?`, which
        // `resolve_module_in_package` mirrors), so these settings are not routed through that
        // resolution here.
        let (lean_options, strong_args, weak_args) = compose_effective_args(
            target_pkg,
            &lib.lean_options,
            &lib.more_lean_args,
            &lib.weak_lean_args,
        );
        let precompile = target_pkg.precompile_modules || lib.precompile_modules.unwrap_or(false);
        let lib_shared_default = lib
            .default_facets
            .iter()
            .any(|f| matches!(f.as_str(), "shared" | "LeanLib.sharedFacet"));
        let emit_c_default = precompile
            || lib_shared_default
            || lib
                .default_facets
                .iter()
                .any(|f| matches!(f.as_str(), "c" | "static" | "LeanLib.staticFacet"));
        let cli_exclude_prefix = if is_default_empty_targets && target_is_root {
            exclude_prefix_for_pkg(
                &target_pkg.pkg_root,
                !crate::splitter::cli_exclude_patterns().is_empty(),
            )
        } else {
            None
        };
        let extern_digests: Vec<String> = target_pkg
            .extern_libs
            .iter()
            .filter_map(|e| {
                e.static_artifact_blake3
                    .as_ref()
                    .map(|h| format!("{}:{}", e.name, h))
            })
            .collect();
        let mut kept_any = false;
        for (m_name, m_path) in expand_lib_configured_modules(target_pkg, lib)? {
            if let Some(ref prefix) = cli_exclude_prefix {
                if m_path
                    .strip_prefix(&target_pkg.pkg_root)
                    .ok()
                    .is_some_and(|rel| {
                        pkg_file_rel_path_strictly_excluded(
                            target_pkg,
                            prefix,
                            rel,
                            &crate::splitter::rel_path_excluded_by_cli,
                        )
                    })
                {
                    continue;
                }
            }
            kept_any = true;
            if force_co_export_for_target {
                co_mods.insert(m_name.clone());
            }
            if force_dynlib_for_target {
                dy_mods.insert(m_name.clone());
            }
            specs_out.push((
                DiscoveredModuleSpec {
                    module_name: m_name,
                    pkg_name: target_pkg.name.clone(),
                    pkg_base_name: target_pkg.base_name.clone(),
                    target_name: lib.name.clone(),
                    platform_independent: lib
                        .platform_independent
                        .or(target_pkg.platform_independent),
                    is_root_pkg: target_is_root,
                    pkg_root: target_pkg.pkg_root.clone(),
                    src_root: lib_src.clone(),
                    src_path: m_path,
                    build_lib_lean_dir: build_lib_lean_dir.clone(),
                    build_native_lib_dir: build_native_lib_dir.clone(),
                    build_ir_dir: build_ir_dir.clone(),
                    precompile_modules: precompile,
                    emit_c_default,
                    is_exe_target: false,
                    lean_options: lean_options.clone(),
                    strong_args: strong_args.clone(),
                    weak_args: weak_args.clone(),
                    extern_lib_digests: extern_digests.clone(),
                    target_needs: lib.target_needs.clone(),
                    pkg_config_digest: target_pkg.config_digest.clone(),
                    unsupported: target_pkg
                        .unsupported
                        .clone()
                        .or_else(|| lib.unsupported.clone()),
                    native_unsupported: target_pkg
                        .native_unsupported
                        .clone()
                        .or_else(|| lib.native_unsupported.clone()),
                    link_unsupported: target_pkg
                        .link_unsupported
                        .clone()
                        .or_else(|| lib.link_unsupported.clone()),
                },
                force_c_for_target || emit_c_default,
            ));
        }
        if force_shared_for_target
            || (kept_any && is_default_lib_facet && (precompile || lib_shared_default))
        {
            req_shared.insert((target_pkg.pkg_root.clone(), lib.name.clone()));
        }
        Ok(())
    };
    for raw_target in &effective_targets {
        let raw_trimmed = raw_target.trim();
        let explicit_pkg = raw_trimmed.starts_with('@');
        let explicit_workspace_module = !explicit_pkg && raw_trimmed.starts_with('+');
        let mut t = raw_trimmed;
        if let Some(r) = t.strip_prefix('@') {
            t = r;
        }
        if t.matches(':').count() > 1 {
            anyhow::bail!(
                "Invalid target spec `{}` (more than one `:`): fail-closed static Lake config gate",
                raw_target
            );
        }
        let (target_base, facet_opt) = match t.split_once(':') {
            Some((b, f)) => (b.trim(), Some(f.trim())),
            None => (t, None),
        };
        let mut force_c_for_target = global_emit_c;
        let mut force_co_export_for_target = false;
        let mut force_dynlib_for_target = false;
        let mut force_shared_for_target = false;
        if let Some(facet) = facet_opt {
            if facet.is_empty() {
                anyhow::bail!(
                    "Invalid target spec `{}` (more than one `:`): fail-closed static Lake config gate",
                    raw_target
                );
            }
            match facet {
                "olean"
                | "ilean"
                | "lib"
                | "modules"
                | "default"
                | "LeanLib.defaultFacet"
                | "leanArts"
                | "LeanLib.leanArtsFacet" => {}
                "c" | "static" | "LeanLib.staticFacet" => {
                    force_c_for_target = true;
                }
                "o.export" | "c.o.export" => {
                    if is_untrusted {
                        let _ = c_abi::verify_static_lake_config(true, false, false, true);
                        anyhow::bail!(
                            "Unsupported target facet `:{}` in untrusted target `{}`: fail-closed static Lake config gate",
                            facet,
                            raw_target
                        );
                    }
                    force_c_for_target = true;
                    force_co_export_for_target = true;
                }
                "dynlib" => {
                    if is_untrusted {
                        let _ = c_abi::verify_static_lake_config(true, false, false, true);
                        anyhow::bail!(
                            "Unsupported target facet `:{}` in untrusted target `{}`: fail-closed static Lake config gate",
                            facet,
                            raw_target
                        );
                    }
                    force_c_for_target = true;
                    force_co_export_for_target = true;
                    force_dynlib_for_target = true;
                }
                "shared" | "LeanLib.sharedFacet" => {
                    if is_untrusted {
                        let _ = c_abi::verify_static_lake_config(true, false, false, true);
                        anyhow::bail!(
                            "Unsupported target facet `:{}` in untrusted target `{}`: fail-closed static Lake config gate",
                            facet,
                            raw_target
                        );
                    }
                    force_c_for_target = true;
                    force_co_export_for_target = true;
                    force_shared_for_target = true;
                }
                other => {
                    let _ = c_abi::verify_static_lake_config(true, false, false, true);
                    anyhow::bail!(
                        "Unsupported target facet `:{}` in target `{}`: fail-closed static Lake config gate",
                        other,
                        raw_target
                    );
                }
            }
        }
        let slash_parts: Vec<&str> = target_base.split('/').collect();
        let (pkg_filter, item_raw, explicit_pkg_item_mod) = match slash_parts.as_slice() {
            [only] => (None, *only, false),
            [pkg, item] => (
                Some((*pkg).trim()),
                (*item).trim(),
                (*item).trim().starts_with('+'),
            ),
            _ => {
                anyhow::bail!(
                    "Invalid target spec `{}` (more than one `/`): fail-closed static Lake config gate",
                    raw_target
                );
            }
        };
        let item_body = item_raw.strip_prefix('+').unwrap_or(item_raw);
        let item_name = if item_raw.is_empty() || (explicit_pkg && pkg_filter.is_none()) {
            String::new()
        } else if explicit_workspace_module || explicit_pkg_item_mod {
            lake_module_name(item_body)?
        } else {
            lake_module_ident(item_body)?
        };
        let ws_pkgs = || std::iter::once(root_pkg).chain(cfg.dep_pkgs.iter());
        let find_pkg_by_base = |spec: &str| -> Option<&PackageConfig> {
            if spec.is_empty() {
                return Some(root_pkg);
            }
            ws_pkgs().find(|p| pkg_matches_cli_spec(p, spec))
        };
        let ws_target_decl_pkg = |name: &str| -> Option<&PackageConfig> {
            ws_pkgs().find(|p| pkg_declares_target(p, name))
        };
        let ws_target_module_pkg = |name: &str| -> Option<&PackageConfig> {
            ws_pkgs().find(|p| {
                resolve_module_in_package(p, p.pkg_root == root_pkg.pkg_root, name).is_some()
            })
        };
        let mut target_pkg = if let Some(pf) = pkg_filter {
            let pf_clean = pf.strip_prefix('@').unwrap_or(pf);
            match find_pkg_by_base(pf_clean) {
                Some(p) => p,
                None => anyhow::bail!("Unknown package `{}` in target `{}`", pf, raw_target),
            }
        } else if explicit_workspace_module {
            match ws_target_module_pkg(&item_name) {
                Some(p) => p,
                None => {
                    anyhow::bail!("Unknown target module `{}` in workspace", raw_target)
                }
            }
        } else if explicit_pkg {
            if item_raw.starts_with('+') {
                anyhow::bail!("Unknown package `{}` in target `{}`", item_raw, raw_target);
            }
            match find_pkg_by_base(item_raw) {
                Some(p) => p,
                None => anyhow::bail!("Unknown package `{}` in target `{}`", item_raw, raw_target),
            }
        } else {
            root_pkg
        };
        let mut bare_as_package = false;
        if pkg_filter.is_none()
            && !explicit_pkg
            && !explicit_workspace_module
            && !item_raw.is_empty()
        {
            if let Some(p) = ws_target_decl_pkg(&item_name) {
                target_pkg = p;
            } else if let Some(p) = find_pkg_by_base(item_body) {
                target_pkg = p;
                bare_as_package = true;
            } else if let Some(p) = ws_target_module_pkg(&item_name) {
                target_pkg = p;
            }
        }
        let target_is_root = target_pkg.pkg_root == root_pkg.pkg_root;
        let package_defaults =
            item_raw.is_empty() || bare_as_package || (explicit_pkg && pkg_filter.is_none());
        let explicit_module = explicit_workspace_module || explicit_pkg_item_mod;
        if package_defaults && facet_opt.is_some() {
            let _ = c_abi::verify_static_lake_config(true, false, false, true);
            anyhow::bail!(
                "Unsupported target facet `:{}` on package `{}`: fail-closed static Lake config gate",
                facet_opt.unwrap_or(""),
                raw_target
            );
        }
        if !package_defaults && !explicit_module {
            let is_custom = target_pkg.custom_targets.iter().any(|ct| ct == &item_name)
                || target_pkg.extern_libs.iter().any(|el| !el.name.is_empty() && format!("{}.static", el.name) == item_name);
            let is_ext = target_pkg.extern_libs.iter().any(|el| el.name == item_name);
            let is_inp = target_pkg.inputs.iter().any(|inp| inp.name == item_name);
            if is_custom || is_ext || is_inp {
                let ok = if is_custom { facet_opt.is_none() } else if is_ext { facet_opt.is_none() || matches!(facet_opt, Some("default" | "static")) } else { facet_opt.is_none() || facet_opt == Some("default") };
                anyhow::ensure!(ok, "Unsupported facet on materialized Lake target `{raw_target}`");
                continue;
            }
        }
        let mut matched = false;
        let mut default_entries: Vec<String> = Vec::new();
        if package_defaults {
            matched = true;
            default_entries = target_pkg.default_targets.clone();
        }
        for entry in &default_entries {
            let entry_name = entry.as_str();
            if target_pkg.custom_targets.iter().any(|ct| ct == entry_name)
                || target_pkg.inputs.iter().any(|i| i.name == entry_name)
                || target_pkg.extern_libs.iter().any(|el| {
                    el.name == entry_name
                        || (!el.name.is_empty() && format!("{}.static", el.name) == entry_name)
                })
            {
                continue;
            }
            if let Some(lib) = target_pkg.libs.iter().find(|l| l.name == entry_name) {
                push_lib_specs(
                    target_pkg,
                    lib,
                    target_is_root,
                    force_c_for_target,
                    false,
                    false,
                    force_shared_for_target,
                    true,
                    &mut requested_shared_libs,
                    &mut explicit_co_export_mods,
                    &mut explicit_dynlib_mods,
                    &mut initial_specs,
                )?;
            } else if let Some(exe) = target_pkg.exes.iter().find(|e| e.name == entry_name) {
                if let Some(spec) = resolve_module_in_package(target_pkg, target_is_root, &exe.root)
                {
                    let emit_c = !is_untrusted || force_c_for_target || spec.emit_c_default;
                    if emit_c && !is_untrusted {
                        exe_cone_roots.insert(spec.module_name.clone());
                    }
                    initial_specs.push((spec, emit_c));
                } else {
                    anyhow::bail!(
                        "Executable `{}` root module `{}` not found in package `{}`",
                        exe.name,
                        exe.root,
                        target_pkg.name
                    );
                }
            } else if let Some(spec) =
                resolve_module_in_package(target_pkg, target_is_root, entry_name)
            {
                let emit_c = force_c_for_target || spec.emit_c_default || spec.is_exe_target;
                if spec.is_exe_target && emit_c && !is_untrusted {
                    exe_cone_roots.insert(spec.module_name.clone());
                }
                initial_specs.push((spec, emit_c));
            } else {
                anyhow::bail!(
                    "Unknown target or module `{}` in package `{}`",
                    entry,
                    target_pkg.name
                );
            }
        }
        // 1. Match against lean_lib targets
        for lib in &target_pkg.libs {
            if !package_defaults && !explicit_module && lib.name == item_name {
                matched = true;
                if facet_opt.is_some_and(|f| matches!(f, "dynlib" | "o.export" | "c.o.export")) {
                    let _ = c_abi::verify_static_lake_config(true, false, false, true);
                    anyhow::bail!(
                        "Unsupported target facet `:{}` on lean_lib `{}`: fail-closed static Lake config gate",
                        facet_opt.unwrap_or(""),
                        raw_target
                    );
                }
                let is_default_lib_facet = match facet_opt {
                    None => true,
                    Some(f) => matches!(f, "default" | "LeanLib.defaultFacet"),
                };
                push_lib_specs(
                    target_pkg,
                    lib,
                    target_is_root,
                    force_c_for_target,
                    force_co_export_for_target,
                    force_dynlib_for_target,
                    force_shared_for_target,
                    is_default_lib_facet,
                    &mut requested_shared_libs,
                    &mut explicit_co_export_mods,
                    &mut explicit_dynlib_mods,
                    &mut initial_specs,
                )?;
            }
        }
        // 2. Match against lean_exe targets. Lake's LeanExe facets are only `default` and `exe`
        // (`LeanExe.initFacetConfigs`); `:exe` links a native binary turbo-lean does not produce,
        // and `default` only succeeds when it stays at module-level preparation (`facet_opt == Some("default")` or `None`).
        for exe in &target_pkg.exes {
            if !package_defaults && exe.name == item_name && !explicit_module {
                matched = true;
                if facet_opt.is_some_and(|f| f != "default") {
                    let _ = c_abi::verify_static_lake_config(true, false, false, true);
                    anyhow::bail!(
                        "Unsupported target facet `:{}` on lean_exe `{}`: fail-closed static Lake config gate",
                        facet_opt.unwrap_or(""),
                        raw_target
                    );
                }
                if let Some(spec) = resolve_module_in_package(target_pkg, target_is_root, &exe.root)
                {
                    let emit_c = !is_untrusted
                        || force_c_for_target
                        || !targets.is_empty()
                        || spec.emit_c_default;
                    if emit_c && !is_untrusted {
                        exe_cone_roots.insert(spec.module_name.clone());
                    }
                    initial_specs.push((spec, emit_c));
                } else {
                    anyhow::bail!(
                        "Executable `{}` root module `{}` not found in package `{}`",
                        exe.name,
                        exe.root,
                        target_pkg.name
                    );
                }
            }
        }
        // 3. Match against a specific module name (e.g. `TurboLean.Spec`)
        if !matched {
            if let Some(spec) = resolve_module_in_package(target_pkg, target_is_root, &item_name) {
                if facet_opt.is_some_and(|f| {
                    matches!(
                        f,
                        "lib"
                            | "modules"
                            | "LeanLib.defaultFacet"
                            | "LeanLib.leanArtsFacet"
                            | "static"
                            | "LeanLib.staticFacet"
                            | "shared"
                            | "LeanLib.sharedFacet"
                    )
                }) {
                    let _ = c_abi::verify_static_lake_config(true, false, false, true);
                    anyhow::bail!(
                        "Unsupported target facet `:{}` on module `{}`: fail-closed static Lake config gate",
                        facet_opt.unwrap_or(""),
                        raw_target
                    );
                }
                if force_co_export_for_target {
                    explicit_co_export_mods.insert(spec.module_name.clone());
                }
                if force_dynlib_for_target {
                    explicit_dynlib_mods.insert(spec.module_name.clone());
                }
                let emit_c = force_c_for_target || spec.emit_c_default || spec.is_exe_target;
                if spec.is_exe_target && emit_c && !is_untrusted {
                    exe_cone_roots.insert(spec.module_name.clone());
                }
                initial_specs.push((spec, emit_c));
                matched = true;
            }
        }
        if !matched {
            anyhow::bail!(
                "Unknown target or module `{}` in package `{}`",
                raw_target,
                target_pkg.name
            );
        }
    }
    // Fallback: if no explicit targets were passed and root package declared no libs and no exes
    // (e.g. bare lakefile.lean `package foo`), discover all `.lean` files under `root_pkg.src_dir`
    if targets.is_empty()
        && initial_specs.is_empty()
        && root_pkg.default_targets.is_empty()
        && root_pkg.libs.is_empty()
        && root_pkg.exes.is_empty()
    {
        let src_root = root_pkg.pkg_root.join(&root_pkg.src_dir);
        let files = lake_build::collect_lean_files(&src_root);
        let build_base = root_pkg.build_root();
        let (lean_options, strong_args, weak_args) =
            compose_effective_args(root_pkg, &LeanOptionsMap::new(), &[], &[]);
        let extern_lib_digests: Vec<String> = root_pkg
            .extern_libs
            .iter()
            .filter_map(|e| {
                e.static_artifact_blake3
                    .as_ref()
                    .map(|h| format!("{}:{}", e.name, h))
            })
            .collect();
        for f in files {
            if let Ok(rel) = f.strip_prefix(&src_root) {
                let mod_name = rel_slash_to_module_name(&rel.with_extension("").to_string_lossy());
                if !mod_name.is_empty() {
                    initial_specs.push((
                        DiscoveredModuleSpec {
                            module_name: mod_name,
                            pkg_name: root_pkg.name.clone(),
                            pkg_base_name: root_pkg.base_name.clone(),
                            target_name: root_pkg.name.clone(),
                            platform_independent: root_pkg.platform_independent,
                            is_root_pkg: true,
                            pkg_root: root_pkg.pkg_root.clone(),
                            src_root: src_root.clone(),
                            src_path: f,
                            build_lib_lean_dir: build_base.join(&root_pkg.lean_lib_dir),
                            build_native_lib_dir: build_base.join(&root_pkg.native_lib_dir),
                            build_ir_dir: build_base.join(&root_pkg.ir_dir),
                            precompile_modules: root_pkg.precompile_modules,
                            emit_c_default: root_pkg.precompile_modules,
                            is_exe_target: false,
                            lean_options: lean_options.clone(),
                            strong_args: strong_args.clone(),
                            weak_args: weak_args.clone(),
                            extern_lib_digests: extern_lib_digests.clone(),
                            target_needs: Vec::new(),
                            pkg_config_digest: root_pkg.config_digest.clone(),
                            unsupported: root_pkg.unsupported.clone(),
                            native_unsupported: root_pkg.native_unsupported.clone(),
                            link_unsupported: root_pkg.link_unsupported.clone(),
                        },
                        global_emit_c || root_pkg.precompile_modules,
                    ));
                }
            }
        }
    }
    // Collect caller LEAN_PATH directories for prebuilt external olean lookup (trusted mode only)
    let external_lean_path_dirs = if is_untrusted {
        Vec::new()
    } else {
        trusted_lean_path_dirs(cfg)
    };
    let mut nodes: BTreeMap<String, ModuleNode> = BTreeMap::new();
    let mut root_modules: Vec<_> = initial_specs.iter().map(|(s, _)| s.module_name.clone()).collect();
    root_modules.sort();
    root_modules.dedup();
    let mut worklist = VecDeque::from(initial_specs);
    let mut expanded_shared_libs: HashSet<(PathBuf, String)> = HashSet::new();
    let enqueue_shared_lib_mods = |pkg_root: &Path,
                                   lib_name: &str,
                                   expanded: &mut HashSet<(PathBuf, String)>,
                                   req_shared: &mut BTreeSet<(PathBuf, String)>,
                                   wl: &mut VecDeque<(DiscoveredModuleSpec, bool)>|
     -> Result<()> {
        let key = (pkg_root.to_path_buf(), lib_name.to_string());
        req_shared.insert(key.clone());
        if !expanded.insert(key) {
            return Ok(());
        }
        let Some(pkg) = cfg
            .dep_pkgs
            .iter()
            .chain(std::iter::once(&cfg.root_pkg))
            .find(|p| p.pkg_root == pkg_root)
        else {
            return Ok(());
        };
        let Some(lib) = pkg.libs.iter().find(|l| l.name == lib_name) else {
            return Ok(());
        };
        let is_root = pkg.pkg_root == root_pkg.pkg_root;
        for (m_name, _) in expand_lib_configured_modules(pkg, lib)? {
            if let Some(lspec) = resolve_importable_module_in_package(pkg, is_root, &m_name) {
                wl.push_back((lspec, true));
            }
        }
        Ok(())
    };
    for (pkg_root, lib_name) in requested_shared_libs.clone() {
        enqueue_shared_lib_mods(
            &pkg_root,
            &lib_name,
            &mut expanded_shared_libs,
            &mut requested_shared_libs,
            &mut worklist,
        )?;
    }
    let mut dep_closure_memo = DepClosureMemo::new(cfg);
    let dep_cones = dep_cone_set_for(cfg, is_untrusted);
    anyhow::ensure!(
        !source_only || dep_cones.is_empty(),
        "Native posture overlay requires source dependencies without cones"
    );
    loop {
        while let Some((mut spec, requested_c)) = worklist.pop_front() {
            // For a dual-homed non-exe module where another library in the same package declares
            // declarative `needs` inputs, re-attribute the DAG node to the first covering library
            // from `sound_extra_dep_candidate_libs` whenever `spec.target_name` is not itself a
            // covering library. This guarantees the native trace writer (`publish.rs`) and all 4
            // trace verifiers agree on `needs`, `lean_options`, `strong_args`, and
            // `platform_independent` even when a 0-`needs` library is declared first.
            if !spec.is_exe_target {
                if let Some(pkg) = package_by_root(cfg, &spec.pkg_root) {
                    if let Some(covering) = sound_extra_dep_candidate_libs(pkg, &spec.module_name) {
                        if !covering.is_empty()
                            && !covering.iter().any(|l| l.name == spec.target_name)
                        {
                            let lib = covering[0];
                            let (lean_options, strong_args, weak_args) = compose_effective_args(
                                pkg,
                                &lib.lean_options,
                                &lib.more_lean_args,
                                &lib.weak_lean_args,
                            );
                            let precompile =
                                pkg.precompile_modules || lib.precompile_modules.unwrap_or(false);
                            let lib_shared_default = lib
                                .default_facets
                                .iter()
                                .any(|f| matches!(f.as_str(), "shared" | "LeanLib.sharedFacet"));
                            let emit_c_default = precompile
                                || lib_shared_default
                                || lib.default_facets.iter().any(|f| {
                                    matches!(f.as_str(), "c" | "static" | "LeanLib.staticFacet")
                                });
                            let pkg_src_base = pkg.pkg_root.join(&pkg.src_dir);
                            let lib_src = match &lib.src_dir {
                                Some(sd) => pkg_src_base.join(sd),
                                None => pkg_src_base,
                            };
                            let cand = lib_src.join(format!(
                                "{}.lean",
                                module_name_to_rel_slash(&spec.module_name)
                            ));
                            if cand.is_file() {
                                spec.src_root = lib_src;
                                spec.src_path = cand;
                            }
                            spec.target_name = lib.name.clone();
                            spec.platform_independent =
                                lib.platform_independent.or(pkg.platform_independent);
                            spec.lean_options = lean_options;
                            spec.strong_args = strong_args;
                            spec.weak_args = weak_args;
                            spec.precompile_modules = precompile;
                            spec.emit_c_default = emit_c_default;
                            spec.target_needs = lib.target_needs.clone();
                            spec.unsupported =
                                pkg.unsupported.clone().or_else(|| lib.unsupported.clone());
                            spec.native_unsupported = pkg
                                .native_unsupported
                                .clone()
                                .or_else(|| lib.native_unsupported.clone());
                            spec.link_unsupported = pkg
                                .link_unsupported
                                .clone()
                                .or_else(|| lib.link_unsupported.clone());
                        }
                    }
                }
            }
            let canon_path = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
            if spec.is_exe_target {
                let lib_owner = if spec.is_root_pkg {
                    dep_closure_memo.resolve_root_pkg_importable(cfg, &spec.module_name)
                } else {
                    dep_closure_memo.resolve_dep_pkg_matches(cfg, &spec.module_name).iter().find(|s| s.pkg_root == spec.pkg_root).cloned()
                };
                if let Some(ref lib_spec) = lib_owner {
                    anyhow::ensure!(
                        canon_path(&spec.src_path) == canon_path(&lib_spec.src_path),
                        "Non-importable executable root `{}` shadows sibling library module `{}`: fail-closed",
                        spec.module_name, lib_spec.target_name
                    );
                } else {
                    let exe_rel = module_name_to_rel_slash(&spec.module_name);
                    let pkg_head = exe_rel.split('/').next().unwrap_or_default();
                    let sibling_src = package_by_root(cfg, &spec.pkg_root).is_some_and(|p| {
                        let base = p.pkg_root.join(&p.src_dir);
                        std::iter::once(base.clone())
                            .chain(p.libs.iter().filter_map(|l| l.src_dir.as_ref()).map(|d| base.join(d)))
                            .map(|r| r.join(format!("{exe_rel}.lean")))
                            .any(|c| c.is_file() && canon_path(&c) != canon_path(&spec.src_path))
                    });
                    let shadows = sibling_src
                        || (!cfg.toolchain_lib_lean.as_os_str().is_empty() && dir_claims_module_prefix(&cfg.toolchain_lib_lean, pkg_head))
                        || other_pkg_shadows_exe_prefix(cfg, &spec.pkg_root, pkg_head)
                        || (!is_untrusted && external_lean_path_dirs.iter().any(|d| dir_claims_module_prefix(d, pkg_head)));
                    anyhow::ensure!(
                        !shadows,
                        "Non-importable executable root `{}` in `{}` shadows module prefix `{}`: fail-closed",
                        spec.module_name, spec.pkg_name, pkg_head
                    );
                }
            }
            if let Some(existing) = nodes.get_mut(&spec.module_name) {
                if existing.pkg_root != spec.pkg_root || canon_path(&existing.src_path) != canon_path(&spec.src_path) {
                    anyhow::bail!(
                    "Ambiguous module `{}` resolved in multiple packages or paths (`{}` at {} vs `{}` at {})",
                    spec.module_name,
                    existing.pkg_name,
                    existing.src_path.display(),
                    spec.pkg_name,
                    spec.src_path.display()
                );
                }
                let mut recheck_native = false;
                if requested_c && !existing.needs_c {
                    existing.needs_c = true;
                    recheck_native = true;
                    if !is_untrusted && !exe_cone_roots.is_empty() {
                        for dep in &existing.direct_dag_deps {
                            if let Some(dspec) = resolve_importable_module_in_package(
                                root_pkg, true, dep,
                            )
                            .or_else(|| {
                                cfg.dep_pkgs.iter().find_map(|dp| {
                                    resolve_importable_module_in_package(dp, false, dep)
                                })
                            }) {
                                worklist.push_back((dspec, true));
                            }
                        }
                        let mut dep_revisit = Vec::new();
                        for (ext_mod, _) in &existing.external_olean_deps {
                            if let Some(dspec) = cfg.dep_pkgs.iter().find_map(|dp| {
                                resolve_importable_module_in_package(dp, false, ext_mod)
                            }) {
                                let fresh_ok = collect_fresh_dep_pkg_closure(
                                    cfg,
                                    &dspec,
                                    false,
                                    true,
                                    &mut dep_closure_memo,
                                )?
                                .is_some();
                                let pb_ok = !fresh_ok
                                    && (allow_prebuilt_dep_pkgs
                                        || is_git_pinned_manifest_package(cfg, &dspec))
                                    && collect_prebuilt_dep_pkg_closure_for_statement(
                                        cfg,
                                        &dspec,
                                        false,
                                        true,
                                        !allow_prebuilt_dep_pkgs,
                                        &mut dep_closure_memo,
                                    )?
                                    .is_some();
                                if !fresh_ok && !pb_ok {
                                    dep_revisit.push(dspec);
                                }
                            }
                        }
                        for dspec in dep_revisit {
                            existing
                                .external_olean_deps
                                .retain(|(m, _)| m != &dspec.module_name);
                            existing.direct_dag_deps.push(dspec.module_name.clone());
                            worklist.push_back((dspec, true));
                        }
                    }
                }
                if spec.precompile_modules && !existing.precompile_modules {
                    existing.precompile_modules = true;
                    recheck_native = true;
                }
                if explicit_co_export_mods.contains(&spec.module_name)
                    || explicit_dynlib_mods.contains(&spec.module_name)
                {
                    recheck_native = true;
                }
                if recheck_native && !is_untrusted {
                    let c_obj_why = existing.native_unsupported.as_ref().filter(|_| {
                        existing.precompile_modules
                            || explicit_co_export_mods.contains(&spec.module_name)
                            || explicit_dynlib_mods.contains(&spec.module_name)
                    });
                    let link_why = existing.link_unsupported.as_ref().filter(|_| {
                        existing.precompile_modules
                            || explicit_dynlib_mods.contains(&spec.module_name)
                    });
                    if let Some(why) = c_obj_why.or(link_why) {
                        let _ = c_abi::verify_static_lake_config(true, true, false, false);
                        anyhow::bail!(
                        "Cannot build module `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate",
                        spec.module_name,
                        spec.pkg_name,
                        why
                    );
                    }
                }
                continue;
            }
            // A module a dependency cone holds keeps the cone's bytes: compiling it would replace
            // the file other importers took from the cone.
            if !spec.is_root_pkg && dep_cones.owner(&spec.module_name)?.is_some() {
                anyhow::bail!(
                    "Module `{}` of package `{}` is in a dependency cone but would be built (an importer needs its native code or Lake's differing `.olean`): fail-closed. Build without dependency cones (`TURBO_LEAN_NO_DEP_CONES=1`)",
                    spec.module_name,
                    spec.pkg_name
                );
            }
            // Every DAG node is compiled or restored and published with a Lake trace, which must
            // not happen for a module Lake would build differently.
            if let Some(why) = &spec.unsupported {
                let _ = c_abi::verify_static_lake_config(true, true, false, false);
                let reuse_hint = if is_untrusted || spec.is_root_pkg {
                    String::new()
                } else {
                    untrusted_host_reader_in_dep_closure(cfg, &spec, &mut dep_closure_memo)
                        .map(|m| format!(
                            "; turbo-lean builds it only because it did not reuse Lake's `.olean` of `{m}`: \
                             that source reads host state (e.g. `include_str`) and `[host_effects] trust` \
                             in turbo-lean.toml does not list it (`ci-verify` reads that list only with `--base`)"
                        ))
                        .unwrap_or_default()
                };
                anyhow::bail!(
                "Cannot build module `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate{}",
                spec.module_name,
                spec.pkg_name,
                why,
                reuse_hint
            );
            }
            let is_git_pinned_mod = !spec.is_root_pkg && is_git_pinned_manifest_package(cfg, &spec);
            let (src_blake3, public_export_digest, private_body_digest, header) =
                if let Ok(an) = load_source_analysis_cached(&spec.src_path) {
                if is_git_pinned_mod {
                    if an.hygiene.has_checking_weakening_option {
                        let s = fs::read_to_string(&spec.src_path).unwrap_or_default();
                        splitter::reject_git_pinned_dep_checking_weakening(&s).with_context(
                            || {
                                format!("Module {} ({})", spec.module_name, spec.src_path.display())
                            },
                        )?;
                    }
                } else if an.hygiene.checking_weakening_for_module(&spec.module_name) {
                    let s = fs::read_to_string(&spec.src_path).unwrap_or_default();
                    splitter::reject_checking_weakening_for_module(&spec.module_name, &s)
                        .with_context(|| {
                            format!("Module {} ({})", spec.module_name, spec.src_path.display())
                        })?;
                }
                let b3 = blake3::Hash::from(an.blake3).to_hex().to_string();
                let (pub_dig, priv_dig) = if !an.public_export_digest.is_empty()
                    && !an.private_body_digest.is_empty()
                {
                    (
                        an.public_export_digest.clone(),
                        an.private_body_digest.clone(),
                    )
                } else {
                    let s = fs::read_to_string(&spec.src_path).unwrap_or_default();
                    compute_module_source_split_digests(&s, &an.header, &b3)
                };
                (b3, pub_dig, priv_dig, an.header.clone())
            } else {
                let s = fs::read_to_string(&spec.src_path).with_context(|| {
                    format!(
                        "Failed to read module `{}` at {}",
                        spec.module_name,
                        spec.src_path.display()
                    )
                })?;
                if is_git_pinned_mod {
                    splitter::reject_git_pinned_dep_checking_weakening(&s).with_context(|| {
                        format!("Module {} ({})", spec.module_name, spec.src_path.display())
                    })?;
                } else {
                    splitter::reject_checking_weakening_for_module(&spec.module_name, &s)
                        .with_context(|| {
                            format!("Module {} ({})", spec.module_name, spec.src_path.display())
                        })?;
                }
                let b3 = blake3::hash(s.as_bytes()).to_hex().to_string();
                let h = parse_header_info(&s);
                let (pub_dig, priv_dig) = compute_module_source_split_digests(&s, &h, &b3);
                (b3, pub_dig, priv_dig, h)
            };
            if let Some(ref herr) = header.header_error {
                anyhow::bail!(
                    "Invalid module header in `{}` ({}): {}",
                    spec.module_name,
                    spec.src_path.display(),
                    herr
                );
            }
            let needs_c =
                requested_c || spec.emit_c_default || header.has_c_export || global_emit_c;
            let native_why = if !is_untrusted {
                let c_obj_why = spec.native_unsupported.as_ref().filter(|_| {
                    spec.precompile_modules
                        || explicit_co_export_mods.contains(&spec.module_name)
                        || explicit_dynlib_mods.contains(&spec.module_name)
                });
                let link_why = spec.link_unsupported.as_ref().filter(|_| {
                    spec.precompile_modules || explicit_dynlib_mods.contains(&spec.module_name)
                });
                c_obj_why.or(link_why)
            } else {
                None
            };
            if let Some(why) = native_why {
                let _ = c_abi::verify_static_lake_config(true, true, false, false);
                anyhow::bail!(
                "Cannot build module `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate",
                spec.module_name,
                spec.pkg_name,
                why
            );
            }
            let mut direct_dag_deps = Vec::new();
            let mut external_olean_deps = Vec::new();
            let mut prebuilt_olean_deps = Vec::new();
            for imp in &header.imports {
                if imp == &spec.module_name {
                    anyhow::bail!(
                        "Module import cycle detected: {} -> {}",
                        spec.module_name,
                        imp
                    );
                }
                // 1. Check if `imp` resolves in root package (`findModule?`, not exe roots)
                let propagate_c_to_deps = !is_untrusted
                    && (spec.precompile_modules
                        || exe_cone_roots.contains(&spec.module_name)
                        || (requested_c && !exe_cone_roots.is_empty()));
                // 0. A dependency cone module: an external `.olean` holding the cone's bytes.
                // When the importer needs native code (cones carry none), the steps below take
                // Lake's build outputs instead, which must then equal the cone's files.
                if !dep_cones.is_empty() {
                    let importer_needs_native = propagate_c_to_deps
                        || global_emit_c
                        || spec.precompile_modules
                        || explicit_dynlib_mods.contains(&spec.module_name)
                        || (!spec.is_exe_target
                            && requested_shared_libs
                                .iter()
                                .any(|(_, ln)| ln == &spec.target_name));
                    if !importer_needs_native {
                        if let Some(cone_closure) =
                            collect_dep_cone_closure(
                                cfg,
                                &dep_cones,
                                imp,
                                is_untrusted,
                                &mut dep_closure_memo,
                            )?
                        {
                            external_olean_deps.extend(cone_closure);
                            continue;
                        }
                    }
                }
                if let Some(dep_spec) = dep_closure_memo.resolve_root_pkg_importable(cfg, imp) {
                    if !dep_spec.is_exe_target
                        && dep_spec.target_name != spec.target_name
                        && (spec.precompile_modules || dep_spec.precompile_modules)
                    {
                        enqueue_shared_lib_mods(
                            &dep_spec.pkg_root,
                            &dep_spec.target_name,
                            &mut expanded_shared_libs,
                            &mut requested_shared_libs,
                            &mut worklist,
                        )?;
                    }
                    direct_dag_deps.push(imp.clone());
                    worklist.push_back((dep_spec, spec.precompile_modules || propagate_c_to_deps));
                    continue;
                }
                // 2. Check if `imp` resolves in any dependency package (failing closed on ambiguity)
                let dep_matches = dep_closure_memo.resolve_dep_pkg_matches(cfg, imp);
                if dep_matches.len() > 1 {
                    let pkg_names: Vec<String> =
                        dep_matches.iter().map(|m| m.pkg_name.clone()).collect();
                    anyhow::bail!(
                    "Ambiguous module import `{}` (imported by `{}`) resolved in multiple dependency packages: {:?}",
                    imp,
                    spec.module_name,
                    pkg_names
                );
                }
                if let Some(dep_spec) = dep_matches.first().cloned() {
                    anyhow::ensure!(
                        earlier_pkg_lib_shadows(cfg, Some(&dep_spec.build_lib_lean_dir), imp).is_none(),
                        "unidentified or shadowed prebuilt module {imp}"
                    );
                    let importer_in_shared = !spec.is_exe_target
                        && requested_shared_libs
                            .iter()
                            .any(|(_, ln)| ln == &spec.target_name);
                    let same_lib_name = !spec.is_exe_target
                        && !dep_spec.is_exe_target
                        && dep_spec.target_name == spec.target_name;
                    let importer_needs_dep_dynlib = spec.precompile_modules
                        || dep_spec.precompile_modules
                        || importer_in_shared
                        || explicit_dynlib_mods.contains(&spec.module_name);
                    let importer_needs_dep_c =
                        importer_needs_dep_dynlib || propagate_c_to_deps || global_emit_c;
                    if !is_untrusted && !source_only {
                        if let Some(fresh_closure) = collect_fresh_dep_pkg_closure(
                            cfg,
                            &dep_spec,
                            importer_needs_dep_dynlib,
                            importer_needs_dep_c,
                            &mut dep_closure_memo,
                        )? {
                            guard_dep_cone_lake_closure(&dep_cones, &fresh_closure)?;
                            external_olean_deps.extend(fresh_closure);
                            continue;
                        }
                        if allow_prebuilt_dep_pkgs || is_git_pinned_manifest_package(cfg, &dep_spec)
                        {
                            if let Some(pb_closure) =
                                collect_prebuilt_dep_pkg_closure_for_statement(
                                    cfg,
                                    &dep_spec,
                                    importer_needs_dep_dynlib,
                                    importer_needs_dep_c,
                                    !allow_prebuilt_dep_pkgs,
                                    &mut dep_closure_memo,
                                )?
                            {
                                guard_dep_cone_lake_closure(&dep_cones, &pb_closure)?;
                                external_olean_deps.extend(pb_closure);
                                continue;
                            }
                        }
                    }
                    if !dep_spec.is_exe_target && !same_lib_name && importer_needs_dep_dynlib {
                        enqueue_shared_lib_mods(
                            &dep_spec.pkg_root,
                            &dep_spec.target_name,
                            &mut expanded_shared_libs,
                            &mut requested_shared_libs,
                            &mut worklist,
                        )?;
                    }
                    direct_dag_deps.push(imp.clone());
                    worklist.push_back((dep_spec.clone(), importer_needs_dep_c));
                    continue;
                }
                // 3. In trusted mode only, check if `imp` exists as a prebuilt `.olean` in `.lake/packages/*/.lake/build/lib/lean` or `LEAN_PATH`
                // BEFORE checking the toolchain library, matching Lean's actual `LEAN_PATH` search order.
                let rel_slash = module_name_to_rel_slash(imp);
                let unowned_pkg_olean = std::iter::once(&cfg.root_pkg)
                    .chain(cfg.dep_pkgs.iter())
                    .any(|p| pkg_lean_lib_dir(p).join(format!("{rel_slash}.olean")).is_file());
                anyhow::ensure!(!unowned_pkg_olean, "unidentified or shadowed prebuilt module {imp}");
                if !is_untrusted && !source_only {
                    let pkg_head = rel_slash.split('/').next().unwrap_or_default();
                    let tc_opt = (!cfg.toolchain_lib_lean.as_os_str().is_empty()).then_some(cfg.toolchain_lib_lean.as_path());
                    let found_prebuilt = external_lean_path_dirs
                        .iter()
                        .find(|d| !crate::zygote::is_toolchain_dir_match(d, tc_opt) && dir_claims_module_prefix(d, pkg_head))
                        .map(|dir| {
                            anyhow::ensure!(earlier_pkg_lib_shadows(cfg, None, imp).is_none(), "unidentified or shadowed prebuilt module {imp}");
                            let cand = dir.join(format!("{rel_slash}.olean"));
                            anyhow::ensure!(
                                cand.is_file() && !is_verified_toolchain_olean_file(&cfg.toolchain_lib_lean, Some(&cfg.lean_githash), &cand),
                                "unidentified or shadowed prebuilt module {imp} in {}", dir.display()
                            );
                            Ok(cand)
                        })
                        .transpose()?;
                    if let Some(pb_path) = found_prebuilt {
                        let pb_closure = dep_closure_memo
                            .collect_prebuilt_olean_closure(cfg, imp, &pb_path)
                            .ok_or_else(|| {
                                anyhow::anyhow!(
                                    "Prebuilt import `{}` at {} lacks valid Lake `.trace` / `.hash` sidecars or has a stale transitive import closure",
                                    imp,
                                    pb_path.display()
                                )
                            })?;
                        guard_dep_cone_lake_closure(&dep_cones, &pb_closure)?;
                        for (pb_mod, _) in &pb_closure {
                            prebuilt_olean_deps.push(pb_mod.clone());
                        }
                        external_olean_deps.extend(pb_closure);
                        continue;
                    }
                }
                // 4. Check if `imp` resolves to a genuine built-in toolchain `.olean` inside `toolchain_lib_lean`
                if is_builtin_toolchain_module(
                    &cfg.toolchain_lib_lean,
                    Some(&cfg.lean_githash),
                    imp,
                ) {
                    anyhow::ensure!(earlier_pkg_lib_shadows(cfg, None, imp).is_none(), "unidentified or shadowed prebuilt module {imp}");
                    continue;
                }
                anyhow::bail!(
                    "Missing module `{}` imported by `{}` ({}): not found in project sources, package dependencies, or toolchain `{}`",
                    imp,
                    spec.module_name,
                    spec.src_path.display(),
                    cfg.toolchain
                );
            }
            direct_dag_deps.sort();
            direct_dag_deps.dedup();
            external_olean_deps.sort_by(|a, b| a.0.cmp(&b.0));
            external_olean_deps.dedup_by(|a, b| a.0 == b.0);
            prebuilt_olean_deps.sort();
            prebuilt_olean_deps.dedup();
            let rel_slash = module_name_to_rel_slash(&spec.module_name);
            let olean_path = spec.build_lib_lean_dir.join(format!("{}.olean", rel_slash));
            let ilean_path = spec.build_lib_lean_dir.join(format!("{}.ilean", rel_slash));
            let c_path = spec.build_ir_dir.join(format!("{}.c", rel_slash));
            nodes.insert(
                spec.module_name.clone(),
                ModuleNode {
                    module_name: spec.module_name.clone(),
                    pkg_name: spec.pkg_name,
                    pkg_base_name: spec.pkg_base_name,
                    target_name: spec.target_name,
                    platform_independent: spec.platform_independent,
                    is_root_pkg: spec.is_root_pkg,
                    pkg_root: spec.pkg_root,
                    src_root: spec.src_root,
                    src_path: spec.src_path,
                    build_lib_lean_dir: spec.build_lib_lean_dir,
                    build_native_lib_dir: spec.build_native_lib_dir,
                    build_ir_dir: spec.build_ir_dir,
                    olean_path,
                    ilean_path,
                    c_path,
                    is_module: header.is_module,
                    has_prelude: header.has_prelude,
                    needs_c,
                    needs_co_export: false,
                    needs_dynlib: false,
                    precompile_modules: spec.precompile_modules,
                    is_exe_target: spec.is_exe_target,
                    lean_options: spec.lean_options,
                    strong_args: spec.strong_args,
                    weak_args: spec.weak_args,
                    src_blake3,
                    public_export_digest,
                    private_body_digest,
                    direct_dag_deps,
                    external_olean_deps,
                    prebuilt_olean_deps,
                    expected_all_deps: Vec::new(),
                    extern_lib_digests: spec.extern_lib_digests,
                    pkg_config_digest: spec.pkg_config_digest,
                    import_specs: header.import_specs,
                    native_unsupported: spec.native_unsupported,
                    link_unsupported: spec.link_unsupported,
                },
            );
        }
        let mut promoted_ext_deps = false;
        let mut native_stack: Vec<String> = explicit_dynlib_mods.iter().cloned().collect();
        while let Some(m) = native_stack.pop() {
            let Some(node) = nodes.get(&m) else {
                continue;
            };
            for dep in &node.direct_dag_deps {
                if let Some(dn) = nodes.get(dep) {
                    if !dn.is_exe_target
                        && !node.is_exe_target
                        && dn.target_name == node.target_name
                        && explicit_dynlib_mods.insert(dep.clone())
                    {
                        native_stack.push(dep.clone());
                    }
                }
            }
            if !node.external_olean_deps.is_empty() {
                let mut promoted_direct: Vec<String> = Vec::new();
                let mut kept_external: Vec<(String, PathBuf)> = Vec::new();
                for (ext_m, ext_p) in &node.external_olean_deps {
                    if let Some(ds) = dep_closure_memo.resolve_dep_pkg_matches(cfg, ext_m).first().cloned() {
                        let is_direct = node.import_specs.iter().any(|is| &is.module == ext_m);
                        if is_direct {
                            if !ds.is_exe_target
                                && (node.is_exe_target || ds.target_name != node.target_name)
                            {
                                enqueue_shared_lib_mods(
                                    &ds.pkg_root,
                                    &ds.target_name,
                                    &mut expanded_shared_libs,
                                    &mut requested_shared_libs,
                                    &mut worklist,
                                )?;
                            } else if !ds.is_exe_target {
                                explicit_dynlib_mods.insert(ext_m.clone());
                                native_stack.push(ext_m.clone());
                            }
                            promoted_direct.push(ext_m.clone());
                            worklist.push_back((ds, true));
                            promoted_ext_deps = true;
                        } else {
                            kept_external.push((ext_m.clone(), ext_p.clone()));
                        }
                    } else {
                        kept_external.push((ext_m.clone(), ext_p.clone()));
                    }
                }
                if let Some(n_mut) = nodes.get_mut(&m) {
                    for dm in promoted_direct {
                        if !n_mut.direct_dag_deps.contains(&dm) {
                            n_mut.direct_dag_deps.push(dm);
                        }
                    }
                    n_mut.external_olean_deps = kept_external;
                }
            }
        }
        let shared_promo_mods: Vec<String> = nodes
            .values()
            .filter(|n| {
                !n.external_olean_deps.is_empty()
                    && (n.precompile_modules
                        || (!n.is_exe_target
                            && requested_shared_libs
                                .iter()
                                .any(|(_, ln)| ln == &n.target_name)))
            })
            .map(|n| n.module_name.clone())
            .collect();
        for sm in shared_promo_mods {
            let Some(node) = nodes.get(&sm) else {
                continue;
            };
            let mut promoted_direct: Vec<String> = Vec::new();
            let mut kept_external: Vec<(String, PathBuf)> = Vec::new();
            for (ext_m, ext_p) in &node.external_olean_deps {
                if let Some(ds) = dep_closure_memo.resolve_dep_pkg_matches(cfg, ext_m).first().cloned() {
                    if !ds.is_exe_target
                        && (node.is_exe_target || ds.target_name != node.target_name)
                    {
                        enqueue_shared_lib_mods(
                            &ds.pkg_root,
                            &ds.target_name,
                            &mut expanded_shared_libs,
                            &mut requested_shared_libs,
                            &mut worklist,
                        )?;
                    }
                    if node.import_specs.iter().any(|is| &is.module == ext_m) {
                        promoted_direct.push(ext_m.clone());
                    }
                    worklist.push_back((ds, true));
                    promoted_ext_deps = true;
                } else {
                    kept_external.push((ext_m.clone(), ext_p.clone()));
                }
            }
            if let Some(n_mut) = nodes.get_mut(&sm) {
                for dm in promoted_direct {
                    if !n_mut.direct_dag_deps.contains(&dm) {
                        n_mut.direct_dag_deps.push(dm);
                    }
                }
                n_mut.external_olean_deps = kept_external;
            }
        }
        let precomp_promo_mods: Vec<String> = nodes
            .values()
            .filter(|n| !n.external_olean_deps.is_empty())
            .map(|n| n.module_name.clone())
            .collect();
        for pm in precomp_promo_mods {
            let Some(node) = nodes.get(&pm) else {
                continue;
            };
            let has_precomp_ext = node.external_olean_deps.iter().any(|(m, _)| {
                dep_closure_memo.resolve_dep_pkg_matches(cfg, m).first().is_some_and(|s| s.precompile_modules)
            });
            if !has_precomp_ext {
                continue;
            }
            let mut promoted_direct: Vec<String> = Vec::new();
            let mut kept_external: Vec<(String, PathBuf)> = Vec::new();
            for (ext_m, ext_p) in &node.external_olean_deps {
                if let Some(ds) = dep_closure_memo.resolve_dep_pkg_matches(cfg, ext_m).first().cloned() {
                    if ds.precompile_modules {
                        if !ds.is_exe_target
                            && (node.is_exe_target || ds.target_name != node.target_name)
                        {
                            enqueue_shared_lib_mods(
                                &ds.pkg_root,
                                &ds.target_name,
                                &mut expanded_shared_libs,
                                &mut requested_shared_libs,
                                &mut worklist,
                            )?;
                        }
                        if node.import_specs.iter().any(|is| &is.module == ext_m) {
                            promoted_direct.push(ext_m.clone());
                        }
                        worklist.push_back((ds, true));
                        promoted_ext_deps = true;
                    } else if node.import_specs.iter().any(|is| &is.module == ext_m)
                        || (!ds.is_exe_target
                            && requested_shared_libs
                                .iter()
                                .any(|(_, ln)| ln == &ds.target_name))
                    {
                        promoted_direct.push(ext_m.clone());
                        worklist.push_back((ds, false));
                        promoted_ext_deps = true;
                    } else {
                        kept_external.push((ext_m.clone(), ext_p.clone()));
                    }
                } else {
                    kept_external.push((ext_m.clone(), ext_p.clone()));
                }
            }
            if let Some(n_mut) = nodes.get_mut(&pm) {
                for dm in promoted_direct {
                    if !n_mut.direct_dag_deps.contains(&dm) {
                        n_mut.direct_dag_deps.push(dm);
                    }
                }
                n_mut.external_olean_deps = kept_external;
            }
        }
        let mut discovered_new_shared = promoted_ext_deps;
        let snapshot_nodes: Vec<(String, PathBuf, String, bool, Vec<String>)> = nodes
            .values()
            .map(|n| {
                (
                    n.module_name.clone(),
                    n.pkg_root.clone(),
                    n.target_name.clone(),
                    n.precompile_modules,
                    n.direct_dag_deps.clone(),
                )
            })
            .collect();
        // Any module transitively reachable from a `precompile_modules` node in `nodes`
        // whose library differs from that importer's library causes that library's shared `.so`
        // (and any cross-library imports of `requested_shared_libs` local modules) to be built by Lake.
        for (imp_mod, _imp_root, imp_target, _imp_precomp, imp_deps) in &snapshot_nodes {
            if explicit_dynlib_mods.contains(imp_mod) {
                let imp_is_exe = nodes.get(imp_mod).is_some_and(|n| n.is_exe_target);
                for dm in imp_deps {
                    if let Some(dn) = nodes.get(dm) {
                        if !dn.is_exe_target && (imp_is_exe || dn.target_name != *imp_target) {
                            let key = (dn.pkg_root.clone(), dn.target_name.clone());
                            if !expanded_shared_libs.contains(&key) {
                                enqueue_shared_lib_mods(
                                    &dn.pkg_root,
                                    &dn.target_name,
                                    &mut expanded_shared_libs,
                                    &mut requested_shared_libs,
                                    &mut worklist,
                                )?;
                                discovered_new_shared = true;
                            }
                        }
                    }
                }
            }
        }
        let any_node_precomp = snapshot_nodes.iter().any(|(_, _, _, p, _)| *p);
        if any_node_precomp || !requested_shared_libs.is_empty() || !explicit_dynlib_mods.is_empty()
        {
            for (imp_mod, _imp_root, imp_target, imp_precomp, imp_deps) in &snapshot_nodes {
                let imp_is_exe = nodes.get(imp_mod).is_some_and(|n| n.is_exe_target);
                let explicit_dynlib = explicit_dynlib_mods.contains(imp_mod);
                let importer_is_in_shared =
                    !imp_is_exe && requested_shared_libs.iter().any(|(_, ln)| ln == imp_target);
                if !(*imp_precomp || importer_is_in_shared || explicit_dynlib || any_node_precomp) {
                    continue;
                }
                let mut visited_t: HashSet<String> = HashSet::new();
                let mut stack_t: Vec<String> = imp_deps.clone();
                while let Some(dm) = stack_t.pop() {
                    if !visited_t.insert(dm.clone()) {
                        continue;
                    }
                    if let Some(dn) = nodes.get(&dm) {
                        if !dn.is_exe_target && (imp_is_exe || dn.target_name != *imp_target) {
                            if *imp_precomp
                                || importer_is_in_shared
                                || explicit_dynlib
                                || dn.precompile_modules
                            {
                                let key = (dn.pkg_root.clone(), dn.target_name.clone());
                                if !expanded_shared_libs.contains(&key) {
                                    enqueue_shared_lib_mods(
                                        &dn.pkg_root,
                                        &dn.target_name,
                                        &mut expanded_shared_libs,
                                        &mut requested_shared_libs,
                                        &mut worklist,
                                    )?;
                                    discovered_new_shared = true;
                                }
                            }
                        } else if !dn.is_exe_target && importer_is_in_shared {
                            if let Some(dn_mut) = nodes.get_mut(&dm) {
                                if !dn_mut.needs_c {
                                    dn_mut.needs_c = true;
                                    discovered_new_shared = true;
                                }
                            }
                        }
                        if let Some(dn_ref) = nodes.get(&dm) {
                            stack_t.extend(dn_ref.direct_dag_deps.iter().cloned());
                        }
                    }
                }
            }
        }
        if !discovered_new_shared && worklist.is_empty() {
            break;
        }
    }
    let canon_p = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let dag_mod_names: HashSet<String> = nodes
        .values()
        .filter(|n| {
            !n.is_exe_target
                || dep_closure_memo.resolve_root_pkg_importable(cfg, &n.module_name).is_some_and(|s| canon_p(&s.src_path) == canon_p(&n.src_path))
                || dep_closure_memo.resolve_dep_pkg_matches(cfg, &n.module_name).iter().any(|s| s.pkg_root == n.pkg_root && canon_p(&s.src_path) == canon_p(&n.src_path))
        })
        .map(|n| n.module_name.clone())
        .collect();
    for node in nodes.values_mut() {
        node.external_olean_deps
            .retain(|(ext_m, _)| !dag_mod_names.contains(ext_m));
        node.prebuilt_olean_deps
            .retain(|pb_m| !dag_mod_names.contains(pb_m));
        for imp in &node.import_specs {
            if imp.module != node.module_name
                && dag_mod_names.contains(&imp.module)
                && !node.direct_dag_deps.contains(&imp.module)
            {
                node.direct_dag_deps.push(imp.module.clone());
            }
        }
    }
    let mut shared_libs: Vec<SharedLibSpec> = Vec::new();
    let tc_native_opt = if !requested_shared_libs.is_empty()
        || !explicit_dynlib_mods.is_empty()
        || nodes.values().any(|n| n.precompile_modules)
    {
        Some(query_toolchain_native_spec(&cfg.lean_bin)?)
    } else {
        None
    };
    let (sh_ext, sh_lib_prefix) = match &tc_native_opt {
        Some(spec) => (
            spec.shared_lib_ext(),
            if spec.is_windows { "" } else { "lib" },
        ),
        None => (
            if cfg!(target_os = "macos") {
                "dylib"
            } else if cfg!(target_os = "windows") {
                "dll"
            } else {
                "so"
            },
            if cfg!(target_os = "windows") {
                ""
            } else {
                "lib"
            },
        ),
    };
    for (pkg_root, lib_name) in &requested_shared_libs {
        let Some(pkg) = cfg
            .dep_pkgs
            .iter()
            .chain(std::iter::once(&cfg.root_pkg))
            .find(|p| &p.pkg_root == pkg_root)
        else {
            continue;
        };
        let Some(lib) = pkg.libs.iter().find(|l| &l.name == lib_name) else {
            continue;
        };
        let mut local_modules = Vec::new();
        let mut visited_local = HashSet::new();
        fn rec_collect_local(
            m: &str,
            lib_name: &str,
            nodes: &BTreeMap<String, ModuleNode>,
            visited: &mut HashSet<String>,
            out: &mut Vec<String>,
        ) {
            if !visited.insert(m.to_string()) {
                return;
            }
            let Some(node) = nodes.get(m) else {
                return;
            };
            if node.is_exe_target || node.target_name != lib_name {
                return;
            }
            for imp in &node.import_specs {
                if let Some(dn) = nodes.get(&imp.module) {
                    if !dn.is_exe_target && dn.target_name == lib_name {
                        rec_collect_local(&imp.module, lib_name, nodes, visited, out);
                    }
                }
            }
            out.push(m.to_string());
        }
        if targets.is_empty()
            || expanded_shared_libs.contains(&(pkg_root.clone(), lib_name.clone()))
        {
            for (m, _) in expand_lib_configured_modules(pkg, lib)? {
                rec_collect_local(&m, lib_name, &nodes, &mut visited_local, &mut local_modules);
            }
        } else {
            for m in nodes
                .values()
                .filter(|n| {
                    !n.is_exe_target && &n.pkg_root == pkg_root && &n.target_name == lib_name
                })
                .map(|n| n.module_name.clone())
                .collect::<Vec<_>>()
            {
                rec_collect_local(&m, lib_name, &nodes, &mut visited_local, &mut local_modules);
            }
        }
        if local_modules.is_empty() {
            continue;
        }
        let stem = lean_mk_module_initialization_stem(lib_name, Some(&pkg.name));
        let so_path = pkg
            .build_root().join(&pkg.native_lib_dir)
            .join(format!("{sh_lib_prefix}{stem}.{sh_ext}"));
        let is_plugin = lib.roots.len() == 1
            && stem == lean_mk_module_initialization_stem(&lib.roots[0], Some(&pkg.name));
        shared_libs.push(SharedLibSpec {
            pkg_name: pkg.name.clone(),
            pkg_base_name: pkg.base_name.clone(),
            pkg_root: pkg.pkg_root.clone(),
            lib_name: lib_name.clone(),
            stem,
            path: so_path,
            is_plugin,
            local_modules,
        });
    }
    // A missing shared spec silently disappears from both link and load
    // order. Explicit trusted targets need the same check as default builds.
    if !is_untrusted {
        for (root, name) in &requested_shared_libs {
            anyhow::ensure!(
                shared_libs
                    .iter()
                    .any(|s| &s.pkg_root == root && &s.lib_name == name),
                "Missing required shared library {name} in {}",
                root.display()
            );
        }
    }
    let mut precompiled_by_lib: BTreeMap<String, HashSet<String>> = BTreeMap::new();
    let mut visited_by_lib = HashMap::new();
    for other in nodes.values() {
        if !other.is_exe_target && other.precompile_modules {
            // Only the union of reachable imports for each target is observed.
            let visited_trans = visited_by_lib.entry(&other.target_name).or_insert_with(HashSet::new);
            let mut stack: Vec<String> = other
                .import_specs
                .iter()
                .filter(|imp| imp.module != other.module_name)
                .map(|imp| imp.module.clone())
                .collect();
            let entry = precompiled_by_lib
                .entry(other.target_name.clone())
                .or_default();
            while let Some(cur_m) = stack.pop() {
                if !visited_trans.insert(cur_m.clone()) {
                    continue;
                }
                if let Some(dn) = nodes.get(&cur_m) {
                    if !dn.is_exe_target && dn.target_name == other.target_name {
                        entry.insert(cur_m.clone());
                    }
                    for sub_imp in &dn.import_specs {
                        if sub_imp.module != cur_m {
                            stack.push(sub_imp.module.clone());
                        }
                    }
                }
            }
        }
    }
    let shared_modules: HashSet<_> = shared_libs.iter().flat_map(|s| &s.local_modules).collect();
    for node in nodes.values_mut() {
        let explicit_co = explicit_co_export_mods.contains(&node.module_name);
        let explicit_dy = explicit_dynlib_mods.contains(&node.module_name);
        let in_shared_lib = shared_modules.contains(&node.module_name);
        let imported_by_same_lib_precompiled = !node.is_exe_target
            && precompiled_by_lib
                .get(&node.target_name)
                .is_some_and(|s| s.contains(&node.module_name));
        node.needs_dynlib = explicit_dy || imported_by_same_lib_precompiled;
        node.needs_co_export = explicit_co || in_shared_lib || node.needs_dynlib;
        if node.needs_co_export {
            node.needs_c = true;
        }
    }
    let mut shared_local_map: HashMap<(PathBuf, String), Vec<String>> = HashMap::new();
    for s in &shared_libs {
        shared_local_map.insert(
            (s.pkg_root.clone(), s.lib_name.clone()),
            s.local_modules.clone(),
        );
    }
    // 3-color DFS cycle detection with exact cycle path reconstruction
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum VisitState {
        Unvisited,
        Visiting,
        Visited,
    }
    let mut state: BTreeMap<String, VisitState> = nodes
        .keys()
        .map(|k| (k.clone(), VisitState::Unvisited))
        .collect();
    let mut stack: Vec<String> = Vec::new();
    fn dfs_cycle(
        u: &str,
        nodes: &BTreeMap<String, ModuleNode>,
        state: &mut BTreeMap<String, VisitState>,
        stack: &mut Vec<String>,
    ) -> Result<()> {
        state.insert(u.to_string(), VisitState::Visiting);
        stack.push(u.to_string());
        if let Some(node) = nodes.get(u) {
            for dep in &node.direct_dag_deps {
                if !nodes.contains_key(dep) {
                    continue;
                }
                match state.get(dep).copied().unwrap_or(VisitState::Unvisited) {
                    VisitState::Visiting => {
                        let start_pos = stack.iter().position(|x| x == dep).unwrap_or(0);
                        let mut cycle_chain: Vec<String> = stack[start_pos..].to_vec();
                        cycle_chain.push(dep.clone());
                        anyhow::bail!("Module import cycle detected: {}", cycle_chain.join(" -> "));
                    }
                    VisitState::Unvisited => {
                        dfs_cycle(dep, nodes, state, stack)?;
                    }
                    VisitState::Visited => {}
                }
            }
        }
        stack.pop();
        state.insert(u.to_string(), VisitState::Visited);
        Ok(())
    }
    let all_mod_names: Vec<String> = nodes.keys().cloned().collect();
    for m in &all_mod_names {
        if state.get(m) == Some(&VisitState::Unvisited) {
            dfs_cycle(m, &nodes, &mut state, &mut stack)?;
        }
    }
    // Propagate `needs_c` upstream if a downstream module requires `needs_c` and `precompile_modules`
    // and build reverse adjacency + in-degrees for Kahn's algorithm
    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut completed_deps: BTreeMap<String, usize> = BTreeMap::new();
    let mut total_deps: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (m, node) in &nodes {
        let deg = node
            .direct_dag_deps
            .iter()
            .filter(|d| nodes.contains_key(*d))
            .count();
        in_degree.insert(m.clone(), deg);
        completed_deps.insert(m.clone(), 0);
        total_deps.insert(m.clone(), deg);
        for d in &node.direct_dag_deps {
            if nodes.contains_key(d) {
                dependents.entry(d.clone()).or_default().push(m.clone());
            }
        }
    }
    for list in dependents.values_mut() {
        list.sort();
        list.dedup();
    }
    for m in nodes.keys().cloned().collect::<Vec<_>>() {
        let Some(node) = nodes.get(&m).cloned() else {
            continue;
        };
        let node_in_shared = shared_libs
            .iter()
            .any(|s| s.local_modules.iter().any(|lm| lm == &m));
        let mut visited_t: HashSet<String> = HashSet::new();
        let mut stack_t: Vec<String> = node.direct_dag_deps.clone();
        while let Some(dep_mod) = stack_t.pop() {
            if !visited_t.insert(dep_mod.clone()) {
                continue;
            }
            let Some(dn) = nodes.get(&dep_mod) else {
                continue;
            };
            stack_t.extend(dn.direct_dag_deps.iter().cloned());
            if !node.is_exe_target && !dn.is_exe_target && dn.target_name == node.target_name {
                continue;
            }
            let is_direct_dep = node.direct_dag_deps.iter().any(|d| d == &dep_mod);
            if !(node.precompile_modules
                || dn.precompile_modules
                || node_in_shared
                || (node.needs_dynlib && is_direct_dep))
                || dn.is_exe_target
            {
                continue;
            }
            let Some(locals) = shared_local_map.get(&(dn.pkg_root.clone(), dn.target_name.clone()))
            else {
                continue;
            };
            for local in locals {
                if local == &m || !nodes.contains_key(local) {
                    continue;
                }
                let already = dependents
                    .get(local)
                    .is_some_and(|list| list.iter().any(|c| c == &m));
                if !already {
                    *in_degree.entry(m.clone()).or_insert(0) += 1;
                    *total_deps.entry(m.clone()).or_insert(0) += 1;
                    dependents.entry(local.clone()).or_default().push(m.clone());
                }
            }
        }
    }
    for list in dependents.values_mut() {
        list.sort();
        list.dedup();
    }
    let total_nodes = nodes.len();
    let mut visited_nodes = 0usize;
    let mut topological_order = Vec::with_capacity(total_nodes);
    let mut waves: Vec<Vec<String>> = Vec::new();
    let mut current_ready: Vec<String> = in_degree
        .iter()
        .filter(|(_, &deg)| deg == 0)
        .map(|(m, _)| m.clone())
        .collect();
    current_ready.sort();
    while !current_ready.is_empty() {
        let wave_in_deg_sum: u64 = current_ready
            .iter()
            .map(|m| *in_degree.get(m).unwrap_or(&0) as u64)
            .sum();
        let wave_len = current_ready.len() as u64;
        if !c_abi::verify_dag_wave_step(
            wave_in_deg_sum,
            wave_len,
            visited_nodes as u64,
            total_nodes as u64,
            1,
            wave_len.max(1),
        ) {
            anyhow::bail!(
                "C-ABI gate `leansys_verify_dag_wave_step` rejected DAG wave (in_degree_sum={}, wave_len={}, visited={}/{})",
                wave_in_deg_sum,
                wave_len,
                visited_nodes,
                total_nodes
            );
        }
        let mut next_ready = BTreeSet::new();
        for m in &current_ready {
            let deg = *in_degree.get(m).unwrap_or(&0);
            let comp = *completed_deps.get(m).unwrap_or(&0);
            let tot = *total_deps.get(m).unwrap_or(&0);
            let step_ok = c_abi::verify_dag_schedule_step(
                deg as u64,
                comp as u64,
                tot as u64,
                visited_nodes as u64,
                total_nodes as u64,
            );
            if !step_ok {
                anyhow::bail!(
                    "C-ABI gate `turbo_spec_verify_dag_schedule_step` rejected node `{}` (in_degree={}, completed={}/{}, visited={}/{})",
                    m,
                    deg,
                    comp,
                    tot,
                    visited_nodes,
                    total_nodes
                );
            }
            visited_nodes += 1;
            topological_order.push(m.clone());
            if let Some(children) = dependents.get(m) {
                for child in children {
                    if let Some(c_comp) = completed_deps.get_mut(child) {
                        *c_comp += 1;
                    }
                    if let Some(c_deg) = in_degree.get_mut(child) {
                        *c_deg = c_deg.saturating_sub(1);
                        if *c_deg == 0 {
                            next_ready.insert(child.clone());
                        }
                    }
                }
            }
        }
        waves.push(current_ready);
        current_ready = next_ready.into_iter().collect();
    }
    if visited_nodes != total_nodes {
        anyhow::bail!(
            "DAG topological scheduling incomplete ({}/{} nodes visited): cycle detected",
            visited_nodes,
            total_nodes
        );
    }
    {
        let non_pinned_dag_files: Vec<PathBuf> = topological_order
            .iter()
            .filter_map(|m| nodes.get(m))
            .filter(|n| !(!n.is_root_pkg && super::node_is_git_pinned_manifest_package(cfg, n)))
            .map(|n| n.src_path.clone())
            .collect();
        super::reject_imported_macro_trigger_invocations_with_cfg_opts(
            Some(cfg),
            Some(&cfg.root_pkg.pkg_root),
            &non_pinned_dag_files,
            None,
            None,
            true,
        )?;
    }
    let mut propagated = HashSet::new();
    for m in topological_order.iter().rev() {
        let propagate = nodes.get(m).is_some_and(|n| {
            n.needs_c && (n.precompile_modules || (!is_untrusted && exe_cone_roots.contains(m)))
        });
        if propagate {
            let mut stack: Vec<String> = nodes
                .get(m)
                .map(|n| n.direct_dag_deps.clone())
                .unwrap_or_default();
            while let Some(d) = stack.pop() {
                if !propagated.insert(d.clone()) {
                    continue;
                }
                if let Some(dn) = nodes.get_mut(&d) {
                    dn.needs_c = true;
                    stack.extend(dn.direct_dag_deps.iter().cloned());
                }
            }
        }
    }
    if is_untrusted {
        if let Some(sl) = shared_libs.first() {
            let _ = c_abi::verify_static_lake_config(true, true, false, false);
            anyhow::bail!(
                "Refusing to precompile/load native shared library `{}` (`{}:{}`) in untrusted mode: fail-closed untrusted native code gate",
                sl.path.display(),
                sl.pkg_name,
                sl.lib_name
            );
        }
        for m in &topological_order {
            if let Some(node) = nodes.get(m) {
                if node.precompile_modules || node.needs_co_export || node.needs_dynlib {
                    let _ = c_abi::verify_static_lake_config(true, true, false, false);
                    anyhow::bail!(
                        "Refusing `precompileModules` / native dynlib build for module `{}` (`{}`) in untrusted mode: fail-closed untrusted native code gate",
                        node.module_name,
                        node.pkg_name
                    );
                }
            }
        }
    } else {
        for (pkg_root, lib_name) in &requested_shared_libs {
            if let Some(pkg) = std::iter::once(&cfg.root_pkg)
                .chain(&cfg.dep_pkgs)
                .find(|p| &p.pkg_root == pkg_root)
            {
                let lib_cfg = pkg.libs.iter().find(|l| &l.name == lib_name);
                let lib_c_why = lib_cfg.and_then(|l| l.native_unsupported.as_deref());
                let lib_link_why = lib_cfg.and_then(|l| l.link_unsupported.as_deref());
                if let Some(why) = pkg
                    .native_unsupported
                    .as_deref()
                    .or(lib_c_why)
                    .or(pkg.link_unsupported.as_deref())
                    .or(lib_link_why)
                {
                    let _ = c_abi::verify_static_lake_config(true, true, false, false);
                    anyhow::bail!(
                        "Cannot build shared library `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate",
                        lib_name,
                        pkg.name,
                        why
                    );
                }
            }
        }
        for m in &topological_order {
            if let Some(node) = nodes.get(m) {
                if node.precompile_modules || node.needs_co_export || node.needs_dynlib {
                    if let Some(ref why) = node.native_unsupported {
                        let _ = c_abi::verify_static_lake_config(true, true, false, false);
                        anyhow::bail!(
                            "Cannot build module `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate",
                            node.module_name,
                            node.pkg_name,
                            why
                        );
                    }
                }
                if node.precompile_modules || node.needs_dynlib {
                    if let Some(ref why) = node.link_unsupported {
                        let _ = c_abi::verify_static_lake_config(true, true, false, false);
                        anyhow::bail!(
                            "Cannot build module `{}` of package `{}` like Lake ({}): fail-closed static Lake config gate",
                            node.module_name,
                            node.pkg_name,
                            why
                        );
                    }
                }
            }
        }
    }
    let mut all_deps_by_mod: HashMap<String, BTreeSet<String>> =
        HashMap::with_capacity(topological_order.len());
    for m in &topological_order {
        let mut set = BTreeSet::new();
        if let Some(n) = nodes.get(m) {
            for (ext_m, _) in &n.external_olean_deps {
                set.insert(ext_m.clone());
            }
            for d in &n.direct_dag_deps {
                set.insert(d.clone());
                if let Some(sub_set) = all_deps_by_mod.get(d) {
                    for sub_d in sub_set {
                        set.insert(sub_d.clone());
                    }
                }
            }
        }
        if let Some(n_mut) = nodes.get_mut(m) {
            n_mut.expected_all_deps = set.iter().cloned().collect();
        }
        all_deps_by_mod.insert(m.clone(), set);
    }
    Ok(ModuleDag {
        nodes,
        topological_order,
        waves,
        root_modules,
        shared_libs,
    })
}
/// The workspace package a module belongs to (root package or a resolved dependency), matched by `pkg_root`.
pub(super) fn package_by_root<'a>(cfg: &'a ProjectConfig, pkg_root: &Path) -> Option<&'a PackageConfig> {
    let packages = || std::iter::once(&cfg.root_pkg).chain(cfg.dep_pkgs.iter());
    packages().find(|p| p.pkg_root == pkg_root).or_else(|| {
        let canonical_root = pkg_root.canonicalize().ok()?;
        packages().find(|p| p.pkg_root.canonicalize().ok().as_ref() == Some(&canonical_root))
    })
}

/// The content digest of the declarative Lake file inputs (`input_file` / `input_dir`) a module's
/// elaboration may read, i.e. those `needs`-ed by a library that can build it. Empty for every
/// module of a package without inputs, so cache keys there are byte-identical to before.
///
/// Lake v4.31 attributes a module to the **last** declared library that can build it
/// (`Package.findModule?` = `leanLibs.findSomeRev?`), which is what `resolve_module_in_package`
/// reproduces for `node.target_name`. But `lake build <lib>` builds the module list of *that*
/// library, so a module selected by two libraries is built under either attribution depending on
/// the target asked for. The digest therefore folds the union over **every** library that can
/// build the module: the conservative choice, which can only over-invalidate, never miss a change.
///
/// Note the converse, which mirrors Lake rather than guarding against it: a module that no library
/// with a `needs` can build gets the empty digest, so an input edit does not invalidate it. That is
/// correct for Lake, where `needs` feeds the `extraDep` job of the declaring library only and a
/// module outside every such library never has the input on its build path. It does mean a file
/// that reads an input at elaboration time while sitting outside the `needs`-ing library's globs is
/// not tracked -- the same blind spot a plain `lake build` has, not one introduced here.
pub(crate) fn module_lake_input_digest(cfg: &ProjectConfig, node: &ModuleNode) -> Result<String> {
    let Some(pkg) = package_by_root(cfg, &node.pkg_root).filter(|p| !p.inputs.is_empty()) else {
        return Ok(String::new());
    };
    for i in &pkg.inputs {
        if let Some(ref why) = i.unsupported {
            anyhow::bail!(
                "Unsupported Lake input `{}` in package `{}`: {}: fail-closed static Lake config gate",
                i.name,
                pkg.name,
                why
            );
        }
    }
    let needed: BTreeSet<&str> = pkg
        .libs
        .iter()
        .filter(|lib| lib_can_build_module(lib, &node.module_name))
        .flat_map(|lib| lib.needs.iter().map(String::as_str))
        .chain(
            pkg.exes
                .iter()
                .filter(|exe| exe.root == node.module_name)
                .flat_map(|exe| exe.needs.iter().map(String::as_str)),
        )
        .collect();
    Ok(pkg
        .inputs
        .iter()
        .filter(|i| needed.contains(i.name.as_str()))
        .map(|i| format!("{}:{}\n", i.name, i.blake3))
        .collect())
}

/// Content digest of every declarative Lake file input in the **workspace**: the root package and
/// every resolved dependency, each entry qualified by its package name.
///
/// [`module_lake_input_digest`] is the precise, per-module answer, but it can only be computed from
/// a resolved [`ModuleNode`]. The warm-build-directory fast paths accept an existing `.olean` out of
/// `.lake/build/.turbo_verified_sources.json` *without* ever computing a module key -- they only
/// have a source path -- so they guard the whole manifest with this workspace-wide digest and fail
/// closed on any difference. Over-invalidating there is cheap: discarding the manifest only gives
/// up the "the whole project is already up to date, skip the DAG" shortcut, after which
/// `build_project_modules_native` re-elaborates exactly the modules whose
/// [`compute_module_cas_key`] moved. Under-invalidating is not: it serves `.olean` files elaborated
/// against input bytes that no longer exist, under a fresh action key.
///
/// Dependency packages are in scope because a dependency's `input_dir` is read while *its* modules
/// elaborate, and those modules are split, sharded and cached by the same machinery as the root's.
///
/// Empty when no package in the workspace declares inputs, so a manifest written before this field
/// existed stays valid for every input-free project (its recorded digest defaults to the empty
/// string) and every such project's keys stay byte-identical.
///
/// An input whose declaration this parser could not read like Lake
/// ([`InputTargetConfig::unsupported`]) fails closed (`Err`) rather than emitting a constant
/// placeholder string: any deterministic string would compare equal across two runs with different
/// underlying input bytes, turning cache consumers and manifest guards into false-green hits.
pub(crate) fn workspace_lake_inputs_digest(cfg: &ProjectConfig) -> Result<String> {
    validate_materialized_artifacts(cfg)?;
    let mut out = String::new();
    if std::iter::once(&cfg.root_pkg)
        .chain(&cfg.dep_pkgs)
        .any(|p| !p.custom_targets.is_empty() || !p.extern_libs.is_empty())
    {
        out.push_str(&format!("native:{}\n", cfg.canonical_config_digest));
    }
    for p in cfg.dep_pkgs.iter().filter(|p| p.recipes_deferred.is_some()) {
        out.push_str(&format!("deferred:{}\n", p.name));
    }
    for p in std::iter::once(&cfg.root_pkg)
        .chain(cfg.dep_pkgs.iter())
        .filter(|p| !p.inputs.is_empty())
    {
        for i in &p.inputs {
            if let Some(ref why) = i.unsupported {
                anyhow::bail!(
                    "Unsupported Lake input `{}/{}`: {}: fail-closed static Lake config gate",
                    p.name,
                    i.name,
                    why
                );
            }
            out.push_str(&format!("{}/{}:{}\n", p.name, i.name, i.blake3));
        }
    }
    Ok(out)
}

pub(super) fn validate_materialized_artifacts(cfg: &ProjectConfig) -> Result<()> {
    for pkg in std::iter::once(&cfg.root_pkg).chain(&cfg.dep_pkgs) {
        // H-B10: a deferred package contributes nothing to a build; `ensure_no_deferred_recipe_nodes`
        // refuses any DAG that reaches it, so its recipes are never needed.
        if pkg.recipes_deferred.is_some() {
            anyhow::ensure!(pkg.pkg_root != cfg.root_pkg.pkg_root && !cfg.is_untrusted, "Lake recipes of `{}` cannot be deferred", pkg.name);
            continue;
        }
        for name in required_lake_recipe_names(&cfg.root_pkg.pkg_root, pkg, cfg.is_untrusted) {
            anyhow::ensure!(
                pkg.inputs.iter().any(|i| i.name == name),
                "Lake recipe `{}/{name}` has not been materialized",
                pkg.name
            );
        }
        let allow_file_hash_cache =
            !cfg.is_untrusted && !crate::shm_cache::is_untrusted_shm_bypass_active();
        for ext in &pkg.extern_libs {
            let path = ext
                .static_artifact_path
                .as_ref()
                .with_context(|| format!("Missing native archive `{}/{}`", pkg.name, ext.name))?;
            let digest = if allow_file_hash_cache {
                match hash_single_artifact_file_cached(path, false, true) {
                    Ok(h) => blake3::Hash::from(h.blake3).to_hex().to_string(),
                    Err(_) => blake3::hash(&fs::read(path)?).to_hex().to_string(),
                }
            } else {
                blake3::hash(&fs::read(path)?).to_hex().to_string()
            };
            anyhow::ensure!(
                ext.static_artifact_blake3.as_ref() == Some(&digest),
                "Materialized Lake artifact `{}/{}` changed during build",
                pkg.name,
                ext.name
            );
        }
        for input in &pkg.inputs {
            if pkg.custom_targets.contains(&input.name)
                || pkg.extern_libs.iter().any(|e| e.name == input.name)
            {
                let digest = if allow_file_hash_cache && !input.is_dir {
                    let full = pkg.pkg_root.join(&input.path);
                    let canon_pkg_root = canonicalize_dir_cached(&pkg.pkg_root)
                        .unwrap_or_else(|| pkg.pkg_root.clone());
                    let rel = full
                        .strip_prefix(&pkg.pkg_root)
                        .unwrap_or(&full)
                        .as_os_str()
                        .as_encoded_bytes()
                        .to_vec();
                    let window = current_memo_window();
                    let now_ns = crate::zygote::wall_clock_ns();
                    let confined_and_key = full
                        .parent()
                        .and_then(canonicalize_dir_cached)
                        .filter(|cp| cp.starts_with(&canon_pkg_root))
                        .and_then(|_| canon_artifact_path_bytes(&full))
                        .zip(path_regular_stat_sig_nofollow(&full));
                    let cached_hit = confined_and_key.as_ref().and_then(|(k, sig)| {
                        if !olean_stat_sig_trusted_at(sig, now_ns) {
                            return None;
                        }
                        let m = VALIDATED_INPUT_FILE_MEMO.get_or_init(|| Mutex::new(HashMap::new()));
                        m.lock().ok().and_then(|g| {
                            g.get(k).and_then(|(w, cs, ct, cr, d)| {
                                (*w == window && cs == sig && *ct == input.text && *cr == rel)
                                    .then(|| d.clone())
                            })
                        })
                    });
                    if let Some(hit) = cached_hit {
                        hit
                    } else {
                        let (d, _) = hash_input_target(&pkg.pkg_root, input)?;
                        if let Some((k, sig)) = confined_and_key {
                            if path_regular_stat_sig_nofollow(&full) == Some(sig)
                                && olean_stat_sig_trusted_at(&sig, now_ns)
                                && current_memo_window() == window
                            {
                                let m = VALIDATED_INPUT_FILE_MEMO
                                    .get_or_init(|| Mutex::new(HashMap::new()));
                                if let Ok(mut g) = m.lock() {
                                    if g.len() >= 1024 {
                                        g.clear();
                                    }
                                    g.insert(k, (window, sig, input.text, rel, d.clone()));
                                }
                            }
                        }
                        d
                    }
                } else {
                    hash_input_target(&pkg.pkg_root, input)?.0
                };
                anyhow::ensure!(
                    digest == input.blake3,
                    "Materialized Lake artifact `{}/{}` changed during build",
                    pkg.name,
                    input.name
                );
            }
        }
    }
    Ok(())
}

/// Every Lake config file a workspace resolve would read: the root package's, plus one per
/// dependency package [`resolve_project_config_with_trust`] would adopt.
///
/// Derived from the same manifest and resolver logic rather than from `.lake/packages/*`, because
/// four manifest fields move a package's config somewhere else entirely -- `packagesDir`, a
/// package's `subDir`, a `type: path` dependency's `dir`, and a `configFile` that is not
/// `lakefile` -- and a dependency config this list misses is a dependency whose `input_dir`
/// reaches no cache key at all: invisible to [`project_lake_inputs_tag`] and to
/// `lake_build::update_with_lake_input_digests`, so an edit under it is served the old bytes.
///
/// Over-approximates where that is the cheaper side: it enumerates the `packagesDir` directories
/// even when a manifest pins the package list, and lists candidates the resolve may discard. A
/// candidate that declares no input costs one `read_to_string`; a candidate that declares one but
/// is not adopted costs a resolve whose digest simply will not mention it.
///
/// `Err` is the fail-closed answer, and every caller reads it as "may declare inputs": a manifest
/// or a `configFile` that will not parse leaves the dependency set unknown, and the alternative --
/// reporting the default `.lake/packages` layout for a workspace whose real layout nobody could
/// read -- is exactly the silent stale hit this guards. Every `Err` here is one
/// `resolve_project_config` raises too, so no workspace that resolves today starts failing.
pub(crate) fn workspace_lake_config_candidates(project_dir: &Path) -> Result<Vec<PathBuf>> {
    let mut out: Vec<PathBuf> = Vec::new();
    let root_config = package_config_path(project_dir, None)?;
    out.extend(root_config.clone());
    // `is_untrusted = false`: this enumerates candidates to byte-scan, it does not adopt a
    // package. The trust gate stays in `resolve_project_config_with_trust`, which rejects an
    // out-of-workspace dependency before reading anything out of it.
    let (manifest_pkgs_dir, manifest_packages, manifest_hash) =
        parse_lake_manifest(project_dir, false)?;
    for mp in &manifest_packages {
        out.extend(package_config_path(&mp.dir, mp.config_file.as_deref())?);
    }
    let mut pkgs_dirs: Vec<PathBuf> = vec![manifest_pkgs_dir];
    if manifest_hash.is_none() {
        // The resolver's no-manifest path enumerates the root package's `packagesDir` as well.
        // That field only exists inside the root config, so learning a custom value needs the
        // root parse -- paid for only when the config names the field at all, and `is_root_pkg
        // = false` so an unsupported field elsewhere in the config is recorded rather than
        // turning every such project into one that "may declare inputs".
        if root_config
            .as_ref()
            .is_some_and(|p| fs::read_to_string(p).is_ok_and(|s| s.contains("packagesDir")))
        {
            pkgs_dirs.push(resolve_package_config(project_dir, false)?.packages_dir);
        }
    }
    for pkgs_rel in pkgs_dirs {
        let Ok(entries) = fs::read_dir(project_dir.join(pkgs_rel)) else {
            continue;
        };
        let mut dirs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();
        for d in dirs {
            out.extend(package_config_path(&d, None)?);
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Cheap "could this workspace declare Lake file inputs at all?" test: a byte scan of every Lake
/// config [`workspace_lake_config_candidates`] names for `input_file` / `input_dir`.
///
/// Every project that declares none -- which is every project but the one this feature exists for
/// -- answers `false` here and never pays for a config resolve, so the hot per-file key paths that
/// consult [`project_lake_inputs_tag`] stay cheap. It can only over-approximate (the words also
/// appear in comments and strings), never under-approximate: a package that really declares an
/// input necessarily contains the word that declares it, in a file this candidate list names.
pub(crate) fn workspace_may_declare_lake_inputs(project_dir: &Path) -> bool {
    match workspace_lake_config_candidates(project_dir) {
        Ok(candidates) => candidates.iter().any(|p| {
            fs::read_to_string(p).is_ok_and(|s| {
                ["input_file", "input_dir", "extern_lib", "target "]
                    .iter()
                    .any(|needle| s.contains(needle))
            })
        }),
        Err(_) => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_test_pkg(pkg_root: PathBuf) -> PackageConfig {
        PackageConfig { recipes_deferred: None,
            name: "demo".to_string(),
            base_name: "demo".to_string(),
            pkg_root,
            config_file_kind: "lean".to_string(),
            src_dir: PathBuf::from("."),
            build_dir: PathBuf::from(".lake/build"),
            bin_dir: PathBuf::from("bin"),
            lean_lib_dir: PathBuf::from("lib/lean"),
            native_lib_dir: PathBuf::from("lib"),
            ir_dir: PathBuf::from("ir"),
            packages_dir: PathBuf::from(".lake/packages"),
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: BTreeMap::new(),
            precompile_modules: false,
            platform_independent: None,
            default_targets: Vec::new(),
            libs: Vec::new(),
            exes: Vec::new(),
            extern_libs: Vec::new(),
            custom_targets: Vec::new(),
            inputs: Vec::new(),
            config_digest: String::new(),
            pre_recipe_config_digest: String::new(),
            output_ownership_known: false,
            output_dirs_known: false,
            unsupported: None,
            native_unsupported: None,
            link_unsupported: None,
        }
    }

    fn mk_test_lib(
        name: &str,
        src_dir: Option<&str>,
        roots: &[&str],
        globs: Vec<GlobSpec>,
    ) -> LeanLibConfig {
        LeanLibConfig { src_dir_refused: false,
            name: name.to_string(),
            src_dir: src_dir.map(PathBuf::from),
            roots: roots.iter().map(|s| (*s).to_string()).collect(),
            globs,
            more_lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            lean_options: BTreeMap::new(),
            precompile_modules: None,
            platform_independent: None,
            default_facets: Vec::new(),
            is_default_target: false,
            needs: Vec::new(),
            target_needs: Vec::new(),
            unsupported: None,
            native_unsupported: None,
            lib_name: None,
            link_unsupported: None,
            unread_field: None,
            refused_src_dir: None,
        }
    }

    fn prescan_fixture() -> Result<TempDirGuard> {
        let dir = std::env::temp_dir().join(format!("tl-prescan-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir(&dir)?;
        Ok(TempDirGuard(dir))
    }

    /// `needs := #[...]` on the `lakefile.lean` path: a package-qualified key parses into the
    /// qualified arm (before the bare-name split, which cannot read a `@`), a workspace
    /// dependency records it on the needing target, and a root or standalone read refuses it
    /// with the package-qualified reason.
    #[test]
    fn needs_reads_package_qualified_keys_before_the_bare_name_split() -> Result<()> {
        assert_eq!(
            parse_lean_needs_array_expr(
                "#[webAssets, `@helper/«helper-tool», `@helper/+Helper.Code:highlighted]",
                "needs"
            )?,
            vec!["webAssets", "@helper/helper-tool", "@helper/+Helper.Code:highlighted"]
        );
        // The bare-name reader (`defaultFacets`, ...) still refuses the same key.
        assert!(parse_lean_bare_name_array_expr("#[`@helper/«helper-tool»]", "defaultFacets").is_err());
        let loc = || "lakefile.lean at line 1".to_string();
        let mut unsupported = None;
        let (needs, target_needs) = split_target_needs(
            vec!["@helper/helper-tool".to_string()],
            &[],
            &[],
            &[],
            &[],
            LakefileRole::WorkspaceDependency,
            &mut unsupported,
            ("library", "Slides"),
            &loc,
        )?;
        assert_eq!((needs, target_needs), (Vec::new(), vec!["@helper/helper-tool".to_string()]));
        let why = unsupported.as_deref().unwrap_or_default();
        assert!(why.contains("package-qualified target `@helper/helper-tool`"), "{why}");
        // The reason `needs_refusal_reason` feeds for every non-dependency role.
        for role in [LakefileRole::Root, LakefileRole::Standalone] {
            let err = split_target_needs(
                vec!["@helper/helper-tool".to_string()],
                &[],
                &[],
                &[],
                &[],
                role,
                &mut None,
                ("library", "Slides"),
                &loc,
            )
            .unwrap_err()
            .to_string();
            assert!(
                err.contains("a package-qualified target is read only in a dependency package"),
                "{role:?}: {err}"
            );
        }
        // The same refusal through a parsed lakefile: a standalone read of a real file.
        let dir = prescan_fixture()?;
        let lf = dir.0.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Slides where\n  needs := #[`@helper/«helper-tool»]\n",
        )?;
        let err = parse_lakefile_lean(&dir.0, &lf, false).unwrap_err().to_string();
        assert!(
            err.contains("a package-qualified target is read only in a dependency package"),
            "{err}"
        );
        Ok(())
    }

    /// A root target whose `srcDir` was refused fails closed only once it is a default target.
    /// The executable default-target loop must run before that check: with only a
    /// `@[default_target] lean_exe`, `default_targets` would otherwise still be empty when the
    /// check runs and a non-default refused library would read as selected.
    #[test]
    fn src_dir_refusal_fails_closed_only_for_selected_root_targets() -> Result<()> {
        let dir = prescan_fixture()?;
        let lf = dir.0.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target] lean_exe main\nlean_lib Challenge where\n  srcDir := \"..\"\n",
        )?;
        let pkg = parse_lakefile_lean(&dir.0, &lf, true)?;
        let lib = pkg.libs.iter().find(|l| l.name == "Challenge").unwrap();
        assert!(lib.src_dir_refused && lib.unsupported.is_some());
        assert_eq!(pkg.default_targets, vec!["main"]);
        // The same refused library as a default target still fails closed.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target] lean_lib Challenge where\n  srcDir := \"..\"\n",
        )?;
        let err = parse_lakefile_lean(&dir.0, &lf, true).unwrap_err().to_string();
        assert!(err.contains("(a default target)"), "{err}");
        Ok(())
    }

    /// The refused-`srcDir` consumers key on `src_dir_refused`, not on the broader
    /// `unsupported` record: a target carrying some other tolerated-field record neither keeps
    /// a missing module resolvable (`resolve_module_in_package`) nor fails
    /// `finalize_package_config` closed as "a default target", while a genuine `target_src_dir`
    /// refusal still does both.
    #[test]
    fn src_dir_refused_flag_not_bare_unsupported_keys_the_consumers() -> Result<()> {
        let dir = prescan_fixture()?;
        let mk = || {
            let mut pkg = mk_test_pkg(dir.0.clone());
            let mut lib = mk_test_lib(
                "Challenge",
                None,
                &["Challenge"],
                vec![GlobSpec::One("Challenge".to_string())],
            );
            lib.unsupported = Some("synthetic non-srcDir record".to_string());
            pkg.libs.push(lib);
            pkg
        };
        // No `Challenge.lean` exists in the fixture: a bare `unsupported` record must not keep
        // the module resolvable.
        let mut pkg = mk();
        assert!(resolve_module_in_package(&pkg, true, "Challenge").is_none());
        // A refused `srcDir` keeps it, on the root package only.
        pkg.libs[0].src_dir_refused = true;
        let spec = resolve_module_in_package(&pkg, true, "Challenge")
            .expect("refused srcDir keeps the module");
        assert!(!spec.src_path.is_file());
        assert!(resolve_module_in_package(&pkg, false, "Challenge").is_none());
        // finalize: with `default_targets` empty every target reads as selected; a bare
        // `unsupported` record no longer fails closed there...
        let mut p2 = mk();
        finalize_package_config(
            &mut p2,
            true,
            &dir.0.join("lakefile.lean"),
            "00",
            &BTreeSet::new(),
            false,
        )?;
        // ...while the refusal flag still does, with the recorded reason.
        let mut p3 = mk();
        p3.libs[0].src_dir_refused = true;
        let err = finalize_package_config(
            &mut p3,
            true,
            &dir.0.join("lakefile.lean"),
            "00",
            &BTreeSet::new(),
            false,
        )
        .unwrap_err()
        .to_string();
        assert!(
            err.contains("synthetic non-srcDir record") && err.contains("(a default target)"),
            "{err}"
        );
        Ok(())
    }

    /// Lake accepts two `lean_exe`s sharing a root module; turbo-lean resolves an executable by
    /// its root module and cannot tell the pair apart, so the root package fails closed while a
    /// dependency records the ambiguity on both executables and still resolves, with neither
    /// executable ever handed to Lake as a build or link target (a `@pkg/exe:exe` key would have
    /// Lake evaluate the configuration this reader refused). A sibling library is untouched.
    #[test]
    fn duplicate_exe_roots_fail_only_the_executables_in_a_dependency() -> Result<()> {
        let dir = prescan_fixture()?;
        let lf = dir.0.join("lakefile.lean");
        let dup = "import Lake\nopen Lake DSL\npackage demo\nlean_lib Lib\ninput_file data where\n  path := \"d.txt\"\n@[default_target] lean_exe first where\n  root := `Main\n  needs := #[data]\nlean_exe second where\n  root := `Main\n  needs := #[data]\nlean_exe tool where\n  root := `Tool\n  needs := #[data]\n";
        fs::write(dir.0.join("d.txt"), "x\n")?;
        fs::write(&lf, dup)?;
        let err = parse_lakefile_lean(&dir.0, &lf, true).unwrap_err().to_string();
        assert!(err.contains("Duplicate Lake executable root"), "{err}");
        let dep = parse_lakefile_lean(&dir.0, &lf, false)?;
        assert_eq!(dep.exes.len(), 3);
        assert_eq!(dep.exes.iter().filter(|e| e.root == "Main").count(), 2);
        for exe in dep.exes.iter().filter(|e| e.root == "Main") {
            let why = exe.unsupported.as_deref().unwrap_or_default();
            assert!(why.contains("Duplicate Lake executable root `Main`"), "{}: {why}", exe.name);
        }
        let tool = dep.exes.iter().find(|e| e.name == "tool").unwrap();
        assert!(tool.unsupported.is_none(), "the clean sibling executable stays supported: {:?}", tool.unsupported);
        // Resolve a workspace that requires (and imports) the ambiguous package: the spec
        // builders and the link-target resolver exclude both ambiguous executables, the sibling
        // library still resolves, and an explicit request for an ambiguous executable errors
        // with the reader's recorded reason.
        let root = dir.0.join("proj");
        let dep_dir = root.join(".lake/packages/dup");
        fs::create_dir_all(&root)?;
        fs::create_dir_all(&dep_dir)?;
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
        fs::write(root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dup\"\npath = \".lake/packages/dup\"\n[[lean_lib]]\nname = \"App\"\n")?;
        fs::write(root.join("lake-manifest.json"), r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "scope": "", "name": "dup", "manifestFile": "lake-manifest.json", "inherited": false, "dir": ".lake/packages/dup", "configFile": "lakefile.lean"}]}"#)?;
        fs::write(dep_dir.join("lakefile.lean"), dup)?;
        fs::write(dep_dir.join("d.txt"), "x\n")?;
        fs::write(dep_dir.join("Lib.lean"), "def l := 1\n")?;
        fs::write(dep_dir.join("Main.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(dep_dir.join("Tool.lean"), "def main : IO Unit := pure ()\n")?;
        fs::write(root.join("App.lean"), "import Lib\n")?;
        let cfg = crate::module_builder::resolve_project_config(&root)?;
        assert_eq!(cfg.dep_pkgs.len(), 1, "the ambiguous dependency still resolves");
        let dep_pkg = &cfg.dep_pkgs[0];
        assert!(dep_pkg.libs.iter().any(|l| l.name == "Lib" && l.unsupported.is_none()), "the sibling library is untouched");
        assert!(!dep_pkg.inputs.is_empty(), "the input target resolves, so the refresh paths are live");
        assert!(crate::module_builder::exe_targets_for_module(&cfg, "Main").is_empty(), "no build key for an ambiguous executable");
        assert_eq!(crate::module_builder::exe_targets_for_module(&cfg, "Tool"), vec!["@dup/tool:exe".to_string()], "a clean sibling executable keeps its key");
        assert!(crate::module_builder::input_bearing_exes_for_module(&cfg, "Main").is_empty(), "needs-bearing ambiguous executables stay out of the input set");
        assert_eq!(crate::module_builder::input_bearing_exes_for_module(&cfg, "Tool"), vec!["@dup/tool:exe".to_string()]);
        // The one spec source every seed and refresh list reads filters the ambiguous pair.
        let specs: Vec<_> = crate::module_builder::pkg_exe_lake_build_specs(dep_pkg, |e| !e.needs.is_empty()).collect();
        assert_eq!(specs, vec![("@dup/tool:exe".to_string(), "@dup/tool:default".to_string())]);
        let err = resolve_requested_exe_link_targets(&cfg, &["@dup/first:exe".to_string()]).unwrap_err().to_string();
        assert!(err.contains("Duplicate Lake executable root"), "an explicit request carries the reader's reason: {err}");
        // A request selecting the dependency through its default targets gets the same error
        // (`first` is `@[default_target]`): Lake would build and link it, so a silent drop
        // would report success without the binary.
        let err = resolve_requested_exe_link_targets(&cfg, &["@dup".to_string()]).unwrap_err().to_string();
        assert!(
            err.contains("Duplicate Lake executable root") && err.contains("default target"),
            "a default-target entry naming a refused executable errors like an explicit request: {err}"
        );
        let (exes, _) = resolve_requested_exe_link_targets(&cfg, &["@dup/tool:exe".to_string()])?;
        assert_eq!(exes.len(), 1, "a clean explicit request still links");
        Ok(())
    }

    /// A package with no `defaultTargets` selects every target (`finalize_package_config`
    /// reads an empty list the same way), so `@dup` written WITHOUT `@[default_target]` errors
    /// on a refused executable like the attributed form, instead of reporting success without
    /// the ambiguous binary. The complements stay pinned: a refused executable that a
    /// non-empty `defaultTargets` leaves unselected is no part of the request, and a bare
    /// no-target build seeds the root package only, so neither starts erroring.
    #[test]
    fn packages_without_default_targets_error_on_refused_exes() -> Result<()> {
        let dir = prescan_fixture()?;
        let write_proj = |root: &Path, dep_lakefile: &str| -> Result<()> {
            let dep_dir = root.join(".lake/packages/dup");
            fs::create_dir_all(&dep_dir)?;
            fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
            fs::write(root.join("lakefile.toml"), "name = \"app\"\ndefaultTargets = [\"App\"]\n[[require]]\nname = \"dup\"\npath = \".lake/packages/dup\"\n[[lean_lib]]\nname = \"App\"\n")?;
            fs::write(root.join("lake-manifest.json"), r#"{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [{"type": "path", "scope": "", "name": "dup", "manifestFile": "lake-manifest.json", "inherited": false, "dir": ".lake/packages/dup", "configFile": "lakefile.lean"}]}"#)?;
            fs::write(dep_dir.join("lakefile.lean"), dep_lakefile)?;
            fs::write(dep_dir.join("Lib.lean"), "def l := 1\n")?;
            fs::write(dep_dir.join("Main.lean"), "def main : IO Unit := pure ()\n")?;
            fs::write(dep_dir.join("Tool.lean"), "def main : IO Unit := pure ()\n")?;
            fs::write(root.join("App.lean"), "import Lib\n")?;
            Ok(())
        };
        // No `defaultTargets` and an ambiguous pair: `@dup` covers every executable, so it
        // errors with the reader's reason instead of linking `tool` alone.
        let no_defaults = dir.0.join("proj_nd");
        write_proj(
            &no_defaults,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Lib\nlean_exe first where\n  root := `Main\nlean_exe second where\n  root := `Main\nlean_exe tool where\n  root := `Tool\n",
        )?;
        let cfg = crate::module_builder::resolve_project_config(&no_defaults)?;
        let err = resolve_requested_exe_link_targets(&cfg, &["@dup".to_string()]).unwrap_err().to_string();
        assert!(
            err.contains("declares no default targets") && err.contains("Duplicate Lake executable root"),
            "an all-targets selection must error on a refused executable: {err}"
        );
        // A bare no-target build seeds the root package only (the root's one default target is
        // the `App` library), so the dependency's refusal stays out of it.
        let (exes, _) = resolve_requested_exe_link_targets(&cfg, &[])?;
        assert!(exes.is_empty(), "{exes:?}");
        // With a clean executable as the one default target, the refused pair is unselected:
        // `@dup` still links `tool` alone.
        let clean_default = dir.0.join("proj_cd");
        write_proj(
            &clean_default,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Lib\nlean_exe first where\n  root := `Main\nlean_exe second where\n  root := `Main\n@[default_target] lean_exe tool where\n  root := `Tool\n",
        )?;
        let cfg = crate::module_builder::resolve_project_config(&clean_default)?;
        let (exes, _) = resolve_requested_exe_link_targets(&cfg, &["@dup".to_string()])?;
        assert_eq!(exes.len(), 1, "a refused executable outside the default targets is no part of the request: {exes:?}");
        assert!(exes[0].lake_spec.contains("tool"), "{:?}", exes[0].lake_spec);
        Ok(())
    }

    #[test]
    fn prescan_claims_match_expansion() -> Result<()> {
        let dir = prescan_fixture()?;
        let mut pkg = mk_test_pkg(dir.0.clone());
        let src = dir.0.join("src");
        fs::create_dir_all(src.join("A.B"))?;
        pkg.libs.push(mk_test_lib("demo", Some("src"), &[], vec![
            GlobSpec::Submodules("«A.B»".into()), GlobSpec::One("Other".into()),
        ]));
        let compare = |pkg: &PackageConfig| {
            for h in ["A", "A.B", "Other", "Init", ""] {
                let expected = pkg.libs.iter().any(|lib| expand_lib_configured_modules(pkg, lib)
                    .is_ok_and(|ms| ms.iter().any(|(m, _)| module_first_rel_segment(m) == h)));
                assert_eq!(pkg_libs_claim_module_prefix(pkg, h), expected, "{h}");
            }
        };
        compare(&pkg);
        fs::write(src.join("Other.lean"), "")?;
        compare(&pkg);
        fs::write(src.join("A.B/C.lean"), "")?;
        compare(&pkg);
        pkg.libs[0].globs = vec![GlobSpec::AndSubmodules("Other".into())];
        compare(&pkg);
        fs::remove_file(src.join("Other.lean"))?;
        reset_lake_inputs_tag_memo();
        compare(&pkg);
        pkg.libs[0] = mk_test_lib("demo", Some("src"), &["«A.B».C"], vec![]);
        compare(&pkg);
        let out = pkg_lean_lib_dir(&pkg);
        assert!(!pkg_claims_module_prefix(&pkg, &out, "Init"));
        fs::create_dir_all(out.join("Init"))?;
        assert!(pkg_claims_module_prefix(&pkg, &out, "Init"));
        Ok(())
    }

    #[test]
    #[ignore = "Stage 1: 15,020 files, no Lean compilation"]
    fn prescan_15020() -> Result<()> {
        let dir = prescan_fixture()?;
        let root = &dir.0;
        fs::create_dir(root.join("Bench"))?;
        fs::write(root.join("lean-toolchain"), include_str!("../../../../lean/lean-toolchain"))?;
        fs::write(root.join("lakefile.toml"), "name = \"demo\"\n[[lean_lib]]\nname = \"Bench\"\nglobs = [\"Bench.+\"]\n")?;
        for i in 0..15020 {
            fs::write(root.join(format!("Bench/M{i}.lean")), "import Init\n")?;
        }
        let start = std::time::Instant::now();
        let cfg = resolve_project_config(root)?;
        let config = start.elapsed();
        let dag = build_module_dag(&cfg, &["Bench".into()])?;
        let total = start.elapsed();
        assert_eq!(dag.nodes.len(), 15020);
        assert_eq!(dag.root_modules.len(), 15020);
        let preflight = std::time::Instant::now();
        crate::lake_build::validate_module_outputs(&cfg, &dag)?;
        let outputs = preflight.elapsed();
        let probe = std::time::Instant::now();
        for _ in 0..15020 {
            assert!(pkg_libs_claim_module_prefix(&cfg.root_pkg, "Bench"));
            assert!(!pkg_libs_claim_module_prefix(&cfg.root_pkg, "Init"));
        }
        eprintln!("config={config:?} config+dag={total:?} outputs={outputs:?} mixed_claims={:?}", probe.elapsed());
        Ok(())
    }

    #[test]
    fn test_lib_all_roots_missing_fails_closed_on_mixed_and_non_one_globs() -> Result<()> {
        let tmp_dir = std::env::temp_dir().join(format!(
            "turbo_lean_lib_all_roots_missing_{}_{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let res = (|| -> Result<()> {
            fs::create_dir_all(tmp_dir.join("Smoke"))?;
            fs::create_dir_all(tmp_dir.join("custom/Smoke"))?;
            fs::write(tmp_dir.join("Smoke/C.lean"), "def c : Nat := 1\n")?;
            fs::write(tmp_dir.join("custom/Smoke/C.lean"), "def c : Nat := 2\n")?;
            let pkg = mk_test_pkg(tmp_dir.clone());

            // Single missing root -> true (skipped).
            let single_missing =
                mk_test_lib("Gen", None, &["Gen"], vec![GlobSpec::One("Gen".into())]);
            assert!(lib_all_roots_missing(&pkg, &single_missing));

            // Multiple roots all missing -> true (skipped).
            let all_missing = mk_test_lib(
                "Gen",
                None,
                &["Gen", "Gen2"],
                vec![GlobSpec::One("Gen".into()), GlobSpec::One("Gen2".into())],
            );
            assert!(lib_all_roots_missing(&pkg, &all_missing));

            // Mixed-root library (`Gen` missing, `Smoke.C` exists) -> false (fail closed).
            let mixed = mk_test_lib(
                "Gen",
                None,
                &["Gen", "Smoke.C"],
                vec![GlobSpec::One("Gen".into()), GlobSpec::One("Smoke.C".into())],
            );
            assert!(!lib_all_roots_missing(&pkg, &mixed));

            // Missing `.one` glob paired with `.submodules` or `.andSubmodules` -> false.
            let with_submodules = mk_test_lib(
                "Gen",
                None,
                &["Gen"],
                vec![
                    GlobSpec::One("Gen".into()),
                    GlobSpec::Submodules("Smoke".into()),
                ],
            );
            assert!(!lib_all_roots_missing(&pkg, &with_submodules));

            let with_and_submodules = mk_test_lib(
                "Gen",
                None,
                &["Gen"],
                vec![
                    GlobSpec::One("Gen".into()),
                    GlobSpec::AndSubmodules("Smoke".into()),
                ],
            );
            assert!(!lib_all_roots_missing(&pkg, &with_and_submodules));

            // Missing `.one` glob while `roots` names an existing module -> false.
            let roots_has_existing = mk_test_lib(
                "Gen",
                None,
                &["Gen", "Smoke.C"],
                vec![GlobSpec::One("Gen".into())],
            );
            assert!(!lib_all_roots_missing(&pkg, &roots_has_existing));

            // Explicit empty roots / globs -> false (must not vacuously return true).
            let empty_lib = mk_test_lib("Empty", None, &[], vec![]);
            assert!(!lib_all_roots_missing(&pkg, &empty_lib));

            // Unfinalized empty `globs` falls back to `roots`.
            let unfinalized_all_missing = mk_test_lib("Gen", None, &["Gen"], vec![]);
            assert!(lib_all_roots_missing(&pkg, &unfinalized_all_missing));
            let unfinalized_mixed = mk_test_lib("Gen", None, &["Gen", "Smoke.C"], vec![]);
            assert!(!lib_all_roots_missing(&pkg, &unfinalized_mixed));

            // Custom `lib.src_dir` is respected.
            let custom_missing = mk_test_lib(
                "Gen",
                Some("custom"),
                &["Gen"],
                vec![GlobSpec::One("Gen".into())],
            );
            assert!(lib_all_roots_missing(&pkg, &custom_missing));
            let custom_mixed = mk_test_lib(
                "Gen",
                Some("custom"),
                &["Gen", "Smoke.C"],
                vec![GlobSpec::One("Gen".into()), GlobSpec::One("Smoke.C".into())],
            );
            assert!(!lib_all_roots_missing(&pkg, &custom_mixed));

            Ok(())
        })();
        let _ = fs::remove_dir_all(&tmp_dir);
        res
    }

    fn clear_p4_h1_in_process_memos_for_test() {
        if let Some(m) = LEAN_INFO_CACHE.get() {
            if let Ok(mut g) = m.lock() {
                g.clear();
            }
        }
        if let Some(m) = LAKE_MAT_PERSISTENT_MEMO.get() {
            if let Ok(mut g) = m.lock() {
                g.clear();
            }
        }
    }

    struct P4H1EnvGuard {
        saved: Vec<(String, Option<std::ffi::OsString>)>,
    }

    impl P4H1EnvGuard {
        fn new(keys: &[&str]) -> Self {
            let saved = keys
                .iter()
                .map(|k| ((*k).to_string(), std::env::var_os(k)))
                .collect();
            Self { saved }
        }
        fn set(&self, k: &str, v: impl AsRef<std::ffi::OsStr>) {
            std::env::set_var(k, v);
        }
        fn remove(&self, k: &str) {
            std::env::remove_var(k);
        }
    }

    impl Drop for P4H1EnvGuard {
        fn drop(&mut self) {
            for (k, v) in &self.saved {
                match v {
                    Some(val) => std::env::set_var(k, val),
                    None => std::env::remove_var(k),
                }
            }
        }
    }

    struct P4H1LakeFixture {
        root: PathBuf,
        store: PathBuf,
        elan: PathBuf,
        tc_root: PathBuf,
        proj: PathBuf,
        recip_dir: PathBuf,
        otherdep_dir: PathBuf,
        artifact_path: PathBuf,
        lean_log: PathBuf,
        lake_log: PathBuf,
        lake_fail_flag: PathBuf,
    }

    impl P4H1LakeFixture {
        fn new(tag: &str) -> Result<Self> {
            use std::os::unix::fs::PermissionsExt;
            let root = Path::new("/tmp").join(format!(
                "turbo-p4-h1-{tag}-{}-{}",
                std::process::id(),
                crate::pack::next_tmp_id()
            ));
            let store = root.join("store");
            let elan = root.join("elan");
            let tc_root = elan
                .join("toolchains")
                .join("leanprover--lean4---v4.35.0-p4test");
            let tc_bin = tc_root.join("bin");
            let tc_lib = tc_root.join("lib").join("lean");
            let proj = root.join("proj");
            let recip_dir = proj.join(".lake/packages/recip");
            let otherdep_dir = proj.join(".lake/packages/otherdep");
            let artifact_path = recip_dir.join(".lake/build/lib/liblean_foo.a");
            let lean_log = root.join("lean_calls.log");
            let lake_log = root.join("lake_calls.log");
            let lake_fail_flag = root.join("lake_should_fail");
            let lake_payload = root.join("lake_payload.txt");

            fs::create_dir_all(&store)?;
            fs::set_permissions(&store, fs::Permissions::from_mode(0o700))?;
            fs::create_dir_all(&tc_bin)?;
            fs::create_dir_all(&tc_lib)?;
            fs::create_dir_all(recip_dir.join(".git"))?;
            fs::create_dir_all(recip_dir.join("c"))?;
            fs::create_dir_all(&otherdep_dir)?;

            fs::write(&lake_payload, b"ARCHIVE-PAYLOAD-V1\n")?;
            fs::write(tc_lib.join("libleanshared.so"), b"FAKE-SHARED-LIB-0001")?;

            let lean_script = format!(
                "#!/bin/sh\necho call >> \"{}\"\ncase \"$1\" in\n  --githash) echo aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa ;;\n  --version) echo \"Lean (version 4.35.0-p4test, x86_64-unknown-linux-gnu)\" ;;\n  --print-prefix) echo \"{}\" ;;\n  *) exit 0 ;;\nesac\n",
                lean_log.display(),
                tc_root.display(),
            );
            fs::write(tc_bin.join("lean"), lean_script)?;
            fs::set_permissions(tc_bin.join("lean"), fs::Permissions::from_mode(0o755))?;

            let lake_script = format!(
                "#!/bin/sh\necho call >> \"{}\"\nif [ -f \"{}\" ]; then\n  echo \"simulated lake failure\" >&2\n  exit 1\nfi\nmkdir -p \"{}\"\nrm -f \"{}\"\ncp \"{}\" \"{}\"\nprintf '\"%s\"\\n' \"{}\"\n",
                lake_log.display(),
                lake_fail_flag.display(),
                artifact_path.parent().unwrap().display(),
                artifact_path.display(),
                lake_payload.display(),
                artifact_path.display(),
                artifact_path.display(),
            );
            fs::write(tc_bin.join("lake"), lake_script)?;
            fs::set_permissions(tc_bin.join("lake"), fs::Permissions::from_mode(0o755))?;

            fs::write(tc_bin.join("leanc"), "#!/bin/sh\nexit 0\n")?;
            fs::set_permissions(tc_bin.join("leanc"), fs::Permissions::from_mode(0o755))?;

            fs::write(proj.join("lean-toolchain"), "leanprover/lean4:v4.35.0-p4test\n")?;
            fs::write(
                proj.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage «root»\nlean_lib «Root»\n",
            )?;
            fs::write(
                proj.join("lake-manifest.json"),
                r#"{
  "version": "1.1.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "type": "git",
      "name": "recip",
      "url": "https://example.invalid/recip.git",
      "rev": "1111111111111111111111111111111111111111",
      "inherited": false
    },
    {
      "type": "git",
      "name": "otherdep",
      "url": "https://example.invalid/otherdep.git",
      "rev": "2222222222222222222222222222222222222222",
      "inherited": false
    }
  ]
}
"#,
            )?;
            fs::write(
                recip_dir.join(".git/HEAD"),
                "1111111111111111111111111111111111111111\n",
            )?;
            fs::write(
                recip_dir.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage «recip»\nextern_lib liblean_foo pkg := do\n  pure default\n",
            )?;
            fs::write(recip_dir.join("c/foo.c"), "int foo(void) { return 42; }\n")?;
            fs::write(
                otherdep_dir.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage «otherdep»\nlean_lib «OtherDep»\n",
            )?;

            Ok(Self {
                root,
                store,
                elan,
                tc_root,
                proj,
                recip_dir,
                otherdep_dir,
                artifact_path,
                lean_log,
                lake_log,
                lake_fail_flag,
            })
        }

        fn lean_calls(&self) -> usize {
            fs::read_to_string(&self.lean_log)
                .map(|s| s.lines().count())
                .unwrap_or(0)
        }

        fn lake_calls(&self) -> usize {
            fs::read_to_string(&self.lake_log)
                .map(|s| s.lines().count())
                .unwrap_or(0)
        }

        fn apply_env(&self, guard: &P4H1EnvGuard) {
            guard.set("TURBO_LEAN_HOME", &self.store);
            guard.remove("TURBO_LEAN_CACHE_DIR");
            guard.remove("TURBO_LEAN_BIN");
            guard.set("ELAN_HOME", &self.elan);
            guard.set("TURBO_LEAN_ELAN_ROOTS", &self.elan);
            guard.remove("LEAN_CC");
            guard.remove("LAKE_P4_TEST");
        }
    }

    impl Drop for P4H1LakeFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn p4_h1_mutants_l1_to_l16_fail_closed_persistent_caches() -> Result<()> {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let _env_lock = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env_guard = P4H1EnvGuard::new(&[
            "TURBO_LEAN_HOME",
            "TURBO_LEAN_CACHE_DIR",
            "TURBO_LEAN_BIN",
            "ELAN_HOME",
            "TURBO_LEAN_ELAN_ROOTS",
            "LEAN_CC",
            "LAKE_P4_TEST",
        ]);
        let fx = P4H1LakeFixture::new("l1-l16")?;
        fx.apply_env(&env_guard);
        clear_p4_h1_in_process_memos_for_test();

        // Warm fill: 1 `lean --githash` + 1 `lake query`.
        let cfg0 = resolve_project_config_with_trust(&fx.proj, false)?;
        assert_eq!(cfg0.lean_githash, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        assert_eq!(fx.lean_calls(), 1, "initial cold call must invoke lean --githash");
        assert_eq!(fx.lake_calls(), 1, "initial cold call must invoke lake query");

        // Fresh-process simulation: clearing in-process memos must hit persistent disk caches (0 spawns).
        clear_p4_h1_in_process_memos_for_test();
        let cfg_hit = resolve_project_config_with_trust(&fx.proj, false)?;
        assert_eq!(fx.lean_calls(), 1, "persistent lean_githash_v1 hit must skip lean --githash");
        assert_eq!(fx.lake_calls(), 1, "persistent lake_mat_v1 hit must skip lake query");
        let ext0 = cfg0
            .dep_pkgs
            .iter()
            .find(|p| p.base_name == "recip")
            .and_then(|p| p.extern_libs.first())
            .and_then(|e| e.static_artifact_blake3.as_deref());
        let ext_hit = cfg_hit
            .dep_pkgs
            .iter()
            .find(|p| p.base_name == "recip")
            .and_then(|p| p.extern_libs.first())
            .and_then(|e| e.static_artifact_blake3.as_deref());
        assert!(ext0.is_some() && ext0 == ext_hit, "materialized artifact hash must match");
        clear_p4_h1_in_process_memos_for_test();
        let cfg_hit2 = resolve_project_config_with_trust(&fx.proj, false)?;
        assert_eq!(cfg_hit2.canonical_config_digest, cfg_hit.canonical_config_digest);
        assert_eq!(fx.lean_calls(), 1);
        assert_eq!(fx.lake_calls(), 1);

        // L1: comment edit in root lakefile.lean -> lake_mat_v1 miss.
        let mut expected_lake = 1usize;
        let orig_root_lakefile = fs::read_to_string(fx.proj.join("lakefile.lean"))?;
        fs::write(
            fx.proj.join("lakefile.lean"),
            format!("{orig_root_lakefile}-- comment edit L1\n"),
        )?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L1: root lakefile comment edit must miss");
        fs::write(fx.proj.join("lakefile.lean"), &orig_root_lakefile)?;

        // L2: adding lakefile.toml alongside lakefile.lean -> miss.
        fs::write(fx.proj.join("lakefile.toml"), "name = \"root\"\n")?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L2: adding root lakefile.toml must miss");
        fs::remove_file(fx.proj.join("lakefile.toml"))?;

        // L3: changing rev in lake-manifest.json -> miss.
        let orig_manifest = fs::read_to_string(fx.proj.join("lake-manifest.json"))?;
        fs::write(
            fx.proj.join("lake-manifest.json"),
            orig_manifest.replace(
                "2222222222222222222222222222222222222222",
                "3333333333333333333333333333333333333333",
            ),
        )?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L3: manifest rev change must miss");
        fs::write(fx.proj.join("lake-manifest.json"), &orig_manifest)?;

        // L4: changing lean-toolchain (trailing whitespace / content change) -> miss.
        let orig_tc = fs::read_to_string(fx.proj.join("lean-toolchain"))?;
        fs::write(
            fx.proj.join("lean-toolchain"),
            "leanprover/lean4:v4.35.0-p4test  \n",
        )?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L4: lean-toolchain change must miss");
        fs::write(fx.proj.join("lean-toolchain"), &orig_tc)?;

        // L5: editing a non-recipe dep's lakefile.lean -> miss.
        let orig_other = fs::read_to_string(fx.otherdep_dir.join("lakefile.lean"))?;
        fs::write(
            fx.otherdep_dir.join("lakefile.lean"),
            format!("{orig_other}-- dep edit L5\n"),
        )?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L5: non-recipe dep lakefile edit must miss");
        fs::write(fx.otherdep_dir.join("lakefile.lean"), &orig_other)?;

        // L6: same-size libleanshared.so byte swap with exact mtime restored -> ctime catches it -> BOTH miss.
        let lib_so = fx.tc_root.join("lib/lean/libleanshared.so");
        let meta_before = fs::metadata(&lib_so)?;
        let (atime_sec, atime_nsec, mtime_sec, mtime_nsec) = {
            use std::os::unix::fs::MetadataExt;
            (
                meta_before.atime(),
                meta_before.atime_nsec(),
                meta_before.mtime(),
                meta_before.mtime_nsec(),
            )
        };
        // Same byte length (20 bytes), different content; restore exact mtime so only ctime_ns moves.
        std::thread::sleep(std::time::Duration::from_millis(15));
        fs::write(&lib_so, b"FAKE-SHARED-LIB-0002")?;
        {
            use std::ffi::CString;
            use std::os::unix::ffi::OsStrExt;
            let cpath = CString::new(lib_so.as_os_str().as_bytes())?;
            let times = [
                libc::timespec {
                    tv_sec: atime_sec as libc::time_t,
                    tv_nsec: atime_nsec as libc::c_long,
                },
                libc::timespec {
                    tv_sec: mtime_sec as libc::time_t,
                    tv_nsec: mtime_nsec as libc::c_long,
                },
            ];
            let rc = unsafe { libc::utimensat(libc::AT_FDCWD, cpath.as_ptr(), times.as_ptr(), 0) };
            anyhow::ensure!(rc == 0, "utimensat failed for L6");
        }
        clear_p4_h1_in_process_memos_for_test();
        let lean_before_l6 = fx.lean_calls();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(
            fx.lean_calls(),
            lean_before_l6 + 1,
            "L6: same-size libleanshared.so swap with restored mtime must miss lean_githash_v1 via ctime_ns"
        );
        assert_eq!(
            fx.lake_calls(),
            expected_lake,
            "L6: same-size libleanshared.so swap must miss lake_mat_v1"
        );

        // L7: swapping bin/lean wrapper -> miss; PLUS elan proxy bin is NEVER persisted.
        let lean_bin = fx.tc_root.join("bin/lean");
        let orig_lean = fs::read_to_string(&lean_bin)?;
        std::thread::sleep(std::time::Duration::from_millis(15));
        fs::write(&lean_bin, format!("{orig_lean}# swapped wrapper L7\n"))?;
        fs::set_permissions(&lean_bin, fs::Permissions::from_mode(0o755))?;
        clear_p4_h1_in_process_memos_for_test();
        let lean_before_l7 = fx.lean_calls();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(
            fx.lean_calls(),
            lean_before_l7 + 1,
            "L7: swapped bin/lean must miss lean_githash_v1"
        );
        assert_eq!(
            fx.lake_calls(),
            expected_lake,
            "L7: swapped bin/lean must miss lake_mat_v1"
        );
        // Elan proxy check (L7b): `<elan>/bin/lean` with sibling `<elan>/bin/elan` is never persisted.
        let elan_bin_dir = fx.elan.join("bin");
        fs::create_dir_all(&elan_bin_dir)?;
        let proxy_log = fx.root.join("proxy_calls.log");
        fs::write(elan_bin_dir.join("elan"), "#!/bin/sh\nexit 0\n")?;
        fs::set_permissions(elan_bin_dir.join("elan"), fs::Permissions::from_mode(0o755))?;
        fs::write(
            elan_bin_dir.join("lean"),
            format!(
                "#!/bin/sh\necho proxy >> \"{}\"\necho bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\n",
                proxy_log.display()
            ),
        )?;
        fs::set_permissions(elan_bin_dir.join("lean"), fs::Permissions::from_mode(0o755))?;
        let proxy_canon = elan_bin_dir.join("lean").canonicalize()?;
        assert!(
            !is_persistable_toolchain_lean_bin(&proxy_canon),
            "L7: elan proxy must never be persistable"
        );
        let (gh_p1, _) = query_lean_githash_cached(&proxy_canon, "/usr/bin:/bin")?;
        let (gh_p2, _) = query_lean_githash_cached(&proxy_canon, "/usr/bin:/bin")?;
        assert_eq!(gh_p1, "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");
        assert_eq!(gh_p2, gh_p1);
        assert_eq!(
            fs::read_to_string(&proxy_log)?.lines().count(),
            2,
            "L7: elan proxy must never hit persistent lean_githash_v1"
        );

        // L8: deleting cached artifact on disk -> silent miss -> live lake regenerates.
        fs::remove_file(&fx.artifact_path)?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L8: deleted artifact must miss");
        assert!(fx.artifact_path.is_file(), "L8: live lake must regenerate artifact");

        // L9: tampering artifact bytes on disk -> silent miss -> live lake regenerates.
        fs::write(&fx.artifact_path, b"TAMPERED-ARTIFACT-BYTES")?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L9: tampered artifact bytes must miss");
        assert_eq!(
            fs::read(&fx.artifact_path)?,
            b"ARCHIVE-PAYLOAD-V1\n",
            "L9: live lake must restore artifact"
        );

        // L10: replacing artifact or parent dir with symlink outside pkg_root -> silent miss.
        let outside = fx.root.join("outside_artifact.a");
        fs::write(&outside, b"ARCHIVE-PAYLOAD-V1\n")?;
        fs::remove_file(&fx.artifact_path)?;
        symlink(&outside, &fx.artifact_path)?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L10a: symlinked artifact must miss");
        // L10b: symlinked parent directory under pkg_root pointing outside -> rejected by validate_cached_lake_artifacts.
        let outside_dir = fx.root.join("outside_lib_dir");
        fs::create_dir_all(&outside_dir)?;
        fs::write(outside_dir.join("liblean_foo.a"), b"ARCHIVE-PAYLOAD-V1\n")?;
        let lib_parent = fx.artifact_path.parent().unwrap().to_path_buf();
        let lib_backup = fx.recip_dir.join(".lake/build/lib_bak");
        fs::rename(&lib_parent, &lib_backup)?;
        symlink(&outside_dir, &lib_parent)?;
        let expected_hash = blake3::hash(b"ARCHIVE-PAYLOAD-V1\n").to_hex().to_string();
        assert!(
            validate_cached_lake_artifacts(
                &fx.recip_dir.canonicalize()?,
                &["liblean_foo".to_string()],
                &[("liblean_foo".to_string(), fx.artifact_path.clone(), expected_hash)],
            )
            .is_none(),
            "L10b: symlinked parent directory must be rejected"
        );
        fs::remove_file(&lib_parent)?;
        fs::rename(&lib_backup, &lib_parent)?;

        // L11: corrupting/truncating cache JSON, symlink cache file, or 0o644 mode -> silent miss (no error).
        let lake_mat_dir = fx.store.join(LAKE_MAT_CACHE_SCHEMA);
        let cache_files = || -> Result<Vec<PathBuf>> {
            let mut out = Vec::new();
            for e in fs::read_dir(&lake_mat_dir)? {
                let p = e?.path();
                if p.extension().and_then(|s| s.to_str()) == Some("json") {
                    out.push(p);
                }
            }
            Ok(out)
        };
        // L11a: truncate all lake_mat_v1 JSON files.
        for cf in cache_files()? {
            fs::write(&cf, b"{truncated")?;
        }
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L11a: truncated cache JSON must silently miss");
        // L11b: chmod 0o644 on all lake_mat_v1 JSON files.
        for cf in cache_files()? {
            fs::set_permissions(&cf, fs::Permissions::from_mode(0o644))?;
        }
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L11b: 0o644 cache JSON must silently miss");
        // L11c: symlinked cache file -> silent miss (and write refuses symlink without failing build).
        let decoy = fx.root.join("decoy_cache.json");
        fs::write(&decoy, b"{}")?;
        for cf in cache_files()? {
            fs::remove_file(&cf)?;
            symlink(&decoy, &cf)?;
        }
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L11c: symlinked cache JSON must silently miss");
        // Clean symlinks out of lake_mat_v1 so subsequent tests can write normally.
        for cf in cache_files()? {
            let _ = fs::remove_file(&cf);
        }
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake);

        // L12: changing LEAN_CC or LAKE_* env var -> miss.
        env_guard.set("LEAN_CC", "/usr/bin/cc-fake-l12");
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L12a: LEAN_CC change must miss");
        env_guard.set("LAKE_P4_TEST", "1");
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L12b: LAKE_* env var change must miss");
        env_guard.remove("LEAN_CC");
        env_guard.remove("LAKE_P4_TEST");

        // L13: adding a new directory inside .lake/packages/ -> miss.
        let extra_pkg = fx.proj.join(".lake/packages/extra_pkg_l13");
        fs::create_dir_all(&extra_pkg)?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L13: new .lake/packages entry must miss");
        fs::remove_dir_all(&extra_pkg)?;

        // L14: moving recipe dep .git/HEAD away from manifest rev -> miss (never hits or caches).
        fs::write(
            fx.recip_dir.join(".git/HEAD"),
            "9999999999999999999999999999999999999999\n",
        )?;
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L14: drifted recipe dep git HEAD must miss");
        // Second call while still drifted must ALSO miss (never cached when HEAD != manifest rev).
        clear_p4_h1_in_process_memos_for_test();
        let _ = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L14: drifted HEAD must never be cached");
        fs::write(
            fx.recip_dir.join(".git/HEAD"),
            "1111111111111111111111111111111111111111\n",
        )?;

        // L15: Lake query failure is never cached.
        fs::write(fx.recip_dir.join("c/foo.c"), "int foo(void) { return 99; }\n")?;
        fs::write(&fx.lake_fail_flag, b"fail")?;
        clear_p4_h1_in_process_memos_for_test();
        assert!(
            resolve_project_config_with_trust(&fx.proj, false).is_err(),
            "L15: failing lake query must return Err"
        );
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake);
        // Removing failure flag must retry live lake and succeed.
        fs::remove_file(&fx.lake_fail_flag)?;
        clear_p4_h1_in_process_memos_for_test();
        let cfg_ok = resolve_project_config_with_trust(&fx.proj, false)?;
        expected_lake += 1;
        assert_eq!(fx.lake_calls(), expected_lake, "L15: failed lake query must never be cached");

        // L16: is_untrusted = true never reads or writes lake_mat_v1 and rejects dynamic recipe fail-closed.
        let tools = ToolchainExecutables::from_lean(&cfg_ok.lean_bin)?;
        let recip_pkg = cfg_ok
            .dep_pkgs
            .iter()
            .find(|p| p.base_name == "recip")
            .expect("recip dep pkg");
        let trusted_key = compute_lake_mat_cache_key(
            &cfg_ok,
            recip_pkg,
            &["liblean_foo".to_string()],
            &tools,
            false,
        )
        .expect("trusted key");
        assert!(
            compute_lake_mat_cache_key(
                &cfg_ok,
                recip_pkg,
                &["liblean_foo".to_string()],
                &tools,
                true,
            )
            .is_none(),
            "L16: untrusted key must be None"
        );
        assert!(
            read_persistent_lake_mat(
                &trusted_key,
                &fx.recip_dir.canonicalize()?,
                &["liblean_foo".to_string()],
                true,
            )
            .is_none(),
            "L16: untrusted mode must never read lake_mat_v1"
        );
        let untrusted_probe_key = "000000000000000000000000000000000000000000000000000000000000l16u";
        write_persistent_lake_mat(
            untrusted_probe_key,
            &[(
                "liblean_foo".to_string(),
                fx.artifact_path.clone(),
                blake3::hash(b"ARCHIVE-PAYLOAD-V1\n").to_hex().to_string(),
            )],
            true,
        );
        assert!(
            !lake_mat_dir.join(format!("{untrusted_probe_key}.json")).exists(),
            "L16: untrusted mode must never write lake_mat_v1"
        );
        // Removing prebuilt artifact ensures untrusted config resolution rejects dynamic recipe fail-closed.
        fs::remove_file(&fx.artifact_path)?;
        assert!(
            resolve_project_config_with_trust(&fx.proj, true).is_err(),
            "L16: untrusted resolution must reject dynamic Lake recipe fail-closed"
        );
        assert_eq!(
            fx.lake_calls(),
            expected_lake,
            "L16: untrusted mode must never execute lake query"
        );

        Ok(())
    }

    #[test]
    fn p4_h1_mutant_l17_concurrent_persistent_cache_writers_and_readers() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let _env_lock = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let env_guard = P4H1EnvGuard::new(&["TURBO_LEAN_HOME", "TURBO_LEAN_CACHE_DIR"]);
        let root = Path::new("/tmp").join(format!(
            "turbo-p4-h1-l17-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let store = root.join("store");
        let pkg = root.join("pkg");
        let art = pkg.join("libfoo.a");
        fs::create_dir_all(&store)?;
        fs::set_permissions(&store, fs::Permissions::from_mode(0o700))?;
        fs::create_dir_all(&pkg)?;
        fs::write(&art, b"CONCURRENT-ARCHIVE-PAYLOAD-L17")?;
        env_guard.set("TURBO_LEAN_HOME", &store);
        env_guard.remove("TURBO_LEAN_CACHE_DIR");

        let pkg_canon = pkg.canonicalize()?;
        let art_canon = art.canonicalize()?;
        let art_hash = blake3::hash(b"CONCURRENT-ARCHIVE-PAYLOAD-L17")
            .to_hex()
            .to_string();
        let key = "1111111111111111111111111111111111111111111111111111111111111117";
        let items = vec![("liblean_foo".to_string(), art_canon, art_hash)];
        // Seed once so every concurrent read sees an intact atomic entry.
        write_persistent_lake_mat(key, &items, false);

        let barrier = std::sync::Arc::new(std::sync::Barrier::new(8));
        let mut handles = Vec::new();
        for _ in 0..8 {
            let b = barrier.clone();
            let pkg_c = pkg_canon.clone();
            let items_c = items.clone();
            handles.push(std::thread::spawn(move || {
                b.wait();
                for _ in 0..25 {
                    write_persistent_lake_mat(key, &items_c, false);
                    let got = read_persistent_lake_mat(
                        key,
                        &pkg_c,
                        &["liblean_foo".to_string()],
                        false,
                    );
                    assert_eq!(got.as_deref(), Some(items_c.as_slice()));
                }
            }));
        }
        for h in handles {
            h.join().expect("L17 worker thread panicked");
        }
        let _ = fs::remove_dir_all(&root);
        Ok(())
    }

    fn olean_header(version: u8, lean_ver: &str, githash: &str) -> Vec<u8> {
        let mut h = vec![0u8; 104];
        h[..5].copy_from_slice(b"olean");
        h[5] = version;
        h[6] = 1;
        h[7..7 + lean_ver.len()].copy_from_slice(lean_ver.as_bytes());
        h[40..80].copy_from_slice(githash.as_bytes());
        h
    }

    /// Lean 4.37 `.olean` v4 moves the root pointer from 88 to 96; v2 keeps 88; every other
    /// format version and a wrong magic fail closed.
    #[test]
    fn olean_header_v2_v4_layouts_and_unknown_versions_fail_closed() {
        let gh = "97c12b4b3a30da846df0acb6ea9bedffa21428ea";
        let v2 = olean_header(2, "4.36.0", gh);
        let v4 = olean_header(4, "4.37.0-rc2", gh);
        assert_eq!(olean_root_ptr_offset(&v2), Some(88));
        assert_eq!(olean_root_ptr_offset(&v4), Some(96));
        assert_eq!(
            parse_olean_header_version_and_githash(&v2[..80]),
            Some(("4.36.0".to_string(), gh.to_string()))
        );
        assert_eq!(
            parse_olean_header_version_and_githash(&v4[..80]),
            Some(("4.37.0-rc2".to_string(), gh.to_string()))
        );
        for bad_version in [0u8, 1, 3, 5, 255] {
            let h = olean_header(bad_version, "4.99.0", gh);
            assert_eq!(olean_root_ptr_offset(&h), None, "version {bad_version}");
            assert_eq!(parse_olean_header_version_and_githash(&h), None);
            assert_eq!(parse_olean_binary_imports(&h), None);
        }
        let mut bad_magic = v4.clone();
        bad_magic[0] = b'O';
        assert_eq!(olean_root_ptr_offset(&bad_magic), None);
        assert_eq!(olean_root_ptr_offset(b"olean"), None);
        // A v4 header truncated before its root pointer cannot be decoded.
        assert_eq!(parse_olean_binary_imports(&v4[..100]), None);
    }

    /// The toolchain skew gate fails closed on a full `olean` header whose format version this
    /// build cannot parse, instead of skipping it (as it did for Lean 4.37 v4 headers).
    #[test]
    fn olean_githash_skew_gate_reports_unsupported_format_versions() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo-olean-fmt-gate-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let lib = dir.join(".lake/build/lib/lean");
        fs::create_dir_all(&lib)?;
        let gh = "97c12b4b3a30da846df0acb6ea9bedffa21428ea";
        let other = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9";
        let gate = |tc: &str, expected: &str| {
            enforce_project_olean_githash_gate(&dir, tc, Path::new("/l"), expected, &[])
        };
        let res = (|| -> Result<()> {
            fs::write(lib.join("A.olean"), olean_header(4, "4.37.0-rc2", gh))?;
            // Short stubs without a full header stay ignored.
            fs::write(lib.join("Stub.olean"), b"olean")?;
            gate("v4.37.0-rc2", gh)?;
            let err = gate("v4.36.0", other).expect_err("v4 header with another githash is skew");
            assert!(format!("{err:#}").contains("4.37.0-rc2"), "{err:#}");
            fs::write(lib.join("B.olean"), olean_header(9, "4.99.0", gh))?;
            let err = gate("v4.37.0-rc2", gh).expect_err("unsupported .olean format fails closed");
            assert!(format!("{err:#}").contains("unsupported .olean format v9"), "{err:#}");
            // A 4.36 `allowClosures` (v3) image was skipped before; it is reported now.
            fs::write(lib.join("B.olean"), olean_header(3, "4.36.0", gh))?;
            let err = gate("v4.37.0-rc2", gh).expect_err("v3 .olean fails closed");
            assert!(format!("{err:#}").contains("unsupported .olean format v3"), "{err:#}");
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// Decode the import list from `.olean` files produced by real Lean compilers and compare it
    /// with Lean's own `readModuleData`: the `lean` on `PATH`, plus any binaries listed in
    /// `TURBO_LEAN_TEST_EXTRA_LEAN` (`:`-separated), so the same check covers a v2 (Lean <= 4.36)
    /// and a v4 (Lean 4.37+) header on a canary run.
    #[test]
    fn olean_binary_imports_decode_real_compiler_output() -> Result<()> {
        let mut leans: Vec<PathBuf> = vec![PathBuf::from("lean")];
        if let Some(extra) = std::env::var_os("TURBO_LEAN_TEST_EXTRA_LEAN") {
            leans.extend(std::env::split_paths(&extra).filter(|p| !p.as_os_str().is_empty()));
        }
        for lean_cmd in leans {
            let dir = std::env::temp_dir().join(format!(
                "turbo-olean-real-imports-{}-{}",
                std::process::id(),
                crate::pack::next_tmp_id()
            ));
            fs::create_dir_all(&dir)?;
            let res = (|| -> Result<()> {
                // Resolve an elan proxy once to a concrete compiler so every step below runs
                // the same `lean` (proxies re-resolve per call from the working directory).
                let prefix = std::process::Command::new(&lean_cmd)
                    .arg("--print-prefix")
                    .current_dir(&dir)
                    .output()
                    .ok()
                    .filter(|o| o.status.success())
                    .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()));
                let Some(lean) = prefix.map(|p| p.join("bin/lean")).filter(|p| p.is_file())
                else {
                    eprintln!("skipping {}: no resolvable toolchain", lean_cmd.display());
                    return Ok(());
                };
                let out = std::process::Command::new(&lean).arg("--githash").output()?;
                anyhow::ensure!(out.status.success(), "{}: --githash failed", lean.display());
                let githash = String::from_utf8_lossy(&out.stdout).trim().to_string();
                fs::write(dir.join("A.lean"), "def a : Nat := 1\n")?;
                fs::write(dir.join("B.lean"), "import A\ntheorem b : a = 1 := rfl\n")?;
                fs::write(
                    dir.join("Read.lean"),
                    "import Lean\ndef main (args : List String) : IO Unit := do\n  \
                     let (md, _) ← Lean.readModuleData args.head!\n  \
                     IO.println (\" \".intercalate (md.imports.map (·.module.toString)).toList)\n",
                )?;
                for m in ["A", "B"] {
                    let st = std::process::Command::new(&lean)
                        .current_dir(&dir)
                        .env("LEAN_PATH", &dir)
                        .args([format!("{m}.lean"), "-o".into(), format!("{m}.olean")])
                        .status()?;
                    anyhow::ensure!(st.success(), "{} failed on {m}.lean", lean.display());
                }
                let bytes = fs::read(dir.join("B.olean"))?;
                let (imports, is_module) = parse_olean_binary_imports(&bytes).ok_or_else(|| {
                    anyhow::anyhow!("{}: undecodable .olean v{}", lean.display(), bytes[5])
                })?;
                let oracle = std::process::Command::new(&lean)
                    .current_dir(&dir)
                    .args(["--run", "Read.lean", "B.olean"])
                    .output()?;
                let what = lean.display();
                anyhow::ensure!(oracle.status.success(), "{what}: readModuleData failed");
                let expected = String::from_utf8_lossy(&oracle.stdout).trim().to_string();
                let names: Vec<&str> = imports.iter().map(|i| i.module.as_str()).collect();
                assert_eq!(names.join(" "), expected, "{} (.olean v{})", lean.display(), bytes[5]);
                assert_eq!(names.last(), Some(&"A"));
                assert!(!is_module);
                let (_, gh) = parse_olean_header_version_and_githash(&bytes).unwrap();
                assert_eq!(gh, githash, "{}", lean.display());
                Ok(())
            })();
            let _ = fs::remove_dir_all(&dir);
            res?;
        }
        Ok(())
    }

    /// H-B10b (review B04-p1 item 5): both spellings Lake 4.37 accepts for the download service are
    /// known-unsupported (output directories stay known); any other spelling stays unknown.
    #[test]
    fn download_cache_service_spellings_hb10b() {
        for key in ["downloadCacheService", "downloadCacheService?"] {
            assert!(matches!(classify_lake_field(LakeScope::Package, key, "\"svc\""), LakeField::Unsupported), "{key}");
        }
        for key in ["download_cache_service", "downloadcacheservice", "downloadCacheServices"] {
            assert!(matches!(classify_lake_field(LakeScope::Package, key, "\"svc\""), LakeField::Unknown), "{key}");
        }
        assert!(matches!(classify_lake_field(LakeScope::Lib, "downloadCacheService", "\"svc\""), LakeField::Unknown), "package scope only");
    }

    /// Lake 4.37 `[[cache_service]]` declarations are passive; unknown fields and
    /// `downloadCacheService` (which makes Lake download a dependency's artifacts) fail closed.
    #[test]
    fn lakefile_toml_cache_service_is_passive_and_download_service_fails_closed() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo-cache-service-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("Foo.lean"), "def x : Nat := 1\n")?;
        let toml = dir.join("lakefile.toml");
        let lib = "[[lean_lib]]\nname = \"Foo\"\n";
        let services = "[[cache_service]]\nname = \"mirror\"\nkind = \"s3\"\n\
            artifactEndpoint = \"https://example.com/a\"\n\
            revisionEndpoint = \"https://example.com/r\"\nhasPackageScopes = false\n\
            [[cache_service]]\nname = \"res\"\ntype = \"reservoir\"\n\
            apiEndpoint = \"https://example.com/api\"\n";
        let res = (|| -> Result<()> {
            fs::write(&toml, format!("name = \"foo\"\n{services}{lib}"))?;
            let pkg = parse_lakefile_toml(&dir, &toml, true)?;
            assert!(pkg.unsupported.is_none(), "{:?}", pkg.unsupported);
            assert_eq!(pkg.libs.len(), 1);
            let digest = pkg.config_digest.clone();
            fs::write(&toml, format!("name = \"foo\"\n{lib}"))?;
            assert_ne!(parse_lakefile_toml(&dir, &toml, true)?.config_digest, digest);

            fs::write(&toml, format!("name = \"foo\"\n{services}bogus = 1\n{lib}"))?;
            assert!(parse_lakefile_toml(&dir, &toml, true).is_err());
            let dep = parse_lakefile_toml(&dir, &toml, false)?;
            let why = dep.unsupported.unwrap_or_default();
            assert!(why.contains("cache_service field `bogus`"), "{why}");

            let dl = "downloadCacheService = \"mirror\"\n";
            fs::write(&toml, format!("name = \"foo\"\n{dl}{services}{lib}"))?;
            assert!(parse_lakefile_toml(&dir, &toml, true).is_err());
            let dep = parse_lakefile_toml(&dir, &toml, false)?;
            let why = dep.unsupported.unwrap_or_default();
            assert!(why.contains("downloadCacheService"), "{why}");
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// A dependency library's unread field is recorded in its `unread_field` wherever the field
    /// sits in the block, after its `needs` included (a field written with `:=` or a bare line),
    /// and a `needs` written twice fails closed (the duplicate-field gate), so neither the order
    /// nor a repetition of `needs` hides a field from the pinned trust.
    #[test]
    fn lakefile_lean_unread_field_survives_needs_order_and_repeated_needs_fail_closed() -> Result<()>
    {
        let dir = std::env::temp_dir().join(format!(
            "turbo-unread-field-order-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let lean = dir.join("lakefile.lean");
        let head = "import Lake\nopen Lake DSL\npackage dep where\nlean_lib Base\n";
        let res = (|| -> Result<()> {
            for (block, unread) in [
                (
                    "lean_lib A where\n  needs := #[Base]\n  extraDepTargets := #[`Base]\n",
                    true,
                ),
                (
                    "lean_lib A where\n  extraDepTargets := #[`Base]\n  needs := #[Base]\n",
                    true,
                ),
                (
                    "lean_lib A where\n  needs := #[Base]\n  moreLinkObjs\n",
                    true,
                ),
                (
                    "lean_lib A where\n  moreLinkObjs\n  needs := #[Base]\n",
                    true,
                ),
                ("lean_lib A where\n  needs := #[Base]\n", false),
                // An executable's block, in both orders (its own writers).
                (
                    "lean_exe A where\n  root := `Base\n  needs := #[Base]\n  extraDepTargets := #[`Base]\n",
                    true,
                ),
                (
                    "lean_exe A where\n  root := `Base\n  moreLinkObjs\n  needs := #[Base]\n",
                    true,
                ),
                ("lean_exe A where\n  root := `Base\n  needs := #[Base]\n", false),
            ] {
                fs::write(&lean, format!("{head}{block}"))?;
                let pkg = parse_lakefile_lean(&dir, &lean, false)?;
                let (target_needs, stored) = if block.starts_with("lean_exe") {
                    let a = pkg.exes.iter().find(|e| e.name == "A").expect("executable A");
                    (a.target_needs.clone(), serde_json::to_value(a)?)
                } else {
                    let a = pkg.libs.iter().find(|l| l.name == "A").expect("library A");
                    (a.target_needs.clone(), serde_json::to_value(a)?)
                };
                assert_eq!(target_needs, vec!["Base".to_string()], "{block}");
                // Read through the stored form: at a tip without the field the key is absent, so
                // the rows with an unread field fail there, as a red-first check should.
                assert_eq!(
                    stored["unread_field"].is_string(),
                    unread,
                    "{block}: {stored}"
                );
            }
            let twice = "lean_lib A where\n  needs := #[Base]\n  needs := #[Base]\n";
            fs::write(&lean, format!("{head}{twice}"))?;
            let err = parse_lakefile_lean(&dir, &lean, false).expect_err("a repeated `needs`");
            assert!(
                format!("{err:#}").contains("Duplicate field `needs`"),
                "{err:#}"
            );
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// A comment opener inside a string above a real `needs` (`"/-"`, `"--"`) does not hide the
    /// `needs` from the reader: the read either records the entry or fails closed, never reads
    /// the library as needing nothing. A `needs` naming the needing target itself, plain or as a
    /// backtick name, is recorded (the package still resolves, and the library is unsupported),
    /// while a target declared after it is refused with that reason.
    #[test]
    fn lakefile_lean_comment_opener_in_a_string_never_hides_a_needs() -> Result<()> {
        let dir = std::env::temp_dir().join(format!(
            "turbo-needs-comment-in-string-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        fs::create_dir_all(&dir)?;
        let lean = dir.join("lakefile.lean");
        let head = "import Lake\nopen Lake DSL\npackage dep where\nlean_lib Base\n";
        let res = (|| -> Result<()> {
            let mut got = Vec::new();
            let disagree = "comment/string scanners disagree: fail-closed";
            let recorded = "target_needs [\"Base\"]";
            let flag = "Unsupported effective Lean compiler flag";
            for (field, opener, want) in [
                // A read field: the flag check refuses the value itself.
                ("moreLeanArgs", "#[\"/-\"]", flag),
                ("moreLeanArgs", "#[\"--\"]", flag),
                ("moreLeanArgs", "#[\"-/\"]", flag),
                // A passive field the trust does not read: the `needs` below is still recorded.
                ("libName", "\"/-\"", recorded),
                ("libName", "\"--\"", recorded),
                ("libName", "\"-/\"", recorded),
            ] {
                let block =
                    format!("lean_lib A where\n  {field} := {opener}\n  needs := #[Base]\n");
                fs::write(&lean, format!("{head}{block}"))?;
                let read = match parse_lakefile_lean(&dir, &lean, false) {
                    Err(e) if format!("{e:#}").contains(disagree) => disagree.to_string(),
                    Err(e) if format!("{e:#}").contains(flag) => flag.to_string(),
                    Err(e) => format!("other error: {e:#}"),
                    Ok(pkg) => {
                        let a = pkg.libs.iter().find(|l| l.name == "A").expect("library A");
                        format!("target_needs {:?}", a.target_needs)
                    }
                };
                got.push((field, opener, read == want, read));
            }
            assert!(got.iter().all(|(_, _, exact, _)| *exact), "{got:?}");
            let mut selves = Vec::new();
            for block in [
                "lean_lib A where\n  needs := #[A]\n",
                "lean_lib A where\n  needs := #[`A]\n",
            ] {
                fs::write(&lean, format!("{head}{block}"))?;
                let read = match parse_lakefile_lean(&dir, &lean, false) {
                    Err(e) => format!("error: {e:#}"),
                    Ok(pkg) => {
                        let a = pkg.libs.iter().find(|l| l.name == "A").expect("library A");
                        format!("{:?} {}", a.target_needs, a.unsupported.is_some())
                    }
                };
                selves.push((block, read));
            }
            let recorded = "[\"A\"] true".to_string();
            assert_eq!(
                selves,
                vec![
                    ("lean_lib A where\n  needs := #[A]\n", recorded.clone()),
                    ("lean_lib A where\n  needs := #[`A]\n", recorded),
                ]
            );
            let later = "lean_lib A where\n  needs := #[Later]\nlean_lib Later\n";
            fs::write(&lean, format!("{head}{later}"))?;
            let err = format!(
                "{:#}",
                parse_lakefile_lean(&dir, &lean, false).expect_err(later)
            );
            assert!(
                err.contains("not a previously declared `input_file` / `input_dir` or target")
                    && err.contains("fail-closed"),
                "{err}"
            );
            Ok(())
        })();
        let _ = fs::remove_dir_all(&dir);
        res
    }

    /// Lake accepts any string as a package `name`. A `name` outside the Lake ident alphabet
    /// must still parse (the `"name"` arm cleans it, `assign_manifest_dep_base_name` and
    /// `parse_lake_manifest_str` both fall back) rather than fail the whole workspace resolve
    /// at the base-name pre-read.
    #[test]
    fn toml_package_name_outside_ident_alphabet_still_parses() -> Result<()> {
        let dir = prescan_fixture()?;
        fs::write(dir.0.join("Foo.lean"), "def x : Nat := 1\n")?;
        let toml = dir.0.join("lakefile.toml");
        fs::write(&toml, "name = \"two words\"\n[[lean_lib]]\nname = \"Foo\"\n")?;
        let dep = parse_lakefile_toml(&dir.0, &toml, false)?;
        assert_eq!(dep.base_name, "two words");
        assert!(dep.unsupported.is_none(), "{:?}", dep.unsupported);
        assert_eq!(parse_lakefile_toml(&dir.0, &toml, true)?.base_name, "two words");
        // Control: an ident-alphabet name still takes the canonical pre-read path.
        fs::write(&toml, "name = \"demo-pkg\"\n[[lean_lib]]\nname = \"Foo\"\n")?;
        assert_eq!(parse_lakefile_toml(&dir.0, &toml, false)?.base_name, "demo-pkg");
        Ok(())
    }

    /// `libName` shapes Lake accepts must not error the parse: a non-literal expression, an
    /// empty stem and a stem `lake_rel_path` refuses are each recorded as `link_unsupported`
    /// with `lib_name` left unset, on dependencies and the root alike. The pre-existing
    /// single-stem gate keeps its hard error for the root, records on a dependency, and a
    /// plain stem keeps working.
    #[test]
    fn custom_lib_name_records_instead_of_erroring() -> Result<()> {
        let dir = prescan_fixture()?;
        let lf = dir.0.join("lakefile.lean");
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\n\
             lean_lib NonLit where\n  libName := myStem\n\
             lean_lib Empty where\n  libName := \"\"\n\
             lean_lib Refused where\n  libName := \"..\"\n\
             lean_lib Kept where\n  libName := \"mylib\"\n",
        )?;
        for is_root in [false, true] {
            let pkg = parse_lakefile_lean(&dir.0, &lf, is_root)?;
            for (name, lib_name) in [
                ("NonLit", None),
                ("Empty", None),
                ("Refused", None),
                ("Kept", Some("mylib")),
            ] {
                let lib = pkg.libs.iter().find(|l| l.name == name).unwrap();
                assert_eq!(lib.lib_name.as_deref(), lib_name, "{name}");
                let why = lib.link_unsupported.as_deref().unwrap_or_default();
                assert!(why.contains("Custom `libName`"), "{name}: {why}");
                assert!(lib.unsupported.is_none(), "{name}: {:?}", lib.unsupported);
            }
        }
        // The TOML caller reaches the same setter: an empty `libName` records there too.
        fs::write(dir.0.join("Foo.lean"), "def x : Nat := 1\n")?;
        let toml = dir.0.join("lakefile.toml");
        fs::write(&toml, "name = \"demo\"\n[[lean_lib]]\nname = \"Foo\"\nlibName = \"\"\n")?;
        let lib_cfg = parse_lakefile_toml(&dir.0, &toml, false)?;
        let foo = lib_cfg.libs.iter().find(|l| l.name == "Foo").unwrap();
        assert!(foo.lib_name.is_none());
        assert!(
            foo.link_unsupported.as_deref().unwrap_or_default().contains("Custom `libName`"),
            "{:?}",
            foo.link_unsupported
        );
        // The single-stem gate predates this tolerance (upstream #869) and stays a hard error
        // for the ROOT; a dependency records it through `unsupported_lake_field` instead, so
        // one package's `libName` cannot fail the whole workspace resolve.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\nlean_lib Sep where\n  libName := \"a/b\"\n\
             lean_lib Dot where\n  libName := \".\"\n",
        )?;
        let err = parse_lakefile_lean(&dir.0, &lf, true).unwrap_err().to_string();
        assert!(err.contains("must be a single relative file-name stem"), "{err}");
        let dep = parse_lakefile_lean(&dir.0, &lf, false)?;
        for name in ["Sep", "Dot"] {
            let lib = dep.libs.iter().find(|l| l.name == name).unwrap();
            assert!(lib.lib_name.is_none(), "{name}");
            let why = lib.unsupported.as_deref().unwrap_or_default();
            assert!(why.contains("must be a single relative file-name stem"), "{name}: {why}");
        }
        Ok(())
    }

    /// `srcDir` values Lake refuses to LOAD (a TOML type error, an UNBOUND name) fail the
    /// parse; a name bound by the lakefile's own column-0 `def`/`abbrev` resolves to the value
    /// Lake evaluates; only the containment refusal records as `src_dir_refused`, since Lake
    /// loads those lakefiles and only the confined build refuses the directory. The record is a
    /// root-package tolerance for UNSELECTED targets: a refused target that is selected by
    /// default fails `finalize_package_config` closed instead (the
    /// `src_dir_refusal_fails_closed_only_for_selected_root_targets` subject), a package that
    /// declares no `defaultTargets` reads every root target as selected, and a dependency's
    /// refusal fails its parse at once. Binding resolution runs the other way: a referenced
    /// column-0 `def` survives `blank_inert_root_commands` and the root's declaration gate
    /// refuses it, so the recording rows use literal forms on the root and the bound rows read
    /// the lakefile as a dependency.
    #[test]
    fn src_dir_type_errors_fail_the_parse_and_containment_still_records() -> Result<()> {
        let dir = prescan_fixture()?;
        fs::write(dir.0.join("Foo.lean"), "def x : Nat := 1\n")?;
        let toml = dir.0.join("lakefile.toml");
        fs::write(&toml, "name = \"demo\"\n[[lean_lib]]\nname = \"Foo\"\nsrcDir = 42\n")?;
        assert!(parse_lakefile_toml(&dir.0, &toml, true).is_err(), "`srcDir = 42` must fail the root parse");
        // Containment control: Lake loads this lakefile; the confined build is what refuses it.
        // `Keep` is the declared default target, so the refused targets are unselected and record.
        fs::write(&toml, "name = \"demo\"\ndefaultTargets = [\"Keep\"]\n[[lean_lib]]\nname = \"Keep\"\n[[lean_lib]]\nname = \"Foo\"\nsrcDir = \"../x\"\n[[lean_exe]]\nname = \"tool\"\nsrcDir = \"../t\"\n")?;
        let pkg = parse_lakefile_toml(&dir.0, &toml, true)?;
        let foo = pkg.libs.iter().find(|l| l.name == "Foo").unwrap();
        assert!(foo.src_dir_refused && foo.src_dir.is_none());
        let why = foo.unsupported.as_deref().unwrap_or_default();
        assert!(why.contains("must be relative and free of `..`"), "{why}");
        // The refusal keeps the raw the gate refused (upstream's recording, the control row),
        // and the executable records it the same way the library does.
        assert_eq!(foo.refused_src_dir.as_deref(), Some(Path::new("../x")), "{:?}", foo.refused_src_dir);
        let tool = pkg.exes.iter().find(|e| e.name == "tool").unwrap();
        assert!(tool.src_dir_refused && tool.src_dir.is_none());
        assert_eq!(tool.refused_src_dir.as_deref(), Some(Path::new("../t")), "{:?}", tool.refused_src_dir);
        // With no `defaultTargets`, every root target reads as selected, and the same refusal
        // fails the parse closed at `finalize_package_config` (the TOML arm of that gate).
        fs::write(&toml, "name = \"demo\"\n[[lean_lib]]\nname = \"Foo\"\nsrcDir = \"../x\"\n")?;
        let err = parse_lakefile_toml(&dir.0, &toml, true).unwrap_err().to_string();
        assert!(err.contains("(a default target)"), "{err}");
        let lf = dir.0.join("lakefile.lean");
        fs::write(&lf, "import Lake\nopen Lake DSL\npackage demo\nlean_lib Foo where\n  srcDir := myDir\n")?;
        assert!(parse_lakefile_lean(&dir.0, &lf, true).is_err(), "an UNBOUND `srcDir` name must fail the root parse: Lake refuses to load that lakefile");
        // The refused literal forms record on ROOT targets kept unselected by `Keep` - the
        // plain literal (upstream's original class, the parity control), the literal-led join
        // (recording the joined text), and the executable arm - with a resolved clean join
        // untouched beside them.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\npackage demo\n@[default_target] lean_lib Keep\nlean_lib Joined where\n  srcDir := \"src\" / \"lib\"\nlean_lib PEsc where\n  srcDir := \"..\"\nlean_lib JEsc where\n  srcDir := \"../x\" / \"y\"\nlean_exe escApp where\n  srcDir := \"..\"\n",
        )?;
        let pkg = parse_lakefile_lean(&dir.0, &lf, true)?;
        let joined = pkg.libs.iter().find(|l| l.name == "Joined").unwrap();
        assert_eq!(joined.src_dir.as_deref(), Some(Path::new("src/lib")), "a literal-led join resolves like a bound-name join: {:?}", joined.src_dir);
        assert!(!joined.src_dir_refused && joined.unsupported.is_none(), "{:?}", joined.unsupported);
        let pesc = pkg.libs.iter().find(|l| l.name == "PEsc").unwrap();
        assert!(pesc.src_dir_refused && pesc.src_dir.is_none());
        assert_eq!(pesc.refused_src_dir.as_deref(), Some(Path::new("..")), "{:?}", pesc.refused_src_dir);
        let jesc = pkg.libs.iter().find(|l| l.name == "JEsc").unwrap();
        assert!(jesc.src_dir_refused && jesc.src_dir.is_none());
        assert_eq!(jesc.refused_src_dir.as_deref(), Some(Path::new("../x/y")), "a refused literal-led join records the joined text: {:?}", jesc.refused_src_dir);
        let esc_app = pkg.exes.iter().find(|e| e.name == "escApp").unwrap();
        assert!(esc_app.src_dir_refused && esc_app.src_dir.is_none());
        assert_eq!(esc_app.refused_src_dir.as_deref(), Some(Path::new("..")), "{:?}", esc_app.refused_src_dir);
        // A BOUND name is a lakefile Lake loads and resolves - but never as the ROOT, whose
        // declaration gate refuses the referenced `def` lines themselves (they survive
        // `blank_inert_root_commands` exactly because the `srcDir` fields reference them)...
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\ndef srcRoot : FilePath := \"src\"\npackage demo\nlean_lib Foo where\n  srcDir := srcRoot\nlean_exe app where\n  srcDir := srcRoot / \"cli\"\n",
        )?;
        let err = parse_lakefile_lean(&dir.0, &lf, true).unwrap_err().to_string();
        assert!(err.contains("Unsupported top-level declaration `def srcRoot"), "a referenced column-0 `def` fails the root parse: {err}");
        // ...so binding resolution is measured on a DEPENDENCY, the bound name and the
        // bound-name-led `/`-join alike.
        let pkg = parse_lakefile_lean(&dir.0, &lf, false)?;
        let foo = pkg.libs.iter().find(|l| l.name == "Foo").unwrap();
        assert_eq!(foo.src_dir.as_deref(), Some(Path::new("src")), "{:?}", foo.src_dir);
        assert!(!foo.src_dir_refused && foo.unsupported.is_none(), "{:?}", foo.unsupported);
        let app = pkg.exes.iter().find(|e| e.name == "app").unwrap();
        assert_eq!(app.src_dir.as_deref(), Some(Path::new("src/cli")), "{:?}", app.src_dir);
        assert!(!app.src_dir_refused && app.unsupported.is_none(), "{:?}", app.unsupported);
        // A bound value the containment gate refuses fails a DEPENDENCY's parse at once:
        // `target_src_dir` records only on the root, and the root never resolves bindings, so
        // no role observes a bound-name refusal as a record.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\ndef dotsUp : FilePath := \"..\"\npackage demo\nlean_lib Esc where\n  srcDir := dotsUp\n",
        )?;
        let err = parse_lakefile_lean(&dir.0, &lf, false).unwrap_err().to_string();
        assert!(err.contains("must be relative and free of `..`"), "a bound value takes the same containment gate as a literal: {err}");
        // A NON-plain lakefile (an `open` beyond the exact `open Lake DSL` form) resolves no
        // bindings even on a dependency, so the bound name keeps failing the parse there.
        fs::write(
            &lf,
            "import Lake\nopen Lake DSL\nopen System\ndef srcRoot : FilePath := \"src\"\npackage demo\nlean_lib Foo where\n  srcDir := srcRoot\n",
        )?;
        assert!(parse_lakefile_lean(&dir.0, &lf, false).is_err(), "a non-plain lakefile must not resolve the binding");
        Ok(())
    }

    /// Issue #710: whole-project DAG resolution (`targets = &[]`, as used by `pr-verify`'s
    /// transitive `csimp` posture pass) drops CLI-excluded root modules at module granularity
    /// even when their owning library contains a tracked symlink or mixes excluded and
    /// non-excluded globs, while still pulling in any excluded module imported by a
    /// non-excluded module and failing closed on symlinked `.lean` files.
    #[test]
    #[cfg(unix)]
    fn default_empty_targets_dag_drops_cli_excluded_modules_in_libs_with_symlinks() -> Result<()> {
        let _guard = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let prev_cli = std::env::var_os(crate::splitter::CLI_EXCLUDE_ENV);
        let prev_root = std::env::var_os(crate::splitter::EXCLUDE_ROOT_ENV);
        let dir = std::env::temp_dir().join(format!(
            "turbo-dag-cli-exclude-symlink-{}-{}",
            std::process::id(),
            crate::pack::next_tmp_id()
        ));
        let res = (|| -> Result<()> {
            fs::create_dir_all(dir.join("Smoke/fixtures"))?;
            fs::create_dir_all(dir.join("Core"))?;
            let tc = fs::read_to_string(
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean/lean-toolchain"),
            )
            .unwrap_or_else(|_| "leanprover/lean4:v4.36.0\n".to_string());
            fs::write(dir.join("lean-toolchain"), tc)?;
            fs::write(
                dir.join("lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage p\n@[default_target]\nlean_lib Smoke where\n  globs := #[.submodules `Smoke, .one `Core.Kept]\n",
            )?;
            fs::write(dir.join("Core/Kept.lean"), "def kept : Nat := 1\n")?;
            fs::write(dir.join("Smoke/Unimported.lean"), "def unimp : Nat := 2\n")?;
            fs::write(dir.join("Smoke/Imported.lean"), "def impVal : Nat := 3\n")?;
            fs::write(dir.join("Smoke/fixtures/real.txt"), "x\n")?;
            std::os::unix::fs::symlink(
                "real.txt",
                dir.join("Smoke/fixtures/remappings.txt"),
            )?;

            std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, "Smoke");
            std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, &dir);
            let cfg = resolve_project_config(&dir)?;
            let dag = build_module_dag_with_trust(&cfg, &[], false)?;
            assert!(dag.nodes.contains_key("Core.Kept"), "{:?}", dag.nodes.keys());
            assert!(
                !dag.nodes.contains_key("Smoke.Unimported"),
                "CLI-excluded module in symlink-bearing lib must not seed whole-project DAG: {:?}",
                dag.nodes.keys()
            );
            assert!(!dag.nodes.contains_key("Smoke.Imported"));

            // Explicit target request still builds the library's modules.
            let explicit = build_module_dag_with_trust(&cfg, &["Smoke".to_string()], false)?;
            assert!(explicit.nodes.contains_key("Smoke.Unimported"));

            // If a non-excluded module imports an excluded module, the import walk still pulls it in.
            fs::write(
                dir.join("Core/Kept.lean"),
                "import Smoke.Imported\ndef kept : Nat := impVal\n",
            )?;
            let cfg2 = resolve_project_config(&dir)?;
            let dag2 = build_module_dag_with_trust(&cfg2, &[], false)?;
            assert!(dag2.nodes.contains_key("Smoke.Imported"));
            assert!(!dag2.nodes.contains_key("Smoke.Unimported"));

            // A symlinked `.lean` file under `Smoke/` is never trusted as excluded (fail-closed).
            std::os::unix::fs::symlink(
                "Unimported.lean",
                dir.join("Smoke/SymlinkedMod.lean"),
            )?;
            let cfg3 = resolve_project_config(&dir)?;
            let dag3 = build_module_dag_with_trust(&cfg3, &[], false)?;
            assert!(dag3.nodes.contains_key("Smoke.SymlinkedMod"));
            Ok(())
        })();
        match prev_cli {
            Some(v) => std::env::set_var(crate::splitter::CLI_EXCLUDE_ENV, v),
            None => std::env::remove_var(crate::splitter::CLI_EXCLUDE_ENV),
        }
        match prev_root {
            Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ROOT_ENV, v),
            None => std::env::remove_var(crate::splitter::EXCLUDE_ROOT_ENV),
        }
        let _ = fs::remove_dir_all(&dir);
        res
    }
    /// H-B3: the `meta if` source-import walk is memoized per process only while every directory and
    /// source it read keeps its stat signature, and never for inputs inside the stat trust window.
    #[test]
    fn source_imports_memo_is_stat_guarded() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl-srcimp-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("Sub"))?;
        fs::write(dir.join("A.lean"), "import Foo\n")?;
        fs::write(dir.join("Sub/B.lean"), "import Baz\n")?;
        let walks = || SOURCE_IMPORT_WALKS.with(|c| c.get());
        let rels = |si: &SourceImports| { let mut v: Vec<String> = si.rels.iter().filter(|r| *r != "Init").cloned().collect(); v.sort(); v };
        // Just past the trust window, so the waits follow the window instead of a fixed sleep.
        let age = || std::thread::sleep(std::time::Duration::from_nanos(crate::zygote::STAT_TRUST_WINDOW_NS as u64 + 100_000_000));
        // Fresh inputs (inside the trust window) are never memoized.
        let w0 = walks();
        SourceImports::of_packages([dir.as_path()]);
        SourceImports::of_packages([dir.as_path()]);
        assert_eq!(walks() - w0, 2, "fresh inputs must not be reused");
        age();
        // A filesystem without subsecond timestamps never trusts a signature, so the memo never
        // stores there and the reuse half of this test cannot run: skip on the memo's own predicate.
        let aged = crate::zygote::OleanFileStatSig::from_meta(&fs::metadata(dir.join("A.lean"))?);
        if !crate::module_builder::olean_stat_sig_trusted_at(&aged, crate::zygote::wall_clock_ns()) {
            let _ = fs::remove_dir_all(&dir);
            return Ok(());
        }
        let w1 = walks();
        assert_eq!(rels(&SourceImports::of_packages([dir.as_path()])), ["Baz", "Foo"]);
        assert_eq!(rels(&SourceImports::of_packages([dir.as_path()])), ["Baz", "Foo"]);
        assert_eq!(walks() - w1, 1, "unchanged aged inputs are reused");
        // An added source (its directory's mtime moves) is seen.
        fs::write(dir.join("Sub/C.lean"), "import DocGen4.Output\n")?;
        age();
        assert_eq!(rels(&SourceImports::of_packages([dir.as_path()])), ["Baz", "DocGen4/Output", "Foo"]);
        // A same-size in-place rewrite (ctime moves) is seen.
        fs::write(dir.join("A.lean"), "import Fox\n")?;
        age();
        assert_eq!(rels(&SourceImports::of_packages([dir.as_path()])), ["Baz", "DocGen4/Output", "Fox"]);
        // A removed source is seen.
        fs::remove_file(dir.join("Sub/B.lean"))?;
        age();
        assert_eq!(rels(&SourceImports::of_packages([dir.as_path()])), ["DocGen4/Output", "Fox"]);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// B02-01: the literal namespace reader returns `None` (fail closed) for any declaration body it
    /// cannot positively read field by field, including a field split before `:=` that Lake 4.36
    /// accepts (`roots\n  := #[`Hidden]` builds `Hidden`).
    #[test]
    fn lakefile_namespaces_refuse_split_or_unread_fields() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl-ns-split-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        let read = |body: &str| -> Result<Option<Vec<NamespaceClaim>>> {
            fs::write(dir.join("lakefile.lean"), format!("import Lake\nopen Lake DSL\npackage demo\ndef «x» := 1\n{body}"))?;
            Ok(lakefile_lean_import_namespaces(&dir.join("lakefile.lean")))
        };
        let ok = read("lean_lib Visible where\n  roots := #[`Hidden]\n  -- a comment\n  precompileModules := true\n")?.context("single-line fields read")?;
        assert_eq!(ok, vec![NamespaceClaim::Prefix(vec!["Hidden".into()])]);
        for split in ["lean_lib Visible where\n  roots\n    := #[`Hidden]\n", "lean_lib Visible where\n  globs\n    := #[`Hidden]\n",
            "lean_exe vis where\n  root\n    := `Hidden\n", "lean_lib Visible where\n  roots := #[`A,\n    `Hidden]\n",
            "lean_lib Visible where\n  precompileModules\n", "lean_lib Visible where\n  moreLeanArgs := #[\"-a\",\n    \"-b\"\n", "package other where\n  buildDir\n    := \"o\"\n",
            // B02-07: a second field behind a depth-0 `;` (Lake's `sepByIndentSemicolon`), a
            // column-0 continuation line, a bare or glued `package` header, a tokenized or
            // truncated import, and an attribute or qualified config type outside the known
            // set each fail closed.
            "lean_lib Visible where\n  srcDir := \"s\"; roots := #[`Hidden]\n",
            "package other where\n  srcDir := \"s\"; buildDir := \"o\"\n",
            "lean_lib Visible where\nroots := #[`Hidden]\n",
            "package\n", "package«other» where\n  buildDir := \"o\"\n",
            "import\tMathlib\nlean_lib Visible\n", "import\nMathlib\nlean_lib Visible\n",
            "@[command_elab x] def e := 1\nlean_lib Visible\n",
            "def cfg : Lake.LeanLibConfig := {}\nlean_lib Visible\n"] {
            assert!(read(split)?.is_none(), "{split}");
        }
        // The admitted column-0 shapes stay readable: a compiler-hint attribute (verso), a
        // tokenized import of an allowlisted root.
        assert!(read("@[noinline] def y := 1\nlean_lib Visible\n")?.is_some());
        assert!(read("import Lake.DSL\nlean_lib Visible\n")?.is_some());
        // A multi-line value of a field that names no module is still read.
        assert!(read("lean_lib Visible where\n  moreLeanArgs := #[\"-a\",\n    \"-b\"]\n  roots := #[`V]\n")?.is_some());
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// B02-02: a source walk that cannot inspect part of the tree is incomplete, not empty.
    #[cfg(unix)]
    #[test]
    fn source_imports_unreadable_subtree_is_incomplete() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("tl-srcimp-perm-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("Locked"))?;
        fs::write(dir.join("A.lean"), "import Foo\n")?;
        fs::write(dir.join("Locked/B.lean"), "import DocGen4\n")?;
        fs::set_permissions(dir.join("Locked"), fs::Permissions::from_mode(0o000))?;
        let denied = fs::read_dir(dir.join("Locked")).is_err();
        let si = SourceImports::of_packages([dir.as_path()]);
        fs::set_permissions(dir.join("Locked"), fs::Permissions::from_mode(0o755))?;
        if denied {
            assert!(!si.read_all, "an unreadable directory must not read as empty");
            assert!(si.may_import_package(&dir.join("nonexistent-dep"), None), "incomplete imports fail closed");
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A dangling symlink among the sources (a stale `.venv/bin/python3`, an editor's lock
    /// link) is a confirmed absence: the walk stays complete and the imports stay usable.
    #[cfg(unix)]
    #[test]
    fn source_imports_dangling_symlink_is_not_incomplete() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl-srcimp-dangle-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(&dir)?;
        // The link targets live OUTSIDE the walked root: creating one later must not move the
        // walked directory's own signature, so only the dangling entry's `None`-signature watch
        // can explain the re-read below.
        let out = std::env::temp_dir().join(format!("tl-srcimp-dangle-out-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(&out)?;
        fs::write(dir.join("A.lean"), "import Foo\n")?;
        std::os::unix::fs::symlink(out.join("missing-target"), dir.join("gone.lean"))?;
        std::os::unix::fs::symlink(out.join("missing-dir"), dir.join("gonedir"))?;
        let si = SourceImports::of_packages([dir.as_path()]);
        assert!(si.read_all, "a dangling symlink is an absence, not an unreadable source");
        assert!(!si.may_import_package(&dir.join("nonexistent-dep"), None), "complete imports stay usable");
        // The dangling entry is a watch input: its signature is `None` while it dangles, so
        // nothing is memoized over it, and a target that appears later is read, never served
        // stale from a memo that predates it.
        let age = || std::thread::sleep(std::time::Duration::from_nanos(crate::zygote::STAT_TRUST_WINDOW_NS as u64 + 100_000_000));
        age();
        let w = SOURCE_IMPORT_WALKS.with(|c| c.get());
        SourceImports::of_packages([dir.as_path()]);
        SourceImports::of_packages([dir.as_path()]);
        assert_eq!(SOURCE_IMPORT_WALKS.with(|c| c.get()) - w, 2, "a dangling entry blocks memoization");
        fs::write(out.join("missing-target"), "import NewDep\n")?;
        let si2 = SourceImports::of_packages([dir.as_path()]);
        assert!(si2.rels.contains("NewDep"), "a target that appears after the aged read is seen");
        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&out);
        Ok(())
    }

    /// B02-07: a source whose header does not parse leaves only import heads; the exact head
    /// compare misses a prebuilt module under the dependency's build tree and a guillemet
    /// claim split into pieces, but a head must never walk the whole package tree (#819: any
    /// `Lean`-headed import would meet a `Parser/Lean.lean` source stem).
    #[test]
    fn unparseable_header_heads_fall_back_to_the_package_tree() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl-srcimp-heads-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        let (src, dep) = (dir.join("src"), dir.join("dep"));
        fs::create_dir_all(&src)?;
        fs::create_dir_all(&dep)?;
        // `import all ...` does not parse as a header: only head pieces remain.
        fs::write(src.join("A.lean"), "import all Foo.Bar\n")?;
        fs::write(dep.join("lakefile.lean"), "import Lake\nopen Lake DSL\npackage dep\nlean_lib «Dep-Extra»\n")?;
        let si = SourceImports::of_packages([src.as_path()]);
        assert!(si.rels.is_empty() && !si.heads.is_empty(), "the header must not parse");
        assert!(!si.may_import_package(&dep, None), "no claim, no prebuilt: not imported");
        // A prebuilt module whose first component a head names sits on `LEAN_PATH` and counts.
        fs::create_dir_all(dep.join(".lake/build/lib/lean/Foo"))?;
        fs::write(dep.join(".lake/build/lib/lean/Foo/Bar.olean"), b"")?;
        assert!(si.may_import_package(&dep, None), "a prebuilt module the heads name counts");
        fs::remove_dir_all(dep.join(".lake"))?;
        // A guillemet claim's pieces equal no head verbatim, but meet them piece by piece.
        fs::write(src.join("B.lean"), "import all «Dep-Extra».X\n")?;
        let si2 = SourceImports::of_packages([src.as_path()]);
        assert!(si2.may_import_package(&dep, None), "a claim the heads name piece by piece counts");
        // A stale prebuilt under a directory stem the heads meet only piece-wise, with no
        // matching claim left (a renamed library), still counts: the build tree's top level
        // is read once and each entry's stem is compared piece by piece.
        fs::write(dep.join("lakefile.lean"), "import Lake\nopen Lake DSL\npackage dep\nlean_lib Other\n")?;
        fs::create_dir_all(dep.join(".lake/build/lib/lean/Dep-Extra"))?;
        fs::write(dep.join(".lake/build/lib/lean/Dep-Extra/X.olean"), b"")?;
        assert!(si2.may_import_package(&dep, None), "a directory-stem prebuilt the heads meet piece-wise counts");
        fs::remove_dir_all(dep.join(".lake"))?;
        // #819 regression: a head meeting only a stem deep in the tree -- a source file's, or
        // a prebuilt's below the build tree's top level -- is no import of the package; the
        // whole-tree fallback that read it as one is out, and the top-level read never recurses.
        let src2 = dir.join("src2");
        fs::create_dir_all(&src2)?;
        fs::write(src2.join("C.lean"), "import all Lean.Elab\n")?;
        fs::create_dir_all(dep.join("Zed/Parser"))?;
        fs::write(dep.join("Zed/Parser/Lean.lean"), "import Lean\ndef p := 1\n")?;
        fs::create_dir_all(dep.join(".lake/build/lib/lean/Zed/Parser"))?;
        fs::write(dep.join(".lake/build/lib/lean/Zed/Parser/Lean.olean"), b"")?;
        let si3 = SourceImports::of_packages([src2.as_path()]);
        assert!(!si3.heads.is_empty() && !si3.may_import_package(&dep, None), "a stem hit is not an import");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// A glob library whose every expanded module is excluded must seed EMPTY (the exclude's
    /// intent), never `None`, which would seed the whole library and re-add exactly what the
    /// exclude removed. `lib_sources_all_excluded` may read the same fixture either way: its
    /// submodule-directory arm walks the directory's real `.lean` files when it has any, and
    /// falls back to the exclude-pattern probes once it is empty, so the per-module seed list
    /// is what carries the exclude's intent wherever the two reads disagree.
    #[test]
    fn all_excluded_glob_lib_seeds_empty_not_the_whole_library() -> Result<()> {
        // Serialized and Drop-restored like the sibling exclude-env tests: the lock keeps a
        // concurrent env reader out, and the guard restores on panic too, so a failing assert
        // between set and restore cannot leak the exclude env into a sibling.
        let _env_lock = crate::pack::tests::env_test_lock()
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        struct RestoreExcludeEnv(Option<std::ffi::OsString>);
        impl Drop for RestoreExcludeEnv {
            fn drop(&mut self) {
                match self.0.take() {
                    Some(v) => std::env::set_var(crate::splitter::EXCLUDE_ENV, v),
                    None => std::env::remove_var(crate::splitter::EXCLUDE_ENV),
                }
            }
        }
        let _restore = RestoreExcludeEnv(std::env::var_os(crate::splitter::EXCLUDE_ENV));
        let dir = std::env::temp_dir().join(format!("tl-glob-excl-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join("src/Audit"))?;
        fs::write(dir.join("src/Audit.lean"), "def a := 1\n")?;
        fs::write(dir.join("src/Audit/Sub.lean"), "def s := 1\n")?;
        let mut pkg = mk_test_pkg(dir.clone());
        pkg.libs.push(mk_test_lib("Globbed", Some("src"), &[], vec![GlobSpec::AndSubmodules("Audit".into())]));
        std::env::set_var(crate::splitter::EXCLUDE_ENV, "src/Audit.lean,src/Audit/Sub.lean");
        // Every real `.lean` under `src/Audit` is excluded, so the directory walk and the
        // per-module read agree; the seeds are empty, not `None`.
        assert_eq!(lib_kept_module_seeds(&pkg, &pkg.libs[0], "app"), Some(Vec::new()), "every expanded module is excluded");
        assert!(lib_sources_all_excluded(&pkg, &pkg.libs[0]), "the walk counts every real `.lean` as excluded");
        // With the submodule directory EMPTY the walk falls back to the pattern probes, which
        // the file-exact exclude entries do not cover: the whole-library read now DISAGREES
        // with the per-module read, and the seed list staying empty (never `None`) is what
        // keeps the exclude's intent.
        fs::remove_file(dir.join("src/Audit/Sub.lean"))?;
        let seeds = lib_kept_module_seeds(&pkg, &pkg.libs[0], "app");
        let whole = lib_sources_all_excluded(&pkg, &pkg.libs[0]);
        assert_eq!(seeds, Some(Vec::new()), "the root module alone is still excluded");
        assert!(!whole, "the directory probes are not excluded, so the whole-library predicate disagrees here");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    /// The watched walk can leave `.lake/build` out (`of_packages` must neither read nor watch
    /// the build tree), while the default walk keeps it for prebuilt `.olean` probing.
    #[test]
    fn watched_walk_skips_lake_build_only_when_asked() -> Result<()> {
        let dir = std::env::temp_dir().join(format!("tl-walk-lb-{}-{}", std::process::id(), crate::pack::next_tmp_id()));
        fs::create_dir_all(dir.join(".lake/build/lib/lean"))?;
        fs::create_dir_all(dir.join(".lake/packages/dep"))?;
        fs::write(dir.join("A.lean"), "def a := 1\n")?;
        fs::write(dir.join(".lake/build/lib/lean/B.olean"), b"")?;
        fs::write(dir.join(".lake/packages/dep/C.lean"), "def c := 1\n")?;
        let walk = |skip: bool| {
            let (mut seen, mut dirs) = (Vec::new(), Vec::new());
            assert!(walk_lean_names_watched(&dir, &mut |f, _| seen.push(f.to_path_buf()), &mut Some(&mut dirs), skip));
            (seen, dirs)
        };
        let (seen, dirs) = walk(false);
        assert!(seen.iter().any(|p| p.ends_with("B.olean")), "{seen:?}");
        assert!(!seen.iter().any(|p| p.ends_with("C.lean")), "`.lake/packages` stays skipped: {seen:?}");
        assert!(dirs.iter().any(|d| d.ends_with(".lake/build/lib/lean")), "{dirs:?}");
        let (seen, dirs) = walk(true);
        assert_eq!(seen.len(), 1, "only the source remains: {seen:?}");
        assert!(!dirs.iter().any(|d| d.ends_with("build")), "{dirs:?}");
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
