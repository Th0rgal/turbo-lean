//! Multi-core CPU Typed Generator Synthesis, `<50ms` Hierarchical Counterexample Shrinking,
//! and Minimal Witness Evaluation-Trace Extraction for `turbo_fast_check` (Wave 2A Pillar 3).

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::{Duration, Instant};

/// Default wall-clock shrinking budget (`< 50 ms` guarantee, leaving headroom for serialization).
pub const DEFAULT_SHRINK_BUDGET_MS: u64 = 40;
/// Hard ceiling on shrinking budget in interactive MCP calls (`< 50 ms`).
pub const MAX_INTERACTIVE_SHRINK_BUDGET_MS: u64 = 48;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SynthesizedGeneratorInfo {
    pub param: String,
    pub lean_type: String,
    pub strategy: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EvalTraceStep {
    pub kind: String,
    pub expr: String,
    pub value: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TypedSynthFastCheckOutcome {
    pub decl_name: String,
    pub n_states: u64,
    pub threads_used: usize,
    pub violations: u64,
    pub satisfied_preconditions: u64,
    pub verified: bool,
    pub state_idx: u64,
    pub bindings: Vec<(String, String)>,
    pub lean_bindings: Vec<(String, String, String)>,
    pub lhs_value: String,
    pub rhs_value: String,
    pub witness_summary: String,
    pub shrunk: bool,
    pub shrink_steps: u32,
    pub shrink_ms: f64,
    pub search_ms: f64,
    pub eval_trace: Vec<EvalTraceStep>,
    pub synthesized_generators: Vec<SynthesizedGeneratorInfo>,
    pub local_defs_used: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SynthType {
    Nat,
    Int,
    Bool,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    USize,
    Fin(u64),
    BitVec(u32),
    Word256,
    String,
    Option(Box<SynthType>),
    List(Box<SynthType>),
    Array(Box<SynthType>),
    Prod(Box<SynthType>, Box<SynthType>),
    Sum(Box<SynthType>, Box<SynthType>),
    Except(Box<SynthType>, Box<SynthType>),
    Struct {
        name: String,
        fields: Vec<(String, SynthType)>,
    },
    Adt {
        name: String,
        ctors: Vec<SynthCtor>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SynthCtor {
    pub name: String,
    pub fields: Vec<(Option<String>, SynthType)>,
    pub is_recursive: bool,
}

impl SynthType {
    pub fn strategy_label(&self) -> String {
        match self {
            SynthType::Nat => "nat_boundary_geometric".to_string(),
            SynthType::Int => "int_signed_boundary_geometric".to_string(),
            SynthType::Bool => "bool_exhaustive".to_string(),
            SynthType::UInt8 => "uint8_modular".to_string(),
            SynthType::UInt16 => "uint16_modular".to_string(),
            SynthType::UInt32 => "uint32_modular".to_string(),
            SynthType::UInt64 => "uint64_modular".to_string(),
            SynthType::USize => "usize_modular".to_string(),
            SynthType::Fin(n) => format!("fin_bounded({n})"),
            SynthType::BitVec(w) => format!("bitvec_width({w})"),
            SynthType::Word256 => "word256_limbs".to_string(),
            SynthType::String => "string_ascii_bounded".to_string(),
            SynthType::Option(inner) => format!("option({})", inner.strategy_label()),
            SynthType::List(inner) => format!("list({})", inner.strategy_label()),
            SynthType::Array(inner) => format!("array({})", inner.strategy_label()),
            SynthType::Prod(a, b) => {
                format!("prod({},{})", a.strategy_label(), b.strategy_label())
            }
            SynthType::Sum(a, b) => format!("sum({},{})", a.strategy_label(), b.strategy_label()),
            SynthType::Except(e, a) => {
                format!("except({},{})", e.strategy_label(), a.strategy_label())
            }
            SynthType::Struct { name, fields } => {
                format!("struct({name}/{})", fields.len())
            }
            SynthType::Adt { name, ctors } => {
                format!("inductive({name}/{})", ctors.len())
            }
        }
    }

    pub fn lean_type_annotation(&self) -> String {
        match self {
            SynthType::Nat => "Nat".to_string(),
            SynthType::Int => "Int".to_string(),
            SynthType::Bool => "Bool".to_string(),
            SynthType::UInt8 => "UInt8".to_string(),
            SynthType::UInt16 => "UInt16".to_string(),
            SynthType::UInt32 => "UInt32".to_string(),
            SynthType::UInt64 => "UInt64".to_string(),
            SynthType::USize => "USize".to_string(),
            SynthType::Fin(n) => format!("Fin {n}"),
            SynthType::BitVec(w) => format!("BitVec {w}"),
            SynthType::Word256 => "Word256".to_string(),
            SynthType::String => "String".to_string(),
            SynthType::Option(t) => format!("Option ({})", t.lean_type_annotation()),
            SynthType::List(t) => format!("List ({})", t.lean_type_annotation()),
            SynthType::Array(t) => format!("Array ({})", t.lean_type_annotation()),
            SynthType::Prod(a, b) => {
                format!(
                    "({} × {})",
                    a.lean_type_annotation(),
                    b.lean_type_annotation()
                )
            }
            SynthType::Sum(a, b) => {
                format!(
                    "Sum ({}) ({})",
                    a.lean_type_annotation(),
                    b.lean_type_annotation()
                )
            }
            SynthType::Except(e, a) => {
                format!(
                    "Except ({}) ({})",
                    e.lean_type_annotation(),
                    a.lean_type_annotation()
                )
            }
            SynthType::Struct { name, .. } | SynthType::Adt { name, .. } => name.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SynthVal {
    Nat(u64),
    Int(i64),
    Bool(bool),
    UInt { bits: u32, val: u64, is_bitvec: bool, is_usize: bool },
    Fin { modulus: u64, val: u64 },
    Word256([u64; 4]),
    Str(String),
    Option(Option<Box<SynthVal>>),
    List(Vec<SynthVal>),
    Array(Vec<SynthVal>),
    Prod(Box<SynthVal>, Box<SynthVal>),
    Sum(bool, Box<SynthVal>),
    Except(bool, Box<SynthVal>),
    Struct {
        type_name: String,
        fields: Vec<(String, SynthVal)>,
    },
    Adt {
        type_name: String,
        ctor: String,
        args: Vec<SynthVal>,
    },
}

impl SynthVal {
    pub fn format_display(&self) -> String {
        match self {
            SynthVal::Nat(n) => n.to_string(),
            SynthVal::Int(i) => i.to_string(),
            SynthVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            SynthVal::UInt { val, .. } => val.to_string(),
            SynthVal::Fin { val, .. } => val.to_string(),
            SynthVal::Word256(w) => {
                if w[1] == 0 && w[2] == 0 && w[3] == 0 {
                    format!("0x{:x}", w[0])
                } else {
                    format!("0x{:016x}_{:016x}_{:016x}_{:016x}", w[3], w[2], w[1], w[0])
                }
            }
            SynthVal::Str(s) => format!("{s:?}"),
            SynthVal::Option(None) => "none".to_string(),
            SynthVal::Option(Some(v)) => format!("(some {})", v.format_display()),
            SynthVal::List(xs) => {
                let items: Vec<String> = xs.iter().map(Self::format_display).collect();
                format!("[{}]", items.join(", "))
            }
            SynthVal::Array(xs) => {
                let items: Vec<String> = xs.iter().map(Self::format_display).collect();
                format!("#[{}]", items.join(", "))
            }
            SynthVal::Prod(a, b) => format!("({}, {})", a.format_display(), b.format_display()),
            SynthVal::Sum(is_right, v) => {
                if *is_right {
                    format!("(Sum.inr {})", v.format_display())
                } else {
                    format!("(Sum.inl {})", v.format_display())
                }
            }
            SynthVal::Except(is_ok, v) => {
                if *is_ok {
                    format!("(Except.ok {})", v.format_display())
                } else {
                    format!("(Except.error {})", v.format_display())
                }
            }
            SynthVal::Struct { fields, .. } => {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| format!("{k} := {}", v.format_display()))
                    .collect();
                format!("{{ {} }}", fs.join(", "))
            }
            SynthVal::Adt {
                type_name,
                ctor,
                args,
            } => {
                if args.is_empty() {
                    format!("{type_name}.{ctor}")
                } else {
                    let a: Vec<String> = args
                        .iter()
                        .map(|x| {
                            let s = x.format_display();
                            if s.contains(' ') && !s.starts_with(['(', '[', '{', '#']) {
                                format!("({s})")
                            } else {
                                s
                            }
                        })
                        .collect();
                    format!("({type_name}.{ctor} {})", a.join(" "))
                }
            }
        }
    }

    pub fn to_lean_expr(&self, ty: &SynthType, ctx: &ModuleSynthContext) -> String {
        match (self, ty) {
            (SynthVal::Nat(n), _) => format!("({n} : Nat)"),
            (SynthVal::Int(i), _) => format!("({i} : Int)"),
            (SynthVal::Bool(b), _) => if *b { "true" } else { "false" }.to_string(),
            (
                SynthVal::UInt {
                    bits,
                    val,
                    is_bitvec,
                    is_usize,
                },
                _,
            ) => {
                if *is_bitvec {
                    format!("(BitVec.ofNat {bits} {val})")
                } else if *is_usize {
                    format!("(USize.ofNat {val})")
                } else {
                    match bits {
                        8 => format!("(UInt8.ofNat {val})"),
                        16 => format!("(UInt16.ofNat {val})"),
                        32 => format!("(UInt32.ofNat {val})"),
                        _ => format!("(UInt64.ofNat {val})"),
                    }
                }
            }
            (SynthVal::Fin { modulus, val }, _) => {
                let v = if *modulus > 0 { val % modulus } else { 0 };
                format!("(⟨{v}, by decide⟩ : Fin {modulus})")
            }
            (SynthVal::Word256(w), _) => format!(
                "Word256.mk (UInt64.ofNat 0x{:x}) (UInt64.ofNat 0x{:x}) (UInt64.ofNat 0x{:x}) (UInt64.ofNat 0x{:x})",
                w[0], w[1], w[2], w[3]
            ),
            (SynthVal::Str(s), _) => format!("{s:?}"),
            (SynthVal::Option(None), SynthType::Option(inner)) => {
                format!("(none : Option ({}))", inner.lean_type_annotation())
            }
            (SynthVal::Option(Some(v)), SynthType::Option(inner)) => {
                format!("(some {})", v.to_lean_expr(inner, ctx))
            }
            (SynthVal::List(xs), SynthType::List(inner)) => {
                if xs.is_empty() {
                    format!("([] : List ({}))", inner.lean_type_annotation())
                } else {
                    let items: Vec<String> =
                        xs.iter().map(|x| x.to_lean_expr(inner, ctx)).collect();
                    format!("[{}]", items.join(", "))
                }
            }
            (SynthVal::Array(xs), SynthType::Array(inner)) => {
                if xs.is_empty() {
                    format!("(#[] : Array ({}))", inner.lean_type_annotation())
                } else {
                    let items: Vec<String> =
                        xs.iter().map(|x| x.to_lean_expr(inner, ctx)).collect();
                    format!("#[{}]", items.join(", "))
                }
            }
            (SynthVal::Prod(a, b), SynthType::Prod(ta, tb)) => {
                format!("({}, {})", a.to_lean_expr(ta, ctx), b.to_lean_expr(tb, ctx))
            }
            (SynthVal::Sum(is_r, v), SynthType::Sum(ta, tb)) => {
                let ann = ty.lean_type_annotation();
                if *is_r {
                    format!("(Sum.inr {} : {ann})", v.to_lean_expr(tb, ctx))
                } else {
                    format!("(Sum.inl {} : {ann})", v.to_lean_expr(ta, ctx))
                }
            }
            (SynthVal::Except(is_ok, v), SynthType::Except(te, ta)) => {
                let ann = ty.lean_type_annotation();
                if *is_ok {
                    format!("(Except.ok {} : {ann})", v.to_lean_expr(ta, ctx))
                } else {
                    format!("(Except.error {} : {ann})", v.to_lean_expr(te, ctx))
                }
            }
            (
                SynthVal::Struct {
                    type_name, fields, ..
                },
                SynthType::Struct {
                    fields: ty_fields, ..
                },
            ) => {
                let mut parts = Vec::with_capacity(fields.len());
                for ((fname, fval), (_, fty)) in fields.iter().zip(ty_fields.iter()) {
                    parts.push(format!("{fname} := {}", fval.to_lean_expr(fty, ctx)));
                }
                format!("({{ {} }} : {type_name})", parts.join(", "))
            }
            (
                SynthVal::Adt {
                    type_name,
                    ctor,
                    args,
                },
                SynthType::Adt { ctors, .. },
            ) => {
                let resolved = resolve_adt_ctors(type_name, ctors, ctx);
                if let Some(c_spec) = resolved.iter().find(|c| c.name == *ctor) {
                    if args.is_empty() {
                        format!("{type_name}.{ctor}")
                    } else {
                        let rendered: Vec<String> = args
                            .iter()
                            .zip(c_spec.fields.iter())
                            .map(|(v, (_, fty))| v.to_lean_expr(fty, ctx))
                            .collect();
                        format!("({type_name}.{ctor} {})", rendered.join(" "))
                    }
                } else {
                    self.format_display()
                }
            }
            _ => self.format_display(),
        }
    }

    fn as_bool(&self) -> Option<bool> {
        match self {
            SynthVal::Bool(b) => Some(*b),
            _ => None,
        }
    }

    fn as_i128(&self) -> Option<i128> {
        match self {
            SynthVal::Nat(n) => Some(*n as i128),
            SynthVal::Int(i) => Some(*i as i128),
            SynthVal::UInt { val, .. } => Some(*val as i128),
            SynthVal::Fin { val, .. } => Some(*val as i128),
            SynthVal::Word256(w) if w[1] == 0 && w[2] == 0 && w[3] == 0 => Some(w[0] as i128),
            _ => None,
        }
    }
}

#[derive(Debug, Clone)]
pub struct LocalFuncArm {
    pub patterns: Vec<SynthPattern>,
    pub body: SynthExpr,
}

#[derive(Debug, Clone)]
pub struct LocalFuncDef {
    pub name: String,
    pub params: Vec<String>,
    pub body: Option<SynthExpr>,
    pub arms: Vec<LocalFuncArm>,
}

#[derive(Debug, Clone, Default)]
pub struct ModuleSynthContext {
    pub types: HashMap<String, SynthType>,
    pub ctor_to_adt: HashMap<String, (String, String)>,
    pub funcs: HashMap<String, LocalFuncDef>,
}

#[inline]
fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

struct DetRng {
    state: u64,
}

impl DetRng {
    fn new(seed: u64) -> Self {
        Self {
            state: splitmix64(seed),
        }
    }
    fn next_u64(&mut self) -> u64 {
        self.state = splitmix64(self.state);
        self.state
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

fn mask_bits(val: u64, bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        val
    } else {
        val & ((1u64 << bits) - 1)
    }
}

fn resolve_adt_ctors<'a>(
    name: &str,
    inline_ctors: &'a [SynthCtor],
    ctx: &'a ModuleSynthContext,
) -> &'a [SynthCtor] {
    if !inline_ctors.is_empty() {
        inline_ctors
    } else if let Some(SynthType::Adt { ctors, .. }) = ctx.types.get(name) {
        ctors.as_slice()
    } else {
        &[]
    }
}

fn synth_type_mentions_adt(ty: &SynthType, target: &str) -> bool {
    match ty {
        SynthType::Adt { name, .. } => name == target,
        SynthType::Option(inner) | SynthType::List(inner) | SynthType::Array(inner) => {
            synth_type_mentions_adt(inner, target)
        }
        SynthType::Prod(a, b) | SynthType::Sum(a, b) | SynthType::Except(a, b) => {
            synth_type_mentions_adt(a, target) || synth_type_mentions_adt(b, target)
        }
        SynthType::Struct { fields, .. } => {
            fields.iter().any(|(_, fty)| synth_type_mentions_adt(fty, target))
        }
        _ => false,
    }
}

fn substitute_adt_placeholder(ty: &mut SynthType, target: &str, replacement: &SynthType) {
    match ty {
        SynthType::Adt { name, ctors } if name == target && ctors.is_empty() => {
            *ty = replacement.clone();
        }
        SynthType::Option(inner) | SynthType::List(inner) | SynthType::Array(inner) => {
            substitute_adt_placeholder(inner, target, replacement);
        }
        SynthType::Prod(a, b) | SynthType::Sum(a, b) | SynthType::Except(a, b) => {
            substitute_adt_placeholder(a, target, replacement);
            substitute_adt_placeholder(b, target, replacement);
        }
        SynthType::Struct { fields, .. } => {
            for (_, fty) in fields {
                substitute_adt_placeholder(fty, target, replacement);
            }
        }
        _ => {}
    }
}

/// Generate a typed random/boundary value for `ty` at sample `sample_idx` (bounded depth `depth`).
pub fn synthesize_value(
    ty: &SynthType,
    ctx: &ModuleSynthContext,
    sample_idx: u64,
    param_idx: usize,
    depth: usize,
) -> Option<SynthVal> {
    let mut rng = DetRng::new(
        sample_idx
            .wrapping_mul(0x517c_c1b7_2722_0a95)
            .wrapping_add((param_idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
            .wrapping_add(depth as u64),
    );
    synthesize_value_rng(ty, ctx, sample_idx, depth, &mut rng)
}

fn synthesize_value_rng(
    ty: &SynthType,
    ctx: &ModuleSynthContext,
    sample_idx: u64,
    depth: usize,
    rng: &mut DetRng,
) -> Option<SynthVal> {
    if depth > 12 {
        return None;
    }
    let r = rng.next_u64();
    Some(match ty {
        SynthType::Nat => {
            const CORNERS: &[u64] = &[0, 1, 2, 3, 4, 5, 7, 8, 10, 15, 16, 31, 32, 63, 64, 100, 255, 256, 1000];
            if sample_idx < CORNERS.len() as u64 && depth == 0 {
                SynthVal::Nat(CORNERS[sample_idx as usize])
            } else {
                match r % 5 {
                    0 => SynthVal::Nat(CORNERS[(r as usize / 5) % CORNERS.len()]),
                    1 | 2 => SynthVal::Nat((r >> 8) % 32),
                    3 => SynthVal::Nat((r >> 8) % 512),
                    _ => SynthVal::Nat((r >> 8) % 65_536),
                }
            }
        }
        SynthType::Int => {
            const CORNERS: &[i64] = &[0, 1, -1, 2, -2, 3, -3, 5, -5, 10, -10, 16, -16, 64, -64, 127, -128, 256, -256];
            if sample_idx < CORNERS.len() as u64 && depth == 0 {
                SynthVal::Int(CORNERS[sample_idx as usize])
            } else {
                match r % 5 {
                    0 => SynthVal::Int(CORNERS[(r as usize / 5) % CORNERS.len()]),
                    1 | 2 => SynthVal::Int(((r >> 8) % 41) as i64 - 20),
                    3 => SynthVal::Int(((r >> 8) % 513) as i64 - 256),
                    _ => SynthVal::Int(((r >> 8) % 20_001) as i64 - 10_000),
                }
            }
        }
        SynthType::Bool => SynthVal::Bool((r & 1) != 0),
        SynthType::UInt8 => SynthVal::UInt {
            bits: 8,
            val: match r % 4 {
                0 => [0, 1, 2, 127, 128, 254, 255][(r as usize / 4) % 7],
                _ => (r >> 8) & 0xFF,
            },
            is_bitvec: false,
            is_usize: false,
        },
        SynthType::UInt16 => SynthVal::UInt {
            bits: 16,
            val: match r % 4 {
                0 => [0, 1, 2, 255, 256, 32767, 32768, 65535][(r as usize / 4) % 8],
                1 => (r >> 8) & 0x3F,
                _ => (r >> 8) & 0xFFFF,
            },
            is_bitvec: false,
            is_usize: false,
        },
        SynthType::UInt32 => SynthVal::UInt {
            bits: 32,
            val: match r % 4 {
                0 => [0, 1, 2, 255, 65535, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF]
                    [(r as usize / 4) % 8],
                1 => (r >> 8) & 0x3F,
                _ => (r >> 8) & 0xFFFF_FFFF,
            },
            is_bitvec: false,
            is_usize: false,
        },
        SynthType::UInt64 | SynthType::USize => SynthVal::UInt {
            bits: 64,
            val: match r % 4 {
                0 => [0, 1, 2, 255, 65535, 0xFFFF_FFFF, 0x8000_0000_0000_0000, u64::MAX]
                    [(r as usize / 4) % 8],
                1 => (r >> 8) & 0x3F,
                _ => r,
            },
            is_bitvec: false,
            is_usize: matches!(ty, SynthType::USize),
        },
        SynthType::Fin(n) => {
            let m = (*n).max(1);
            let val = if m <= 8 {
                (r >> 3) % m
            } else {
                match r % 4 {
                    0 => [0, 1, 2, m / 2, m.saturating_sub(2), m - 1][(r as usize / 4) % 6] % m,
                    _ => (r >> 8) % m,
                }
            };
            SynthVal::Fin { modulus: m, val }
        }
        SynthType::BitVec(w) => {
            let bits = (*w).clamp(1, 64);
            let max_v = if bits >= 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            let hi_bit = 1u64 << (bits - 1);
            let val = match r % 4 {
                0 => [0, 1, 2.min(max_v), hi_bit, max_v.saturating_sub(1), max_v]
                    [(r as usize / 4) % 6]
                    & max_v,
                1 => ((r >> 8) % 32) & max_v,
                _ => (r >> 8) & max_v,
            };
            SynthVal::UInt {
                bits,
                val,
                is_bitvec: true,
                is_usize: false,
            }
        }
        SynthType::Word256 => {
            let val = match r % 4 {
                0 => [
                    [0, 0, 0, 0],
                    [1, 0, 0, 0],
                    [2, 0, 0, 0],
                    [u64::MAX, 0, 0, 0],
                    [0, 0, 0, 0x8000_0000_0000_0000],
                    [u64::MAX; 4],
                ][(r as usize / 4) % 6],
                1 => [(r >> 8) % 64, 0, 0, 0],
                _ => [rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()],
            };
            SynthVal::Word256(val)
        }
        SynthType::String => {
            const SAMPLES: &[&str] = &["", "a", "b", "0", "ab", "ba", "aa", "abc", "x y", "01"];
            if (r % 3) != 0 {
                SynthVal::Str(SAMPLES[(r as usize / 3) % SAMPLES.len()].to_string())
            } else {
                let len = ((r >> 8) as usize) % 6;
                let mut s = String::with_capacity(len);
                for _ in 0..len {
                    let ch = (b'a' + (rng.next_u64() % 6) as u8) as char;
                    s.push(ch);
                }
                SynthVal::Str(s)
            }
        }
        SynthType::Option(inner) => {
            if depth >= 3 || (r % 4) == 0 {
                SynthVal::Option(None)
            } else {
                SynthVal::Option(Some(Box::new(synthesize_value_rng(
                    inner,
                    ctx,
                    sample_idx,
                    depth + 1,
                    rng,
                )?)))
            }
        }
        SynthType::List(inner) | SynthType::Array(inner) => {
            let max_len = if depth == 0 {
                6
            } else if depth == 1 {
                3
            } else {
                1
            };
            let len = if depth >= 3 {
                0
            } else {
                match r % 6 {
                    0 => 0,
                    1 => 1,
                    2 => 2.min(max_len),
                    3 => 3.min(max_len),
                    _ => ((r >> 8) as usize) % (max_len + 1),
                }
            };
            let mut items = Vec::with_capacity(len);
            for _ in 0..len {
                items.push(synthesize_value_rng(inner, ctx, sample_idx, depth + 1, rng)?);
            }
            if matches!(ty, SynthType::Array(_)) {
                SynthVal::Array(items)
            } else {
                SynthVal::List(items)
            }
        }
        SynthType::Prod(a, b) => SynthVal::Prod(
            Box::new(synthesize_value_rng(a, ctx, sample_idx, depth + 1, rng)?),
            Box::new(synthesize_value_rng(b, ctx, sample_idx, depth + 1, rng)?),
        ),
        SynthType::Sum(a, b) => {
            let right = (r & 1) != 0;
            let v = if right {
                synthesize_value_rng(b, ctx, sample_idx, depth + 1, rng)?
            } else {
                synthesize_value_rng(a, ctx, sample_idx, depth + 1, rng)?
            };
            SynthVal::Sum(right, Box::new(v))
        }
        SynthType::Except(e, a) => {
            let is_ok = (r % 3) != 0;
            let v = if is_ok {
                synthesize_value_rng(a, ctx, sample_idx, depth + 1, rng)?
            } else {
                synthesize_value_rng(e, ctx, sample_idx, depth + 1, rng)?
            };
            SynthVal::Except(is_ok, Box::new(v))
        }
        SynthType::Struct { name, fields } => {
            let mut vals = Vec::with_capacity(fields.len());
            for (fname, fty) in fields {
                vals.push((
                    fname.clone(),
                    synthesize_value_rng(fty, ctx, sample_idx, depth + 1, rng)?,
                ));
            }
            SynthVal::Struct {
                type_name: name.clone(),
                fields: vals,
            }
        }
        SynthType::Adt { name, ctors } => {
            let resolved = resolve_adt_ctors(name, ctors, ctx);
            if resolved.is_empty() {
                return None;
            }
            let eligible: Vec<&SynthCtor> = if depth >= 2 {
                resolved.iter().filter(|c| !c.is_recursive).collect()
            } else {
                resolved.iter().collect()
            };
            if eligible.is_empty() {
                return None;
            }
            let chosen = eligible[rng.next_usize(eligible.len())];
            let mut args = Vec::with_capacity(chosen.fields.len());
            for (_, fty) in &chosen.fields {
                args.push(synthesize_value_rng(fty, ctx, sample_idx, depth + 1, rng)?);
            }
            SynthVal::Adt {
                type_name: name.clone(),
                ctor: chosen.name.clone(),
                args,
            }
        }
    })
}

/// Produce prioritized shrink candidates strictly simpler than `val`.
fn shrink_candidates(val: &SynthVal, ty: &SynthType, ctx: &ModuleSynthContext) -> Vec<SynthVal> {
    let mut out = Vec::new();
    match (val, ty) {
        (SynthVal::Nat(n), _) => {
            if *n > 0 {
                out.push(SynthVal::Nat(0));
                if *n > 1 {
                    out.push(SynthVal::Nat(1));
                }
                let mut step = *n / 2;
                while step > 0 {
                    let cand = *n - step;
                    if cand > 0 && cand < *n && !out.contains(&SynthVal::Nat(cand)) {
                        out.push(SynthVal::Nat(cand));
                    }
                    step /= 2;
                }
            }
        }
        (SynthVal::Int(i), _) => {
            if *i != 0 {
                out.push(SynthVal::Int(0));
                if *i < 0 {
                    if let Some(pos) = i.checked_neg() {
                        out.push(SynthVal::Int(pos));
                    }
                }
                let half = *i / 2;
                if half != 0 && half != *i {
                    out.push(SynthVal::Int(half));
                }
                let toward_zero = if *i > 0 { *i - 1 } else { *i + 1 };
                if toward_zero != 0 && !out.contains(&SynthVal::Int(toward_zero)) {
                    out.push(SynthVal::Int(toward_zero));
                }
            }
        }
        (SynthVal::Bool(true), _) => {
            out.push(SynthVal::Bool(false));
        }
        (SynthVal::Bool(false), _) => {}
        (
            SynthVal::UInt {
                bits,
                val: n,
                is_bitvec,
                is_usize,
            },
            _,
        ) => {
            if *n > 0 {
                let mk = |v: u64| SynthVal::UInt {
                    bits: *bits,
                    val: mask_bits(v, *bits),
                    is_bitvec: *is_bitvec,
                    is_usize: *is_usize,
                };
                out.push(mk(0));
                if *n > 1 {
                    out.push(mk(1));
                }
                let mut step = *n / 2;
                while step > 0 {
                    let cand = *n - step;
                    if cand > 0 && cand < *n {
                        let c = mk(cand);
                        if !out.contains(&c) {
                            out.push(c);
                        }
                    }
                    step /= 2;
                }
            }
        }
        (SynthVal::Fin { modulus, val: n }, _) => {
            if *n > 0 {
                out.push(SynthVal::Fin {
                    modulus: *modulus,
                    val: 0,
                });
                if *n > 1 {
                    out.push(SynthVal::Fin {
                        modulus: *modulus,
                        val: 1,
                    });
                }
                let half = *n / 2;
                if half > 0 && half < *n {
                    out.push(SynthVal::Fin {
                        modulus: *modulus,
                        val: half,
                    });
                }
                if *n - 1 > 0 {
                    out.push(SynthVal::Fin {
                        modulus: *modulus,
                        val: *n - 1,
                    });
                }
            }
        }
        (SynthVal::Word256(w), _) => {
            if *w != [0, 0, 0, 0] {
                out.push(SynthVal::Word256([0, 0, 0, 0]));
                if *w != [1, 0, 0, 0] {
                    out.push(SynthVal::Word256([1, 0, 0, 0]));
                }
                if w[1] != 0 || w[2] != 0 || w[3] != 0 {
                    out.push(SynthVal::Word256([w[0], 0, 0, 0]));
                }
                if w[0] > 1 {
                    out.push(SynthVal::Word256([w[0] / 2, w[1], w[2], w[3]]));
                    out.push(SynthVal::Word256([w[0] - 1, w[1], w[2], w[3]]));
                }
            }
        }
        (SynthVal::Str(s), _) => {
            if !s.is_empty() {
                out.push(SynthVal::Str(String::new()));
                let chars: Vec<char> = s.chars().collect();
                if chars.len() >= 2 {
                    let mid = chars.len() / 2;
                    out.push(SynthVal::Str(chars[..mid].iter().collect()));
                    out.push(SynthVal::Str(chars[mid..].iter().collect()));
                }
                for i in 0..chars.len() {
                    let mut c = chars.clone();
                    c.remove(i);
                    let cand = SynthVal::Str(c.into_iter().collect());
                    if !out.contains(&cand) {
                        out.push(cand);
                    }
                }
                for i in 0..chars.len() {
                    if chars[i] > 'a' {
                        let mut c = chars.clone();
                        c[i] = 'a';
                        let cand = SynthVal::Str(c.into_iter().collect());
                        if !out.contains(&cand) {
                            out.push(cand);
                        }
                    }
                }
            }
        }
        (SynthVal::Option(Some(inner)), SynthType::Option(inner_ty)) => {
            out.push(SynthVal::Option(None));
            for sc in shrink_candidates(inner, inner_ty, ctx) {
                out.push(SynthVal::Option(Some(Box::new(sc))));
            }
        }
        (SynthVal::Option(None), _) => {}
        (SynthVal::List(xs), SynthType::List(inner_ty)) => {
            if !xs.is_empty() {
                out.push(SynthVal::List(Vec::new()));
                if xs.len() >= 2 {
                    let mid = xs.len() / 2;
                    out.push(SynthVal::List(xs[..mid].to_vec()));
                    out.push(SynthVal::List(xs[mid..].to_vec()));
                }
                for i in 0..xs.len() {
                    let mut c = xs.clone();
                    c.remove(i);
                    if !out.contains(&SynthVal::List(c.clone())) {
                        out.push(SynthVal::List(c));
                    }
                }
                for i in 0..xs.len() {
                    for sc in shrink_candidates(&xs[i], inner_ty, ctx) {
                        let mut c = xs.clone();
                        c[i] = sc;
                        out.push(SynthVal::List(c));
                    }
                }
            }
        }
        (SynthVal::Array(xs), SynthType::Array(inner_ty)) => {
            for lc in shrink_candidates(
                &SynthVal::List(xs.clone()),
                &SynthType::List(inner_ty.clone()),
                ctx,
            ) {
                if let SynthVal::List(items) = lc {
                    out.push(SynthVal::Array(items));
                }
            }
        }
        (SynthVal::Prod(a, b), SynthType::Prod(ta, tb)) => {
            for sa in shrink_candidates(a, ta, ctx) {
                out.push(SynthVal::Prod(Box::new(sa), b.clone()));
            }
            for sb in shrink_candidates(b, tb, ctx) {
                out.push(SynthVal::Prod(a.clone(), Box::new(sb)));
            }
        }
        (SynthVal::Sum(is_r, v), SynthType::Sum(ta, tb)) => {
            if *is_r {
                if let Some(def_l) = synthesize_value(ta, ctx, 0, 0, 2) {
                    out.push(SynthVal::Sum(false, Box::new(def_l)));
                }
                for sv in shrink_candidates(v, tb, ctx) {
                    out.push(SynthVal::Sum(true, Box::new(sv)));
                }
            } else {
                for sv in shrink_candidates(v, ta, ctx) {
                    out.push(SynthVal::Sum(false, Box::new(sv)));
                }
            }
        }
        (SynthVal::Except(is_ok, v), SynthType::Except(te, ta)) => {
            if *is_ok {
                for sv in shrink_candidates(v, ta, ctx) {
                    out.push(SynthVal::Except(true, Box::new(sv)));
                }
            } else {
                for sv in shrink_candidates(v, te, ctx) {
                    out.push(SynthVal::Except(false, Box::new(sv)));
                }
            }
        }
        (
            SynthVal::Struct {
                type_name, fields, ..
            },
            SynthType::Struct {
                fields: ty_fields, ..
            },
        ) => {
            for idx in 0..fields.len().min(ty_fields.len()) {
                for sf in shrink_candidates(&fields[idx].1, &ty_fields[idx].1, ctx) {
                    let mut next_fields = fields.clone();
                    next_fields[idx].1 = sf;
                    out.push(SynthVal::Struct {
                        type_name: type_name.clone(),
                        fields: next_fields,
                    });
                }
            }
        }
        (
            SynthVal::Adt {
                type_name,
                ctor,
                args,
            },
            SynthType::Adt { ctors, .. },
        ) => {
            let resolved = resolve_adt_ctors(type_name, ctors, ctx);
            if let Some(cur_idx) = resolved.iter().position(|c| c.name == *ctor) {
                let cur_spec = &resolved[cur_idx];
                // 1. Direct or container-wrapped subterms of the same recursive ADT type.
                for (arg_val, (_, arg_ty)) in args.iter().zip(cur_spec.fields.iter()) {
                    match (arg_val, arg_ty) {
                        (_, SynthType::Adt { name: an, .. }) if an == type_name => {
                            out.push(arg_val.clone());
                        }
                        (SynthVal::Option(Some(sub)), SynthType::Option(inner))
                            if matches!(inner.as_ref(), SynthType::Adt { name: an, .. } if an == type_name) =>
                        {
                            out.push((**sub).clone());
                        }
                        (SynthVal::List(xs) | SynthVal::Array(xs), SynthType::List(inner) | SynthType::Array(inner))
                            if matches!(inner.as_ref(), SynthType::Adt { name: an, .. } if an == type_name) =>
                        {
                            for item in xs {
                                out.push(item.clone());
                            }
                        }
                        _ => {}
                    }
                }
                // 2. Earlier nullary / non-recursive constructors.
                for earlier in &resolved[..cur_idx] {
                    if earlier.fields.is_empty() {
                        out.push(SynthVal::Adt {
                            type_name: type_name.clone(),
                            ctor: earlier.name.clone(),
                            args: Vec::new(),
                        });
                    }
                }
                // 3. Argument-by-argument shrinking.
                for idx in 0..args.len().min(cur_spec.fields.len()) {
                    for sa in shrink_candidates(&args[idx], &cur_spec.fields[idx].1, ctx) {
                        let mut next_args = args.clone();
                        next_args[idx] = sa;
                        out.push(SynthVal::Adt {
                            type_name: type_name.clone(),
                            ctor: ctor.clone(),
                            args: next_args,
                        });
                    }
                }
            }
        }
        _ => {}
    }
    out
}

// ============================================================================
// Rich Lean 4 Type, ADT (`structure` / `inductive`), `def`, and Expression Parser
// ============================================================================

pub fn parse_synth_type(raw: &str, ctx: &ModuleSynthContext) -> Option<SynthType> {
    let mut s = raw.trim();
    while s.starts_with('(') && s.ends_with(')') && has_outer_parens(s) {
        s = s[1..s.len() - 1].trim();
    }
    if let Some((l, r)) = split_top_level_infix(s, "×") {
        return Some(SynthType::Prod(
            Box::new(parse_synth_type(l, ctx)?),
            Box::new(parse_synth_type(r, ctx)?),
        ));
    }
    if let Some((l, r)) = split_top_level_infix(s, "⊕") {
        return Some(SynthType::Sum(
            Box::new(parse_synth_type(l, ctx)?),
            Box::new(parse_synth_type(r, ctx)?),
        ));
    }
    match s {
        "Nat" => return Some(SynthType::Nat),
        "Int" => return Some(SynthType::Int),
        "Bool" => return Some(SynthType::Bool),
        "UInt8" => return Some(SynthType::UInt8),
        "UInt16" => return Some(SynthType::UInt16),
        "UInt32" => return Some(SynthType::UInt32),
        "UInt64" => return Some(SynthType::UInt64),
        "USize" => return Some(SynthType::USize),
        "String" => return Some(SynthType::String),
        "Word256"
        | "TurboLean.FastCheck.Word256"
        | "TurboLean.FastCheckCore.Word256"
        | "LeanNative.Backend.FastCheck.Word256"
        | "UInt256" => return Some(SynthType::Word256),
        _ => {}
    }
    if let Some(ty) = ctx.types.get(s) {
        return Some(ty.clone());
    }
    if let Some(short) = s.rsplit('.').next() {
        if let Some(ty) = ctx.types.get(short) {
            return Some(ty.clone());
        }
    }
    let parts = split_top_level_app_tokens(s);
    match parts.as_slice() {
        [head, arg] if *head == "Fin" => {
            let n = arg.trim_matches(['(', ')']).parse::<u64>().ok()?;
            (n > 0).then_some(SynthType::Fin(n))
        }
        [head, arg] if *head == "BitVec" => {
            let w = arg.trim_matches(['(', ')']).parse::<u32>().ok()?;
            if w == 256 {
                Some(SynthType::Word256)
            } else if (1..=64).contains(&w) {
                Some(SynthType::BitVec(w))
            } else {
                None
            }
        }
        [head, arg] if *head == "Option" => {
            Some(SynthType::Option(Box::new(parse_synth_type(arg, ctx)?)))
        }
        [head, arg] if *head == "List" => {
            Some(SynthType::List(Box::new(parse_synth_type(arg, ctx)?)))
        }
        [head, arg] if *head == "Array" => {
            Some(SynthType::Array(Box::new(parse_synth_type(arg, ctx)?)))
        }
        [head, a, b] if *head == "Prod" => Some(SynthType::Prod(
            Box::new(parse_synth_type(a, ctx)?),
            Box::new(parse_synth_type(b, ctx)?),
        )),
        [head, a, b] if *head == "Sum" => Some(SynthType::Sum(
            Box::new(parse_synth_type(a, ctx)?),
            Box::new(parse_synth_type(b, ctx)?),
        )),
        [head, e, a] if *head == "Except" => Some(SynthType::Except(
            Box::new(parse_synth_type(e, ctx)?),
            Box::new(parse_synth_type(a, ctx)?),
        )),
        _ => None,
    }
}

fn has_outer_parens(s: &str) -> bool {
    if !(s.starts_with('(') && s.ends_with(')')) {
        return false;
    }
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => {
                depth -= 1;
                if depth == 0 && idx + ch.len_utf8() < s.len() {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

fn split_top_level_infix<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            _ if depth == 0 && s[idx..].starts_with(op) => {
                return Some((s[..idx].trim(), s[idx + op.len()..].trim()));
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_app_tokens(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start: Option<usize> = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => {
                if start.is_none() {
                    start = Some(idx);
                }
                depth += 1;
            }
            ')' | ']' | '}' | '⟩' => {
                depth -= 1;
            }
            c if c.is_whitespace() && depth == 0 => {
                if let Some(st) = start.take() {
                    out.push(&s[st..idx]);
                }
            }
            _ => {
                if start.is_none() {
                    start = Some(idx);
                }
            }
        }
    }
    if let Some(st) = start {
        out.push(&s[st..]);
    }
    out
}

fn parse_binder_groups(raw: &str) -> Vec<(Vec<String>, String)> {
    let mut groups = Vec::new();
    let bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && raw[i..].chars().next().is_some_and(char::is_whitespace) {
            i += raw[i..].chars().next().map_or(1, char::len_utf8);
        }
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'(' {
            let mut j = i + 1;
            let mut depth = 1i32;
            while j < bytes.len() && depth > 0 {
                let ch = raw[j..].chars().next().unwrap();
                match ch {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ => {}
                }
                j += ch.len_utf8();
            }
            if depth == 0 {
                let inner = raw[i + 1..j - 1].trim();
                if let Some((names_s, ty_s)) = super::split_top_level_colon(inner) {
                    let names: Vec<String> = names_s
                        .split_whitespace()
                        .map(str::to_string)
                        .filter(|n| !n.is_empty())
                        .collect();
                    if !names.is_empty() {
                        groups.push((names, ty_s.trim().to_string()));
                    }
                } else if !inner.is_empty() {
                    groups.push((Vec::new(), inner.to_string()));
                }
            }
            i = j;
        } else {
            let rest = &raw[i..];
            let tok = rest.split_whitespace().next().unwrap_or("");
            if tok.is_empty() {
                break;
            }
            groups.push((Vec::new(), tok.to_string()));
            i += tok.len();
        }
    }
    groups
}

/// Extract local `structure`, `inductive`, and pure `def`/`abbrev` declarations from `lean_src`.
pub fn parse_module_synth_context(lean_src: &str) -> ModuleSynthContext {
    let clean = crate::splitter::strip_lean_comments(lean_src);
    let mut ctx = ModuleSynthContext::default();
    let lines: Vec<&str> = clean.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        let stripped = trimmed
            .strip_prefix("public ")
            .or_else(|| trimmed.strip_prefix("private "))
            .unwrap_or(trimmed)
            .trim_start();
        if let Some(after_struct) = stripped.strip_prefix("structure ") {
            let name = after_struct
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap_or("")
                .trim();
            let mut block_lines = Vec::new();
            if let Some((_, inline_after_where)) = stripped.split_once(" where") {
                if !inline_after_where.trim().is_empty() {
                    block_lines.push(inline_after_where.trim());
                }
            }
            i += 1;
            while i < lines.len() {
                let l = lines[i];
                if l.trim().is_empty() {
                    i += 1;
                    continue;
                }
                if !l.starts_with(char::is_whitespace) {
                    break;
                }
                if l.trim_start().starts_with("deriving ") {
                    i += 1;
                    continue;
                }
                block_lines.push(l.trim());
                i += 1;
            }
            if !name.is_empty() {
                let mut fields = Vec::new();
                let mut all_ok = true;
                for raw_entry in block_lines.into_iter().flat_map(|l| l.split(';')) {
                    let entry = raw_entry.trim();
                    if entry.is_empty() || entry.starts_with("deriving ") {
                        continue;
                    }
                    let entry = entry.trim_matches(['(', ')']).trim();
                    if let Some((fnames, fty_raw)) = super::split_top_level_colon(entry) {
                        let fty_clean = fty_raw.split(":=").next().unwrap_or(fty_raw).trim();
                        if let Some(fty) = parse_synth_type(fty_clean, &ctx) {
                            for fnm in fnames.split_whitespace() {
                                fields.push((fnm.to_string(), fty.clone()));
                            }
                        } else {
                            all_ok = false;
                        }
                    }
                }
                if all_ok && !fields.is_empty() {
                    let mk_fields: Vec<(Option<String>, SynthType)> = fields
                        .iter()
                        .map(|(n, t)| (Some(n.clone()), t.clone()))
                        .collect();
                    ctx.ctor_to_adt
                        .insert(format!("{name}.mk"), (name.to_string(), "mk".to_string()));
                    ctx.types.insert(
                        name.to_string(),
                        SynthType::Struct {
                            name: name.to_string(),
                            fields,
                        },
                    );
                    let _ = mk_fields;
                }
            }
            continue;
        }
        if let Some(after_ind) = stripped.strip_prefix("inductive ") {
            let name = after_ind
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            let mut raw_arms: Vec<String> = Vec::new();
            if let Some((_, inline_after_where)) = stripped.split_once(" where") {
                for seg in inline_after_where.split('|').skip(1) {
                    raw_arms.push(seg.trim().to_string());
                }
            }
            i += 1;
            while i < lines.len() {
                let l = lines[i];
                if l.trim().is_empty() {
                    i += 1;
                    continue;
                }
                if !l.starts_with(char::is_whitespace) && !l.trim_start().starts_with('|') {
                    break;
                }
                let lt = l.trim();
                if lt.starts_with("deriving ") {
                    i += 1;
                    continue;
                }
                for seg in lt.split('|').skip(usize::from(lt.starts_with('|'))) {
                    let st = seg.trim();
                    if !st.is_empty() {
                        raw_arms.push(st.to_string());
                    }
                }
                i += 1;
            }
            if !name.is_empty() && !raw_arms.is_empty() {
                // Temporarily seed self placeholder so simple recursive fields (`Tree`) parse cleanly.
                let placeholder = SynthType::Adt {
                    name: name.clone(),
                    ctors: Vec::new(),
                };
                let mut temp_ctx = ctx.clone();
                temp_ctx.types.insert(name.clone(), placeholder);
                let mut ctors = Vec::new();
                let mut all_ok = true;
                for arm in &raw_arms {
                    let arm_head_and_binders =
                        if let Some((lhs, _ret_ty)) = super::split_top_level_colon(arm) {
                            lhs.trim()
                        } else {
                            arm.trim()
                        };
                    let mut ws = arm_head_and_binders.splitn(2, char::is_whitespace);
                    let cname = ws.next().unwrap_or("").trim().to_string();
                    let rest = ws.next().unwrap_or("").trim();
                    if cname.is_empty() {
                        all_ok = false;
                        break;
                    }
                    let mut c_fields = Vec::new();
                    let mut is_rec = false;
                    if !rest.is_empty() {
                        for (bnames, bty) in parse_binder_groups(rest) {
                            let Some(parsed_ty) = parse_synth_type(&bty, &temp_ctx) else {
                                all_ok = false;
                                break;
                            };
                            if synth_type_mentions_adt(&parsed_ty, &name) {
                                is_rec = true;
                            }
                            if bnames.is_empty() {
                                c_fields.push((None, parsed_ty));
                            } else {
                                for bn in bnames {
                                    c_fields.push((Some(bn), parsed_ty.clone()));
                                }
                            }
                        }
                    }
                    if !all_ok {
                        break;
                    }
                    ctors.push(SynthCtor {
                        name: cname,
                        fields: c_fields,
                        is_recursive: is_rec,
                    });
                }
                let has_base = ctors.iter().any(|c| !c.is_recursive);
                if all_ok && !ctors.is_empty() && has_base {
                    // Populate one level of recursive constructor metadata across both direct and
                    // container-wrapped (`List Tree`, `Option Chain`, ...) fields; deeper nesting
                    // resolves dynamically against `ctx.types` via `resolve_adt_ctors`.
                    let base_adt = SynthType::Adt {
                        name: name.clone(),
                        ctors: ctors.clone(),
                    };
                    for c in &mut ctors {
                        for (_, fty) in &mut c.fields {
                            substitute_adt_placeholder(fty, &name, &base_adt);
                        }
                        ctx.ctor_to_adt
                            .insert(format!("{name}.{}", c.name), (name.clone(), c.name.clone()));
                        ctx.ctor_to_adt
                            .entry(c.name.clone())
                            .or_insert_with(|| (name.clone(), c.name.clone()));
                    }
                    ctx.types
                        .insert(name.clone(), SynthType::Adt { name, ctors });
                }
            }
            continue;
        }
        let def_rest = stripped
            .strip_prefix("def ")
            .or_else(|| stripped.strip_prefix("abbrev "));
        if let Some(after_def) = def_rest {
            let mut chunk = String::from(after_def);
            i += 1;
            while i < lines.len() {
                let l = lines[i];
                if !l.trim().is_empty()
                    && !l.starts_with(char::is_whitespace)
                    && !l.trim_start().starts_with('|')
                {
                    break;
                }
                if l.trim_start().starts_with("termination_by")
                    || l.trim_start().starts_with("decreasing_by")
                {
                    i += 1;
                    continue;
                }
                chunk.push('\n');
                chunk.push_str(l);
                i += 1;
            }
            if let Some(fdef) = parse_local_func_def(&chunk) {
                ctx.funcs.insert(fdef.name.clone(), fdef);
            }
            continue;
        }
        i += 1;
    }
    ctx
}

// ============================================================================
// Expression AST, Pattern Matching & Trace-Recording Evaluator
// ============================================================================

#[derive(Debug, Clone)]
pub enum SynthPattern {
    Wildcard,
    Var(String),
    IntLit(i64),
    BoolLit(bool),
    Nil,
    Cons(Box<SynthPattern>, Box<SynthPattern>),
    ListLit(Vec<SynthPattern>),
    Tuple(Vec<SynthPattern>),
    OptionNone,
    OptionSome(Box<SynthPattern>),
    Ctor(String, Vec<SynthPattern>),
}

#[derive(Debug, Clone)]
pub enum SynthExpr {
    Var(String),
    NatLit(u64),
    StrLit(String),
    BoolLit(bool),
    ListLit(Vec<SynthExpr>),
    ArrayLit(Vec<SynthExpr>),
    Tuple(Vec<SynthExpr>),
    AnonCtor(Vec<SynthExpr>),
    StructLit(Vec<(String, SynthExpr)>),
    Field(Box<SynthExpr>, String),
    Unary(String, Box<SynthExpr>),
    Binary(String, Box<SynthExpr>, Box<SynthExpr>),
    App(Box<SynthExpr>, Vec<SynthExpr>),
    If(Box<SynthExpr>, Box<SynthExpr>, Box<SynthExpr>),
    Let(String, Box<SynthExpr>, Box<SynthExpr>),
    Match(Box<SynthExpr>, Vec<(SynthPattern, SynthExpr)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum STok {
    Ident(String),
    Num(u64),
    Str(String),
    LParen,
    RParen,
    LBrack,
    RBrack,
    HashLBrack,
    LBrace,
    RBrace,
    LAngle,
    RAngle,
    Comma,
    Semi,
    Colon,
    ColonEq,
    Bar,
    FatArrow,
    Dot,
    Op(String),
}

fn lex_synth(src: &str) -> Option<Vec<STok>> {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < n {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '#' && i + 1 < n && chars[i + 1] == '[' {
            out.push(STok::HashLBrack);
            i += 2;
            continue;
        }
        if c == '"' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < n {
                if chars[i] == '"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if chars[i] == '\\' && i + 1 < n {
                    i += 1;
                    match chars[i] {
                        'n' => s.push('\n'),
                        't' => s.push('\t'),
                        other => s.push(other),
                    }
                    i += 1;
                } else {
                    s.push(chars[i]);
                    i += 1;
                }
            }
            if !closed {
                return None;
            }
            out.push(STok::Str(s));
            continue;
        }
        let single = match c {
            '(' => Some(STok::LParen),
            ')' => Some(STok::RParen),
            '[' => Some(STok::LBrack),
            ']' => Some(STok::RBrack),
            '{' => Some(STok::LBrace),
            '}' => Some(STok::RBrace),
            '⟨' => Some(STok::LAngle),
            '⟩' => Some(STok::RAngle),
            ',' => Some(STok::Comma),
            ';' => Some(STok::Semi),
            '.' => Some(STok::Dot),
            _ => None,
        };
        if let Some(tok) = single {
            out.push(tok);
            i += 1;
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            if c == '0' && i + 1 < n && matches!(chars[i + 1], 'x' | 'X') {
                i += 2;
                while i < n && (chars[i].is_ascii_hexdigit() || chars[i] == '_') {
                    i += 1;
                }
                let hex: String = chars[start + 2..i].iter().filter(|&&x| x != '_').collect();
                out.push(STok::Num(u64::from_str_radix(&hex, 16).ok()?));
            } else {
                while i < n && (chars[i].is_ascii_digit() || chars[i] == '_') {
                    i += 1;
                }
                let dec: String = chars[start..i].iter().filter(|&&x| x != '_').collect();
                out.push(STok::Num(dec.parse::<u64>().ok()?));
            }
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let start = i;
            while i < n
                && (chars[i].is_alphanumeric()
                    || matches!(chars[i], '_' | '\'' | '?'))
            {
                i += 1;
            }
            out.push(STok::Ident(chars[start..i].iter().collect()));
            continue;
        }
        if i + 2 < n {
            let s3: String = chars[i..i + 3].iter().collect();
            if matches!(s3.as_str(), "&&&" | "|||" | "^^^" | "<<<" | ">>>") {
                out.push(STok::Op(s3));
                i += 3;
                continue;
            }
        }
        if i + 1 < n {
            let s2: String = chars[i..i + 2].iter().collect();
            match s2.as_str() {
                ":=" => {
                    out.push(STok::ColonEq);
                    i += 2;
                    continue;
                }
                "=>" => {
                    out.push(STok::FatArrow);
                    i += 2;
                    continue;
                }
                "::" | "++" | "&&" | "||" | "==" | "!=" | "<=" | ">=" | "->" => {
                    out.push(STok::Op(s2));
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }
        match c {
            ':' => {
                out.push(STok::Colon);
                i += 1;
            }
            '|' => {
                out.push(STok::Bar);
                i += 1;
            }
            '+' | '-' | '*' | '/' | '%' | '=' | '<' | '>' | '!' | '¬' | '≠' | '≤' | '≥' | '∧'
            | '∨' | '→' => {
                out.push(STok::Op(c.to_string()));
                i += 1;
            }
            _ => return None,
        }
    }
    Some(out)
}

struct SParser {
    toks: Vec<STok>,
    pos: usize,
}

impl SParser {
    fn new(toks: Vec<STok>) -> Self {
        Self { toks, pos: 0 }
    }
    fn peek(&self) -> Option<&STok> {
        self.toks.get(self.pos)
    }
    fn next(&mut self) -> Option<STok> {
        let t = self.toks.get(self.pos)?.clone();
        self.pos += 1;
        Some(t)
    }

    fn parse_expr(&mut self) -> Option<SynthExpr> {
        match self.peek() {
            Some(STok::Ident(k)) if k == "let" => {
                self.next();
                let Some(STok::Ident(var)) = self.next() else {
                    return None;
                };
                if matches!(self.peek(), Some(STok::Colon)) {
                    self.next();
                    while !matches!(self.peek(), Some(STok::ColonEq) | None) {
                        self.next();
                    }
                }
                if !matches!(self.next(), Some(STok::ColonEq)) {
                    return None;
                }
                let val = self.parse_let_rhs()?;
                if matches!(self.peek(), Some(STok::Semi)) {
                    self.next();
                } else if matches!(self.peek(), Some(STok::Ident(k)) if k == "in") {
                    self.next();
                }
                let body = self.parse_expr()?;
                Some(SynthExpr::Let(var, Box::new(val), Box::new(body)))
            }
            Some(STok::Ident(k)) if k == "if" => {
                self.next();
                let cond = self.parse_expr()?;
                if !matches!(self.next(), Some(STok::Ident(k)) if k == "then") {
                    return None;
                }
                let t_br = self.parse_expr()?;
                if !matches!(self.next(), Some(STok::Ident(k)) if k == "else") {
                    return None;
                }
                let e_br = self.parse_expr()?;
                Some(SynthExpr::If(Box::new(cond), Box::new(t_br), Box::new(e_br)))
            }
            Some(STok::Ident(k)) if k == "match" => {
                self.next();
                let mut scruts = vec![self.parse_binary(1)?];
                while matches!(self.peek(), Some(STok::Comma)) {
                    self.next();
                    scruts.push(self.parse_binary(1)?);
                }
                if !matches!(self.next(), Some(STok::Ident(k)) if k == "with") {
                    return None;
                }
                let scrut = if scruts.len() == 1 {
                    scruts.into_iter().next()?
                } else {
                    SynthExpr::Tuple(scruts)
                };
                let mut arms = Vec::new();
                while matches!(self.peek(), Some(STok::Bar)) {
                    self.next();
                    let mut pats = vec![self.parse_pattern()?];
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        pats.push(self.parse_pattern()?);
                    }
                    let pat = if pats.len() == 1 {
                        pats.into_iter().next()?
                    } else {
                        SynthPattern::Tuple(pats)
                    };
                    if !matches!(self.next(), Some(STok::FatArrow)) {
                        return None;
                    }
                    let rhs = self.parse_expr()?;
                    arms.push((pat, rhs));
                }
                (!arms.is_empty()).then_some(SynthExpr::Match(Box::new(scrut), arms))
            }
            _ => self.parse_binary(1),
        }
    }

    fn parse_let_rhs(&mut self) -> Option<SynthExpr> {
        // Parse expression up to `;` or `in` or another `let` when unparenthesized.
        self.parse_binary(1)
    }

    fn parse_pattern(&mut self) -> Option<SynthPattern> {
        let head = self.parse_pattern_atom()?;
        if matches!(self.peek(), Some(STok::Op(op)) if op == "::") {
            self.next();
            let tail = self.parse_pattern()?;
            return Some(SynthPattern::Cons(Box::new(head), Box::new(tail)));
        }
        if let SynthPattern::Var(ref name) | SynthPattern::Ctor(ref name, _) = head {
            if matches!(head, SynthPattern::Var(_))
                || matches!(&head, SynthPattern::Ctor(_, a) if a.is_empty())
            {
                let mut args = Vec::new();
                while self.can_start_pattern_arg() {
                    args.push(self.parse_pattern_atom()?);
                }
                if !args.is_empty() {
                    let short = name.rsplit('.').next().unwrap_or(name);
                    if short == "some" && args.len() == 1 {
                        return Some(SynthPattern::OptionSome(Box::new(
                            args.into_iter().next()?,
                        )));
                    }
                    return Some(SynthPattern::Ctor(name.clone(), args));
                }
            }
        }
        Some(head)
    }

    fn can_start_pattern_arg(&self) -> bool {
        matches!(
            self.peek(),
            Some(
                STok::Ident(_)
                    | STok::Num(_)
                    | STok::LParen
                    | STok::LBrack
                    | STok::LAngle
                    | STok::Dot
            )
        )
    }

    fn parse_pattern_atom(&mut self) -> Option<SynthPattern> {
        match self.next()? {
            STok::Dot => {
                let STok::Ident(cname) = self.next()? else {
                    return None;
                };
                if cname == "none" {
                    Some(SynthPattern::OptionNone)
                } else {
                    Some(SynthPattern::Ctor(cname, Vec::new()))
                }
            }
            STok::Ident(mut id) => {
                while matches!(self.peek(), Some(STok::Dot)) {
                    self.next();
                    let STok::Ident(seg) = self.next()? else {
                        return None;
                    };
                    id.push('.');
                    id.push_str(&seg);
                }
                match id.as_str() {
                    "_" => Some(SynthPattern::Wildcard),
                    "true" => Some(SynthPattern::BoolLit(true)),
                    "false" => Some(SynthPattern::BoolLit(false)),
                    "none" | "Option.none" => Some(SynthPattern::OptionNone),
                    "nil" | "List.nil" => Some(SynthPattern::Nil),
                    _ if id.contains('.') => Some(SynthPattern::Ctor(id, Vec::new())),
                    _ => Some(SynthPattern::Var(id)),
                }
            }
            STok::Num(n) => i64::try_from(n).ok().map(SynthPattern::IntLit),
            STok::Op(op) if op == "-" => {
                let STok::Num(n) = self.next()? else {
                    return None;
                };
                let neg = if n == (i64::MAX as u64) + 1 {
                    Some(i64::MIN)
                } else {
                    i64::try_from(n).ok()?.checked_neg()
                };
                neg.map(SynthPattern::IntLit)
            }
            STok::LBrack => {
                let mut items = Vec::new();
                if !matches!(self.peek(), Some(STok::RBrack)) {
                    items.push(self.parse_pattern()?);
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_pattern()?);
                    }
                }
                matches!(self.next(), Some(STok::RBrack)).then_some(if items.is_empty() {
                    SynthPattern::Nil
                } else {
                    SynthPattern::ListLit(items)
                })
            }
            STok::LParen | STok::LAngle => {
                let first = self.parse_pattern()?;
                if matches!(self.peek(), Some(STok::Comma)) {
                    let mut items = vec![first];
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_pattern()?);
                    }
                    self.next()?;
                    Some(SynthPattern::Tuple(items))
                } else {
                    self.next()?;
                    Some(first)
                }
            }
            _ => None,
        }
    }

    fn op_prec(op: &str) -> Option<(u8, bool)> {
        match op {
            "->" | "→" => Some((1, true)),
            "||" | "∨" => Some((2, false)),
            "&&" | "∧" => Some((3, false)),
            "=" | "==" | "!=" | "≠" | "<" | "<=" | "≤" | ">" | ">=" | "≥" => Some((4, false)),
            "::" => Some((5, true)),
            "++" => Some((6, true)),
            "|||" => Some((7, false)),
            "^^^" => Some((8, false)),
            "&&&" => Some((9, false)),
            "<<<" | ">>>" => Some((10, false)),
            "+" | "-" => Some((11, false)),
            "*" | "/" | "%" => Some((12, false)),
            _ => None,
        }
    }

    fn parse_binary(&mut self, min_prec: u8) -> Option<SynthExpr> {
        let mut lhs = self.parse_unary_or_app()?;
        while let Some(STok::Op(op)) = self.peek().cloned() {
            let Some((prec, right_assoc)) = Self::op_prec(&op) else {
                break;
            };
            if prec < min_prec {
                break;
            }
            self.next();
            let rhs = self.parse_binary(if right_assoc { prec } else { prec + 1 })?;
            lhs = SynthExpr::Binary(op, Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_unary_or_app(&mut self) -> Option<SynthExpr> {
        if let Some(STok::Op(op)) = self.peek().cloned() {
            if matches!(op.as_str(), "-" | "!" | "¬" | "~~~") {
                self.next();
                return Some(SynthExpr::Unary(op, Box::new(self.parse_unary_or_app()?)));
            }
        }
        let head = self.parse_postfix()?;
        let mut args = Vec::new();
        while self.can_start_arg() {
            args.push(self.parse_postfix()?);
        }
        Some(if args.is_empty() {
            head
        } else {
            SynthExpr::App(Box::new(head), args)
        })
    }

    fn can_start_arg(&self) -> bool {
        match self.peek() {
            Some(STok::Ident(k)) => !matches!(
                k.as_str(),
                "then" | "else" | "in" | "with" | "let" | "if" | "match"
            ),
            Some(
                STok::Num(_)
                | STok::Str(_)
                | STok::LParen
                | STok::LBrack
                | STok::HashLBrack
                | STok::LBrace
                | STok::LAngle
                | STok::Dot,
            ) => true,
            _ => false,
        }
    }

    fn parse_postfix(&mut self) -> Option<SynthExpr> {
        let mut base = self.parse_primary()?;
        while matches!(self.peek(), Some(STok::Dot)) {
            self.next();
            let field = match self.next()? {
                STok::Ident(s) => s,
                STok::Num(n) => n.to_string(),
                _ => return None,
            };
            base = SynthExpr::Field(Box::new(base), field);
        }
        Some(base)
    }

    fn parse_primary(&mut self) -> Option<SynthExpr> {
        match self.next()? {
            STok::Dot => {
                let STok::Ident(cname) = self.next()? else {
                    return None;
                };
                Some(SynthExpr::Var(format!(".{cname}")))
            }
            STok::Ident(id) => match id.as_str() {
                "true" | "True" => Some(SynthExpr::BoolLit(true)),
                "false" | "False" => Some(SynthExpr::BoolLit(false)),
                _ => Some(SynthExpr::Var(id)),
            },
            STok::Num(n) => Some(SynthExpr::NatLit(n)),
            STok::Str(s) => Some(SynthExpr::StrLit(s)),
            STok::LBrack => {
                let mut items = Vec::new();
                if !matches!(self.peek(), Some(STok::RBrack)) {
                    items.push(self.parse_expr()?);
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_expr()?);
                    }
                }
                matches!(self.next(), Some(STok::RBrack)).then_some(SynthExpr::ListLit(items))
            }
            STok::HashLBrack => {
                let mut items = Vec::new();
                if !matches!(self.peek(), Some(STok::RBrack)) {
                    items.push(self.parse_expr()?);
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_expr()?);
                    }
                }
                matches!(self.next(), Some(STok::RBrack)).then_some(SynthExpr::ArrayLit(items))
            }
            STok::LBrace => {
                let mut fields = Vec::new();
                while !matches!(self.peek(), Some(STok::RBrace) | None) {
                    let STok::Ident(fname) = self.next()? else {
                        return None;
                    };
                    if !matches!(self.next(), Some(STok::ColonEq)) {
                        return None;
                    }
                    let fval = self.parse_expr()?;
                    fields.push((fname, fval));
                    if matches!(self.peek(), Some(STok::Comma | STok::Semi)) {
                        self.next();
                    }
                }
                matches!(self.next(), Some(STok::RBrace)).then_some(SynthExpr::StructLit(fields))
            }
            STok::LAngle => {
                let mut items = Vec::new();
                if !matches!(self.peek(), Some(STok::RAngle)) {
                    items.push(self.parse_expr()?);
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_expr()?);
                    }
                }
                matches!(self.next(), Some(STok::RAngle)).then_some(SynthExpr::AnonCtor(items))
            }
            STok::LParen => {
                let first = self.parse_expr()?;
                if matches!(self.peek(), Some(STok::Colon)) {
                    // Type ascription `(e : T)`: skip type tokens up to matching `)`.
                    self.next();
                    let mut depth = 1i32;
                    while let Some(tok) = self.next() {
                        match tok {
                            STok::LParen => depth += 1,
                            STok::RParen => {
                                depth -= 1;
                                if depth == 0 {
                                    return Some(first);
                                }
                            }
                            _ => {}
                        }
                    }
                    None
                } else if matches!(self.peek(), Some(STok::Comma)) {
                    let mut items = vec![first];
                    while matches!(self.peek(), Some(STok::Comma)) {
                        self.next();
                        items.push(self.parse_expr()?);
                    }
                    matches!(self.next(), Some(STok::RParen)).then_some(SynthExpr::Tuple(items))
                } else {
                    matches!(self.next(), Some(STok::RParen)).then_some(first)
                }
            }
            _ => None,
        }
    }
}

pub fn parse_synth_expr_str(raw: &str) -> Option<SynthExpr> {
    let toks = lex_synth(raw)?;
    if toks.is_empty() {
        return None;
    }
    let mut parser = SParser::new(toks);
    let expr = parser.parse_expr()?;
    (parser.pos == parser.toks.len()).then_some(expr)
}

fn parse_local_func_def(chunk_after_def: &str) -> Option<LocalFuncDef> {
    let trimmed = chunk_after_def.trim();
    let name_end = trimmed.find(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')?;
    let name = trimmed[..name_end].trim().to_string();
    if name.is_empty() {
        return None;
    }
    let rest = trimmed[name_end..].trim();
    // Case 1: `def f (x : A) (y : B) : R := body`
    if let Some((sig, body_str)) = split_top_level_assign_str(rest) {
        let sig_before_ret = super::split_top_level_colon(sig)
            .map(|(l, _)| l)
            .unwrap_or(sig);
        let mut params = Vec::new();
        for (bnames, _) in parse_binder_groups(sig_before_ret) {
            params.extend(bnames);
        }
        let body = parse_synth_expr_str(body_str.trim())?;
        return Some(LocalFuncDef {
            name,
            params,
            body: Some(body),
            arms: Vec::new(),
        });
    }
    // Case 2: equation-compiler arms `def f : A → B\n  | pat => rhs`
    let first_bar = find_top_level_bar(rest)?;
    let sig = &rest[..first_bar];
    let sig_before_ret = super::split_top_level_colon(sig)
        .map(|(l, _)| l)
        .unwrap_or("");
    let mut fixed_params = Vec::new();
    for (bnames, _) in parse_binder_groups(sig_before_ret) {
        fixed_params.extend(bnames);
    }
    let arms_src = &rest[first_bar..];
    let toks = lex_synth(arms_src)?;
    let mut p = SParser::new(toks);
    let mut arms = Vec::new();
    while matches!(p.peek(), Some(STok::Bar)) {
        p.next();
        let mut pats = vec![p.parse_pattern()?];
        while matches!(p.peek(), Some(STok::Comma)) {
            p.next();
            pats.push(p.parse_pattern()?);
        }
        if !matches!(p.next(), Some(STok::FatArrow)) {
            return None;
        }
        let rhs = p.parse_expr()?;
        arms.push(LocalFuncArm {
            patterns: pats,
            body: rhs,
        });
    }
    if arms.is_empty() || p.pos != p.toks.len() {
        return None;
    }
    Some(LocalFuncDef {
        name,
        params: fixed_params,
        body: None,
        arms,
    })
}

fn split_top_level_assign_str(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            ':' if depth == 0 && bytes.get(idx + 1) == Some(&b'=') => {
                return Some((&s[..idx], &s[idx + 2..]));
            }
            _ => {}
        }
    }
    None
}

fn find_top_level_bar(s: &str) -> Option<usize> {
    let mut depth = 0i32;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth -= 1,
            '|' if depth == 0
                && bytes.get(idx + 1) != Some(&b'|')
                && (idx == 0 || bytes.get(idx - 1) != Some(&b'|')) =>
            {
                return Some(idx);
            }
            _ => {}
        }
    }
    None
}

fn format_pat_brief(pat: &SynthPattern) -> String {
    match pat {
        SynthPattern::Wildcard => "_".to_string(),
        SynthPattern::Var(v) => v.clone(),
        SynthPattern::IntLit(i) => i.to_string(),
        SynthPattern::BoolLit(b) => b.to_string(),
        SynthPattern::Nil => "[]".to_string(),
        SynthPattern::Cons(h, t) => format!("{} :: {}", format_pat_brief(h), format_pat_brief(t)),
        SynthPattern::ListLit(xs) => {
            let items: Vec<String> = xs.iter().map(format_pat_brief).collect();
            format!("[{}]", items.join(", "))
        }
        SynthPattern::Tuple(xs) => {
            let items: Vec<String> = xs.iter().map(format_pat_brief).collect();
            format!("({})", items.join(", "))
        }
        SynthPattern::OptionNone => "none".to_string(),
        SynthPattern::OptionSome(p) => format!("some {}", format_pat_brief(p)),
        SynthPattern::Ctor(c, args) => {
            if args.is_empty() {
                c.clone()
            } else {
                let a: Vec<String> = args.iter().map(format_pat_brief).collect();
                format!("{c} {}", a.join(" "))
            }
        }
    }
}

fn match_pattern(
    pat: &SynthPattern,
    val: &SynthVal,
    ctx: &ModuleSynthContext,
    binds: &mut HashMap<String, SynthVal>,
) -> bool {
    match pat {
        SynthPattern::Wildcard => true,
        SynthPattern::Var(v) => {
            if let Some((_, cname)) = ctx.ctor_to_adt.get(v) {
                if let SynthVal::Adt { ctor, args, .. } = val {
                    if args.is_empty() && ctor == cname {
                        return true;
                    }
                }
            }
            binds.insert(v.clone(), val.clone());
            true
        }
        SynthPattern::IntLit(n) => val.as_i128() == Some(*n as i128),
        SynthPattern::BoolLit(b) => val.as_bool() == Some(*b),
        SynthPattern::Nil => matches!(val, SynthVal::List(xs) if xs.is_empty()),
        SynthPattern::Cons(hp, tp) => {
            let SynthVal::List(xs) = val else {
                return false;
            };
            if xs.is_empty() {
                return false;
            }
            match_pattern(hp, &xs[0], ctx, binds)
                && match_pattern(tp, &SynthVal::List(xs[1..].to_vec()), ctx, binds)
        }
        SynthPattern::ListLit(ps) => {
            let SynthVal::List(xs) = val else {
                return false;
            };
            xs.len() == ps.len()
                && ps
                    .iter()
                    .zip(xs.iter())
                    .all(|(p, x)| match_pattern(p, x, ctx, binds))
        }
        SynthPattern::Tuple(ps) => match (ps.as_slice(), val) {
            ([p1, p2], SynthVal::Prod(a, b)) => {
                match_pattern(p1, a, ctx, binds) && match_pattern(p2, b, ctx, binds)
            }
            (_, SynthVal::Struct { fields, .. }) if fields.len() == ps.len() => ps
                .iter()
                .zip(fields.iter())
                .all(|(p, (_, fv))| match_pattern(p, fv, ctx, binds)),
            _ => false,
        },
        SynthPattern::OptionNone => matches!(val, SynthVal::Option(None)),
        SynthPattern::OptionSome(inner) => match val {
            SynthVal::Option(Some(v)) => match_pattern(inner, v, ctx, binds),
            _ => false,
        },
        SynthPattern::Ctor(cname, pargs) => {
            let short = cname.rsplit('.').next().unwrap_or(cname);
            match (short, val) {
                ("some", SynthVal::Option(Some(v))) if pargs.len() == 1 => {
                    match_pattern(&pargs[0], v, ctx, binds)
                }
                ("none", SynthVal::Option(None)) if pargs.is_empty() => true,
                ("inl", SynthVal::Sum(false, v)) if pargs.len() == 1 => {
                    match_pattern(&pargs[0], v, ctx, binds)
                }
                ("inr", SynthVal::Sum(true, v)) if pargs.len() == 1 => {
                    match_pattern(&pargs[0], v, ctx, binds)
                }
                ("error", SynthVal::Except(false, v)) if pargs.len() == 1 => {
                    match_pattern(&pargs[0], v, ctx, binds)
                }
                ("ok", SynthVal::Except(true, v)) if pargs.len() == 1 => {
                    match_pattern(&pargs[0], v, ctx, binds)
                }
                ("zero", _) if pargs.is_empty() => val.as_i128() == Some(0),
                ("succ", SynthVal::Nat(n)) if pargs.len() == 1 && *n > 0 => {
                    match_pattern(&pargs[0], &SynthVal::Nat(*n - 1), ctx, binds)
                }
                ("mk", SynthVal::Struct { fields, .. }) if fields.len() == pargs.len() => pargs
                    .iter()
                    .zip(fields.iter())
                    .all(|(p, (_, fv))| match_pattern(p, fv, ctx, binds)),
                (_, SynthVal::Adt { ctor, args, .. }) => {
                    ctor == short
                        && args.len() == pargs.len()
                        && pargs
                            .iter()
                            .zip(args.iter())
                            .all(|(p, a)| match_pattern(p, a, ctx, binds))
                }
                _ => false,
            }
        }
    }
}

struct EvalSession<'a> {
    ctx: &'a ModuleSynthContext,
    trace: Option<&'a mut Vec<EvalTraceStep>>,
    funcs_used: Option<&'a mut BTreeMap<String, ()>>,
}

impl<'a> EvalSession<'a> {
    fn push_trace(&mut self, kind: &str, expr: String, value: String) {
        if let Some(ref mut tr) = self.trace {
            if tr.len() < 16 {
                tr.push(EvalTraceStep {
                    kind: kind.to_string(),
                    expr,
                    value,
                });
            }
        }
    }

    fn eval(
        &mut self,
        expr: &SynthExpr,
        env: &HashMap<String, SynthVal>,
        default_ty: Option<&SynthType>,
        fuel: usize,
    ) -> Option<SynthVal> {
        if fuel == 0 {
            return None;
        }
        match expr {
            SynthExpr::BoolLit(b) => Some(SynthVal::Bool(*b)),
            SynthExpr::StrLit(s) => Some(SynthVal::Str(s.clone())),
            SynthExpr::NatLit(n) => Some(match default_ty {
                Some(SynthType::Int) => SynthVal::Int(i64::try_from(*n).ok()?),
                Some(SynthType::UInt8) => SynthVal::UInt {
                    bits: 8,
                    val: *n & 0xFF,
                    is_bitvec: false,
                    is_usize: false,
                },
                Some(SynthType::UInt16) => SynthVal::UInt {
                    bits: 16,
                    val: *n & 0xFFFF,
                    is_bitvec: false,
                    is_usize: false,
                },
                Some(SynthType::UInt32) => SynthVal::UInt {
                    bits: 32,
                    val: *n & 0xFFFF_FFFF,
                    is_bitvec: false,
                    is_usize: false,
                },
                Some(SynthType::UInt64) => SynthVal::UInt {
                    bits: 64,
                    val: *n,
                    is_bitvec: false,
                    is_usize: false,
                },
                Some(SynthType::USize) => SynthVal::UInt {
                    bits: 64,
                    val: *n,
                    is_bitvec: false,
                    is_usize: true,
                },
                Some(SynthType::BitVec(w)) => SynthVal::UInt {
                    bits: *w,
                    val: mask_bits(*n, *w),
                    is_bitvec: true,
                    is_usize: false,
                },
                Some(SynthType::Fin(m)) if *m > 0 => SynthVal::Fin {
                    modulus: *m,
                    val: *n % *m,
                },
                Some(SynthType::Word256) => SynthVal::Word256([*n, 0, 0, 0]),
                _ => SynthVal::Nat(*n),
            }),
            SynthExpr::Var(name) => {
                if let Some(v) = env.get(name) {
                    return Some(v.clone());
                }
                match name.as_str() {
                    "none" | ".none" | "Option.none" => return Some(SynthVal::Option(None)),
                    "nil" | ".nil" | "List.nil" => return Some(SynthVal::List(Vec::new())),
                    _ => {}
                }
                let lookup_key = name.strip_prefix('.').unwrap_or(name);
                if let Some((tname, cname)) = self.ctx.ctor_to_adt.get(lookup_key) {
                    if let Some(SynthType::Adt { ctors, .. }) = self.ctx.types.get(tname) {
                        if ctors.iter().any(|c| c.name == *cname && c.fields.is_empty()) {
                            return Some(SynthVal::Adt {
                                type_name: tname.clone(),
                                ctor: cname.clone(),
                                args: Vec::new(),
                            });
                        }
                    }
                }
                if let Some(fdef) = self.ctx.funcs.get(name) {
                    if fdef.params.is_empty() {
                        if let Some(ref b) = fdef.body {
                            if let Some(ref mut fu) = self.funcs_used {
                                fu.insert(fdef.name.clone(), ());
                            }
                            return self.eval(b, env, default_ty, fuel - 1);
                        }
                    }
                }
                None
            }
            SynthExpr::ListLit(items) => {
                let inner_ty = match default_ty {
                    Some(SynthType::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(self.eval(it, env, inner_ty, fuel - 1)?);
                }
                Some(SynthVal::List(out))
            }
            SynthExpr::ArrayLit(items) => {
                let inner_ty = match default_ty {
                    Some(SynthType::Array(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let mut out = Vec::with_capacity(items.len());
                for it in items {
                    out.push(self.eval(it, env, inner_ty, fuel - 1)?);
                }
                Some(SynthVal::Array(out))
            }
            SynthExpr::Tuple(items) => {
                if items.len() != 2 {
                    return None;
                }
                let (ta, tb) = match default_ty {
                    Some(SynthType::Prod(a, b)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                Some(SynthVal::Prod(
                    Box::new(self.eval(&items[0], env, ta, fuel - 1)?),
                    Box::new(self.eval(&items[1], env, tb, fuel - 1)?),
                ))
            }
            SynthExpr::AnonCtor(items) => match default_ty {
                Some(SynthType::Struct { name, fields }) if fields.len() == items.len() => {
                    let mut out = Vec::with_capacity(items.len());
                    for (it, (fnm, fty)) in items.iter().zip(fields.iter()) {
                        out.push((fnm.clone(), self.eval(it, env, Some(fty), fuel - 1)?));
                    }
                    Some(SynthVal::Struct {
                        type_name: name.clone(),
                        fields: out,
                    })
                }
                Some(SynthType::Prod(a, b)) if items.len() == 2 => Some(SynthVal::Prod(
                    Box::new(self.eval(&items[0], env, Some(a), fuel - 1)?),
                    Box::new(self.eval(&items[1], env, Some(b), fuel - 1)?),
                )),
                _ => None,
            },
            SynthExpr::StructLit(entries) => {
                let mut matched_struct: Option<(&String, &Vec<(String, SynthType)>)> = None;
                if let Some(SynthType::Struct { name, fields }) = default_ty {
                    matched_struct = Some((name, fields));
                } else {
                    let given: HashSet<&str> = entries.iter().map(|(k, _)| k.as_str()).collect();
                    for (tname, sty) in &self.ctx.types {
                        if let SynthType::Struct { fields, .. } = sty {
                            let expected: HashSet<&str> =
                                fields.iter().map(|(k, _)| k.as_str()).collect();
                            if given == expected {
                                matched_struct = Some((tname, fields));
                                break;
                            }
                        }
                    }
                }
                let (tname, ty_fields) = matched_struct?;
                let mut eval_map = HashMap::new();
                for (fname, fexpr) in entries {
                    let fty = ty_fields.iter().find(|(n, _)| n == fname).map(|(_, t)| t);
                    eval_map.insert(fname.as_str(), self.eval(fexpr, env, fty, fuel - 1)?);
                }
                let mut ordered = Vec::with_capacity(ty_fields.len());
                for (fnm, _) in ty_fields {
                    ordered.push((fnm.clone(), eval_map.remove(fnm.as_str())?));
                }
                Some(SynthVal::Struct {
                    type_name: tname.clone(),
                    fields: ordered,
                })
            }
            SynthExpr::Field(base, field) => {
                if let SynthExpr::Var(prefix) = base.as_ref() {
                    if !env.contains_key(prefix) {
                        let qname = format!("{prefix}.{field}");
                        match qname.as_str() {
                            "Option.none" => return Some(SynthVal::Option(None)),
                            "List.nil" => return Some(SynthVal::List(Vec::new())),
                            "Nat.zero" => return Some(SynthVal::Nat(0)),
                            "Int.zero" => return Some(SynthVal::Int(0)),
                            _ => {}
                        }
                        if let Some((tname, cname)) = self.ctx.ctor_to_adt.get(&qname) {
                            if let Some(SynthType::Adt { ctors, .. }) = self.ctx.types.get(tname) {
                                if ctors.iter().any(|c| c.name == *cname && c.fields.is_empty()) {
                                    return Some(SynthVal::Adt {
                                        type_name: tname.clone(),
                                        ctor: cname.clone(),
                                        args: Vec::new(),
                                    });
                                }
                            }
                        }
                    }
                }
                let bval = self.eval(base, env, None, fuel - 1)?;
                eval_projection(&bval, field)
            }
            SynthExpr::Let(var, val_e, body_e) => {
                let v = self.eval(val_e, env, None, fuel - 1)?;
                self.push_trace("let", format!("let {var}"), v.format_display());
                let mut next_env = env.clone();
                next_env.insert(var.clone(), v);
                self.eval(body_e, &next_env, default_ty, fuel - 1)
            }
            SynthExpr::If(c, t, e) => {
                let cv = self.eval(c, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                self.push_trace(
                    "branch",
                    "if_cond".to_string(),
                    format!("{cv} ({})", if cv { "then" } else { "else" }),
                );
                if cv {
                    self.eval(t, env, default_ty, fuel - 1)
                } else {
                    self.eval(e, env, default_ty, fuel - 1)
                }
            }
            SynthExpr::Match(scrut, arms) => {
                let sv = self.eval(scrut, env, None, fuel - 1)?;
                for (pat, rhs) in arms {
                    let mut binds = HashMap::new();
                    if match_pattern(pat, &sv, self.ctx, &mut binds) {
                        self.push_trace(
                            "match",
                            format!("match {}", sv.format_display()),
                            format!("| {} => ...", format_pat_brief(pat)),
                        );
                        let mut next_env = env.clone();
                        next_env.extend(binds);
                        return self.eval(rhs, &next_env, default_ty, fuel - 1);
                    }
                }
                None
            }
            SynthExpr::Unary(op, inner) => {
                let v = self.eval(inner, env, default_ty, fuel - 1)?;
                match op.as_str() {
                    "!" | "¬" => Some(SynthVal::Bool(!v.as_bool()?)),
                    "-" => match v {
                        SynthVal::Int(i) => i.checked_neg().map(SynthVal::Int),
                        SynthVal::Nat(n) => {
                            if n == (i64::MAX as u64) + 1 {
                                Some(SynthVal::Int(i64::MIN))
                            } else {
                                i64::try_from(n).ok()?.checked_neg().map(SynthVal::Int)
                            }
                        }
                        SynthVal::UInt {
                            bits,
                            val,
                            is_bitvec,
                            is_usize,
                        } => Some(SynthVal::UInt {
                            bits,
                            val: mask_bits(0u64.wrapping_sub(val), bits),
                            is_bitvec,
                            is_usize,
                        }),
                        SynthVal::Fin { modulus, val } if modulus > 0 => Some(SynthVal::Fin {
                            modulus,
                            val: (modulus - (val % modulus)) % modulus,
                        }),
                        _ => None,
                    },
                    "~~~" => match v {
                        SynthVal::UInt {
                            bits,
                            val,
                            is_bitvec,
                            is_usize,
                        } => Some(SynthVal::UInt {
                            bits,
                            val: mask_bits(!val, bits),
                            is_bitvec,
                            is_usize,
                        }),
                        _ => None,
                    },
                    _ => None,
                }
            }
            SynthExpr::Binary(op, l, r) => {
                if matches!(op.as_str(), "&&" | "∧") {
                    let lv = self.eval(l, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    if !lv {
                        return Some(SynthVal::Bool(false));
                    }
                    let rv = self.eval(r, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    return Some(SynthVal::Bool(rv));
                }
                if matches!(op.as_str(), "||" | "∨") {
                    let lv = self.eval(l, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    if lv {
                        return Some(SynthVal::Bool(true));
                    }
                    let rv = self.eval(r, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    return Some(SynthVal::Bool(rv));
                }
                if matches!(op.as_str(), "->" | "→") {
                    let lv = self.eval(l, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    if !lv {
                        return Some(SynthVal::Bool(true));
                    }
                    let rv = self.eval(r, env, Some(&SynthType::Bool), fuel - 1)?.as_bool()?;
                    return Some(SynthVal::Bool(rv));
                }
                let lv = self.eval(l, env, default_ty, fuel - 1)?;
                let hint = infer_val_type_hint(&lv).or_else(|| default_ty.cloned());
                let rv = self.eval(r, env, hint.as_ref(), fuel - 1)?;
                eval_binary_op(op, lv, rv)
            }
            SynthExpr::App(head, args) => self.eval_call(head, args, env, default_ty, fuel - 1),
        }
    }

    fn eval_call(
        &mut self,
        head: &SynthExpr,
        args: &[SynthExpr],
        env: &HashMap<String, SynthVal>,
        default_ty: Option<&SynthType>,
        fuel: usize,
    ) -> Option<SynthVal> {
        if fuel == 0 {
            return None;
        }
        // Method call syntax `x.getD d` / `xs.append ys` / `arr.push v`
        if let SynthExpr::Field(base, method) = head {
            let is_type_or_ns = matches!(base.as_ref(), SynthExpr::Var(v) if !env.contains_key(v));
            if !is_type_or_ns {
                let recv = self.eval(base, env, None, fuel)?;
                let mut vargs = Vec::with_capacity(args.len());
                for a in args {
                    vargs.push(self.eval(a, env, None, fuel)?);
                }
                return eval_method_call(recv, method, &vargs);
            }
        }

        let fname = flatten_head_name(head)?;
        let short = fname.rsplit('.').next().unwrap_or(fname.as_str());

        // Local pure `def` / `abbrev` unfolding with trace recording!
        if let Some(fdef) = self
            .ctx
            .funcs
            .get(&fname)
            .or_else(|| self.ctx.funcs.get(short))
        {
            let mut vargs = Vec::with_capacity(args.len());
            for a in args {
                vargs.push(self.eval(a, env, None, fuel)?);
            }
            if let Some(ref mut fu) = self.funcs_used {
                fu.insert(fdef.name.clone(), ());
            }
            let arg_disp: Vec<String> = vargs.iter().map(SynthVal::format_display).collect();
            if let Some(ref body) = fdef.body {
                if vargs.len() == fdef.params.len() {
                    let mut fenv = HashMap::with_capacity(vargs.len());
                    for (p, v) in fdef.params.iter().zip(vargs.into_iter()) {
                        fenv.insert(p.clone(), v);
                    }
                    let ret = self.eval(body, &fenv, default_ty, fuel)?;
                    self.push_trace(
                        "call",
                        format!("{}({})", fdef.name, arg_disp.join(", ")),
                        ret.format_display(),
                    );
                    return Some(ret);
                }
            } else if !fdef.arms.is_empty() {
                let arity = fdef.params.len() + fdef.arms[0].patterns.len();
                if vargs.len() == arity {
                    let mut base_env = HashMap::new();
                    for (p, v) in fdef.params.iter().zip(vargs.iter()) {
                        base_env.insert(p.clone(), v.clone());
                    }
                    let match_vals = &vargs[fdef.params.len()..];
                    for arm in &fdef.arms {
                        if arm.patterns.len() != match_vals.len() {
                            continue;
                        }
                        let mut binds = base_env.clone();
                        if arm
                            .patterns
                            .iter()
                            .zip(match_vals.iter())
                            .all(|(pat, mv)| match_pattern(pat, mv, self.ctx, &mut binds))
                        {
                            let ret = self.eval(&arm.body, &binds, default_ty, fuel)?;
                            self.push_trace(
                                "call",
                                format!("{}({})", fdef.name, arg_disp.join(", ")),
                                ret.format_display(),
                            );
                            return Some(ret);
                        }
                    }
                }
            }
        }

        // ADT & Struct constructors
        let lookup_ctor = fname.strip_prefix('.').unwrap_or(&fname);
        if let Some((tname, cname)) = self.ctx.ctor_to_adt.get(lookup_ctor) {
            if let Some(sty) = self.ctx.types.get(tname) {
                match sty {
                    SynthType::Struct { fields, .. } if cname == "mk" && args.len() == fields.len() => {
                        let mut out = Vec::with_capacity(args.len());
                        for (a, (fnm, fty)) in args.iter().zip(fields.iter()) {
                            out.push((fnm.clone(), self.eval(a, env, Some(fty), fuel)?));
                        }
                        return Some(SynthVal::Struct {
                            type_name: tname.clone(),
                            fields: out,
                        });
                    }
                    SynthType::Adt { ctors, .. } => {
                        if let Some(cspec) = ctors.iter().find(|c| c.name == *cname) {
                            if args.len() == cspec.fields.len() {
                                let mut out = Vec::with_capacity(args.len());
                                for (a, (_, fty)) in args.iter().zip(cspec.fields.iter()) {
                                    out.push(self.eval(a, env, Some(fty), fuel)?);
                                }
                                return Some(SynthVal::Adt {
                                    type_name: tname.clone(),
                                    ctor: cname.clone(),
                                    args: out,
                                });
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        // Standard library constructors & operations
        let mut vargs = Vec::with_capacity(args.len());
        for a in args {
            vargs.push(self.eval(a, env, None, fuel)?);
        }
        match (fname.as_str(), short, vargs.as_slice()) {
            (_, "some", [x]) => Some(SynthVal::Option(Some(Box::new(x.clone())))),
            ("Sum.inl" | ".inl", _, [x]) => Some(SynthVal::Sum(false, Box::new(x.clone()))),
            ("Sum.inr" | ".inr", _, [x]) => Some(SynthVal::Sum(true, Box::new(x.clone()))),
            ("Except.error" | ".error", _, [x]) => {
                Some(SynthVal::Except(false, Box::new(x.clone())))
            }
            ("Except.ok" | ".ok", _, [x]) => Some(SynthVal::Except(true, Box::new(x.clone()))),
            ("Nat.succ", _, [SynthVal::Nat(n)]) => Some(SynthVal::Nat(n.checked_add(1)?)),
            ("Nat.pred", _, [SynthVal::Nat(n)]) => Some(SynthVal::Nat(n.saturating_sub(1))),
            ("Nat.min" | "min", _, [a, b]) => {
                let (ia, ib) = (a.as_i128()?, b.as_i128()?);
                Some(if ia <= ib { a.clone() } else { b.clone() })
            }
            ("Nat.max" | "max", _, [a, b]) => {
                let (ia, ib) = (a.as_i128()?, b.as_i128()?);
                Some(if ia >= ib { a.clone() } else { b.clone() })
            }
            ("Int.natAbs", _, [SynthVal::Int(i)]) => Some(SynthVal::Nat(i.unsigned_abs())),
            ("List.length", _, [SynthVal::List(xs)]) => Some(SynthVal::Nat(xs.len() as u64)),
            ("List.reverse", _, [SynthVal::List(xs)]) => {
                let mut r = xs.clone();
                r.reverse();
                Some(SynthVal::List(r))
            }
            ("List.append", _, [SynthVal::List(a), SynthVal::List(b)]) => {
                let mut out = a.clone();
                out.extend(b.iter().cloned());
                Some(SynthVal::List(out))
            }
            ("List.head?", _, [SynthVal::List(xs)]) => {
                Some(SynthVal::Option(xs.first().cloned().map(Box::new)))
            }
            ("List.sum", _, [SynthVal::List(xs)]) => {
                let mut sum_nat = 0u64;
                let mut is_int = false;
                let mut sum_int = 0i64;
                for x in xs {
                    match x {
                        SynthVal::Int(i) => {
                            is_int = true;
                            sum_int = sum_int.checked_add(*i)?;
                        }
                        SynthVal::Nat(n) => {
                            sum_nat = sum_nat.checked_add(*n)?;
                            sum_int = sum_int.checked_add(i64::try_from(*n).ok()?)?;
                        }
                        _ => return None,
                    }
                }
                Some(if is_int {
                    SynthVal::Int(sum_int)
                } else {
                    SynthVal::Nat(sum_nat)
                })
            }
            ("Array.size", _, [SynthVal::Array(xs)]) => Some(SynthVal::Nat(xs.len() as u64)),
            ("Array.toList", _, [SynthVal::Array(xs)]) => Some(SynthVal::List(xs.clone())),
            ("Array.push", _, [SynthVal::Array(xs), v]) => {
                let mut out = xs.clone();
                out.push(v.clone());
                Some(SynthVal::Array(out))
            }
            ("Option.getD", _, [SynthVal::Option(opt), def_v]) => Some(match opt {
                Some(v) => (**v).clone(),
                None => def_v.clone(),
            }),
            ("Option.isSome", _, [SynthVal::Option(opt)]) => Some(SynthVal::Bool(opt.is_some())),
            ("Option.isNone", _, [SynthVal::Option(opt)]) => Some(SynthVal::Bool(opt.is_none())),
            ("String.length", _, [SynthVal::Str(s)]) => {
                Some(SynthVal::Nat(s.chars().count() as u64))
            }
            ("String.append", _, [SynthVal::Str(a), SynthVal::Str(b)]) => {
                Some(SynthVal::Str(format!("{a}{b}")))
            }
            ("BitVec.ofNat", _, [SynthVal::Nat(w), SynthVal::Nat(v)]) if (1..=64).contains(w) => {
                Some(SynthVal::UInt {
                    bits: *w as u32,
                    val: mask_bits(*v, *w as u32),
                    is_bitvec: true,
                    is_usize: false,
                })
            }
            _ => None,
        }
    }
}

fn flatten_head_name(expr: &SynthExpr) -> Option<String> {
    match expr {
        SynthExpr::Var(s) => Some(s.clone()),
        SynthExpr::Field(base, f) => Some(format!("{}.{}", flatten_head_name(base)?, f)),
        _ => None,
    }
}

fn infer_val_type_hint(v: &SynthVal) -> Option<SynthType> {
    match v {
        SynthVal::Nat(_) => Some(SynthType::Nat),
        SynthVal::Int(_) => Some(SynthType::Int),
        SynthVal::Bool(_) => Some(SynthType::Bool),
        SynthVal::UInt {
            bits,
            is_bitvec: true,
            ..
        } => Some(SynthType::BitVec(*bits)),
        SynthVal::UInt {
            is_usize: true, ..
        } => Some(SynthType::USize),
        SynthVal::UInt { bits: 8, .. } => Some(SynthType::UInt8),
        SynthVal::UInt { bits: 16, .. } => Some(SynthType::UInt16),
        SynthVal::UInt { bits: 32, .. } => Some(SynthType::UInt32),
        SynthVal::UInt { .. } => Some(SynthType::UInt64),
        SynthVal::Fin { modulus, .. } => Some(SynthType::Fin(*modulus)),
        SynthVal::Word256(_) => Some(SynthType::Word256),
        SynthVal::Str(_) => Some(SynthType::String),
        _ => None,
    }
}

fn eval_projection(base: &SynthVal, field: &str) -> Option<SynthVal> {
    match (base, field) {
        (SynthVal::Prod(a, _), "1" | "fst") => Some((**a).clone()),
        (SynthVal::Prod(_, b), "2" | "snd") => Some((**b).clone()),
        (SynthVal::Struct { fields, .. }, f) => {
            fields.iter().find(|(n, _)| n == f).map(|(_, v)| v.clone())
        }
        (SynthVal::List(xs), "length") => Some(SynthVal::Nat(xs.len() as u64)),
        (SynthVal::List(xs), "isEmpty") => Some(SynthVal::Bool(xs.is_empty())),
        (SynthVal::List(xs), "head?") => Some(SynthVal::Option(xs.first().cloned().map(Box::new))),
        (SynthVal::List(xs), "reverse") => {
            let mut r = xs.clone();
            r.reverse();
            Some(SynthVal::List(r))
        }
        (SynthVal::List(xs), "sum") => {
            let mut acc = 0u64;
            for x in xs {
                let SynthVal::Nat(n) = x else {
                    return None;
                };
                acc = acc.checked_add(*n)?;
            }
            Some(SynthVal::Nat(acc))
        }
        (SynthVal::Array(xs), "size") => Some(SynthVal::Nat(xs.len() as u64)),
        (SynthVal::Array(xs), "isEmpty") => Some(SynthVal::Bool(xs.is_empty())),
        (SynthVal::Array(xs), "toList") => Some(SynthVal::List(xs.clone())),
        (SynthVal::Option(opt), "isSome") => Some(SynthVal::Bool(opt.is_some())),
        (SynthVal::Option(opt), "isNone") => Some(SynthVal::Bool(opt.is_none())),
        (SynthVal::Str(s), "length") => Some(SynthVal::Nat(s.chars().count() as u64)),
        (SynthVal::Str(s), "isEmpty") => Some(SynthVal::Bool(s.is_empty())),
        (SynthVal::UInt { val, .. } | SynthVal::Fin { val, .. }, "val" | "toNat") => {
            Some(SynthVal::Nat(*val))
        }
        (SynthVal::Int(i), "natAbs") => Some(SynthVal::Nat(i.unsigned_abs())),
        _ => None,
    }
}

fn eval_method_call(recv: SynthVal, method: &str, args: &[SynthVal]) -> Option<SynthVal> {
    match (recv, method, args) {
        (SynthVal::Option(opt), "getD", [def_v]) => Some(match opt {
            Some(v) => *v,
            None => def_v.clone(),
        }),
        (SynthVal::List(xs), "getD", [ idx_v, def_v ]) => {
            let idx = usize::try_from(idx_v.as_i128().filter(|&i| i >= 0)?).ok()?;
            Some(xs.get(idx).cloned().unwrap_or_else(|| def_v.clone()))
        }
        (SynthVal::List(mut a), "append", [SynthVal::List(b)]) => {
            a.extend(b.iter().cloned());
            Some(SynthVal::List(a))
        }
        (SynthVal::Array(mut xs), "push", [v]) => {
            xs.push(v.clone());
            Some(SynthVal::Array(xs))
        }
        (SynthVal::Array(xs), "getD", [idx_v, def_v]) => {
            let idx = usize::try_from(idx_v.as_i128().filter(|&i| i >= 0)?).ok()?;
            Some(xs.get(idx).cloned().unwrap_or_else(|| def_v.clone()))
        }
        _ => None,
    }
}

fn eval_binary_op(op: &str, l: SynthVal, r: SynthVal) -> Option<SynthVal> {
    match op {
        "=" | "==" => Some(SynthVal::Bool(vals_equal(&l, &r))),
        "!=" | "≠" => Some(SynthVal::Bool(!vals_equal(&l, &r))),
        "::" => {
            let SynthVal::List(mut tail) = r else {
                return None;
            };
            let mut out = Vec::with_capacity(tail.len() + 1);
            out.push(l);
            out.append(&mut tail);
            Some(SynthVal::List(out))
        }
        "++" => match (l, r) {
            (SynthVal::List(mut a), SynthVal::List(b)) => {
                a.extend(b);
                Some(SynthVal::List(a))
            }
            (SynthVal::Array(mut a), SynthVal::Array(b)) => {
                a.extend(b);
                Some(SynthVal::Array(a))
            }
            (SynthVal::Str(a), SynthVal::Str(b)) => Some(SynthVal::Str(format!("{a}{b}"))),
            _ => None,
        },
        "<" | "<=" | "≤" | ">" | ">=" | "≥" => {
            let cmp = match (&l, &r) {
                (SynthVal::Str(a), SynthVal::Str(b)) => a.cmp(b),
                _ => l.as_i128()?.cmp(&r.as_i128()?),
            };
            let res = match op {
                "<" => cmp.is_lt(),
                "<=" | "≤" => cmp.is_le(),
                ">" => cmp.is_gt(),
                _ => cmp.is_ge(),
            };
            Some(SynthVal::Bool(res))
        }
        "+" | "-" | "*" | "/" | "%" => eval_arith_op(op, l, r),
        "&&&" | "|||" | "^^^" | "<<<" | ">>>" => eval_bit_op(op, l, r),
        _ => None,
    }
}

fn vals_equal(a: &SynthVal, b: &SynthVal) -> bool {
    match (a, b) {
        (SynthVal::Nat(x), SynthVal::UInt { val: y, .. })
        | (SynthVal::UInt { val: y, .. }, SynthVal::Nat(x)) => x == y,
        (SynthVal::Int(x), SynthVal::Nat(y)) | (SynthVal::Nat(y), SynthVal::Int(x)) => {
            (*x as i128) == (*y as i128)
        }
        _ => a == b,
    }
}

fn eval_arith_op(op: &str, l: SynthVal, r: SynthVal) -> Option<SynthVal> {
    match (l, r) {
        (SynthVal::Nat(a), SynthVal::Nat(b)) => match op {
            "+" => a.checked_add(b).map(SynthVal::Nat),
            "-" => Some(SynthVal::Nat(a.saturating_sub(b))),
            "*" => a.checked_mul(b).map(SynthVal::Nat),
            "/" => Some(SynthVal::Nat(if b == 0 { 0 } else { a / b })),
            "%" => Some(SynthVal::Nat(if b == 0 { a } else { a % b })),
            _ => None,
        },
        (SynthVal::Int(a), SynthVal::Int(b)) => match op {
            "+" => a.checked_add(b).map(SynthVal::Int),
            "-" => a.checked_sub(b).map(SynthVal::Int),
            "*" => a.checked_mul(b).map(SynthVal::Int),
            "/" => {
                if b == 0 {
                    Some(SynthVal::Int(0))
                } else {
                    a.checked_div_euclid(b).map(SynthVal::Int)
                }
            }
            "%" => {
                if b == 0 {
                    Some(SynthVal::Int(a))
                } else {
                    a.checked_rem_euclid(b).map(SynthVal::Int)
                }
            }
            _ => None,
        },
        (SynthVal::Int(a), SynthVal::Nat(b)) => {
            eval_arith_op(op, SynthVal::Int(a), SynthVal::Int(i64::try_from(b).ok()?))
        }
        (SynthVal::Nat(a), SynthVal::Int(b)) => {
            eval_arith_op(op, SynthVal::Int(i64::try_from(a).ok()?), SynthVal::Int(b))
        }
        (
            SynthVal::UInt {
                bits,
                val: a,
                is_bitvec,
                is_usize,
            },
             other,
        ) => {
            let b = match other {
                SynthVal::UInt { val, .. } | SynthVal::Nat(val) => mask_bits(val, bits),
                _ => return None,
            };
            let v = match op {
                "+" => a.wrapping_add(b),
                "-" => a.wrapping_sub(b),
                "*" => a.wrapping_mul(b),
                "/" => if b == 0 { 0 } else { a / b },
                "%" => if b == 0 { a } else { a % b },
                _ => return None,
            };
            Some(SynthVal::UInt {
                bits,
                val: mask_bits(v, bits),
                is_bitvec,
                is_usize,
            })
        }
        (
            SynthVal::Fin { modulus: m1, val: a },
            SynthVal::Fin { modulus: m2, val: b },
        ) if m1 == m2 && m1 > 0 => {
            let m128 = m1 as u128;
            let a128 = (a % m1) as u128;
            let b128 = (b % m1) as u128;
            let v = match op {
                "+" => ((a128 + b128) % m128) as u64,
                "-" => ((a128 + m128 - b128) % m128) as u64,
                "*" => ((a128 * b128) % m128) as u64,
                "/" => {
                    if b128 == 0 {
                        0
                    } else {
                        ((a128 / b128) % m128) as u64
                    }
                }
                "%" => {
                    if b128 == 0 {
                        a128 as u64
                    } else {
                        ((a128 % b128) % m128) as u64
                    }
                }
                _ => return None,
            };
            Some(SynthVal::Fin {
                modulus: m1,
                val: v,
            })
        }
        (SynthVal::Fin { modulus, val: a }, SynthVal::Nat(b)) if modulus > 0 => eval_arith_op(
            op,
            SynthVal::Fin { modulus, val: a },
            SynthVal::Fin {
                modulus,
                val: b % modulus,
            },
        ),
        _ => None,
    }
}

fn eval_bit_op(op: &str, l: SynthVal, r: SynthVal) -> Option<SynthVal> {
    match l {
        SynthVal::UInt {
            bits,
            val: a,
            is_bitvec,
            is_usize,
        } => {
            let b = match r {
                SynthVal::UInt { val, .. } | SynthVal::Nat(val) => val,
                _ => return None,
            };
            let w = bits.clamp(1, 64);
            let v = match op {
                "&&&" => a & b,
                "|||" => a | b,
                "^^^" => a ^ b,
                "<<<" => {
                    if is_bitvec {
                        if b >= w as u64 {
                            0
                        } else {
                            a.wrapping_shl(b as u32)
                        }
                    } else {
                        a.wrapping_shl((b % (w as u64)) as u32)
                    }
                }
                ">>>" => {
                    if is_bitvec {
                        if b >= w as u64 {
                            0
                        } else {
                            a.wrapping_shr(b as u32)
                        }
                    } else {
                        a.wrapping_shr((b % (w as u64)) as u32)
                    }
                }
                _ => return None,
            };
            Some(SynthVal::UInt {
                bits,
                val: mask_bits(v, bits),
                is_bitvec,
                is_usize,
            })
        }
        SynthVal::Nat(a) => {
            let SynthVal::Nat(b) = r else {
                return None;
            };
            match op {
                "&&&" => Some(SynthVal::Nat(a & b)),
                "|||" => Some(SynthVal::Nat(a | b)),
                "^^^" => Some(SynthVal::Nat(a ^ b)),
                "<<<" if b < 60 => a.checked_shl(b as u32).map(SynthVal::Nat),
                ">>>" => Some(SynthVal::Nat(if b >= 64 { 0 } else { a >> (b as u32) })),
                _ => None,
            }
        }
        _ => None,
    }
}

// ============================================================================
// Multi-Core Parallel Search + `<50ms` Hierarchical Shrinking + Trace Extraction
// ============================================================================

struct PreparedSynthProp {
    params: Vec<(String, String, SynthType)>,
    hyps: Vec<(String, SynthExpr)>,
    lhs_src: String,
    rhs_src: String,
    lhs_ast: SynthExpr,
    rhs_ast: SynthExpr,
    is_ne: bool,
}

#[derive(Clone)]
enum EvalOutcome {
    PreconditionSkipped,
    Satisfied,
    Violated {
        lhs_val: SynthVal,
        rhs_val: SynthVal,
    },
}

fn eval_prepared(
    prop: &PreparedSynthProp,
    ctx: &ModuleSynthContext,
    vals: &[SynthVal],
    mut trace_opt: Option<&mut Vec<EvalTraceStep>>,
    mut funcs_opt: Option<&mut BTreeMap<String, ()>>,
) -> Option<EvalOutcome> {
    let mut env = HashMap::with_capacity(prop.params.len());
    for ((name, _, _), val) in prop.params.iter().zip(vals.iter()) {
        env.insert(name.clone(), val.clone());
    }
    if let Some(ref mut tr) = trace_opt {
        for ((name, _, _), val) in prop.params.iter().zip(vals.iter()) {
            if tr.len() < 16 {
                tr.push(EvalTraceStep {
                    kind: "param".to_string(),
                    expr: name.clone(),
                    value: val.format_display(),
                });
            }
        }
    }
    for (h_src, h_ast) in &prop.hyps {
        let mut sess = EvalSession {
            ctx,
            trace: trace_opt.as_deref_mut(),
            funcs_used: funcs_opt.as_deref_mut(),
        };
        let hv = sess
            .eval(h_ast, &env, Some(&SynthType::Bool), 32)?
            .as_bool()?;
        if !hv {
            return Some(EvalOutcome::PreconditionSkipped);
        }
        if let Some(ref mut tr) = trace_opt {
            if tr.len() < 16 {
                tr.push(EvalTraceStep {
                    kind: "precondition".to_string(),
                    expr: h_src.clone(),
                    value: "true".to_string(),
                });
            }
        }
    }
    let lv = {
        let mut sess = EvalSession {
            ctx,
            trace: trace_opt.as_deref_mut(),
            funcs_used: funcs_opt.as_deref_mut(),
        };
        sess.eval(&prop.lhs_ast, &env, None, 32)?
    };
    let hint = infer_val_type_hint(&lv);
    let rv = {
        let mut sess = EvalSession {
            ctx,
            trace: trace_opt.as_deref_mut(),
            funcs_used: funcs_opt,
        };
        sess.eval(&prop.rhs_ast, &env, hint.as_ref(), 32)?
    };
    let eq = vals_equal(&lv, &rv);
    let holds = if prop.is_ne { !eq } else { eq };
    if let Some(tr) = trace_opt {
        tr.push(EvalTraceStep {
            kind: "lhs".to_string(),
            expr: prop.lhs_src.clone(),
            value: lv.format_display(),
        });
        tr.push(EvalTraceStep {
            kind: "rhs".to_string(),
            expr: prop.rhs_src.clone(),
            value: rv.format_display(),
        });
    }
    if holds {
        Some(EvalOutcome::Satisfied)
    } else {
        Some(EvalOutcome::Violated {
            lhs_val: lv,
            rhs_val: rv,
        })
    }
}

/// Run multi-core CPU typed property search + `<50ms` counterexample shrinking + trace synthesis.
/// Wrapped in `catch_unwind` so malformed/adversarial inputs never crash the MCP server.
pub fn run_typed_synth_fastcheck(
    lean_src: &str,
    decl_name: &str,
    binders: &[(Vec<String>, String)],
    prop_str: &str,
    n_states: u64,
    shrink_budget_ms: u64,
) -> Option<TypedSynthFastCheckOutcome> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_typed_synth_fastcheck_inner(
            lean_src,
            decl_name,
            binders,
            prop_str,
            n_states,
            shrink_budget_ms,
        )
    }))
    .ok()
    .flatten()
}

fn run_typed_synth_fastcheck_inner(
    lean_src: &str,
    decl_name: &str,
    binders: &[(Vec<String>, String)],
    prop_str: &str,
    n_states: u64,
    shrink_budget_ms: u64,
) -> Option<TypedSynthFastCheckOutcome> {
    let search_t0 = Instant::now();
    let ctx = parse_module_synth_context(lean_src);
    let mut params: Vec<(String, String, SynthType)> = Vec::new();
    let mut hyps: Vec<(String, SynthExpr)> = Vec::new();

    for (names, ty_raw) in binders {
        if let Some(sty) = parse_synth_type(ty_raw, &ctx) {
            for nm in names {
                params.push((nm.clone(), ty_raw.trim().to_string(), sty.clone()));
            }
        } else {
            let h_ast = parse_synth_expr_str(ty_raw.trim())?;
            hyps.push((ty_raw.trim().to_string(), h_ast));
        }
    }
    if params.is_empty() {
        return None;
    }

    let imp_segs = super::split_top_level_implications(prop_str);
    let conclusion = imp_segs.last()?.trim();
    for pre in &imp_segs[..imp_segs.len().saturating_sub(1)] {
        let stripped = super::strip_hypothesis_binder_name(pre);
        let h_ast = parse_synth_expr_str(stripped)?;
        hyps.push((stripped.to_string(), h_ast));
    }

    let (lhs_src, rhs_src, is_ne) = if let Some((l, r, ne)) = super::split_top_level_eq(conclusion)
    {
        (l, r, ne)
    } else {
        (conclusion.to_string(), "true".to_string(), false)
    };
    let lhs_ast = parse_synth_expr_str(&lhs_src)?;
    let rhs_ast = parse_synth_expr_str(&rhs_src)?;

    let prepared = PreparedSynthProp {
        params,
        hyps,
        lhs_src,
        rhs_src,
        lhs_ast,
        rhs_ast,
        is_ne,
    };

    let synthesized_generators: Vec<SynthesizedGeneratorInfo> = prepared
        .params
        .iter()
        .map(|(nm, lty, sty)| SynthesizedGeneratorInfo {
            param: nm.clone(),
            lean_type: lty.clone(),
            strategy: sty.strategy_label(),
        })
        .collect();

    let eff_states = n_states.clamp(64, 65_536);
    // Probe 0: sanity-check that our synthesizer & evaluator handle this AST without abstaining (`None`).
    let mut probe0 = Vec::with_capacity(prepared.params.len());
    for (pi, (_, _, sty)) in prepared.params.iter().enumerate() {
        probe0.push(synthesize_value(sty, &ctx, 0, pi, 0)?);
    }
    eval_prepared(&prepared, &ctx, &probe0, None, None)?;

    let hw_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .clamp(1, 8);
    let threads_used = if eff_states >= 256 {
        hw_threads.min((eff_states as usize / 64).max(1))
    } else {
        1
    };

    let sample_at = |idx: u64| -> Option<Vec<SynthVal>> {
        let mut vals = Vec::with_capacity(prepared.params.len());
        for (pi, (_, _, sty)) in prepared.params.iter().enumerate() {
            vals.push(synthesize_value(sty, &ctx, idx, pi, 0)?);
        }
        // Inject pairwise diagonal probes every 16th sample so `x == y` corner bugs are caught immediately!
        if prepared.params.len() >= 2 && (idx % 16) == 15 {
            for j in 1..prepared.params.len() {
                if prepared.params[j].2 == prepared.params[0].2 {
                    vals[j] = vals[0].clone();
                }
            }
        }
        Some(vals)
    };

    #[derive(Default)]
    struct ChunkResult {
        violations: u64,
        satisfied_pre: u64,
        abstained: bool,
        min_hit: Option<(u64, Vec<SynthVal>, SynthVal, SynthVal)>,
    }

    let eval_range = |start: u64, end: u64| -> ChunkResult {
        let mut cr = ChunkResult::default();
        for idx in start..end {
            let Some(vals) = sample_at(idx) else {
                cr.abstained = true;
                return cr;
            };
            match eval_prepared(&prepared, &ctx, &vals, None, None) {
                None => {
                    cr.abstained = true;
                    return cr;
                }
                Some(EvalOutcome::PreconditionSkipped) => {}
                Some(EvalOutcome::Satisfied) => {
                    cr.satisfied_pre += 1;
                }
                Some(EvalOutcome::Violated { lhs_val, rhs_val }) => {
                    cr.satisfied_pre += 1;
                    cr.violations += 1;
                    if cr.min_hit.as_ref().is_none_or(|(best_i, _, _, _)| idx < *best_i) {
                        cr.min_hit = Some((idx, vals, lhs_val, rhs_val));
                    }
                }
            }
        }
        cr
    };

    let chunk_results: Vec<ChunkResult> = if threads_used <= 1 {
        vec![eval_range(0, eff_states)]
    } else {
        let chunk_sz = eff_states.div_ceil(threads_used as u64);
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(threads_used);
            for t in 0..threads_used {
                let st = (t as u64) * chunk_sz;
                let en = ((t as u64 + 1) * chunk_sz).min(eff_states);
                if st < en {
                    handles.push(s.spawn(move || eval_range(st, en)));
                }
            }
            handles
                .into_iter()
                .map(|h| {
                    h.join().unwrap_or_else(|_| ChunkResult {
                        abstained: true,
                        ..Default::default()
                    })
                })
                .collect()
        })
    };

    let mut total_violations = 0u64;
    let mut total_satisfied_pre = 0u64;
    let mut best_hit: Option<(u64, Vec<SynthVal>, SynthVal, SynthVal)> = None;
    for cr in chunk_results {
        if cr.abstained {
            return None;
        }
        total_violations += cr.violations;
        total_satisfied_pre += cr.satisfied_pre;
        if let Some(hit) = cr.min_hit {
            if best_hit.as_ref().is_none_or(|b| hit.0 < b.0) {
                best_hit = Some(hit);
            }
        }
    }
    let search_ms = (search_t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;

    let Some((win_idx, mut cur_vals, mut cur_lhs, mut cur_rhs)) = best_hit else {
        return Some(TypedSynthFastCheckOutcome {
            decl_name: decl_name.to_string(),
            n_states: eff_states,
            threads_used,
            violations: 0,
            satisfied_preconditions: total_satisfied_pre,
            verified: true,
            state_idx: u64::MAX,
            bindings: Vec::new(),
            lean_bindings: Vec::new(),
            lhs_value: String::new(),
            rhs_value: String::new(),
            witness_summary: String::new(),
            shrunk: false,
            shrink_steps: 0,
            shrink_ms: 0.0,
            search_ms,
            eval_trace: Vec::new(),
            synthesized_generators,
            local_defs_used: Vec::new(),
        });
    };

    // `<50ms` hierarchical coordinate-descent counterexample shrinking!
    let shrink_t0 = Instant::now();
    let eff_budget = Duration::from_millis(
        shrink_budget_ms
            .clamp(1, MAX_INTERACTIVE_SHRINK_BUDGET_MS),
    );
    let mut shrink_steps = 0u32;
    'shrink_outer: loop {
        if shrink_t0.elapsed() >= eff_budget || shrink_steps >= 256 {
            break;
        }
        let mut improved = false;
        for p_idx in 0..prepared.params.len() {
            if shrink_t0.elapsed() >= eff_budget {
                break 'shrink_outer;
            }
            let cands = shrink_candidates(&cur_vals[p_idx], &prepared.params[p_idx].2, &ctx);
            for cand in cands {
                if shrink_t0.elapsed() >= eff_budget {
                    break 'shrink_outer;
                }
                let mut trial = cur_vals.clone();
                trial[p_idx] = cand;
                if let Some(EvalOutcome::Violated { lhs_val, rhs_val }) =
                    eval_prepared(&prepared, &ctx, &trial, None, None)
                {
                    cur_vals = trial;
                    cur_lhs = lhs_val;
                    cur_rhs = rhs_val;
                    shrink_steps += 1;
                    improved = true;
                    break;
                }
            }
        }
        if !improved {
            break;
        }
    }
    let shrink_ms = (shrink_t0.elapsed().as_secs_f64() * 1000.0 * 1000.0).round() / 1000.0;

    // Extract minimal evaluation trace & local defs used on the shrunk witness!
    let mut eval_trace = Vec::new();
    let mut funcs_used = BTreeMap::new();
    let _ = eval_prepared(
        &prepared,
        &ctx,
        &cur_vals,
        Some(&mut eval_trace),
        Some(&mut funcs_used),
    );

    let mut bindings = Vec::with_capacity(prepared.params.len());
    let mut lean_bindings = Vec::with_capacity(prepared.params.len());
    let mut summary_parts = Vec::with_capacity(prepared.params.len());
    for ((nm, lty, sty), val) in prepared.params.iter().zip(cur_vals.iter()) {
        let disp = val.format_display();
        summary_parts.push(format!("{nm}={disp}"));
        bindings.push((nm.clone(), disp));
        lean_bindings.push((nm.clone(), lty.clone(), val.to_lean_expr(sty, &ctx)));
    }
    let lhs_str = cur_lhs.format_display();
    let rhs_str = cur_rhs.format_display();
    let witness_summary = format!(
        "sample#{win_idx}{}: {} (lhs={lhs_str}, rhs={rhs_str})",
        if shrink_steps > 0 { " [shrunk]" } else { "" },
        summary_parts.join(", ")
    );

    Some(TypedSynthFastCheckOutcome {
        decl_name: decl_name.to_string(),
        n_states: eff_states,
        threads_used,
        violations: total_violations,
        satisfied_preconditions: total_satisfied_pre,
        verified: false,
        state_idx: win_idx,
        bindings,
        lean_bindings,
        lhs_value: lhs_str,
        rhs_value: rhs_str,
        witness_summary,
        shrunk: shrink_steps > 0,
        shrink_steps,
        shrink_ms,
        search_ms,
        eval_trace,
        synthesized_generators,
        local_defs_used: funcs_used.into_keys().collect(),
    })
}
