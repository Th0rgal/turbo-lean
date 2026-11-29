/-
C1x expansion of the verified C1 conformance corpus.

Every declaration is a closed scalar, bitwise, or join-point function on
`UInt64`. The module is imported by `LeanNative` and differentially executed
by `ScalarFrontend.test_c1x_scalar_corpus_to_250`.
-/
namespace LeanNative.Tests.C1xCorpus

def c1x_add_mask (x : UInt64) : UInt64 := (x + 0x9E3779B97F4A7C15) ^^^ (x >>> (17 : UInt64))
def c1x_mul_xor (x : UInt64) : UInt64 := (x * 0xBF58476D1CE4E5B9) ^^^ (x <<< (7 : UInt64))
def c1x_sub_or (x : UInt64) : UInt64 := (x - 0x94D049BB133111EB) ||| (x >>> (3 : UInt64))
def c1x_and_not (x : UInt64) : UInt64 := (x &&& 0x0F0F0F0F0F0F0F0F) ^^^ (~~~x >>> (1 : UInt64))
def c1x_wrap_u32 (x : UInt64) : UInt64 :=
  let w := x.toUInt32
  ((w + 1) * (w ^^^ 0xA5A5A5A5)).toUInt64
def c1x_wrap_u16 (x : UInt64) : UInt64 :=
  let w := x.toUInt16
  ((w - 1) ^^^ (w <<< (3 : UInt16))).toUInt64
def c1x_wrap_u8 (x : UInt64) : UInt64 :=
  let w := x.toUInt8
  ((w * 3) + (~~~w)).toUInt64
def c1x_div_safe (x : UInt64) : UInt64 :=
  let d := (x &&& (15 : UInt64)) + 1
  (x / d) + (x % d)
def c1x_shift_pair (x : UInt64) : UInt64 :=
  (x <<< (13 : UInt64)) ^^^ (x >>> (7 : UInt64)) ^^^ ((x &&& (31 : UInt64)) <<< (1 : UInt64))
def c1x_cmp_ladder (x : UInt64) : UInt64 :=
  if x == 0 then 1
  else if x < 16 then 2
  else if x ≤ 255 then 3
  else if x < 65536 then 4
  else 5
def c1x_bool_pack (x : UInt64) : UInt64 :=
  let a := x.toUInt8 == 0
  let b := (x >>> (8 : UInt64)).toUInt8 < 128
  let c := (x &&& (1 : UInt64)) == 0
  (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if c && !a then 4 else 0) ||| (if a != b then 8 else 0)
def c1x_neg_u32 (x : UInt64) : UInt64 :=
  let w := -x.toUInt32
  (w.toUInt64 <<< (32 : UInt64)) ||| (~~~w).toUInt64
def c1x_byte0 (x : UInt64) : UInt64 := x &&& (255 : UInt64)
def c1x_byte1 (x : UInt64) : UInt64 := (x >>> (8 : UInt64)) &&& (255 : UInt64)
def c1x_byte2 (x : UInt64) : UInt64 := (x >>> (16 : UInt64)) &&& (255 : UInt64)
def c1x_byte3 (x : UInt64) : UInt64 := (x >>> (24 : UInt64)) &&& (255 : UInt64)
def c1x_byte4 (x : UInt64) : UInt64 := (x >>> (32 : UInt64)) &&& (255 : UInt64)
def c1x_byte5 (x : UInt64) : UInt64 := (x >>> (40 : UInt64)) &&& (255 : UInt64)
def c1x_byte6 (x : UInt64) : UInt64 := (x >>> (48 : UInt64)) &&& (255 : UInt64)
def c1x_byte7 (x : UInt64) : UInt64 := (x >>> (56 : UInt64)) &&& (255 : UInt64)
def c1x_pack_bytes (x : UInt64) : UInt64 :=
  c1x_byte0 x ||| (c1x_byte1 x <<< (8 : UInt64)) ||| (c1x_byte2 x <<< (16 : UInt64)) ||| (c1x_byte3 x <<< (24 : UInt64)) |||
    (c1x_byte4 x <<< (32 : UInt64)) ||| (c1x_byte5 x <<< (40 : UInt64)) ||| (c1x_byte6 x <<< (48 : UInt64)) ||| (c1x_byte7 x <<< (56 : UInt64))
def c1x_pop_byte (b : UInt64) : UInt64 :=
  let b := b &&& (255 : UInt64)
  (b &&& (1 : UInt64)) + ((b >>> (1 : UInt64)) &&& (1 : UInt64)) + ((b >>> (2 : UInt64)) &&& (1 : UInt64)) + ((b >>> (3 : UInt64)) &&& (1 : UInt64)) +
    ((b >>> (4 : UInt64)) &&& (1 : UInt64)) + ((b >>> (5 : UInt64)) &&& (1 : UInt64)) + ((b >>> (6 : UInt64)) &&& (1 : UInt64)) + ((b >>> (7 : UInt64)) &&& (1 : UInt64))
def c1x_pop64 (x : UInt64) : UInt64 :=
  c1x_byte0 x + c1x_byte1 x + c1x_byte2 x + c1x_byte3 x + c1x_byte4 x + c1x_byte5 x + c1x_byte6 x + c1x_byte7 x
def c1x_parity (x : UInt64) : UInt64 := (c1x_byte0 x ^^^ c1x_byte7 x) &&& (1 : UInt64)
def c1x_swap16 (x : UInt64) : UInt64 := ((x &&& 0x00FF00FF00FF00FF) <<< (8 : UInt64)) ||| ((x &&& 0xFF00FF00FF00FF00) >>> (8 : UInt64))
def c1x_swap32 (x : UInt64) : UInt64 := ((x &&& 0x0000FFFF0000FFFF) <<< (16 : UInt64)) ||| ((x &&& 0xFFFF0000FFFF0000) >>> (16 : UInt64))
def c1x_bswap64 (x : UInt64) : UInt64 := c1x_swap16 (c1x_swap32 (((x &&& 0x00000000FFFFFFFF) <<< (32 : UInt64)) ||| ((x &&& 0xFFFFFFFF00000000) >>> (32 : UInt64))))
-- Bucketed rotate, not a variable-distance rotate: `r &&& 63` only selects one of
-- four fixed distances (13, 17, 32, 41). A zero bucket returns `x` unchanged.
def c1x_rotl (x r : UInt64) : UInt64 :=
  let s := r &&& (63 : UInt64)
  if s == 0 then x
  else if s < 16 then (x <<< (13 : UInt64)) ||| (x >>> (51 : UInt64))
  else if s < 32 then (x <<< (17 : UInt64)) ||| (x >>> (47 : UInt64))
  else if s < 48 then (x <<< (32 : UInt64)) ||| (x >>> (32 : UInt64))
  else (x <<< (41 : UInt64)) ||| (x >>> (23 : UInt64))
-- Bucketed rotate, not a variable-distance rotate: `r &&& 63` only selects one of
-- four fixed distances (13, 17, 32, 41). A zero bucket returns `x` unchanged.
def c1x_rotr (x r : UInt64) : UInt64 :=
  let s := r &&& (63 : UInt64)
  if s == 0 then x
  else if s < 16 then (x >>> (13 : UInt64)) ||| (x <<< (51 : UInt64))
  else if s < 32 then (x >>> (17 : UInt64)) ||| (x <<< (47 : UInt64))
  else if s < 48 then (x >>> (32 : UInt64)) ||| (x <<< (32 : UInt64))
  else (x >>> (41 : UInt64)) ||| (x <<< (23 : UInt64))
def c1x_rotl_roundtrip (x : UInt64) : UInt64 := c1x_rotr (c1x_rotl x 13) 13
def c1x_gray (x : UInt64) : UInt64 := x ^^^ (x >>> (1 : UInt64))
def c1x_gray_inv_step (x : UInt64) : UInt64 :=
  let x := x ^^^ (x >>> (1 : UInt64))
  let x := x ^^^ (x >>> (2 : UInt64))
  let x := x ^^^ (x >>> (4 : UInt64))
  let x := x ^^^ (x >>> (8 : UInt64))
  let x := x ^^^ (x >>> (16 : UInt64))
  x ^^^ (x >>> (32 : UInt64))
def c1x_clmul2 (a b : UInt64) : UInt64 :=
  let p0 := if (b &&& (1 : UInt64)) != 0 then a else 0
  let p1 := if (b &&& (2 : UInt64)) != 0 then a <<< (1 : UInt64) else 0
  p0 ^^^ p1
def c1x_clmul4 (a b : UInt64) : UInt64 := c1x_clmul2 a b ^^^ ((c1x_clmul2 a (b >>> (2 : UInt64))) <<< (2 : UInt64))
def c1x_gf_step (x : UInt64) : UInt64 :=
  let x := (x <<< (1 : UInt64)) ^^^ (if (x >>> (63 : UInt64)) == 1 then 0x1B else 0)
  x &&& (255 : UInt64)
def c1x_swar_add (a b : UInt64) : UInt64 :=
  let lo := (a &&& 0x7F7F7F7F7F7F7F7F) + (b &&& 0x7F7F7F7F7F7F7F7F)
  lo ^^^ ((a ^^^ b) &&& 0x8080808080808080)
def c1x_swar_sub (a b : UInt64) : UInt64 := c1x_swar_add a (b ^^^ 0x8080808080808080) ^^^ 0x8080808080808080
def c1x_hi32 (x : UInt64) : UInt64 := x >>> (32 : UInt64)
def c1x_lo32 (x : UInt64) : UInt64 := x &&& 0xFFFFFFFF
def c1x_mul_hi_lo (x : UInt64) : UInt64 :=
  let a := c1x_lo32 x
  let b := c1x_hi32 x
  ((a * b) &&& 0xFFFFFFFF) ||| (((a + b) &&& 0xFFFFFFFF) <<< (32 : UInt64))
def c1x_mix1 (x : UInt64) : UInt64 := c1x_rotl (x * 0x9E3779B185EBCA87) 23
def c1x_mix2 (x : UInt64) : UInt64 := c1x_mix1 (x ^^^ (x >>> (29 : UInt64)))
def c1x_mix3 (x : UInt64) : UInt64 := c1x_mix2 x ^^^ c1x_mix1 (x + 1)
def c1x_finalizer (x : UInt64) : UInt64 :=
  let x := c1x_mix3 x
  let x := x ^^^ (x >>> (33 : UInt64))
  let x := x * 0xFF51AFD7ED558CCD
  let x := x ^^^ (x >>> (33 : UInt64))
  x * 0xC4CEB9FE1A85EC53
def c1x_sip_half (v0 v1 : UInt64) : UInt64 :=
  let u0 := v0 + v1
  let u1 := c1x_rotl v1 13 ^^^ u0
  c1x_rotl u0 32 + u1
def c1x_sip_round (x : UInt64) : UInt64 :=
  let y := x ^^^ 0x6C7967656E657261
  c1x_sip_half (c1x_sip_half x y) (c1x_sip_half y x)
def c1x_choose (x y z : UInt64) : UInt64 := (x &&& y) ^^^ ((~~~x) &&& z)
def c1x_majority (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def c1x_sha_small (x : UInt64) : UInt64 :=
  let a := c1x_rotl x 5
  let b := c1x_rotl x 11
  let c := c1x_rotl x 27
  c1x_choose a b c + c1x_majority a b x
def c1x_crc_bit (crc : UInt64) : UInt64 :=
  if (crc &&& (1 : UInt64)) != 0 then (crc >>> (1 : UInt64)) ^^^ 0xEDB88320 else crc >>> (1 : UInt64)
def c1x_crc8 (crc b : UInt64) : UInt64 :=
  let c := c1x_crc_bit (crc ^^^ (b &&& (255 : UInt64)))
  let c := c1x_crc_bit c
  let c := c1x_crc_bit c
  let c := c1x_crc_bit c
  let c := c1x_crc_bit c
  let c := c1x_crc_bit c
  let c := c1x_crc_bit c
  c1x_crc_bit c
def c1x_crc_fold (x : UInt64) : UInt64 :=
  let c := c1x_crc_bit (0xFFFFFFFF ^^^ c1x_byte0 x)
  let c := c1x_crc_bit (c ^^^ c1x_byte1 x)
  let c := c1x_crc_bit (c ^^^ c1x_byte2 x)
  ~~~(c1x_crc_bit (c ^^^ c1x_byte3 x))
def c1x_saturating_add_u8 (a b : UInt64) : UInt64 :=
  let s := (a &&& (255 : UInt64)) + (b &&& (255 : UInt64))
  if s < 256 then s else 255
def c1x_saturating_sub_u8 (a b : UInt64) : UInt64 :=
  let a := a &&& (255 : UInt64)
  let b := b &&& (255 : UInt64)
  if b ≤ a then a - b else 0
def c1x_clamp_u16 (x lo hi : UInt64) : UInt64 :=
  let x := x &&& (65535 : UInt64)
  let lo := lo &&& (65535 : UInt64)
  let hi := hi &&& (65535 : UInt64)
  if x < lo then lo else if hi < x then hi else x
def c1x_absdiff (a b : UInt64) : UInt64 := if a < b then b - a else a - b
def c1x_min2 (a b : UInt64) : UInt64 := if a < b then a else b
def c1x_max2 (a b : UInt64) : UInt64 := if a < b then b else a
def c1x_median3 (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  let c := c1x_byte2 x
  c1x_max2 (c1x_min2 a b) (c1x_min2 (c1x_max2 a b) c)
def c1x_sign_mask (x : UInt64) : UInt64 := if (x >>> (63 : UInt64)) == 1 then 0xFFFFFFFFFFFFFFFF else 0
def c1x_blend (m a b : UInt64) : UInt64 := (m &&& a) ||| ((~~~m) &&& b)
def c1x_if_bit (x : UInt64) : UInt64 := c1x_blend (c1x_sign_mask x) (~~~x) (x + 1)

def c1x_run_phase (x : UInt64) : UInt64 :=
  let s0 := c1x_byte0 x
  let s1 := if s0 &&& (1 : UInt64) == 1 then s0 ^^^ 0x20 else s0 + 1
  let s2 := if s1 &&& (2 : UInt64) == 2 then s1 <<< (1 : UInt64) else s1 ^^^ c1x_byte1 x
  let s3 := if s2 &&& (4 : UInt64) == 4 then s2 + c1x_byte2 x else s2 >>> (1 : UInt64)
  (s3 &&& (255 : UInt64)) ||| ((s2 &&& (255 : UInt64)) <<< (8 : UInt64)) ||| ((s1 &&& (255 : UInt64)) <<< (16 : UInt64))
def c1x_pair_join (x : UInt64) : UInt64 :=
  let lo := c1x_lo32 x
  let hi := c1x_hi32 x
  let a := if (x &&& (1 : UInt64)) == 0 then lo else hi
  let b := if (x &&& (1 : UInt64)) == 0 then hi else lo
  if a < b then a + b else a ^^^ (b <<< (1 : UInt64))
def c1x_splitmix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> (30 : UInt64))) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> (27 : UInt64))) * 0x94D049BB133111EB
  z ^^^ (z >>> (31 : UInt64))
def c1x_pow2_mask (x : UInt64) : UInt64 :=
  let s := x &&& (63 : UInt64)
  if s < 8 then 0xFF
  else if s < 16 then 0xFFFF
  else if s < 32 then 0xFFFFFFFF
  else 0xFFFFFFFFFFFFFFFF
def c1x_broadcast_byte (x : UInt64) : UInt64 :=
  let b := x &&& (255 : UInt64)
  b ||| (b <<< (8 : UInt64)) ||| (b <<< (16 : UInt64)) ||| (b <<< (24 : UInt64)) ||| (b <<< (32 : UInt64)) ||| (b <<< (40 : UInt64)) ||| (b <<< (48 : UInt64)) ||| (b <<< (56 : UInt64))
def c1x_nibble_swap (x : UInt64) : UInt64 := ((x &&& 0x0F0F0F0F0F0F0F0F) <<< (4 : UInt64)) ||| ((x &&& 0xF0F0F0F0F0F0F0F0) >>> (4 : UInt64))
def c1x_interleave_lo (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  (a &&& (1 : UInt64)) ||| ((b &&& (1 : UInt64)) <<< (1 : UInt64)) ||| ((a &&& (2 : UInt64)) <<< (1 : UInt64)) ||| ((b &&& (2 : UInt64)) <<< (2 : UInt64)) |||
    ((a &&& (4 : UInt64)) <<< (2 : UInt64)) ||| ((b &&& (4 : UInt64)) <<< (3 : UInt64)) ||| ((a &&& (8 : UInt64)) <<< (3 : UInt64)) ||| ((b &&& (8 : UInt64)) <<< (4 : UInt64))
def c1x_deinterleave (x : UInt64) : UInt64 :=
  ((x &&& (1 : UInt64)) ||| ((x >>> (1 : UInt64)) &&& (2 : UInt64)) ||| ((x >>> (2 : UInt64)) &&& (4 : UInt64)) ||| ((x >>> (3 : UInt64)) &&& (8 : UInt64))) |||
    ((((x >>> (1 : UInt64)) &&& (1 : UInt64)) ||| ((x >>> (2 : UInt64)) &&& (2 : UInt64)) ||| ((x >>> (3 : UInt64)) &&& (4 : UInt64)) ||| ((x >>> (4 : UInt64)) &&& (8 : UInt64))) <<< (8 : UInt64))
def c1x_leading_zero_byte (x : UInt64) : UInt64 :=
  if x &&& (128 : UInt64) != 0 then 0
  else if x &&& (64 : UInt64) != 0 then 1
  else if x &&& (32 : UInt64) != 0 then 2
  else if x &&& (16 : UInt64) != 0 then 3
  else if x &&& (8 : UInt64) != 0 then 4
  else if x &&& (4 : UInt64) != 0 then 5
  else if x &&& (2 : UInt64) != 0 then 6
  else if x &&& (1 : UInt64) != 0 then 7
  else 8
def c1x_trailing_zero_byte (x : UInt64) : UInt64 :=
  if x &&& (1 : UInt64) != 0 then 0
  else if x &&& (2 : UInt64) != 0 then 1
  else if x &&& (4 : UInt64) != 0 then 2
  else if x &&& (8 : UInt64) != 0 then 3
  else if x &&& (16 : UInt64) != 0 then 4
  else if x &&& (32 : UInt64) != 0 then 5
  else if x &&& (64 : UInt64) != 0 then 6
  else if x &&& (128 : UInt64) != 0 then 7
  else 8
def c1x_reverse_byte (x : UInt64) : UInt64 :=
  let x := ((x &&& 0xF0) >>> (4 : UInt64)) ||| ((x &&& 0x0F) <<< (4 : UInt64))
  let x := ((x &&& 0xCC) >>> (2 : UInt64)) ||| ((x &&& 0x33) <<< (2 : UInt64))
  ((x &&& 0xAA) >>> (1 : UInt64)) ||| ((x &&& 0x55) <<< (1 : UInt64))
def c1x_reverse64_bytes (x : UInt64) : UInt64 :=
  c1x_reverse_byte (c1x_byte0 x) ||| (c1x_reverse_byte (c1x_byte1 x) <<< (8 : UInt64)) |||
    (c1x_reverse_byte (c1x_byte2 x) <<< (16 : UInt64)) ||| (c1x_reverse_byte (c1x_byte3 x) <<< (24 : UInt64))
def c1x_u8_arith (x : UInt64) : UInt64 :=
  let a := x.toUInt8
  let b := (x >>> (8 : UInt64)).toUInt8
  let s := a + b
  let d := a - b
  let m := a * b
  let q := a / (b + 1)
  (s.toUInt64) ||| (d.toUInt64 <<< (8 : UInt64)) ||| (m.toUInt64 <<< (16 : UInt64)) ||| (q.toUInt64 <<< (24 : UInt64))
def c1x_u16_arith (x : UInt64) : UInt64 :=
  let a := x.toUInt16
  let b := (x >>> (16 : UInt64)).toUInt16 + 1
  ((a + b).toUInt64) ^^^ ((a * b).toUInt64 <<< (16 : UInt64)) ^^^ ((a % b).toUInt64 <<< (32 : UInt64))
def c1x_u32_arith (x : UInt64) : UInt64 :=
  let a := x.toUInt32
  let b := (x >>> (32 : UInt64)).toUInt32 ||| 1
  ((a ^^^ b).toUInt64) + ((a / b).toUInt64 <<< (32 : UInt64))
def c1x_bool_chain (x : UInt64) : UInt64 :=
  let p := x < 1000
  let q := (x &&& (3 : UInt64)) == 0
  let r := (x >>> (8 : UInt64)) ≤ 20
  if (p && q) || (!p && r) then (if q != r then 7 else 3) else (if p || r then 1 else 0)
def c1x_nested_ite (x : UInt64) : UInt64 :=
  let a := if x < 10 then x + 1 else x ^^^ 2
  let b := if a < 20 then a * 3 else a >>> (1 : UInt64)
  let c := if b &&& (1 : UInt64) == 0 then b + 5 else b - 1
  if c < a then c else a ^^^ c
def c1x_join_swap (x : UInt64) : UInt64 :=
  let a := x &&& (65535 : UInt64)
  let b := (x >>> (16 : UInt64)) &&& (65535 : UInt64)
  let p := if a < b then (b, a) else (a, b)
  let q := if (x &&& (1 : UInt64)) == 1 then (p.2, p.1) else p
  q.1 * 65536 + q.2
def c1x_diamond (x : UInt64) : UInt64 :=
  let left := c1x_mix1 x
  let right := c1x_gray x
  if (left &&& (1 : UInt64)) == 0 then c1x_swar_add left right else c1x_rotl (left ^^^ right) 9
def c1x_tree_sum (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x + c1x_byte1 x
  let b := c1x_byte2 x + c1x_byte3 x
  let c := c1x_byte4 x + c1x_byte5 x
  let d := c1x_byte6 x + c1x_byte7 x
  (a + b) ^^^ ((c + d) <<< (8 : UInt64))
def c1x_weighted (x : UInt64) : UInt64 :=
  c1x_byte0 x * 1 + c1x_byte1 x * 3 + c1x_byte2 x * 5 + c1x_byte3 x * 7 +
    c1x_byte4 x * 11 + c1x_byte5 x * 13 + c1x_byte6 x * 17 + c1x_byte7 x * 19
def c1x_checksum (x : UInt64) : UInt64 :=
  let s := c1x_tree_sum x
  let w := c1x_weighted x
  (s + w) ^^^ c1x_pop64 x
def c1x_lane_eq (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  let c := c1x_byte2 x
  (if a == b then 1 else 0) ||| (if b == c then 2 else 0) ||| (if a == c then 4 else 0) ||| (if a < b then 8 else 0)
def c1x_range_bucket (x : UInt64) : UInt64 :=
  if x < 16 then 0
  else if x < 256 then 1
  else if x < 4096 then 2
  else if x < 65536 then 3
  else if x < 1048576 then 4
  else if x < 16777216 then 5
  else if x < 4294967296 then 6
  else 7
def c1x_has_zero_byte (x : UInt64) : UInt64 :=
  let m := 0x7F7F7F7F7F7F7F7F
  if ((x - 0x0101010101010101) &&& (~~~x) &&& (~~~m)) != 0 then 1 else 0
def c1x_spread (x : UInt64) : UInt64 :=
  (x &&& (1 : UInt64)) ||| ((x &&& (2 : UInt64)) <<< (7 : UInt64)) ||| ((x &&& (4 : UInt64)) <<< (14 : UInt64)) ||| ((x &&& (8 : UInt64)) <<< (21 : UInt64)) |||
    ((x &&& (16 : UInt64)) <<< (28 : UInt64)) ||| ((x &&& (32 : UInt64)) <<< (35 : UInt64)) ||| ((x &&& (64 : UInt64)) <<< (42 : UInt64)) ||| ((x &&& (128 : UInt64)) <<< (49 : UInt64))
def c1x_compact (x : UInt64) : UInt64 :=
  (x &&& (1 : UInt64)) ||| ((x >>> (7 : UInt64)) &&& (2 : UInt64)) ||| ((x >>> (14 : UInt64)) &&& (4 : UInt64)) ||| ((x >>> (21 : UInt64)) &&& (8 : UInt64)) |||
    ((x >>> (28 : UInt64)) &&& (16 : UInt64)) ||| ((x >>> (35 : UInt64)) &&& (32 : UInt64)) ||| ((x >>> (42 : UInt64)) &&& (64 : UInt64)) ||| ((x >>> (49 : UInt64)) &&& (128 : UInt64))
def c1x_select4 (x : UInt64) : UInt64 :=
  match (x &&& (3 : UInt64)) with
  | 0 => c1x_byte0 x
  | 1 => c1x_byte1 x
  | 2 => c1x_byte2 x
  | _ => c1x_byte3 x
def c1x_cond_neg (x : UInt64) : UInt64 :=
  if (x &&& (1 : UInt64)) == 1 then 0 - x else x
def c1x_fused_xor_add (x : UInt64) : UInt64 :=
  let y := x ^^^ 0xA5A5A5A5A5A5A5A5
  let z := y + 0x0123456789ABCDEF
  (z ^^^ (z <<< (13 : UInt64))) + (y >>> (7 : UInt64))
def c1x_schedule (x : UInt64) : UInt64 :=
  let w0 := c1x_lo32 x
  let w1 := c1x_hi32 x
  let w2 := c1x_rotl (w0 ^^^ w1) 7
  let w3 := c1x_rotr (w1 + w2) 11
  w0 ^^^ w1 ^^^ w2 ^^^ w3
def c1x_chacha_qr (x : UInt64) : UInt64 :=
  let a := c1x_lo32 x
  let b := c1x_hi32 x
  let a := a + b
  let d := c1x_rotl (a ^^^ b) 16
  let c := b + d
  let b := c1x_rotl (b ^^^ c) 12
  (a ^^^ c) ||| ((b ^^^ d) <<< (32 : UInt64))
def c1x_xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< (13 : UInt64))
  let x := x ^^^ (x >>> (7 : UInt64))
  x ^^^ (x <<< (17 : UInt64))
def c1x_xorshift_star (x : UInt64) : UInt64 := c1x_xorshift x * 0x2545F4914F6CDD1D
def c1x_wyhash_step (x : UInt64) : UInt64 :=
  let x := x * 0x60BEE2BEE120FC15
  let y := x ^^^ 0xA3B195354A39B70D
  ((c1x_lo32 x) * (c1x_hi32 y)) ^^^ ((c1x_hi32 x) * (c1x_lo32 y))
def c1x_pearson_mix (x : UInt64) : UInt64 :=
  let a := c1x_reverse_byte (c1x_byte0 x ^^^ 0x5A)
  let b := c1x_reverse_byte (c1x_byte1 x ^^^ a)
  let c := c1x_reverse_byte (c1x_byte2 x ^^^ b)
  let d := c1x_reverse_byte (c1x_byte3 x ^^^ c)
  a ||| (b <<< (8 : UInt64)) ||| (c <<< (16 : UInt64)) ||| (d <<< (24 : UInt64))
def c1x_fnv1a (x : UInt64) : UInt64 :=
  let h := (0xCBF29CE484222325 ^^^ c1x_byte0 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte1 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte2 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte3 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte4 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte5 x) * 0x100000001B3
  let h := (h ^^^ c1x_byte6 x) * 0x100000001B3
  (h ^^^ c1x_byte7 x) * 0x100000001B3
def c1x_jenkins (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x + c1x_byte1 x
  let a := (a <<< (10 : UInt64)) ^^^ a
  let a := a + (a >>> (6 : UInt64)) + c1x_byte2 x
  let a := (a <<< (3 : UInt64)) + c1x_byte3 x
  let a := a ^^^ (a >>> (11 : UInt64))
  a + (a <<< (15 : UInt64))
def c1x_adler (x : UInt64) : UInt64 :=
  let a0 := (1 + c1x_byte0 x) % 65521
  let b0 := a0 % 65521
  let a1 := (a0 + c1x_byte1 x) % 65521
  let b1 := (b0 + a1) % 65521
  let a2 := (a1 + c1x_byte2 x) % 65521
  let b2 := (b1 + a2) % 65521
  let a3 := (a2 + c1x_byte3 x) % 65521
  let b3 := (b2 + a3) % 65521
  a3 ||| (b3 <<< (16 : UInt64))
def c1x_coff_checksum (x : UInt64) : UInt64 :=
  let s := c1x_byte0 x + c1x_byte1 x * 2 + c1x_byte2 x * 3 + c1x_byte3 x * 4
  s &&& 0xFFFF
def c1x_tcp_fold (x : UInt64) : UInt64 :=
  let s := c1x_lo32 x + c1x_hi32 x
  let s := (s &&& 0xFFFFFFFF) + (s >>> (32 : UInt64))
  ~~~(s &&& 0xFFFF)
def c1x_bitrev_step (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x5555555555555555) <<< (1 : UInt64)) ||| ((x &&& 0xAAAAAAAAAAAAAAAA) >>> (1 : UInt64))
  let x := ((x &&& 0x3333333333333333) <<< (2 : UInt64)) ||| ((x &&& 0xCCCCCCCCCCCCCCCC) >>> (2 : UInt64))
  let x := ((x &&& 0x0F0F0F0F0F0F0F0F) <<< (4 : UInt64)) ||| ((x &&& 0xF0F0F0F0F0F0F0F0) >>> (4 : UInt64))
  c1x_bswap64 x
def c1x_delta (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  let c := c1x_byte2 x
  let d := c1x_byte3 x
  c1x_absdiff a b ||| (c1x_absdiff b c <<< (8 : UInt64)) ||| (c1x_absdiff c d <<< (16 : UInt64))
def c1x_prefix_xor (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := a ^^^ c1x_byte1 x
  let c := b ^^^ c1x_byte2 x
  let d := c ^^^ c1x_byte3 x
  a ||| (b <<< (8 : UInt64)) ||| (c <<< (16 : UInt64)) ||| (d <<< (24 : UInt64))
def c1x_running_sum (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := a + c1x_byte1 x
  let c := b + c1x_byte2 x
  let d := c + c1x_byte3 x
  (a &&& (255 : UInt64)) ||| ((b &&& (255 : UInt64)) <<< (8 : UInt64)) ||| ((c &&& (255 : UInt64)) <<< (16 : UInt64)) ||| ((d &&& (255 : UInt64)) <<< (24 : UInt64))
def c1x_cmp_bytes (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  if a == b then 0 else if a < b then 1 else 2
def c1x_clamp01_u32 (x : UInt64) : UInt64 :=
  let x := c1x_lo32 x
  if x == 0 then 0 else if x < 0xFFFFFFFF then x else 0xFFFFFFFE
def c1x_next_pow2_byte (x : UInt64) : UInt64 :=
  let n := (x &&& (255 : UInt64))
  if n ≤ 1 then 1
  else if n ≤ 2 then 2
  else if n ≤ 4 then 4
  else if n ≤ 8 then 8
  else if n ≤ 16 then 16
  else if n ≤ 32 then 32
  else if n ≤ 64 then 64
  else if n ≤ 128 then 128
  else 256
def c1x_log2_byte (x : UInt64) : UInt64 :=
  let n := x &&& (255 : UInt64)
  if n < 2 then 0 else if n < 4 then 1 else if n < 8 then 2 else if n < 16 then 3
  else if n < 32 then 4 else if n < 64 then 5 else if n < 128 then 6 else 7
def c1x_isqrt_step (x : UInt64) : UInt64 :=
  let n := x &&& (65535 : UInt64)
  let g0 := (1 : UInt64) <<< ((c1x_log2_byte (n >>> (8 : UInt64)) + (8 : UInt64)) / (2 : UInt64))
  let g1 := if g0 == 0 then 1 else (g0 + n / g0) / 2
  let g2 := (g1 + n / (g1 + 1)) / 2
  g2
def c1x_digit_sum (x : UInt64) : UInt64 :=
  let n := x &&& 0xFFFFFF
  let a := n % 10
  let n := n / 10
  let b := n % 10
  let n := n / 10
  let c := n % 10
  let n := n / 10
  a + b + c + (n % 10)
def c1x_rev_digits (x : UInt64) : UInt64 :=
  let n := x &&& 0xFFFF
  let a := n % 10
  let n := n / 10
  let b := n % 10
  let n := n / 10
  let c := n % 10
  let d := n / 10
  ((a * 10 + b) * 10 + c) * 10 + d
def c1x_modexp_small (x : UInt64) : UInt64 :=
  let b := (x &&& (15 : UInt64)) + 1
  let e := (x >>> (4 : UInt64)) &&& (7 : UInt64)
  let m := ((x >>> (8 : UInt64)) &&& (31 : UInt64)) + 1
  let r0 := 1
  let r1 := if e &&& (1 : UInt64) == 1 then (r0 * b) % m else r0
  let b := (b * b) % m
  let r2 := if e &&& (2 : UInt64) == 2 then (r1 * b) % m else r1
  let b := (b * b) % m
  if e &&& (4 : UInt64) == 4 then (r2 * b) % m else r2
def c1x_lfsr8 (x : UInt64) : UInt64 :=
  let s := x &&& (255 : UInt64)
  let bit := (s ^^^ (s >>> (2 : UInt64)) ^^^ (s >>> (3 : UInt64)) ^^^ (s >>> (4 : UInt64))) &&& (1 : UInt64)
  ((s >>> (1 : UInt64)) ||| (bit <<< (7 : UInt64))) &&& (255 : UInt64)
def c1x_lfsr_run (x : UInt64) : UInt64 :=
  let s1 := c1x_lfsr8 x
  let s2 := c1x_lfsr8 s1
  let s3 := c1x_lfsr8 s2
  let s4 := c1x_lfsr8 s3
  s1 ||| (s2 <<< (8 : UInt64)) ||| (s3 <<< (16 : UInt64)) ||| (s4 <<< (24 : UInt64))
def c1x_parse_frame (x : UInt64) : UInt64 :=
  let b0 := c1x_byte0 x
  let b1 := c1x_byte1 x
  let b2 := c1x_byte2 x
  let s0 := if b0 == 0x7E then 1 else 0
  let e0 := if s0 == 1 then b0 else 0
  let s1 := if s0 == 1 && b1 == 0 then 4 else if s0 == 1 then 2 else s0
  let e1 := if s1 == 2 then b1 + 16 else if s1 == 4 then 64 else e0
  let s2 := if s1 == 2 && b2 == 0x7D then 3 else if s1 == 2 then 4 else s1
  (s2 <<< (24 : UInt64)) ||| (e0 <<< (8 : UInt64)) ||| e1
def c1x_enum_fold (x : UInt64) : UInt64 :=
  let t0 := c1x_byte0 x &&& (7 : UInt64)
  let t1 := c1x_byte1 x &&& (7 : UInt64)
  let base := (t1 + 1) * 17 + c1x_byte2 x
  if t0 == 0 then base + 3
  else if t0 == 1 then base ^^^ 0xFF
  else if t0 == 2 then c1x_rotl base 5
  else if t0 == 3 then base * 9
  else if t0 == 4 then ~~~base
  else if t0 == 5 then base >>> (3 : UInt64)
  else if t0 == 6 then c1x_gray base
  else c1x_pop64 base
def c1x_pair_pipeline (x : UInt64) : UInt64 :=
  let y := c1x_splitmix x
  let lo := c1x_lo32 y
  let hi := c1x_hi32 y
  (lo + hi) ^^^ (hi ^^^ (lo <<< (1 : UInt64)))
def c1x_join_point_dag (x : UInt64) : UInt64 :=
  let a := c1x_byte0 x
  let b := c1x_byte1 x
  let left := if a < b then c1x_saturating_add_u8 a b else c1x_saturating_sub_u8 a b
  let right := if (a ^^^ b) &&& (1 : UInt64) == 0 then c1x_reverse_byte a else c1x_reverse_byte b
  let merged := if left < right then left ^^^ right else left + right
  merged ||| (c1x_pop_byte (left + right) <<< (16 : UInt64))
def c1x_control_nest (x : UInt64) : UInt64 :=
  let k := x &&& (7 : UInt64)
  if k == 0 then c1x_pop64 x
  else if k == 1 then c1x_gray x
  else if k == 2 then c1x_bswap64 x
  else if k == 3 then c1x_crc_fold x
  else if k == 4 then c1x_fnv1a x
  else if k == 5 then c1x_jenkins x
  else if k == 6 then c1x_sip_round x
  else c1x_finalizer x
def c1x_reduce_lanes (x : UInt64) : UInt64 :=
  c1x_min2 (c1x_byte0 x) (c1x_min2 (c1x_byte1 x) (c1x_min2 (c1x_byte2 x) (c1x_byte3 x))) |||
    (c1x_max2 (c1x_byte4 x) (c1x_max2 (c1x_byte5 x) (c1x_max2 (c1x_byte6 x) (c1x_byte7 x))) <<< (8 : UInt64))
def c1x_roundtrip_pack (x : UInt64) : UInt64 := c1x_pack_bytes (c1x_bswap64 (c1x_bswap64 x))
def c1x_roundtrip_rot (x : UInt64) : UInt64 := c1x_rotl (c1x_rotr x 19) 19
def c1x_roundtrip_gray (x : UInt64) : UInt64 := c1x_gray_inv_step (c1x_gray x)
def c1x_roundtrip_spread (x : UInt64) : UInt64 := c1x_compact (c1x_spread (x &&& (255 : UInt64)))
def c1x_compose (x : UInt64) : UInt64 :=
  c1x_checksum x ^^^ c1x_schedule x ^^^ c1x_xorshift_star x
def c1x_pop_byte_u (x : UInt64) : UInt64 := c1x_pop_byte x
def c1x_rotl_u (x : UInt64) : UInt64 := c1x_rotl x (13 : UInt64) ^^^ ((x >>> (8 : UInt64)) &&& (63 : UInt64))
def c1x_rotr_u (x : UInt64) : UInt64 := c1x_rotr x (19 : UInt64) ^^^ ((x >>> (16 : UInt64)) &&& (63 : UInt64))
def c1x_clmul2_u (x : UInt64) : UInt64 := c1x_clmul2 (c1x_lo32 x) (c1x_hi32 x)
def c1x_clmul4_u (x : UInt64) : UInt64 := c1x_clmul4 (c1x_lo32 x) (c1x_hi32 x)
def c1x_swar_add_u (x : UInt64) : UInt64 := c1x_swar_add x (c1x_bswap64 x)
def c1x_swar_sub_u (x : UInt64) : UInt64 := c1x_swar_sub x (x >>> (8 : UInt64))
def c1x_sip_half_u (x : UInt64) : UInt64 := c1x_sip_half x (x ^^^ 0x736F6D6570736575)
def c1x_choose_u (x : UInt64) : UInt64 := c1x_choose x (c1x_rotl x 5) (c1x_rotr x 11)
def c1x_majority_u (x : UInt64) : UInt64 := c1x_majority x (c1x_gray x) (~~~x)
def c1x_crc_bit_u (x : UInt64) : UInt64 := c1x_crc_bit x
def c1x_crc8_u (x : UInt64) : UInt64 := c1x_crc8 (c1x_hi32 x) (c1x_byte0 x)
def c1x_saturating_add_u8_u (x : UInt64) : UInt64 := c1x_saturating_add_u8 (c1x_byte0 x) (c1x_byte1 x)
def c1x_saturating_sub_u8_u (x : UInt64) : UInt64 := c1x_saturating_sub_u8 (c1x_byte0 x) (c1x_byte1 x)
def c1x_clamp_u16_u (x : UInt64) : UInt64 := c1x_clamp_u16 x (c1x_byte2 x) (c1x_byte3 x <<< (8 : UInt64))
def c1x_absdiff_u (x : UInt64) : UInt64 := c1x_absdiff (c1x_lo32 x) (c1x_hi32 x)
def c1x_min2_u (x : UInt64) : UInt64 := c1x_min2 (c1x_lo32 x) (c1x_hi32 x)
def c1x_max2_u (x : UInt64) : UInt64 := c1x_max2 (c1x_lo32 x) (c1x_hi32 x)
def c1x_blend_u (x : UInt64) : UInt64 := c1x_blend (c1x_sign_mask x) x (c1x_bswap64 x)

def c1x_lane0 (x : UInt64) : UInt64 := (x &&& (255 : UInt64)) * 3 + 1
def c1x_lane1 (x : UInt64) : UInt64 := ((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5 + 2
def c1x_lane2 (x : UInt64) : UInt64 := ((x >>> (16 : UInt64)) &&& (255 : UInt64)) * 7 + 3
def c1x_lane3 (x : UInt64) : UInt64 := ((x >>> (24 : UInt64)) &&& (255 : UInt64)) * 11 + 4
def c1x_lane4 (x : UInt64) : UInt64 := ((x >>> (32 : UInt64)) &&& (255 : UInt64)) * 13 + 5
def c1x_lane5 (x : UInt64) : UInt64 := ((x >>> (40 : UInt64)) &&& (255 : UInt64)) * 17 + 6
def c1x_lane6 (x : UInt64) : UInt64 := ((x >>> (48 : UInt64)) &&& (255 : UInt64)) * 19 + 7
def c1x_lane7 (x : UInt64) : UInt64 := ((x >>> (56 : UInt64)) &&& (255 : UInt64)) * 23 + 8
def c1x_lane_xor (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) * 3) ^^^ (((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5) ^^^ (((x >>> (16 : UInt64)) &&& (255 : UInt64)) * 7)
def c1x_lane_sum (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) * 3) + (((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5) + (((x >>> (16 : UInt64)) &&& (255 : UInt64)) * 7)
def c1x_odd_lanes (x : UInt64) : UInt64 := (((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5) ^^^ (((x >>> (24 : UInt64)) &&& (255 : UInt64)) * 11)
def c1x_even_lanes (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) * 3) ^^^ (((x >>> (16 : UInt64)) &&& (255 : UInt64)) * 7)
def c1x_lane_delta (x : UInt64) : UInt64 := let a := (x &&& (255 : UInt64)) * 3; let b := ((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5; if a < b then b - a else a - b
def c1x_nib0 (x : UInt64) : UInt64 := x &&& (15 : UInt64)
def c1x_nib1 (x : UInt64) : UInt64 := (x >>> (4 : UInt64)) &&& (15 : UInt64)
def c1x_nib2 (x : UInt64) : UInt64 := (x >>> (8 : UInt64)) &&& (15 : UInt64)
def c1x_nib3 (x : UInt64) : UInt64 := (x >>> (12 : UInt64)) &&& (15 : UInt64)
def c1x_nibble_sum (x : UInt64) : UInt64 := (x &&& (15 : UInt64)) + ((x >>> (4 : UInt64)) &&& (15 : UInt64)) + ((x >>> (8 : UInt64)) &&& (15 : UInt64))
def c1x_nibble_xor (x : UInt64) : UInt64 := (x &&& (15 : UInt64)) ^^^ ((x >>> (4 : UInt64)) &&& (15 : UInt64)) ^^^ ((x >>> (8 : UInt64)) &&& (15 : UInt64))
def c1x_nibble_pack (x : UInt64) : UInt64 := (x &&& (15 : UInt64)) ||| (((x >>> (4 : UInt64)) &&& (15 : UInt64)) <<< (4 : UInt64))
def c1x_mul_odd (x : UInt64) : UInt64 := (x ||| (1 : UInt64)) * 0xD6E8FEB86659FD93
def c1x_mul_mix (x : UInt64) : UInt64 := ((x ||| (1 : UInt64)) * 0xD6E8FEB86659FD93) ^^^ ((((x >>> (7 : UInt64)) ||| (1 : UInt64)) * 0xD6E8FEB86659FD93) <<< (1 : UInt64))
def c1x_add_chain (x : UInt64) : UInt64 := let a := x + 0x1111111111111111; let b := a + 0x2222222222222222; b ^^^ (b >>> (17 : UInt64))
def c1x_sub_chain (x : UInt64) : UInt64 := let a := x - 0x0101010101010101; a ||| (a <<< (3 : UInt64))
def c1x_xor_chain (x : UInt64) : UInt64 := (x ^^^ 0x5555555555555555) ^^^ 0x3333333333333333
def c1x_or_and_mix (x : UInt64) : UInt64 := ((x ||| 0x00FF00FF00FF00FF) &&& 0x0F0F0F0F0F0F0F0F) ^^^ (x >>> (5 : UInt64))
def c1x_not_and (x : UInt64) : UInt64 := (~~~x) &&& ((x <<< (1 : UInt64)) ||| (1 : UInt64))
def c1x_shift_mix (x : UInt64) : UInt64 := (x <<< (3 : UInt64)) ^^^ (x >>> (5 : UInt64)) ^^^ (x <<< (11 : UInt64))
def c1x_div_mod_pair (x : UInt64) : UInt64 := let d := (x &&& (15 : UInt64)) + 1; (x / d) ^^^ ((x % d) <<< (8 : UInt64))
def c1x_mod_digits (x : UInt64) : UInt64 := let n := x &&& 0xFFFF; (n % 3) ||| ((n % 5) <<< (4 : UInt64)) ||| ((n % 7) <<< (8 : UInt64))
def c1x_cmp_hi_lo (x : UInt64) : UInt64 := let lo := x &&& 0xFFFFFFFF; let hi := x >>> (32 : UInt64); if lo < hi then 1 else if lo == hi then 2 else 3
def c1x_bool_maj (x : UInt64) : UInt64 := let a := (x &&& (1 : UInt64)) == 1; let b := (x &&& (2 : UInt64)) == 2; let c := (x &&& (4 : UInt64)) == 4; if (a && b) || (a && c) || (b && c) then 1 else 0
def c1x_bool_parity3 (x : UInt64) : UInt64 := (x &&& (1 : UInt64)) ^^^ ((x >>> (8 : UInt64)) &&& (1 : UInt64)) ^^^ ((x >>> (16 : UInt64)) &&& (1 : UInt64))
def c1x_u8_muladd (x : UInt64) : UInt64 := let a := x.toUInt8; let b := (x >>> (8 : UInt64)).toUInt8; ((a * b) + (a ^^^ b)).toUInt64
def c1x_u16_diff (x : UInt64) : UInt64 := let a := x.toUInt16; let b := (x >>> (16 : UInt64)).toUInt16; (if a < b then b - a else a - b).toUInt64
def c1x_u32_mix (x : UInt64) : UInt64 := let a := x.toUInt32; let b := (x >>> (32 : UInt64)).toUInt32; ((a + b) ^^^ (a * (b ||| 1))).toUInt64
def c1x_nested_cmp (x : UInt64) : UInt64 := let a := if x < 64 then x + 9 else x ^^^ 0x3C; if a ≤ 128 then a * 2 else a >>> (2 : UInt64)
def c1x_ite_diamond (x : UInt64) : UInt64 := if (x &&& (1 : UInt64)) == 0 then x ^^^ (x >>> (1 : UInt64)) else x ^^^ (x <<< (13 : UInt64))
def c1x_select_byte (x : UInt64) : UInt64 := match (x >>> (4 : UInt64)) &&& (3 : UInt64) with | 0 => (x >>> (32 : UInt64)) &&& (255 : UInt64) | 1 => (x >>> (40 : UInt64)) &&& (255 : UInt64) | 2 => (x >>> (48 : UInt64)) &&& (255 : UInt64) | _ => (x >>> (56 : UInt64)) &&& (255 : UInt64)
def c1x_match_scale (x : UInt64) : UInt64 := match x &&& (3 : UInt64) with | 0 => x + 1 | 1 => x ^^^ 0xFF | 2 => x <<< (1 : UInt64) | _ => x >>> (1 : UInt64)
def c1x_sat_pair (x : UInt64) : UInt64 := let a := x &&& (255 : UInt64); let b := (x >>> (8 : UInt64)) &&& (255 : UInt64); let s := a + b; if s < 256 then s else 255
def c1x_clamp_byte (x : UInt64) : UInt64 := let v := x &&& (255 : UInt64); let lo := (x >>> (4 : UInt64)) &&& (15 : UInt64); if v < lo then lo else if (255 : UInt64) < v then 255 else v
def c1x_min_lanes (x : UInt64) : UInt64 := let a := x &&& (255 : UInt64); let b := (x >>> (8 : UInt64)) &&& (255 : UInt64); if a < b then a else b
def c1x_max_lanes (x : UInt64) : UInt64 := let a := (x >>> (32 : UInt64)) &&& (255 : UInt64); let b := (x >>> (40 : UInt64)) &&& (255 : UInt64); if a < b then b else a
def c1x_median_hi (x : UInt64) : UInt64 := let a := (x >>> (40 : UInt64)) &&& (255 : UInt64); let b := (x >>> (48 : UInt64)) &&& (255 : UInt64); let c := (x >>> (56 : UInt64)) &&& (255 : UInt64); if a < b then (if b < c then b else (if a < c then c else a)) else (if a < c then a else (if b < c then c else b))
def c1x_blend_lanes (x : UInt64) : UInt64 := let m := if (x &&& (1 : UInt64)) == 1 then 0xFFFFFFFFFFFFFFFF else 0; (m &&& (x &&& 0xFFFFFFFF)) ||| ((~~~m) &&& (x >>> (32 : UInt64)))
def c1x_pop_lanes (x : UInt64) : UInt64 := (x &&& (1 : UInt64)) + ((x >>> (1 : UInt64)) &&& (1 : UInt64)) + ((x >>> (8 : UInt64)) &&& (1 : UInt64)) + ((x >>> (9 : UInt64)) &&& (1 : UInt64))
def c1x_reverse_pair (x : UInt64) : UInt64 := let b := x &&& (255 : UInt64); (((b &&& 0xF0) >>> (4 : UInt64)) ||| ((b &&& 0x0F) <<< (4 : UInt64)))
def c1x_spread_compact (x : UInt64) : UInt64 := let s := (x &&& (255 : UInt64)) ^^^ ((x >>> (8 : UInt64)) &&& (255 : UInt64)); (s &&& (1 : UInt64)) ||| ((s >>> (6 : UInt64)) &&& (2 : UInt64))
def c1x_gray_round (x : UInt64) : UInt64 := let g := x ^^^ (x >>> (1 : UInt64)); g ^^^ (g >>> (1 : UInt64))
def c1x_crc_pair (x : UInt64) : UInt64 := if (x &&& (1 : UInt64)) != 0 then (x >>> (1 : UInt64)) ^^^ 0xEDB88320 else x >>> (1 : UInt64)
def c1x_fnv_fold (x : UInt64) : UInt64 := (0xCBF29CE484222325 ^^^ (x &&& (255 : UInt64))) * 0x100000001B3
def c1x_hash_mix (x : UInt64) : UInt64 := let z := (x + 0x9E3779B97F4A7C15) ^^^ ((x + 0x9E3779B97F4A7C15) >>> (30 : UInt64)); z * 0xBF58476D1CE4E5B9
def c1x_sip_fold (x : UInt64) : UInt64 := (x + (x ^^^ 0x6C7967656E657261)) ^^^ ((x <<< (13 : UInt64)) ||| (x >>> (51 : UInt64)))
def c1x_chacha_fold (x : UInt64) : UInt64 := let a := (x &&& 0xFFFFFFFF) + (x >>> (32 : UInt64)); a ^^^ ((x >>> (32 : UInt64)) <<< (16 : UInt64))
def c1x_gf_twice (x : UInt64) : UInt64 := let s := ((x &&& (255 : UInt64)) <<< (1 : UInt64)) ^^^ (if ((x >>> (7 : UInt64)) &&& (1 : UInt64)) == 1 then 0x1B else 0); s &&& (255 : UInt64)
def c1x_clmul_fold (x : UInt64) : UInt64 := if ((x >>> (32 : UInt64)) &&& (1 : UInt64)) != 0 then x &&& 0xFFFFFFFF else 0
def c1x_swar_fold (x : UInt64) : UInt64 := ((x &&& 0x7F7F7F7F7F7F7F7F) + (((x >>> (1 : UInt64)) &&& 0x7F7F7F7F7F7F7F7F))) ^^^ ((x &&& 0x8080808080808080))
def c1x_rot_bucket (x : UInt64) : UInt64 := let s := x &&& (63 : UInt64); if s < 16 then (x <<< (13 : UInt64)) ||| (x >>> (51 : UInt64)) else (x <<< (17 : UInt64)) ||| (x >>> (47 : UInt64))
def c1x_bswap_delta (x : UInt64) : UInt64 := let y := ((x &&& 0x00FF00FF00FF00FF) <<< (8 : UInt64)) ||| ((x &&& 0xFF00FF00FF00FF00) >>> (8 : UInt64)); if x < y then y - x else x - y
def c1x_pack_check (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) ||| (((x >>> (8 : UInt64)) &&& (255 : UInt64)) <<< (8 : UInt64))) ^^^ (x &&& 0xFFFF)
def c1x_prefix_sum (x : UInt64) : UInt64 := let a := x &&& (255 : UInt64); let b := (x >>> (8 : UInt64)) &&& (255 : UInt64); a + b
def c1x_byte_spread (x : UInt64) : UInt64 := (x &&& (255 : UInt64)) ||| (((x >>> (16 : UInt64)) &&& (255 : UInt64)) <<< (16 : UInt64)) ||| (((x >>> (32 : UInt64)) &&& (255 : UInt64)) <<< (32 : UInt64))
def c1x_byte_fold4 (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) + ((x >>> (8 : UInt64)) &&& (255 : UInt64))) ^^^ (((x >>> (16 : UInt64)) &&& (255 : UInt64)) <<< (8 : UInt64))
def c1x_low_mask_mix (x : UInt64) : UInt64 := (x &&& 0x00FF00FF00FF00FF) ^^^ ((x &&& 0xFF00FF00FF00FF00) >>> (8 : UInt64))
def c1x_high_mask_mix (x : UInt64) : UInt64 := (x &&& 0xFFFF0000FFFF0000) ^^^ ((x &&& 0x0000FFFF0000FFFF) <<< (16 : UInt64))
def c1x_add_xor_const (x : UInt64) : UInt64 := (x + 0x9E3779B97F4A7C15) ^^^ 0xC6A4A7935BD1E995
def c1x_mul_add_const (x : UInt64) : UInt64 := (x * 0xBF58476D1CE4E5B9) + 0x94D049BB133111EB
def c1x_shift_xor_const (x : UInt64) : UInt64 := (x <<< (9 : UInt64)) ^^^ (x >>> (23 : UInt64)) ^^^ 0x6C7967656E657261
def c1x_final_compose (x : UInt64) : UInt64 := ((x &&& (255 : UInt64)) * 3) ^^^ (((x >>> (8 : UInt64)) &&& (255 : UInt64)) * 5) ^^^ (x + 0x9E3779B97F4A7C15)

end LeanNative.Tests.C1xCorpus
