#!/usr/bin/env python3
"""H3.2-0 RuntimeTable gate (docs/H3_RUNTIME_OBJECTS.md R4, R5, G6).

1. Export the closed table (`--json`) and the C shim (`--emit-shim`) from
   `LeanNative.Runtime.CShim` via `scripts/h3_runtime_table.lean`.
2. R4: every entry's `sig` agrees with its prototype in the pinned `lean.h`
   (`lean_obj_arg` owned, `b_lean_obj_arg` borrowed, `u_lean_obj_arg` unique;
   an unannotated `lean_object *` accepts owned/borrowed; scalars by C spelling).
3. Drift: the committed `crates/turbo-lean/runtime/lean_native_rt.c` equals the
   regenerated shim byte for byte (`--write` refreshes it).
4. Compile: `cc -c -Wall -Wextra -Werror -Wmissing-prototypes -std=c11` (and clang / C++
   when available) against the pinned `include/lean/lean.h`.
5. Symbols: every shim name is a defined text symbol (`nm`).
6. ABI probe: link the shim with `libleanshared` and run box/ctor/RC round trips.
7. H3.2-P1 derived shims (`derived`): `lean_native_rt_ptr_eq` is built from `lean_ptr_addr`,
   whose `lean.h` prototype must borrow its argument; the probe checks same/distinct object
   (1/0), equal/unequal scalars (1/0), object vs scalar (0) and that no RC changed.
8. H3.2-REPR-NAME: `nat_pow` (small and `2^64`), `string_of_usize`, `string_mk`, `name_eq` on
   `Name.anonymous`, and the derived `lean_native_rt_system_platform_nbits` (`lean_box` of the
   pointer width) agrees with the exported `lean_system_platform_nbits`, which has no `lean.h`
   prototype.
9. H3.2-CONV-BA-EMPTY: `uint8_to_nat` (0, 255), `uint32_to_nat` (`2^32-1`, a scalar on 64-bit),
   `mk_empty_byte_array` (size 0, capacity borrowed: no RC change) and the derived
   `lean_native_rt_byte_array_empty` (size 0, built from `lean_mk_empty_byte_array`).
10. H3.2-PANIC: `panic_fn_borrowed` (messages off via `lean_set_panic_messages(false)`) returns
   its borrowed default with one more reference (object) or unchanged (`lean_box(3)`), and consumes
   the owned message.
   H3.2-PANIC-DEFAULTS: the derived `lean_native_rt_panic_fn_nullary` (built from `lean_panic_fn`,
   which must consume both arguments) returns its borrowed nullary default word (`NULL`, the bridge
   word `0`) unchanged and consumes the owned message (one reference dropped).
11. H3.2-EXPRDATA: the derived `lean_native_rt_{expr_mk_data,level_mk_data,expr_mk_app_data}` (no
   `lean.h` prototype; built from `lean_unbox` / `lean_uint64_mix_hash`) agree with the exported
   `libleanshared` symbols they replace (`exported`, checked with `nm -D`) on a fixed pseudo-random
   differential (in-range arguments, depth edges `0/254/255`).
12. H3.2-BA-STR-PTR (Slice 33): four `lean.h` forwarders (`byte_array_push`, `byte_array_set`,
   `string_utf8_get_fast`, `string_utf8_next_fast`), four direct exported `libleanshared`
   forwarders (`string_to_utf8`, `byte_array_copy_slice`, `string_validate_utf8`,
   `string_from_utf8_unchecked`, checked via `exported_forwarders` + `nm -D`), and the derived
   `lean_native_rt_byte_array_is_empty` (`uses: lean_sarray_size`). Live ABI probes verify empty &
   multibyte UTF-8 NUL stripping, `validateUTF8`, `ofByteArray`, `push`, in-bounds/OOB `set!`,
   `copySlice` (exact=0/1, aliasing, OOB), `utf8_get_fast`, `utf8_next_fast` (tagged Nat return),
   `isEmpty`, and `@lean_native_dec_obj` teardown.
13. Slice 36 (Batch 2A — Hosted Allocator Unification): verifies `lean_alloc_object` and
   `lean_free_object` prototypes in `lean.h` + `nm -D libleanshared.so` exports (plus
   `lean_object_byte_size` and `lean_native_rt_alloc_ctor` in `entries`), and runs a **3-mode**
   10,000-iteration live cross-boundary stress probe against the unmodified emitted LLVM IR:
   - Mode 1 (Hosted: `lean_native_rt.o + libleanshared.so`, Priority 1 `@lean_native_rt_alloc_ctor`)
   - Mode 2 (Direct `-lleanshared` without `lean_native_rt.o`, Priority 2 `@lean_alloc_object` +
     `align8` + trailing-word zeroing + `m_cs_sz = align8(sz)` + `@lean_free_object`)
   - Mode 3 (Standalone: NO `libleanshared.so`, NO `lean_native_rt.o`, Priority 3 `@malloc`/`@free`)
14. H3.2-HOSTED-IO-FS (Slice 37): fifteen Wave A direct exported `libleanshared.so` forwarders
   (`get_stdout`, `get_stderr`, `io_prim_handle_mk`, `io_prim_handle_read`, `io_realpath`,
   `io_metadata`, `io_exit`, `io_basemutex_{new,lock,try_lock,unlock}`,
   `io_condvar_{new,wait,notify_one,notify_all}`). Live C ABI & `@lean_native_dec_obj` teardown
   probes check `getStdout`/`getStderr`, `realPath` ok + error path (verifying owned `fname` RC
   returns to its starting value after teardown), `Handle.mk`/`read` ok + error path, `metadata`
   ok + error path, `BaseMutex` lock/tryLock/unlock, `Condvar` new/notifyOne/notifyAll + `wait`
   prototype, and `IO.Process.exit` prototype + `nm`/`nm -D` export.

`--self-test` plants a signature mismatch and a missing helper and requires both to fail.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
SHIM_PATH = ROOT / "crates/turbo-lean/runtime/lean_native_rt.c"
GEN = ROOT / "scripts/h3_runtime_table.lean"
CFLAGS = ["-Wall", "-Wextra", "-Werror", "-Wmissing-prototypes", "-std=c11"]

OBJ_MODES = {
    "lean_obj_arg": {"lean_obj_arg"},
    "b_lean_obj_arg": {"b_lean_obj_arg"},
    "u_lean_obj_arg": {"u_lean_obj_arg"},
    "lean_object *": {"lean_obj_arg", "b_lean_obj_arg"},
    "lean_obj_res": {"lean_obj_res"},
    "b_lean_obj_res": {"b_lean_obj_res"},
}
RET_OBJ = {"lean_obj_res": {"lean_obj_res"}, "b_lean_obj_res": {"b_lean_obj_res"},
           "lean_object *": {"lean_obj_res"}}

PROBE_C = r"""
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
void lean_initialize_runtime_module(void);
lean_obj_res initialize_Init_System_IO(uint8_t builtin);
lean_obj_res lean_system_platform_nbits(lean_obj_arg);
uint64_t lean_expr_mk_data(uint64_t, lean_obj_arg, uint32_t, uint8_t, uint8_t, uint8_t, uint8_t);
uint64_t lean_level_mk_data(uint64_t, lean_obj_arg, uint8_t, uint8_t);
uint64_t lean_expr_mk_app_data(uint64_t, uint64_t);
static uint64_t probe_rnd_s = 88172645463325252ULL;
static uint64_t probe_rnd(void) {
  probe_rnd_s ^= probe_rnd_s << 13; probe_rnd_s ^= probe_rnd_s >> 7; probe_rnd_s ^= probe_rnd_s << 17;
  return probe_rnd_s;
}
extern void lean_native_dec_obj(lean_object *o, uint64_t c);
extern lean_obj_res lean_io_promise_new(void);
static lean_obj_res probe_dummy_fn(lean_obj_arg x) { return x; }
static lean_obj_res probe_foldl_step(lean_obj_arg acc, lean_obj_arg c_box) {
  return lean_string_push(acc, lean_unbox_uint32(c_box));
}
%(protos)s
int main(void) {
  lean_initialize_runtime_module();
  lean_object *b = lean_native_rt_box(42);
  if (!lean_native_rt_is_scalar(b) || lean_native_rt_unbox(b) != 42) return 1;
  if (lean_native_rt_unbox_uint64(lean_native_rt_box_uint64(UINT64_MAX)) != UINT64_MAX)
    return 2;
  lean_object *c = lean_native_rt_alloc_ctor(3, 1, 8);
  lean_native_rt_ctor_set(c, 0, lean_native_rt_box(7));
  lean_native_rt_ctor_set_uint64(c, sizeof(void *), 0x0123456789abcdefULL);
  if (lean_native_rt_obj_tag(c) != 3 || lean_native_rt_ctor_num_objs(c) != 1) return 3;
  if (lean_native_rt_unbox(lean_native_rt_ctor_get(c, 0)) != 7) return 4;
  if (lean_native_rt_ctor_get_uint64(c, sizeof(void *)) != 0x0123456789abcdefULL) return 5;
  if (!lean_native_rt_is_exclusive(c)) return 6;
  lean_native_rt_inc(c);
  if (lean_native_rt_is_exclusive(c)) return 7;
  lean_native_rt_dec(c);
  lean_native_rt_ctor_set_tag(c, 1);
  if (lean_native_rt_obj_tag(c) != 1) return 8;
  lean_object *r = lean_native_rt_io_result_mk_ok(c);
  if (lean_native_rt_obj_tag(r) != 0) return 9;
  lean_native_rt_dec(r);
  if (!lean_native_rt_is_scalar(lean_native_rt_io_mk_world())) return 10;
  lean_object *p = lean_native_rt_alloc_ctor(0, 0, 0);
  lean_object *q = lean_native_rt_alloc_ctor(0, 0, 0);
  if (lean_native_rt_ptr_eq(p, p) != 1 || lean_native_rt_ptr_eq(p, q) != 0) return 11;
  if (lean_native_rt_ptr_eq(lean_native_rt_box(5), lean_native_rt_box(5)) != 1) return 12;
  if (lean_native_rt_ptr_eq(lean_native_rt_box(5), lean_native_rt_box(6)) != 0) return 13;
  if (lean_native_rt_ptr_eq(p, lean_native_rt_box(5)) != 0) return 14;
  if (!lean_native_rt_is_exclusive(p) || !lean_native_rt_is_exclusive(q)) return 15;
  lean_native_rt_dec(p);
  lean_native_rt_dec(q);
  lean_object *n0 = lean_native_rt_system_platform_nbits(lean_box(0));
  if (n0 != lean_system_platform_nbits(lean_box(0))) return 16;
  if (lean_unbox(n0) != sizeof(void *) * 8) return 17;
  lean_object *two = lean_box(2), *ten = lean_box(10);
  lean_object *k = lean_native_rt_nat_pow(two, ten);
  if (!lean_is_scalar(k) || lean_unbox(k) != 1024) return 18;
  lean_object *big = lean_native_rt_nat_pow(two, lean_box(64));
  if (lean_is_scalar(big) || lean_usize_of_nat(big) != 0) return 19;
  lean_dec(big);
  lean_object *s = lean_native_rt_string_of_usize(12345);
  if (strcmp(lean_string_cstr(s), "12345") != 0) return 20;
  lean_dec(s);
  lean_object *cs = lean_alloc_ctor(1, 2, 0);
  lean_ctor_set(cs, 0, lean_box_uint32('h'));
  lean_ctor_set(cs, 1, lean_box(0));
  lean_object *hs = lean_native_rt_string_mk(cs);
  if (strcmp(lean_string_cstr(hs), "h") != 0) return 21;
  lean_dec(hs);
  if (lean_native_rt_name_eq(lean_box(0), lean_box(0)) != 1) return 22;
  if (lean_unbox(lean_native_rt_uint8_to_nat(0)) != 0) return 23;
  if (lean_unbox(lean_native_rt_uint8_to_nat(255)) != 255) return 24;
  lean_object *u32 = lean_native_rt_uint32_to_nat(UINT32_MAX);
  if (lean_usize_of_nat(u32) != UINT32_MAX) return 25;
  lean_dec(u32);
  lean_object *cap = lean_box(16);
  lean_object *ba = lean_native_rt_mk_empty_byte_array(cap);
  if (lean_sarray_size(ba) != 0 || !lean_is_exclusive(ba)) return 26;
  lean_dec(ba);
  lean_object *be = lean_native_rt_byte_array_empty();
  if (lean_sarray_size(be) != 0 || lean_sarray_elem_size(be) != 1) return 27;
  lean_dec(be);
  lean_set_panic_messages(false);
  lean_object *pd = lean_alloc_ctor(0, 0, 0);
  lean_object *pm = lean_mk_string("probe");
  lean_object *pr = lean_native_rt_panic_fn_borrowed(pd, pm);
  if (pr != pd || lean_is_exclusive(pd)) return 28;
  lean_dec(pr);
  if (!lean_is_exclusive(pd)) return 29;
  lean_dec(pd);
  if (lean_native_rt_panic_fn_borrowed(lean_box(3), lean_mk_string("probe")) != lean_box(3)) return 30;
  lean_object *nm = lean_mk_string("probe");
  lean_inc(nm);
  if (lean_native_rt_panic_fn_nullary(NULL, nm) != NULL) return 36;
  if (!lean_is_exclusive(nm)) return 37;
  lean_dec(nm);
  for (int i = 0; i < 200000; i++) {
    uint64_t h = probe_rnd(), fl = probe_rnd();
    size_t l = probe_rnd() %% ((size_t)1 << 20), dp = probe_rnd() %% ((size_t)1 << 24);
    uint32_t d = (i %% 3 == 0) ? (uint32_t)(probe_rnd() %% 300) : (uint32_t)probe_rnd();
    uint8_t a = fl & 1, b = (fl >> 1) & 1, c2 = (fl >> 2) & 1, e = (fl >> 3) & 1;
    if (i == 0) { l = ((size_t)1 << 20) - 1; dp = ((size_t)1 << 24) - 1; }
    if (lean_native_rt_expr_mk_data(h, lean_box(l), d, a, b, c2, e) !=
        lean_expr_mk_data(h, lean_box(l), d, a, b, c2, e)) return 31;
    if (lean_native_rt_level_mk_data(h, lean_box(dp), a, b) != lean_level_mk_data(h, lean_box(dp), a, b))
      return 32;
    uint64_t f = probe_rnd(), x = probe_rnd();
    if (i %% 2 == 0) {
      f = lean_expr_mk_data(f, lean_box(probe_rnd() %% ((size_t)1 << 20)), (uint32_t)(probe_rnd() %% 256), a, b, c2, e);
      x = lean_expr_mk_data(x, lean_box(probe_rnd() %% ((size_t)1 << 20)), (uint32_t)(probe_rnd() %% 256), e, c2, b, a);
    }
    if (lean_native_rt_expr_mk_app_data(f, x) != lean_expr_mk_app_data(f, x)) return 33;
  }
  uint64_t edges[3] = {0, 254, 255};
  for (int i = 0; i < 3; i++)
    for (int j = 0; j < 3; j++)
      if (lean_native_rt_expr_mk_app_data(edges[i] << 32, edges[j] << 32) !=
          lean_expr_mk_app_data(edges[i] << 32, edges[j] << 32)) return 34;
  /* Slice 32: live @lean_native_dec_obj probe (c = 1 and c = 2) on IO.Promise (tag 244),
     small/large ByteArray (tag 248), String (tag 249), big Nat / LeanMPZ (tag 250),
     Closure (tag 245), Array (tag 246), nested malloc ctor, scalar, NULL, persistent. */
  if (LeanMaxCtorTag != 243 || LeanPromise != 244 || LeanScalarArray != 248) return 38;
  lean_init_task_manager();
  lean_native_dec_obj(NULL, 1);
  lean_native_dec_obj(lean_box(42), 1);
  lean_object *pers = (lean_object *)calloc(1, 16);
  pers->m_rc = 0; pers->m_cs_sz = 16; pers->m_other = 0; pers->m_tag = 0;
  lean_native_dec_obj(pers, 1);
  free(pers);
  for (int iter = 0; iter < 64; iter++) {
    for (int k = 0; k < 2; k++) {
      uint64_t dc = (uint64_t)(k + 1);
      lean_object *pr = lean_io_promise_new();
      if (lean_is_scalar(pr) || lean_ptr_tag(pr) != LeanPromise) return 39;
      if (dc == 2) lean_inc_ref(pr);
      lean_native_dec_obj(pr, dc);
      lean_object *ba_s = lean_mk_empty_byte_array(lean_box(0));
      if (dc == 2) lean_inc_ref(ba_s);
      lean_native_dec_obj(ba_s, dc);
      lean_object *ba_l = lean_alloc_sarray(1, 4096, 4096);
      if (dc == 2) lean_inc_ref(ba_l);
      lean_native_dec_obj(ba_l, dc);
      lean_object *st = lean_mk_string("slice32_dec_obj_probe_string");
      if (dc == 2) lean_inc_ref(st);
      lean_native_dec_obj(st, dc);
      lean_object *bn = lean_cstr_to_nat("1234567890123456789012345678901234567890");
      if (dc == 2) lean_inc_ref(bn);
      lean_native_dec_obj(bn, dc);
      lean_object *cl_ba = lean_mk_empty_byte_array(lean_box(0));
      lean_object *cl = lean_alloc_closure((void *)probe_dummy_fn, 2, 1);
      lean_closure_set(cl, 0, cl_ba);
      if (dc == 2) lean_inc_ref(cl);
      lean_native_dec_obj(cl, dc);
      lean_object *ar = lean_mk_empty_array();
      ar = lean_array_push(ar, lean_mk_empty_byte_array(lean_box(0)));
      if (dc == 2) lean_inc_ref(ar);
      lean_native_dec_obj(ar, dc);
      lean_object *inner_ba = lean_mk_empty_byte_array(lean_box(0));
      lean_object *ct = lean_alloc_ctor(0, 1, 0);
      if (dc == 2) lean_inc_ref(ct);
      lean_ctor_set(ct, 0, inner_ba);
      lean_native_dec_obj(ct, dc);
    }
  }
  lean_finalize_task_manager();
  /* Slice 33 (H3.2-BA-STR-PTR): live C ABI probes for all 9 hosted ByteArray / String shims. */
  {
    /* 1. ByteArray.isEmpty + ByteArray.push */
    lean_object *ba0 = lean_native_rt_byte_array_empty();
    if (lean_native_rt_byte_array_is_empty(ba0) != 1 || !lean_is_exclusive(ba0)) return 40;
    ba0 = lean_native_rt_byte_array_push(ba0, 0x41);
    ba0 = lean_native_rt_byte_array_push(ba0, 0x42);
    ba0 = lean_native_rt_byte_array_push(ba0, 0x43);
    if (lean_native_rt_byte_array_is_empty(ba0) != 0 || !lean_is_exclusive(ba0)) return 41;
    if (lean_sarray_size(ba0) != 3) return 42;
    if (lean_sarray_cptr(ba0)[0] != 0x41 || lean_sarray_cptr(ba0)[1] != 0x42 ||
        lean_sarray_cptr(ba0)[2] != 0x43) return 43;
    /* 2. ByteArray.set! (in-bounds, OOB scalar, OOB big Nat) */
    ba0 = lean_native_rt_byte_array_set(ba0, lean_box(1), 0x7a);
    if (lean_sarray_cptr(ba0)[1] != 0x7a || lean_sarray_cptr(ba0)[0] != 0x41 ||
        lean_sarray_cptr(ba0)[2] != 0x43) return 44;
    lean_object *ba0_oob = lean_native_rt_byte_array_set(ba0, lean_box(99), 0x00);
    if (ba0_oob != ba0 || lean_sarray_cptr(ba0_oob)[1] != 0x7a) return 45;
    lean_object *big_idx = lean_cstr_to_nat("1234567890123456789012345678901234567890");
    lean_object *ba0_big = lean_native_rt_byte_array_set(ba0_oob, big_idx, 0x00);
    if (ba0_big != ba0_oob || !lean_is_exclusive(big_idx)) return 46;
    lean_dec(big_idx);
    /* 3. ByteArray.copySlice (normal, exact=0/1, OOB, aliasing) */
    lean_object *dst0 = lean_native_rt_byte_array_empty();
    dst0 = lean_native_rt_byte_array_copy_slice(ba0_big, lean_box(1), dst0, lean_box(0), lean_box(2), 1);
    if (lean_sarray_size(dst0) != 2 || lean_sarray_cptr(dst0)[0] != 0x7a ||
        lean_sarray_cptr(dst0)[1] != 0x43 || !lean_is_exclusive(ba0_big)) return 47;
    lean_object *dst1 = lean_native_rt_byte_array_empty();
    dst1 = lean_native_rt_byte_array_copy_slice(ba0_big, lean_box(0), dst1, lean_box(0), lean_box(3), 0);
    if (lean_sarray_size(dst1) != 3 || lean_sarray_cptr(dst1)[0] != 0x41 ||
        lean_sarray_cptr(dst1)[2] != 0x43) return 48;
    /* OOB srcOff returns dest unchanged */
    dst1 = lean_native_rt_byte_array_copy_slice(ba0_big, lean_box(99), dst1, lean_box(0), lean_box(2), 1);
    if (lean_sarray_size(dst1) != 3 || lean_sarray_cptr(dst1)[0] != 0x41) return 49;
    /* Aliasing: src == dest with shared RC */
    lean_inc(dst1);
    lean_object *aliased = lean_native_rt_byte_array_copy_slice(dst1, lean_box(1), dst1, lean_box(0), lean_box(2), 1);
    if (lean_sarray_size(aliased) != 3 || lean_sarray_cptr(aliased)[0] != 0x7a ||
        lean_sarray_cptr(aliased)[1] != 0x43 || lean_sarray_cptr(aliased)[2] != 0x43) return 50;
    if (!lean_is_exclusive(dst1)) return 51;
    lean_native_dec_obj(aliased, 1);
    lean_native_dec_obj(dst1, 1);
    lean_native_dec_obj(dst0, 1);
    lean_native_dec_obj(ba0_big, 1);
    /* 4. String.toUTF8 ("" and multibyte UTF-8 NUL stripping; v4.36.0 lean_string_to_utf8
       takes owned `obj_arg` and calls `lean_dec(s)`) + validateUTF8 + ofByteArray */
    lean_object *s_empty = lean_mk_string("");
    lean_inc(s_empty);
    lean_object *ba_empty = lean_native_rt_string_to_utf8(s_empty);
    if (!lean_is_exclusive(s_empty) || lean_sarray_size(ba_empty) != 0 ||
        lean_native_rt_byte_array_is_empty(ba_empty) != 1) return 52;
    if (lean_native_rt_string_validate_utf8(ba_empty) != 1) return 53;
    lean_object *s_empty_rt = lean_native_rt_string_from_utf8_unchecked(ba_empty);
    if (strcmp(lean_string_cstr(s_empty_rt), "") != 0 || lean_string_size(s_empty_rt) != 1 ||
        lean_string_len(s_empty_rt) != 0) return 54;
    lean_native_dec_obj(s_empty_rt, 1);
    lean_native_dec_obj(s_empty, 1);
    /* Multibyte UTF-8: "h\xc3\xa9llo \xf0\x9f\x9a\x80" = 11 UTF-8 bytes, 7 Unicode scalars */
    const char *mb = "h\xc3\xa9llo \xf0\x9f\x9a\x80";
    lean_object *s_mb = lean_mk_string(mb);
    lean_inc(s_mb);
    lean_object *ba_mb = lean_native_rt_string_to_utf8(s_mb);
    if (!lean_is_exclusive(s_mb)) return 55;
    if (lean_sarray_size(ba_mb) != 11) return 56;
    if (memcmp(lean_sarray_cptr(ba_mb), mb, 11) != 0) return 57;
    if (lean_native_rt_string_validate_utf8(ba_mb) != 1 || !lean_is_exclusive(ba_mb)) return 58;
    lean_object *s_mb_rt = lean_native_rt_string_from_utf8_unchecked(ba_mb);
    if (strcmp(lean_string_cstr(s_mb_rt), mb) != 0 || lean_string_size(s_mb_rt) != 12 ||
        lean_string_len(s_mb_rt) != 7) return 59;
    /* Invalid UTF-8 rejected by validateUTF8 */
    lean_object *ba_bad = lean_native_rt_byte_array_empty();
    ba_bad = lean_native_rt_byte_array_push(ba_bad, 0xff);
    ba_bad = lean_native_rt_byte_array_push(ba_bad, 0xfe);
    if (lean_native_rt_string_validate_utf8(ba_bad) != 0 || !lean_is_exclusive(ba_bad)) return 60;
    lean_native_dec_obj(ba_bad, 1);
    /* 5. String.decodeChar (utf8_get_fast) + String.Pos.next (utf8_next_fast, tagged Nat) */
    if (lean_native_rt_string_utf8_get_fast(s_mb_rt, lean_box(0)) != 0x68u) return 61;
    if (lean_native_rt_string_utf8_get_fast(s_mb_rt, lean_box(1)) != 0x00e9u) return 62;
    if (lean_native_rt_string_utf8_get_fast(s_mb_rt, lean_box(7)) != 0x1f680u) return 63;
    lean_object *nx0 = lean_native_rt_string_utf8_next_fast(s_mb_rt, lean_box(0));
    lean_object *nx1 = lean_native_rt_string_utf8_next_fast(s_mb_rt, lean_box(1));
    lean_object *nx7 = lean_native_rt_string_utf8_next_fast(s_mb_rt, lean_box(7));
    if (!lean_is_scalar(nx0) || lean_unbox(nx0) != 1) return 64;
    if (!lean_is_scalar(nx1) || lean_unbox(nx1) != 3) return 65;
    if (!lean_is_scalar(nx7) || lean_unbox(nx7) != 11) return 66;
    if (!lean_is_exclusive(s_mb_rt)) return 67;
    lean_native_dec_obj(s_mb_rt, 1);
    lean_native_dec_obj(s_mb, 1);
  }
  /* Slice 35 (H3.2-STR-BASEIO-C12): live C ABI probes for all 20 new shims/forwarders. */
  {
    /* 1. String.Internal.isEmpty (owned!) */
    lean_object *se0 = lean_mk_string("");
    lean_inc(se0);
    if (lean_native_rt_string_isempty(se0) != 1 || !lean_is_exclusive(se0)) return 68;
    lean_native_dec_obj(se0, 1);
    if (lean_native_rt_string_isempty(lean_mk_string("abc")) != 0) return 69;
    /* 2. String.Internal.foldl (all 3 owned!) */
    lean_object *fcl = lean_alloc_closure((void *)probe_foldl_step, 2, 0);
    lean_object *fres = lean_native_rt_string_foldl(fcl, lean_mk_string(">"), lean_mk_string("a\xc3\xa9"));
    if (strcmp(lean_string_cstr(fres), ">a\xc3\xa9") != 0) return 70;
    lean_native_dec_obj(fres, 1);
    /* 3. String.extract (fast) + String.Pos.Raw.extract + get + next + set + atEnd + getUTF8Byte */
    lean_object *sx = lean_mk_string("h\xc3\xa9llo");
    lean_object *ex1 = lean_native_rt_string_utf8_extract_fast(sx, lean_box(1), lean_box(5));
    lean_object *ex2 = lean_native_rt_string_utf8_extract(sx, lean_box(1), lean_box(5));
    if (strcmp(lean_string_cstr(ex1), "\xc3\xa9ll") != 0 ||
        strcmp(lean_string_cstr(ex2), "\xc3\xa9ll") != 0 || !lean_is_exclusive(sx)) return 71;
    lean_native_dec_obj(ex1, 1);
    lean_native_dec_obj(ex2, 1);
    if (lean_native_rt_string_utf8_get(sx, lean_box(1)) != 0x00e9u) return 72;
    if (lean_native_rt_string_utf8_get(sx, lean_box(99)) != (uint32_t)'A') return 73;
    lean_object *sn1 = lean_native_rt_string_utf8_next(sx, lean_box(1));
    lean_object *sn99 = lean_native_rt_string_utf8_next(sx, lean_box(99));
    if (!lean_is_scalar(sn1) || lean_unbox(sn1) != 3) return 74;
    if (!lean_is_scalar(sn99) || lean_unbox(sn99) != 100) return 75;
    if (lean_native_rt_string_utf8_at_end(sx, lean_box(5)) != 0 ||
        lean_native_rt_string_utf8_at_end(sx, lean_box(6)) != 1) return 76;
    lean_object *big_p = lean_cstr_to_nat("123456789012345678901234567890");
    if (lean_native_rt_string_utf8_at_end(sx, big_p) != 1 || !lean_is_exclusive(big_p)) return 77;
    lean_dec(big_p);
    if (lean_native_rt_string_get_byte_fast(sx, lean_box(0)) != 0x68u ||
        lean_native_rt_string_get_byte_fast(sx, lean_box(1)) != 0xc3u ||
        lean_native_rt_string_get_byte_fast(sx, lean_box(2)) != 0xa9u) return 78;
    if (!lean_is_exclusive(sx)) return 79;
    lean_native_dec_obj(sx, 1);
    lean_object *sset = lean_native_rt_string_utf8_set(lean_mk_string("abc"), lean_box(1), 'Z');
    if (strcmp(lean_string_cstr(sset), "aZc") != 0) return 80;
    lean_native_dec_obj(sset, 1);
    /* 4. String.Slice.Pattern.Internal.memcmpStr + String.compare */
    lean_object *mc1 = lean_mk_string("hello world");
    lean_object *mc2 = lean_mk_string("xxlloyy");
    if (lean_native_rt_string_memcmp(mc1, mc2, lean_box(2), lean_box(2), lean_box(3)) != 1) return 81;
    if (lean_native_rt_string_memcmp(mc1, mc2, lean_box(0), lean_box(2), lean_box(3)) != 0) return 82;
    if (!lean_is_exclusive(mc1) || !lean_is_exclusive(mc2)) return 83;
    lean_native_dec_obj(mc1, 1);
    lean_native_dec_obj(mc2, 1);
    lean_object *ca = lean_mk_string("abc");
    lean_object *cb = lean_mk_string("abd");
    if (lean_native_rt_string_compare(ca, cb) != 0 ||
        lean_native_rt_string_compare(ca, ca) != 1 ||
        lean_native_rt_string_compare(cb, ca) != 2) return 84;
    if (!lean_is_exclusive(ca) || !lean_is_exclusive(cb)) return 85;
    lean_native_dec_obj(ca, 1);
    lean_native_dec_obj(cb, 1);
    /* 5. Nat.gcd (small + big) */
    lean_object *g0 = lean_native_rt_nat_gcd(lean_box(48), lean_box(18));
    if (!lean_is_scalar(g0) || lean_unbox(g0) != 6) return 86;
    lean_object *ga = lean_nat_pow(lean_box(2), lean_box(80));
    lean_object *gb_p = lean_nat_pow(lean_box(2), lean_box(70));
    lean_object *gb = lean_nat_mul(lean_box(3), gb_p);
    lean_object *gg = lean_native_rt_nat_gcd(ga, gb);
    if (!lean_nat_dec_eq(gg, gb_p) || !lean_is_exclusive(ga) || !lean_is_exclusive(gb)) return 87;
    lean_native_dec_obj(gg, 1);
    lean_native_dec_obj(gb, 1);
    lean_native_dec_obj(gb_p, 1);
    lean_native_dec_obj(ga, 1);
    /* 6. IO.monoMsNow + IO.monoNanosNow + getHardwareConcurrency */
    lean_object *ms1 = lean_native_rt_io_mono_ms_now();
    lean_object *ms2 = lean_native_rt_io_mono_ms_now();
    if (!lean_nat_dec_le(ms1, ms2)) return 88;
    lean_native_dec_obj(ms1, 1);
    lean_native_dec_obj(ms2, 1);
    lean_object *ns1 = lean_native_rt_io_mono_nanos_now();
    lean_object *ns2 = lean_native_rt_io_mono_nanos_now();
    if (!lean_nat_dec_le(ns1, ns2)) return 89;
    lean_native_dec_obj(ns1, 1);
    lean_native_dec_obj(ns2, 1);
    if (lean_native_rt_internal_get_hardware_concurrency(lean_box(0)) < 1u) return 90;
    /* 7. Lean.Expr.data on a malloc'd Lean.Expr-layout ctor (verifying borrow!) */
    lean_object *expr_obj = (lean_object *)calloc(1, sizeof(lean_object) + 2 * sizeof(void *) + sizeof(uint64_t));
    expr_obj->m_rc = 1;
    expr_obj->m_cs_sz = (uint16_t)(sizeof(lean_object) + 2 * sizeof(void *) + sizeof(uint64_t));
    expr_obj->m_other = 2;
    expr_obj->m_tag = 5;
    lean_ctor_set_uint64(expr_obj, 2 * sizeof(void *), 0xdeadbeefcafebabeULL);
    if (lean_native_rt_expr_data(expr_obj) != 0xdeadbeefcafebabeULL || expr_obj->m_rc != 1) return 91;
    free(expr_obj);
    /* 8. ByteArray.get! (in-bounds, OOB scalar, OOB big Nat) */
    lean_object *bag = lean_native_rt_byte_array_empty();
    bag = lean_native_rt_byte_array_push(bag, 0x41);
    bag = lean_native_rt_byte_array_push(bag, 0x7a);
    if (lean_native_rt_byte_array_get(bag, lean_box(0)) != 0x41u ||
        lean_native_rt_byte_array_get(bag, lean_box(1)) != 0x7au ||
        lean_native_rt_byte_array_get(bag, lean_box(99)) != 0u) return 92;
    lean_object *big_bi = lean_cstr_to_nat("99999999999999999999999999999");
    if (lean_native_rt_byte_array_get(bag, big_bi) != 0u ||
        !lean_is_exclusive(bag) || !lean_is_exclusive(big_bi)) return 93;
    lean_native_dec_obj(big_bi, 1);
    lean_native_dec_obj(bag, 1);
    /* 9. Array.get!Internal (in-bounds owned return + OOB panic default) */
    lean_object *arr = lean_mk_empty_array();
    lean_object *ae0 = lean_mk_string("a0");
    lean_object *ae1 = lean_mk_string("a1");
    arr = lean_array_push(arr, ae0);
    arr = lean_array_push(arr, ae1);
    lean_object *adef = lean_mk_string("def");
    lean_object *ag1 = lean_native_rt_array_get(adef, arr, lean_box(1));
    if (strcmp(lean_string_cstr(ag1), "a1") != 0 || lean_is_exclusive(ag1)) return 94;
    lean_native_dec_obj(ag1, 1);
    lean_object *ag_oob = lean_native_rt_array_get(adef, arr, lean_box(99));
    if (ag_oob != adef || lean_is_exclusive(adef)) return 95;
    lean_native_dec_obj(ag_oob, 1);
    if (!lean_is_exclusive(adef) || !lean_is_exclusive(arr)) return 96;
    if (lean_native_rt_array_get(lean_box(7), arr, lean_box(99)) != lean_box(7)) return 97;
    lean_native_dec_obj(adef, 1);
    lean_native_dec_obj(arr, 1);
    /* 10. Char.ofNatAux (uint32_of_nat borrowed) + UInt32.ofBitVec (uint32_of_nat_mk owned!) */
    lean_object *bn1 = lean_nat_add(lean_nat_pow(lean_box(2), lean_box(64)), lean_box(42));
    if (lean_native_rt_uint32_of_nat(lean_box(0x12345678u)) != 0x12345678u ||
        lean_native_rt_uint32_of_nat(bn1) != 42u || !lean_is_exclusive(bn1)) return 98;
    lean_inc(bn1);
    if (lean_native_rt_uint32_of_nat_mk(lean_box(99)) != 99u ||
        lean_native_rt_uint32_of_nat_mk(bn1) != 42u || !lean_is_exclusive(bn1)) return 99;
    lean_native_dec_obj(bn1, 1);
  }
  /* Slice 37 (H3.2-HOSTED-IO-FS): live C ABI & @lean_native_dec_obj teardown probes for all 15 Wave A shims. */
  {
    lean_object *io_init = initialize_Init_System_IO(1);
    if (lean_io_result_is_error(io_init)) return 100;
    lean_native_dec_obj(io_init, 1);
    /* 1. getStdout / getStderr */
    lean_object *st_out = lean_native_rt_get_stdout();
    lean_object *st_err = lean_native_rt_get_stderr();
    if (lean_is_scalar(st_out) || lean_ptr_tag(st_out) > LeanMaxCtorTag) return 101;
    if (lean_is_scalar(st_err) || lean_ptr_tag(st_err) > LeanMaxCtorTag) return 102;
    lean_native_dec_obj(st_out, 1);
    lean_native_dec_obj(st_err, 1);
    /* 2. IO.FS.realPath (owned fname!): success path AND error path verifying RC returns to starting value */
    lean_object *rp_ok_arg = lean_mk_string("/tmp");
    lean_inc_ref(rp_ok_arg); /* RC = 2 */
    lean_object *rp_ok_res = lean_native_rt_io_realpath(rp_ok_arg); /* consumes 1 ref -> RC = 1 */
    if (lean_io_result_is_error(rp_ok_res) || !lean_is_exclusive(rp_ok_arg)) return 103;
    lean_native_dec_obj(rp_ok_res, 1);
    lean_native_dec_obj(rp_ok_arg, 1);
    lean_object *rp_err_arg = lean_mk_string("/nonexistent_s37_probe_path_xyz_999");
    lean_inc_ref(rp_err_arg); /* starting RC = 2 (we hold 1 ref, pass 1 owned ref to realPath) */
    lean_object *rp_err_res = lean_native_rt_io_realpath(rp_err_arg);
    if (!lean_io_result_is_error(rp_err_res)) return 104;
    lean_native_dec_obj(rp_err_res, 1);
    /* After releasing the IO.Error result, rp_err_arg's RC must return to 1 (our retained ref)! */
    if (!lean_is_exclusive(rp_err_arg)) return 105;
    lean_native_dec_obj(rp_err_arg, 1);
    /* 3. IO.FS.Handle.mk + Handle.read + System.FilePath.metadata (ok + error paths) */
    const char *tmp_path = "/tmp/s37_abi_probe_fixture.txt";
    FILE *fp = fopen(tmp_path, "wb");
    if (!fp) return 106;
    if (fwrite("hello_s37", 1, 9, fp) != 9) { fclose(fp); return 107; }
    fclose(fp);
    lean_object *p_ok = lean_mk_string(tmp_path);
    lean_object *h_res = lean_native_rt_io_prim_handle_mk(p_ok, 0 /* read */);
    if (lean_io_result_is_error(h_res) || !lean_is_exclusive(p_ok)) return 108;
    lean_object *h_obj = lean_io_result_get_value(h_res);
    lean_object *rd_res = lean_native_rt_io_prim_handle_read(h_obj, 5);
    if (lean_io_result_is_error(rd_res)) return 109;
    lean_object *rd_ba = lean_io_result_get_value(rd_res);
    if (lean_sarray_size(rd_ba) != 5 || memcmp(lean_sarray_cptr(rd_ba), "hello", 5) != 0) return 110;
    lean_native_dec_obj(rd_res, 1);
    lean_native_dec_obj(h_res, 1);
    lean_object *md_res = lean_native_rt_io_metadata(p_ok);
    if (lean_io_result_is_error(md_res) || !lean_is_exclusive(p_ok)) return 111;
    lean_native_dec_obj(md_res, 1);
    lean_native_dec_obj(p_ok, 1);
    remove(tmp_path);
    lean_object *p_bad = lean_mk_string("/nonexistent_s37_handle_xyz_999");
    lean_object *h_err = lean_native_rt_io_prim_handle_mk(p_bad, 0);
    if (!lean_io_result_is_error(h_err)) return 112;
    lean_native_dec_obj(h_err, 1);
    if (!lean_is_exclusive(p_bad)) return 122;
    lean_object *md_err = lean_native_rt_io_metadata(p_bad);
    if (!lean_io_result_is_error(md_err)) return 113;
    lean_native_dec_obj(md_err, 1);
    if (!lean_is_exclusive(p_bad)) return 123;
    lean_native_dec_obj(p_bad, 1);
    /* 4. Std.BaseMutex (new / tryLock / unlock / lock / unlock + dec_obj external teardown) */
    lean_object *mtx = lean_native_rt_io_basemutex_new();
    if (lean_is_scalar(mtx) || lean_ptr_tag(mtx) != LeanExternal) return 114;
    if (lean_native_rt_io_basemutex_try_lock(mtx) != 1 || !lean_is_exclusive(mtx)) return 115;
    if (lean_native_rt_io_basemutex_try_lock(mtx) != 0) return 116;
    lean_object *u1 = lean_native_rt_io_basemutex_unlock(mtx);
    lean_object *u2 = lean_native_rt_io_basemutex_lock(mtx);
    lean_object *u3 = lean_native_rt_io_basemutex_unlock(mtx);
    if (u1 != lean_box(0) || u2 != lean_box(0) || u3 != lean_box(0) || !lean_is_exclusive(mtx)) return 117;
    lean_native_dec_obj(mtx, 1);
    /* 5. Std.Condvar (new / notifyOne / notifyAll + wait signature check + dec_obj external teardown) */
    lean_object *cv = lean_native_rt_io_condvar_new();
    if (lean_is_scalar(cv) || lean_ptr_tag(cv) != LeanExternal) return 118;
    lean_object *u4 = lean_native_rt_io_condvar_notify_one(cv);
    lean_object *u5 = lean_native_rt_io_condvar_notify_all(cv);
    if (u4 != lean_box(0) || u5 != lean_box(0) || !lean_is_exclusive(cv)) return 119;
    lean_obj_res (*wait_fn)(b_lean_obj_arg, b_lean_obj_arg) = lean_native_rt_io_condvar_wait;
    if (!wait_fn) return 120;
    lean_native_dec_obj(cv, 1);
    /* 6. IO.Process.exit signature check (noreturn; symbol also verified by nm + nm -D) */
    lean_obj_res (*exit_fn)(uint8_t) = lean_native_rt_io_exit;
    if (!exit_fn) return 121;
  }
  /* Slice 39 (H3.2-WAVE-B-CONTAINERS): live C ABI probes for all 4 ST-pure container shims. */
  {
    /* Condition 2: ByteArray.beq (lean_native_rt_sarray_dec_eq) — equal, unequal, diff-len, empty, rc untouched */
    lean_object *ba_e1 = lean_native_rt_byte_array_empty();
    lean_object *ba_e2 = lean_native_rt_byte_array_empty();
    lean_object *ba_a1 = lean_native_rt_byte_array_push(lean_native_rt_byte_array_push(lean_native_rt_byte_array_empty(), 0x12), 0x34);
    lean_object *ba_a2 = lean_native_rt_byte_array_push(lean_native_rt_byte_array_push(lean_native_rt_byte_array_empty(), 0x12), 0x34);
    lean_object *ba_b  = lean_native_rt_byte_array_push(lean_native_rt_byte_array_push(lean_native_rt_byte_array_empty(), 0x12), 0x99);
    lean_object *ba_c  = lean_native_rt_byte_array_push(lean_native_rt_byte_array_empty(), 0x12);
    lean_inc_ref(ba_a1);
    lean_inc_ref(ba_a2);
    lean_inc_ref(ba_b);
    lean_inc_ref(ba_c);
    int rc_a1 = ba_a1->m_rc, rc_a2 = ba_a2->m_rc, rc_b = ba_b->m_rc, rc_c = ba_c->m_rc;
    if (lean_native_rt_sarray_dec_eq(ba_e1, ba_e2) != 1) return 130;
    if (lean_native_rt_sarray_dec_eq(ba_e1, ba_c) != 0) return 131;
    if (lean_native_rt_sarray_dec_eq(ba_a1, ba_a2) != 1) return 132;
    if (lean_native_rt_sarray_dec_eq(ba_a1, ba_b) != 0) return 133;
    if (lean_native_rt_sarray_dec_eq(ba_a1, ba_c) != 0) return 134;
    if (ba_a1->m_rc != rc_a1 || ba_a2->m_rc != rc_a2 || ba_b->m_rc != rc_b || ba_c->m_rc != rc_c) return 135;
    lean_native_dec_obj(ba_e1, 1);
    lean_native_dec_obj(ba_e2, 1);
    lean_dec_ref(ba_a1); lean_native_dec_obj(ba_a1, 1);
    lean_dec_ref(ba_a2); lean_native_dec_obj(ba_a2, 1);
    lean_dec_ref(ba_b);  lean_native_dec_obj(ba_b, 1);
    lean_dec_ref(ba_c);  lean_native_dec_obj(ba_c, 1);

    /* Condition 3: String.toList (lean_native_rt_string_data) — "" == (lean_object*)1 and UTF-8 List.cons teardown */
    lean_object *s_empty = lean_mk_string("");
    lean_object *l_empty = lean_native_rt_string_data(s_empty);
    if (l_empty != (lean_object *)1 || !lean_is_scalar(l_empty)) return 136;
    lean_object *s_utf8 = lean_mk_string("\xce\xb1\xce\xb2\xf0\x9f\x9a\x80"); /* "αβ🚀" */
    lean_inc_ref(s_utf8);
    int rc_s = s_utf8->m_rc;
    lean_object *l_utf8 = lean_native_rt_string_data(s_utf8);
    if (s_utf8->m_rc != rc_s - 1) return 137;
    lean_native_dec_obj(s_utf8, 1);
    const uint32_t expected_cps[3] = { 0x03B1u, 0x03B2u, 0x1F680u };
    lean_object *cur = l_utf8;
    for (int ci = 0; ci < 3; ci++) {
      if (lean_is_scalar(cur) || lean_obj_tag(cur) != 1) return 138;
      if (lean_unbox(lean_ctor_get(cur, 0)) != expected_cps[ci]) return 139;
      cur = lean_ctor_get(cur, 1);
    }
    if (cur != (lean_object *)1) return 140;
    lean_native_dec_obj(l_utf8, 1);

    /* Condition 4: ByteArray.mk / ByteArray.data round-trip + input refcount consumption */
    const uint8_t sample_bytes[5] = { 0x00, 0x2A, 0x7F, 0x80, 0xFF };
    lean_object *arr_in = lean_mk_empty_array_with_capacity(lean_box(5));
    for (int bi = 0; bi < 5; bi++) arr_in = lean_array_push(arr_in, lean_box(sample_bytes[bi]));
    lean_inc_ref(arr_in);
    int rc_arr = arr_in->m_rc;
    lean_object *ba_rt = lean_native_rt_byte_array_mk(arr_in);
    if (arr_in->m_rc != rc_arr - 1) return 141;
    lean_native_dec_obj(arr_in, 1);
    if (lean_is_scalar(ba_rt) || lean_sarray_size(ba_rt) != 5) return 142;
    for (int bi = 0; bi < 5; bi++) {
      if (lean_sarray_cptr(ba_rt)[bi] != sample_bytes[bi]) return 143;
    }
    lean_inc_ref(ba_rt);
    int rc_ba = ba_rt->m_rc;
    lean_object *arr_out = lean_native_rt_byte_array_data(ba_rt);
    if (ba_rt->m_rc != rc_ba - 1) return 144;
    lean_native_dec_obj(ba_rt, 1);
    if (lean_is_scalar(arr_out) || lean_array_size(arr_out) != 5) return 145;
    for (int bi = 0; bi < 5; bi++) {
      lean_object *el = lean_array_get_core(arr_out, (size_t)bi);
      if (!lean_is_scalar(el) || lean_unbox(el) != sample_bytes[bi]) return 146;
    }
    lean_native_dec_obj(arr_out, 1);
    /* Empty Array UInt8 -> mk -> data round-trip */
    lean_object *ba_z = lean_native_rt_byte_array_mk(lean_mk_empty_array());
    if (lean_sarray_size(ba_z) != 0) return 147;
    lean_object *arr_z = lean_native_rt_byte_array_data(ba_z);
    if (lean_array_size(arr_z) != 0) return 148;
    lean_native_dec_obj(arr_z, 1);
  }
  puts("ABI_PROBE_OK");
  return 0;
}
"""

LLVM_TRAMPOLINE_C = r"""
#include <stdint.h>
extern void *lean_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
extern void *lean_native_alloc_raw(uint64_t sz);
extern void lean_native_free_obj(void *o);
extern void lean_native_dec_obj(void *o, uint64_t c);
extern void *lean_native_ensure_exclusive_e1(void *arr);

void *probe_llvm_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
void *probe_llvm_alloc_raw(uint64_t sz);
void probe_llvm_free_obj(void *o);
void probe_llvm_dec_obj(void *o, uint64_t c);
void *probe_llvm_ensure_exclusive_e1(void *arr);

void *probe_llvm_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz) {
  return lean_alloc_ctor(tag, num_objs, scalar_sz);
}
void *probe_llvm_alloc_raw(uint64_t sz) {
  return lean_native_alloc_raw(sz);
}
void probe_llvm_free_obj(void *o) {
  lean_native_free_obj(o);
}
void probe_llvm_dec_obj(void *o, uint64_t c) {
  lean_native_dec_obj(o, c);
}
void *probe_llvm_ensure_exclusive_e1(void *arr) {
  return lean_native_ensure_exclusive_e1(arr);
}
"""

HOSTED_ALLOC_PROBE_C = r"""
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void lean_initialize_runtime_module(void);
lean_obj_res initialize_Init_System_IO(uint8_t builtin);
lean_obj_res lean_get_stdout(void);
extern void *probe_llvm_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
extern void probe_llvm_dec_obj(void *o, uint64_t c);
extern void *probe_llvm_ensure_exclusive_e1(void *arr);
__attribute__((weak)) extern lean_obj_res lean_native_rt_alloc_ctor(unsigned, unsigned, unsigned);

static size_t align8(size_t sz) { return (sz + 7u) & ~(size_t)7u; }

static int check_ctor_alloc_and_teardown(unsigned tag, unsigned nobjs, unsigned ssz,
                                         int use_lean_free, int with_lean_child) {
  size_t raw_sz = sizeof(lean_object) + (size_t)nobjs * sizeof(void *) + (size_t)ssz;
  size_t al_sz = align8(raw_sz);
  /* Poison a mimalloc block of the exact aligned size class so any missing tail zeroing is caught. */
  lean_object *poison = lean_alloc_object(al_sz);
  memset((uint8_t *)poison + sizeof(lean_object), 0xAA, al_sz - sizeof(lean_object));
  poison->m_rc = 1;
  poison->m_cs_sz = (uint16_t)al_sz;
  poison->m_other = (uint8_t)nobjs;
  poison->m_tag = (uint8_t)tag;
  lean_free_object(poison);

  lean_object *o = (lean_object *)probe_llvm_alloc_ctor(tag, nobjs, ssz);
  if (!o) return 10;
  if (o->m_rc != 1 || o->m_tag != (uint8_t)tag || o->m_other != (uint8_t)nobjs) return 11;
  if ((size_t)o->m_cs_sz != al_sz) return 12;
  if (lean_object_byte_size(o) != al_sz) return 13;
  /* Verify trailing padding bytes [raw_sz .. al_sz) are zeroed (lean.h:532-557). */
  const uint8_t *bytes = (const uint8_t *)o;
  for (size_t k = raw_sz; k < al_sz; k++) {
    if (bytes[k] != 0) return 14;
  }
  for (unsigned j = 0; j < nobjs; j++) {
    lean_object *child = (with_lean_child && j == 0) ? lean_mk_string("s36_child") : lean_box(j + 1);
    lean_ctor_set(o, j, child);
  }
  if (use_lean_free) {
    lean_dec_ref_cold(o);
  } else {
    probe_llvm_dec_obj(o, 1);
  }
  return 0;
}

int main(void) {
  lean_initialize_runtime_module();
  lean_object *io_init = initialize_Init_System_IO(1);
  if (lean_io_result_is_error(io_init)) return 1;
  probe_llvm_dec_obj(io_init, 1);

#if PROBE_EXPECT_RT
  if (lean_native_rt_alloc_ctor == NULL) return 2;
#else
  if (lean_native_rt_alloc_ctor != NULL) return 3;
#endif

  static const unsigned sszs[] = {0, 1, 2, 3, 5, 7, 8, 9, 12, 15, 16};
  static const unsigned tags[] = {0, 1, 42, 243};
  for (size_t ti = 0; ti < sizeof(tags) / sizeof(tags[0]); ti++) {
    for (unsigned nobjs = 0; nobjs <= 3; nobjs++) {
      for (size_t si = 0; si < sizeof(sszs) / sizeof(sszs[0]); si++) {
        int rc = check_ctor_alloc_and_teardown(tags[ti], nobjs, sszs[si], 0, 1);
        if (rc != 0) return rc;
        rc = check_ctor_alloc_and_teardown(tags[ti], nobjs, sszs[si], 1, 1);
        if (rc != 0) return rc + 20;
      }
    }
  }

  /* Verify IO.getStdout produces a real non-scalar stream ctor safely dec'd by lean_native_dec_obj. */
  lean_object *out_stream = lean_get_stdout();
  if (lean_is_scalar(out_stream) || lean_ptr_tag(out_stream) > LeanMaxCtorTag) return 40;
  probe_llvm_dec_obj(out_stream, 1);

  /* 10,000-iteration cross-boundary stress loop. */
  for (int iter = 0; iter < 10000; iter++) {
    unsigned ssz = sszs[(size_t)iter % (sizeof(sszs) / sizeof(sszs[0]))];
    unsigned nobjs = (unsigned)(iter % 3);
    unsigned tag = tags[(size_t)iter % (sizeof(tags) / sizeof(tags[0]))];
    int rc = check_ctor_alloc_and_teardown(tag, nobjs, ssz, iter & 1, 1);
    if (rc != 0) return 50 + rc;

    /* Lean-allocated 3-node List Char (['a', 'b', 0xe9]; lean_string_data removed in v4.36.0),
       IO.Result.ok, IO.Error, ByteArray.mk/data -> dec_obj. */
    lean_object *c2 = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(c2, 0, lean_box_uint32(0xe9u));
    lean_ctor_set(c2, 1, lean_box(0));
    lean_object *c1 = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(c1, 0, lean_box_uint32('b'));
    lean_ctor_set(c1, 1, c2);
    lean_object *chars = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(chars, 0, lean_box_uint32('a'));
    lean_ctor_set(chars, 1, c1);
    probe_llvm_dec_obj(chars, 1);

    lean_object *ok_res = lean_io_result_mk_ok(lean_mk_string("ok"));
    probe_llvm_dec_obj(ok_res, 1);

    lean_object *err_obj = lean_mk_io_user_error(lean_mk_string("err"));
    probe_llvm_dec_obj(err_obj, 1);

    lean_object *u8arr = lean_mk_empty_array_with_capacity(lean_box(4));
    u8arr = lean_array_push(u8arr, lean_box(0x41));
    u8arr = lean_array_push(u8arr, lean_box(0x42));
    lean_object *ba = lean_byte_array_mk(u8arr);
    lean_object *arr_back = lean_byte_array_data(ba);
    if (lean_array_size(arr_back) != 2) return 70;
    probe_llvm_dec_obj(arr_back, 1);

    if ((iter & 7) == 0) {
      lean_object *st = lean_get_stdout();
      probe_llvm_dec_obj(st, 1);
    }

    /* Shared ByteArray cloned via emitted @lean_native_ensure_exclusive_e1 -> assert m_cs_sz == 0,
       free clone via lean_dec_ref_cold (and alternate with probe_llvm_dec_obj). */
    lean_object *sba = lean_alloc_sarray(1, 37, 37);
    for (size_t j = 0; j < 37; j++) lean_sarray_cptr(sba)[j] = (uint8_t)(j ^ (uint8_t)iter);
    lean_inc_ref(sba);
    lean_object *clone = (lean_object *)probe_llvm_ensure_exclusive_e1(sba);
    if (clone == sba || clone->m_rc != 1 || clone->m_cs_sz != 0 ||
        clone->m_tag != LeanScalarArray || lean_sarray_size(clone) != 37 ||
        lean_sarray_capacity(clone) != 37 || sba->m_rc != 1) return 71;
    if (memcmp(lean_sarray_cptr(clone), lean_sarray_cptr(sba), 37) != 0) return 72;
    if (iter & 1) {
      lean_dec_ref_cold(clone);
      probe_llvm_dec_obj(sba, 1);
    } else {
      probe_llvm_dec_obj(clone, 1);
      lean_dec_ref_cold(sba);
    }
  }

  puts(PROBE_EXPECT_RT ? "MODE1_HOSTED_OK" : "MODE2_DIRECT_OK");
  return 0;
}
"""

STANDALONE_ALLOC_PROBE_C = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  int32_t m_rc;
  uint16_t m_cs_sz;
  uint8_t m_other;
  uint8_t m_tag;
} std_obj;

typedef struct {
  std_obj m_header;
  uint64_t m_size;
  uint64_t m_capacity;
  uint8_t m_data[];
} std_sarray;

extern void *probe_llvm_alloc_ctor(unsigned tag, unsigned num_objs, unsigned scalar_sz);
extern void *probe_llvm_alloc_raw(uint64_t sz);
extern void probe_llvm_free_obj(void *o);
extern void probe_llvm_dec_obj(void *o, uint64_t c);
extern void *probe_llvm_ensure_exclusive_e1(void *arr);

__attribute__((weak)) extern void *lean_native_rt_alloc_ctor(unsigned, unsigned, unsigned);
__attribute__((weak)) extern void *lean_alloc_object(size_t);
__attribute__((weak)) extern void lean_free_object(void *);
__attribute__((weak)) extern void lean_dec_ref_cold(void *);

static size_t align8(size_t sz) { return (sz + 7u) & ~(size_t)7u; }

int main(void) {
  /* Confirm true standalone linkage: zero Lean runtime symbols present. */
  if (lean_native_rt_alloc_ctor != NULL || lean_alloc_object != NULL ||
      lean_free_object != NULL || lean_dec_ref_cold != NULL) return 1;

  static const unsigned sszs[] = {0, 1, 2, 3, 5, 7, 8, 9, 12, 15, 16};
  static const unsigned tags[] = {0, 1, 42, 243};

  for (int iter = 0; iter < 10000; iter++) {
    unsigned ssz = sszs[(size_t)iter % (sizeof(sszs) / sizeof(sszs[0]))];
    unsigned tag = tags[(size_t)iter % (sizeof(tags) / sizeof(tags[0]))];
    size_t raw_sz = 8u + 8u + (size_t)ssz;
    size_t al_sz = align8(raw_sz);

    /* Poison a freed malloc block so trailing-word zeroing is exercised. */
    void *p = malloc(al_sz);
    if (!p) return 2;
    memset(p, 0xAA, al_sz);
    free(p);

    std_obj *child = (std_obj *)probe_llvm_alloc_ctor(1, 0, ssz);
    if (!child || child->m_rc != 1 || child->m_cs_sz != (uint16_t)align8(8u + ssz) ||
        child->m_other != 0 || child->m_tag != 1) return 3;

    std_obj *outer = (std_obj *)probe_llvm_alloc_ctor(tag, 1, ssz);
    if (!outer || outer->m_rc != 1 || outer->m_cs_sz != (uint16_t)al_sz ||
        outer->m_other != 1 || outer->m_tag != (uint8_t)tag) return 4;
    const uint8_t *bytes = (const uint8_t *)outer;
    for (size_t k = raw_sz; k < al_sz; k++) {
      if (bytes[k] != 0) return 5;
    }
    *(void **)((uint8_t *)outer + 8) = child;
    probe_llvm_dec_obj(outer, 1);

    /* Shared sarray cloned via emitted @lean_native_ensure_exclusive_e1: dirty m_cs_sz -> 0. */
    std_sarray *arr = (std_sarray *)probe_llvm_alloc_raw(24u + 37u);
    if (!arr) return 6;
    arr->m_header.m_rc = 2;
    arr->m_header.m_cs_sz = 0x1234u;
    arr->m_header.m_other = 1;
    arr->m_header.m_tag = 248;
    arr->m_size = 37;
    arr->m_capacity = 37;
    for (size_t j = 0; j < 37; j++) arr->m_data[j] = (uint8_t)(j ^ (uint8_t)iter);

    std_sarray *clone = (std_sarray *)probe_llvm_ensure_exclusive_e1(arr);
    if (!clone || clone == arr || clone->m_header.m_rc != 1 || clone->m_header.m_cs_sz != 0 ||
        clone->m_header.m_tag != 248 || clone->m_size != 37 || clone->m_capacity != 37 ||
        arr->m_header.m_rc != 1) return 7;
    if (memcmp(clone->m_data, arr->m_data, 37) != 0) return 8;
    probe_llvm_free_obj(clone);
    probe_llvm_free_obj(arr);
  }

  puts("MODE3_STANDALONE_OK");
  return 0;
}
"""


def fail(msg: str) -> None:
    print(f"[h3-runtime-sig-check] FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def lean_prefix() -> Path:
    out = subprocess.run(["lean", "--print-prefix"], cwd=LEAN_DIR, check=True,
                         capture_output=True, text=True)
    return Path(out.stdout.strip())


def export(flag: str) -> str:
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    out = subprocess.run(["lake", "env", "lean", "--run", str(GEN), flag], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


def norm(ty: str) -> str:
    ty = re.sub(r"\bLEAN_ALWAYS_INLINE\b", "", ty)
    ty = re.sub(r"\s*\*\s*", " *", ty.strip())
    return re.sub(r"\s+", " ", ty).strip()


def strip_param_name(p: str) -> str:
    """Drop a trailing parameter name; an unnamed parameter (`size_t`, `lean_object *`) is kept
    whole (`LEAN_EXPORT lean_obj_res lean_string_of_usize(size_t);`)."""
    p = p.strip()
    stripped = re.sub(r"\s*\b\w+$", "", p)
    return p if not stripped or stripped.endswith(("(", ",")) else stripped


def header_protos(lean_h: str) -> dict[str, tuple[str, list[str]]]:
    """name -> (return type, [param types]) for static inline / LEAN_EXPORT prototypes."""
    protos: dict[str, tuple[str, list[str]]] = {}
    pat = re.compile(r"^(?:static inline|LEAN_EXPORT)\s+([^(;{]*?)\b(lean_\w+)\(([^)]*)\)",
                     re.M)
    for m in pat.finditer(lean_h):
        ret = norm(m.group(1).replace("static inline", ""))
        params = [] if m.group(3).strip() in ("", "void") else [
            norm(strip_param_name(p)) for p in m.group(3).split(",")]
        protos.setdefault(m.group(2), (ret, params))
    return protos


def compatible(table_ty: str, header_ty: str, objs: dict[str, set[str]]) -> bool:
    return table_ty in objs.get(header_ty, {header_ty})


def sig_disagreements(entries: list[dict], protos: dict) -> list[str]:
    bad = []
    for e in entries:
        if e["sym"] not in protos:
            bad.append(f"{e['sym']}: no prototype in lean.h")
            continue
        ret, params = protos[e["sym"]]
        if len(params) != len(e["args"]):
            bad.append(f"{e['sym']}: arity {len(e['args'])} != lean.h {len(params)}")
        bad += [f"{e['sym']}: arg {i} {t} vs lean.h {h}"
                for i, (t, h) in enumerate(zip(e["args"], params))
                if not compatible(t, h, OBJ_MODES)]
        if not compatible(e["ret"], ret, RET_OBJ):
            bad.append(f"{e['sym']}: ret {e['ret']} vs lean.h {ret}")
    return bad


def derived_disagreements(derived: list[dict], protos: dict) -> list[str]:
    """H3.2-P1: a derived shim is built from one `lean.h` helper (`uses`), whose prototype must
    take exactly `uses_args`; the shim itself borrows its object arguments (`args`)."""
    bad = []
    for e in derived:
        if e["uses"] not in protos:
            bad.append(f"{e['shim']}: uses {e['uses']} with no prototype in lean.h")
            continue
        _, params = protos[e["uses"]]
        if len(params) != len(e["uses_args"]):
            bad.append(f"{e['shim']}: {e['uses']} arity {len(params)} != {len(e['uses_args'])}")
        bad += [f"{e['shim']}: {e['uses']} arg {i} {t} vs lean.h {h}"
                for i, (t, h) in enumerate(zip(e["uses_args"], params))
                if not compatible(t, h, OBJ_MODES)]
    return bad


def find_clang() -> tuple[str, list[str]] | None:
    """Resolve clang without tripping over Lean's bundled toolchain clang in PATH."""
    clang = "/usr/bin/clang" if os.access("/usr/bin/clang", os.X_OK) else shutil.which("clang")
    if not clang:
        return None
    inc_clang = Path(clang).resolve().parent.parent / "include" / "clang"
    extra = [f"-isystem{inc_clang}"] if inc_clang.is_dir() else []
    return clang, extra


def emit_dec_obj_llvm_ir(td: str) -> str:
    """Emit the actual LLVM runtime helpers from LeanNative.Backend.LLVM for the live dec_obj probe."""
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    snippet_file = Path(td, "emit_dec_obj.lean")
    snippet_file.write_text(
        "import LeanNative.Backend.LLVM\n"
        "open LeanNative.IR in\n"
        "def main : IO Unit := do\n"
        "  let d : LNIRDecl := { name := \"probe_noop\", "
        "params := [{ id := 0, name := \"x\", ty := .i64 }], retTy := .i64, "
        "body := .ret 0, assurance := .tested }\n"
        "  IO.println (LeanNative.Backend.LLVM.emitLLVMOptimized "
        "{ moduleName := \"dec_obj_probe\", decls := [d] })\n"
    )
    out = subprocess.run(["lake", "env", "lean", "--run", str(snippet_file)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


def emit_slice38_box_escape_llvm_ir(td: str) -> str:
    """Slice 38 (Batch 2B, C11 + C6): lower real LCNF decls through RealLCNFBridge and emit
    hosted 64-bit LLVM IR for live C ABI round-trip probing against stock libleanshared.so."""
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    snippet_file = Path(td, "emit_s38.lean")
    snippet_file.write_text(
        "import LeanNative.IR.RealLCNFBridge\n"
        "import LeanNative.Backend.LLVM\n"
        "open Lean Lean.Compiler.LCNF LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.Backend.LLVM\n"
        "def fv (n : Nat) : FVarId := { name := .num `s38 n }\n"
        "def mkP (n : Nat) (ty : Expr) : Param .impure :=\n"
        "  { fvarId := fv n, binderName := .num `p n, type := ty, borrow := false }\n"
        "def mkL (n : Nat) (ty : Expr) (v : LetValue .impure) : LetDecl .impure :=\n"
        "  { fvarId := fv n, binderName := .num `x n, type := ty, value := v }\n"
        "def mkD (name : Name) (ps : Array (Param .impure)) (ty : Expr) (c : Code .impure) : Decl .impure :=\n"
        "  { name, levelParams := [], type := ty, params := ps, value := .code c, inlineAttr? := none }\n"
        "def layouts : List (Name × RcCtorLayoutSpec) :=\n"
        "  [ (``List.cons, { ctorName := ``List.cons, cidx := 1, objSlots := 2 }),\n"
        "    (``Option.some, { ctorName := ``Option.some, cidx := 1, objSlots := 1 }) ]\n"
        "def nullaries : List (Name × Nat) :=\n"
        "  [ (``List.nil, 0), (``Ordering.eq, 1), (``Option.none, 0) ]\n"
        "def mkCtx (ps : List (FVarId × LNIRType)) (callees : List (Name × String) := [])\n"
        "    (abi : List (Name × List (Bool × Bool)) := []) : RealBridgeCtx :=\n"
        "  { paramTypeMap := ps, allowStage1DHeap := true, arch := .x86_64,\n"
        "    ctorLayouts := layouts, nullaryCtors := nullaries,\n"
        "    localCallees := callees, calleeParamAbi := abi }\n"
        "def listNil : CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }\n"
        "def listCons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }\n"
        "def ordEq : CtorInfo := { name := ``Ordering.eq, cidx := 1, size := 0, usize := 0, ssize := 0 }\n"
        "def optNone : CtorInfo := { name := ``Option.none, cidx := 0, size := 0, usize := 0, ssize := 0 }\n"
        "def optSome : CtorInfo := { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }\n"
        "def lowerOrFail (ctx : RealBridgeCtx) (d : Decl .impure) (sym : String) : IO LNIRDecl :=\n"
        "  match lowerRealLCNFDecl 32 ctx d sym with\n"
        "  | .ok lnir => pure lnir\n"
        "  | .error e => throw <| IO.userError s!\"lower {sym} failed: {e}\"\n"
        "def main : IO Unit := do\n"
        "  let obj := ImpureType.object\n"
        "  let u8 := ImpureType.uint8\n"
        "  let u64 := ImpureType.uint64\n"
        "  let f32 := ImpureType.float32\n"
        "  let dConsNil ← lowerOrFail (mkCtx [(fv 1, .objPtr)])\n"
        "    (mkD `s38_live_cons_nil #[mkP 1 obj] obj\n"
        "      (.let (mkL 2 obj (.ctor listNil #[]))\n"
        "        (.let (mkL 3 obj (.ctor listCons #[.fvar (fv 1), .fvar (fv 2)])) (.return (fv 3)))))\n"
        "    \"s38_live_cons_nil\"\n"
        "  let dSomeOrdEq ← lowerOrFail (mkCtx [])\n"
        "    (mkD `s38_live_some_ord_eq #[] obj\n"
        "      (.let (mkL 1 obj (.ctor ordEq #[]))\n"
        "        (.let (mkL 2 obj (.ctor optSome #[.fvar (fv 1)])) (.return (fv 2)))))\n"
        "    \"s38_live_some_ord_eq\"\n"
        "  let dRetNone ← lowerOrFail (mkCtx [])\n"
        "    (mkD `s38_live_ret_none #[] obj\n"
        "      (.let (mkL 1 obj (.ctor optNone #[])) (.return (fv 1))))\n"
        "    \"s38_live_ret_none\"\n"
        "  let dBoxU8 ← lowerOrFail (mkCtx [(fv 1, .i8)])\n"
        "    (mkD `s38_live_box_u8 #[mkP 1 u8] obj\n"
        "      (.let (mkL 2 obj (.box u8 (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_box_u8\"\n"
        "  let dUnboxU8 ← lowerOrFail (mkCtx [(fv 1, .objPtr)])\n"
        "    (mkD `s38_live_unbox_u8 #[mkP 1 obj] u8\n"
        "      (.let (mkL 2 u8 (.unbox (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_unbox_u8\"\n"
        "  let dBoxU64 ← lowerOrFail (mkCtx [(fv 1, .i64)])\n"
        "    (mkD `s38_live_box_u64 #[mkP 1 u64] obj\n"
        "      (.let (mkL 2 obj (.box u64 (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_box_u64\"\n"
        "  let dUnboxU64 ← lowerOrFail (mkCtx [(fv 1, .objPtr)])\n"
        "    (mkD `s38_live_unbox_u64 #[mkP 1 obj] u64\n"
        "      (.let (mkL 2 u64 (.unbox (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_unbox_u64\"\n"
        "  let dBoxF32 ← lowerOrFail (mkCtx [(fv 1, .f32)])\n"
        "    (mkD `s38_live_box_f32 #[mkP 1 f32] obj\n"
        "      (.let (mkL 2 obj (.box f32 (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_box_f32\"\n"
        "  let dUnboxF32 ← lowerOrFail (mkCtx [(fv 1, .objPtr)])\n"
        "    (mkD `s38_live_unbox_f32 #[mkP 1 obj] f32\n"
        "      (.let (mkL 2 f32 (.unbox (fv 1))) (.return (fv 2))))\n"
        "    \"s38_live_unbox_f32\"\n"
        "  let dBorCall ← lowerOrFail\n"
        "    (mkCtx [(fv 1, .i64)] [(`s38_live_unbox_u64, \"s38_live_unbox_u64\")]\n"
        "      [(`s38_live_unbox_u64, [(true, true)])])\n"
        "    (mkD `s38_live_call_bor_u64 #[mkP 1 u64] u64\n"
        "      (.let (mkL 2 obj (.box u64 (fv 1)))\n"
        "        (.let (mkL 3 u64 (.fap `s38_live_unbox_u64 #[.fvar (fv 2)] rfl)) (.return (fv 3)))))\n"
        "    \"s38_live_call_bor_u64\"\n"
        "  let mod : LNIRModule := {\n"
        "    moduleName := \"s38_live_probe\",\n"
        "    decls := [dConsNil, dSomeOrdEq, dRetNone, dBoxU8, dUnboxU8,\n"
        "              dBoxU64, dUnboxU64, dBoxF32, dUnboxF32, dBorCall]\n"
        "  }\n"
        "  if let some bad := findUnsupportedLLVMCallWith? true mod then\n"
        "    throw <| IO.userError s!\"findUnsupportedLLVMCallWith? rejected {bad}\"\n"
        "  IO.println (emitLLVMOptimized mod)\n"
    )
    out = subprocess.run(["lake", "env", "lean", "--run", str(snippet_file)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


BOX_AT_ESCAPE_PROBE_C = r'''
#include <lean/lean.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern lean_obj_res s38_live_cons_nil(lean_obj_arg x);
extern lean_obj_res s38_live_some_ord_eq(void);
extern lean_obj_res s38_live_ret_none(void);
extern lean_obj_res s38_live_box_u8(uint8_t v);
extern uint8_t s38_live_unbox_u8(lean_obj_arg o);
extern lean_obj_res s38_live_box_u64(uint64_t v);
extern uint64_t s38_live_unbox_u64(lean_obj_arg o);
extern lean_obj_res s38_live_box_f32(uint64_t v_bits);
extern uint64_t s38_live_unbox_f32(lean_obj_arg o);
extern uint64_t s38_live_call_bor_u64(uint64_t v);
extern uint64_t lean_native_ctor_tag(void *o);

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "S38_FAIL: %s\n", msg); return 1; } } while (0)

int main(void) {
    /* 1. List.cons x [] round-trip with stock lean.h */
    lean_obj_res c = s38_live_cons_nil(lean_box(42));
    CHECK(!lean_is_scalar(c), "cons must be heap object");
    CHECK(lean_obj_tag(c) == 1, "List.cons tag == 1");
    CHECK(lean_ctor_get(c, 0) == lean_box(42), "List.cons head == lean_box(42)");
    lean_object *tl = lean_ctor_get(c, 1);
    CHECK(lean_is_scalar(tl), "List.nil tail must be scalar (tagged immediate)");
    CHECK(tl == lean_box(0), "List.nil tail == lean_box(0) == (void*)1");
    CHECK(lean_unbox(tl) == 0, "lean_unbox(List.nil) == 0");
    CHECK(lean_obj_tag(tl) == 0, "lean_obj_tag(List.nil) == 0");
    CHECK(lean_native_ctor_tag(tl) == 0, "lean_native_ctor_tag(List.nil) == 0");
    lean_dec(c);

    /* 2. Option.some Ordering.eq (cidx = 1 nullary ctor, NOT 0!) */
    lean_obj_res some_eq = s38_live_some_ord_eq();
    CHECK(!lean_is_scalar(some_eq), "Option.some must be heap object");
    CHECK(lean_obj_tag(some_eq) == 1, "Option.some tag == 1");
    lean_object *ord = lean_ctor_get(some_eq, 0);
    CHECK(lean_is_scalar(ord), "Ordering.eq must be scalar");
    CHECK(ord == lean_box(1), "Ordering.eq == lean_box(1) == (void*)3");
    CHECK(lean_obj_tag(ord) == 1, "lean_obj_tag(Ordering.eq) == 1");
    CHECK(lean_native_ctor_tag(ord) == 1, "lean_native_ctor_tag(Ordering.eq) == 1");
    lean_dec(some_eq);

    /* 3. Option.none direct heap-pointer return */
    lean_obj_res none_v = s38_live_ret_none();
    CHECK(lean_is_scalar(none_v), "Option.none must be scalar");
    CHECK(none_v == lean_box(0), "Option.none == lean_box(0)");
    CHECK(lean_obj_tag(none_v) == 0, "lean_obj_tag(Option.none) == 0");

    /* 4. UInt8 .box/.unbox through stock Array (push + get + dec) */
    lean_obj_res arr8 = lean_mk_empty_array();
    lean_obj_res b8 = s38_live_box_u8(0xAB);
    CHECK(lean_is_scalar(b8), "boxed UInt8 is scalar");
    CHECK(lean_unbox(b8) == 0xAB, "stock lean_unbox(UInt8) == 0xAB");
    arr8 = lean_array_push(arr8, b8);
    lean_object *e8 = lean_array_get_core(arr8, 0);
    CHECK(s38_live_unbox_u8(e8) == 0xAB, "s38_live_unbox_u8 round-trip");
    lean_dec(arr8);

    /* 5. UInt64 .box/.unbox through stock Array (push + get + dec) */
    const uint64_t u64_val = 0xDEADBEEFCAFEBABEULL;
    lean_obj_res arr64 = lean_mk_empty_array();
    lean_obj_res b64 = s38_live_box_u64(u64_val);
    CHECK(!lean_is_scalar(b64), "boxed UInt64 is heap object");
    CHECK(b64->m_rc == 1, "boxed UInt64 m_rc == 1");
    CHECK(lean_unbox_uint64(b64) == u64_val, "stock lean_unbox_uint64 exact");
    arr64 = lean_array_push(arr64, b64);
    lean_object *e64 = lean_array_get_core(arr64, 0);
    CHECK(s38_live_unbox_u64(e64) == u64_val, "s38_live_unbox_u64 exact");
    lean_dec(arr64);
    /* Also verify s38_live_unbox_u64 on stock lean_box_uint64 */
    lean_obj_res stock_b64 = lean_box_uint64(0x0123456789ABCDEFULL);
    CHECK(s38_live_unbox_u64(stock_b64) == 0x0123456789ABCDEFULL, "unbox stock lean_box_uint64");
    lean_dec(stock_b64);

    /* 6. Float32 .box/.unbox (including -0.0f sign bit!) through stock Array */
    const float f32_cases[3] = { -3.25f, 0x1.abcdefp-17f, -0.0f };
    for (int i = 0; i < 3; i++) {
        uint32_t in_bits = 0;
        memcpy(&in_bits, &f32_cases[i], sizeof(uint32_t));
        lean_obj_res arrf = lean_mk_empty_array();
        lean_obj_res bf = s38_live_box_f32((uint64_t)in_bits);
        CHECK(!lean_is_scalar(bf), "boxed Float32 is heap object");
        CHECK(bf->m_rc == 1, "boxed Float32 m_rc == 1");
        float stock_f = lean_unbox_float32(bf);
        uint32_t stock_bits = 0;
        memcpy(&stock_bits, &stock_f, sizeof(uint32_t));
        CHECK(stock_bits == in_bits, "stock lean_unbox_float32 bit-exact");
        arrf = lean_array_push(arrf, bf);
        lean_object *ef = lean_array_get_core(arrf, 0);
        uint64_t out_bits = s38_live_unbox_f32(ef);
        CHECK(out_bits == (uint64_t)in_bits, "s38_live_unbox_f32 bit-exact");
        lean_dec(arrf);
        /* Also verify s38_live_unbox_f32 on stock lean_box_float32 */
        lean_obj_res stock_bf = lean_box_float32(f32_cases[i]);
        CHECK(s38_live_unbox_f32(stock_bf) == (uint64_t)in_bits, "unbox stock lean_box_float32 bit-exact");
        lean_dec(stock_bf);
    }

    /* 7. C4 borrowed (@&) ptr-ABI heap-width box stress (10,000 iters, caller decRef frees box) */
    for (uint64_t i = 0; i < 10000; i++) {
        uint64_t v = 0x55AA000000000000ULL ^ (i * 2654435761ULL);
        uint64_t got = s38_live_call_bor_u64(v);
        CHECK(got == v, "borrowed ptr-ABI u64 round-trip");
    }

    /* 8. C6 NULL guard on @lean_native_ctor_tag */
    CHECK(lean_native_ctor_tag(NULL) == 0, "lean_native_ctor_tag(NULL) == 0");

    printf("S38_BOX_ESCAPE_OK\n");
    return 0;
}
'''


def emit_slice40a_mt_rc_llvm_ir(td: str) -> str:
    """Slice 40A (Batch 2C): emit hosted 64-bit -O3 LLVM IR containing @lean_native_inc,
    @lean_native_dec, @lean_native_dec_obj, AND -O3 inline emitRefCountOp decls (both
    singleThreaded and atomic rcModes, plus count==0 no-op) for live 4-thread MT C ABI stress."""
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    snippet_file = Path(td, "emit_s40a.lean")
    snippet_file.write_text(
        "import LeanNative.Backend.LLVM\n"
        "open LeanNative.IR LeanNative.Backend.LLVM\n"
        "def main : IO Unit := do\n"
        "  let dIncSt : LNIRDecl := {\n"
        "    name := \"s40a_inline_inc_st\",\n"
        "    params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .objPtr, body := .incRef 0 1 (.ret 0), assurance := .tested\n"
        "  }\n"
        "  let dDecSarrSt : LNIRDecl := {\n"
        "    name := \"s40a_inline_dec_sarray_st\",\n"
        "    params := [{ id := 0, name := \"o\", ty := .sarray .i8 }],\n"
        "    retTy := .sarray .i8, body := .decRef 0 1 (.ret 0), assurance := .tested\n"
        "  }\n"
        "  let dRcAtomic : LNIRDecl := {\n"
        "    name := \"s40a_inline_rc_atomic\",\n"
        "    params := [{ id := 0, name := \"o\", ty := .objPtr },\n"
        "               { id := 1, name := \"a\", ty := .sarray .i64 },\n"
        "               { id := 2, name := \"n\", ty := .i64 }],\n"
        "    retTy := .objPtr,\n"
        "    body := .incRef 0 1 (.decRef 0 1 (.parFor 1 2 [1] .i64 (.mapScaleAdd 1 0) (.ret 0))),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dZeroNoop : LNIRDecl := {\n"
        "    name := \"s40a_inline_zero_noop\",\n"
        "    params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .objPtr, body := .incRef 0 0 (.decRef 0 0 (.ret 0)), assurance := .tested\n"
        "  }\n"
        "  IO.println (emitLLVMOptimized { moduleName := \"s40a_mt_probe\", decls := [dIncSt, dDecSarrSt, dRcAtomic, dZeroNoop] })\n"
    )
    out = subprocess.run(["lake", "env", "lean", "--run", str(snippet_file)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


MT_RC_STRESS_PROBE_C = r'''
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern void lean_init_task_manager(void);
extern void lean_mark_mt(lean_object *o);
extern void lean_native_inc(void *o, uint64_t c);
extern void lean_native_dec(void *o, uint64_t c);
extern void lean_native_dec_obj(void *o, uint64_t c);
extern void *s40a_inline_inc_st(void *o);
extern void *s40a_inline_dec_sarray_st(void *o);
extern void *s40a_inline_rc_atomic(void *o, void *a, uint64_t n);
extern void *s40a_inline_zero_noop(void *o);

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "S40A_FAIL: %s\n", msg); return 1; } } while (0)

typedef struct {
    int tid;
    lean_object *mt_obj;
    lean_object *persistent_obj;
    int iters;
} worker_arg_t;

static void *mt_worker(void *raw) {
    worker_arg_t *arg = (worker_arg_t *)raw;
    lean_object *o = arg->mt_obj;
    lean_object *p = arg->persistent_obj;
    for (int i = 0; i < arg->iters; i++) {
        /* Out-of-line @lean_native_inc / @lean_native_dec */
        lean_native_inc(o, 1);
        lean_native_dec(o, 1);
        /* Multi-count inc + @lean_native_dec_obj loop */
        lean_native_inc(o, 3);
        lean_native_dec_obj(o, 3);
        /* -O3 inline emitRefCountOp (singleThreaded rcMode, rc <= 0 cold path) */
        (void)s40a_inline_inc_st(o);
        (void)s40a_inline_dec_sarray_st(o);
        /* c == 0 no-op guards */
        lean_native_inc(o, 0);
        lean_native_dec(o, 0);
        lean_native_dec_obj(o, 0);
        (void)s40a_inline_zero_noop(o);
        /* Persistent m_rc == 0 must stay 0 with zero mutation */
        lean_native_inc(p, 1);
        lean_native_dec(p, 1);
        lean_native_dec_obj(p, 1);
        (void)s40a_inline_inc_st(p);
        (void)s40a_inline_dec_sarray_st(p);
    }
    /* Release the 1 owned reference handed to this thread */
    if ((arg->tid & 1) == 0) {
        lean_native_dec_obj(o, 1);
    } else {
        lean_native_dec(o, 1);
    }
    return NULL;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_init_task_manager();

    /* Build a real heap constructor with non-trivial heap children (String + boxed UInt64) and mark MT. */
    lean_object *child_str = lean_mk_string("slice40a-mt-child");
    lean_object *child_u64 = lean_box_uint64(0xCAFEBABE12345678ULL);
    lean_object *obj = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(obj, 0, child_str);
    lean_ctor_set(obj, 1, child_u64);
    lean_mark_mt(obj);
    CHECK(obj->m_rc == -1, "lean_mark_mt sets m_rc == -1");
    CHECK(child_str->m_rc == -1, "lean_mark_mt marks child_str MT");
    CHECK(child_u64->m_rc == -1, "lean_mark_mt marks child_u64 MT");

    /* 1. c == 0 no-op on MT object, NULL, and tagged immediate */
    lean_native_inc(obj, 0);
    lean_native_dec(obj, 0);
    lean_native_dec_obj(obj, 0);
    (void)s40a_inline_zero_noop(obj);
    CHECK(obj->m_rc == -1, "c == 0 leaves MT m_rc == -1");
    lean_native_inc(NULL, 0);
    lean_native_dec(NULL, 0);
    lean_native_dec_obj(NULL, 0);
    lean_native_inc(lean_box(7), 1);
    lean_native_dec(lean_box(7), 1);
    lean_native_dec_obj(lean_box(7), 1);

    /* 2. Sticky persistent (m_rc == 0) and sticky MT (LEAN_RC_STICKY / LEAN_RC_STICKY_DROP) */
    lean_ctor_object persistent_obj;
    memset(&persistent_obj, 0, sizeof(persistent_obj));
    persistent_obj.m_header.m_rc = 0;
    persistent_obj.m_header.m_tag = 0;
    lean_ctor_object sticky_inc_obj;
    memset(&sticky_inc_obj, 0, sizeof(sticky_inc_obj));
    sticky_inc_obj.m_header.m_rc = -1879048192; /* LEAN_RC_STICKY = 0x90000000 */
    sticky_inc_obj.m_header.m_tag = 0;
    lean_ctor_object sticky_drop_obj;
    memset(&sticky_drop_obj, 0, sizeof(sticky_drop_obj));
    sticky_drop_obj.m_header.m_rc = -1610612736; /* LEAN_RC_STICKY_DROP = 0xA0000000 */
    sticky_drop_obj.m_header.m_tag = 0;

    lean_native_inc(&sticky_inc_obj, 1);
    lean_native_inc(&sticky_inc_obj, 5);
    lean_native_dec(&sticky_inc_obj, 1);
    lean_native_dec_obj(&sticky_inc_obj, 2);
    CHECK(sticky_inc_obj.m_header.m_rc == -1879048192, "LEAN_RC_STICKY stays stuck");

    lean_native_dec(&sticky_drop_obj, 1);
    lean_native_dec(&sticky_drop_obj, 3);
    lean_native_dec_obj(&sticky_drop_obj, 2);
    CHECK(sticky_drop_obj.m_header.m_rc == -1610612736, "LEAN_RC_STICKY_DROP never decrements/frees");

    /* 3. 4-thread concurrent MT stress (25,000 iters/thread = 500,000+ MT RC ops) */
    lean_native_inc(obj, 4);
    CHECK(obj->m_rc == -5, "pre-inc by 4 yields m_rc == -5");

    pthread_t tids[4];
    worker_arg_t wargs[4];
    for (int t = 0; t < 4; t++) {
        wargs[t].tid = t;
        wargs[t].mt_obj = obj;
        wargs[t].persistent_obj = &persistent_obj.m_header;
        wargs[t].iters = 25000;
        CHECK(pthread_create(&tids[t], NULL, mt_worker, &wargs[t]) == 0, "pthread_create");
    }
    for (int t = 0; t < 4; t++) {
        CHECK(pthread_join(tids[t], NULL) == 0, "pthread_join");
    }
    CHECK(obj->m_rc == -1, "exact final m_rc == -1 after 4-thread stress");
    CHECK(persistent_obj.m_header.m_rc == 0, "persistent object m_rc == 0 after 4-thread stress");

    /* 4. -O3 inline atomic rcMode (parFor decl) on MT object */
    /* Allocate a minimal 1-element sarray for parFor (n = 0 -> empty copy, zero UB). */
    lean_object *sarr_dummy = lean_alloc_sarray(8, 0, 0);
    (void)s40a_inline_rc_atomic(obj, sarr_dummy, 0);
    CHECK(obj->m_rc == -1, "atomic rcMode -O3 inline inc+dec preserves MT m_rc == -1");
    lean_dec(sarr_dummy);

    /* 5. Huge inc (> 65536) via @lean_inc_ref_huge_n on an MT object */
    lean_object *huge_obj = lean_mk_string("slice40a-huge-mt");
    lean_mark_mt(huge_obj);
    CHECK(huge_obj->m_rc == -1, "huge_obj starts at m_rc == -1");
    lean_native_inc(huge_obj, 70000);
    CHECK(huge_obj->m_rc == -70001, "huge MT inc by 70000 yields m_rc == -70001");
    lean_native_dec(huge_obj, 70000);
    CHECK(huge_obj->m_rc == -1, "MT dec by 70000 returns m_rc == -1");
    lean_native_dec_obj(huge_obj, 1);

    /* 6. Final teardown (-1 -> 0 -> @lean_dec_ref_cold) on MT ctor and MT Strings */
    lean_native_dec_obj(obj, 1);

    lean_object *mt_s1 = lean_mk_string("slice40a-teardown-dec");
    lean_mark_mt(mt_s1);
    lean_native_inc(mt_s1, 2);
    CHECK(mt_s1->m_rc == -3, "mt_s1 m_rc == -3");
    lean_native_dec(mt_s1, 3); /* -3 -> -2 -> -1 -> 0 -> @lean_dec_ref_cold */

    lean_object *mt_s2 = lean_mk_string("slice40a-teardown-dec-obj");
    lean_mark_mt(mt_s2);
    lean_native_inc(mt_s2, 2);
    CHECK(mt_s2->m_rc == -3, "mt_s2 m_rc == -3");
    lean_native_dec_obj(mt_s2, 3); /* -3 -> -2 -> -1 -> 0 -> @lean_dec_ref_cold */

    printf("S40A_MT_RC_STRESS_OK\n");
    return 0;
}
'''


MT_ST_PROMISE_PROBE_C = r'''
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void lean_initialize_runtime_module(void);
extern void lean_init_task_manager(void);
extern void lean_mark_mt(lean_object *o);
extern void lean_native_dec_obj(void *o, uint64_t c);
extern lean_obj_res lean_native_rt_st_mk_ref(lean_obj_arg a0);
extern lean_obj_res lean_native_rt_st_ref_get(b_lean_obj_arg a0);
extern lean_obj_res lean_native_rt_st_ref_put(b_lean_obj_arg a0, lean_obj_arg a1);
extern lean_obj_res lean_native_rt_st_ref_take(b_lean_obj_arg a0);
extern lean_obj_res lean_native_rt_st_ref_swap(b_lean_obj_arg a0, lean_obj_arg a1);
extern lean_obj_res lean_native_rt_io_promise_new(void);
extern lean_obj_res lean_native_rt_io_promise_resolve(lean_obj_arg a0, b_lean_obj_arg a1);
extern lean_obj_res lean_native_rt_io_promise_result_opt(b_lean_obj_arg a0);

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "S40B_FAIL: %s\n", msg); return 1; } } while (0)

typedef struct {
    lean_object *promise;
    uint64_t payload;
} promise_worker_arg_t;

static void *promise_resolver(void *raw) {
    promise_worker_arg_t *arg = (promise_worker_arg_t *)raw;
    lean_object *ctor = lean_alloc_ctor(2, 0, 8);
    lean_ctor_set_uint64(ctor, 0, arg->payload);
    lean_object *u = lean_native_rt_io_promise_resolve(ctor, arg->promise);
    (void)u;
    return NULL;
}

typedef struct {
    int tid;
    lean_object *ref;
    int iters;
} ref_worker_arg_t;

static void *st_ref_worker(void *raw) {
    ref_worker_arg_t *arg = (ref_worker_arg_t *)raw;
    for (int i = 0; i < arg->iters; i++) {
        lean_object *nv;
        if ((i & 1) == 0) {
            nv = lean_box((size_t)(arg->tid * 10000 + i));
        } else {
            nv = lean_alloc_ctor(1, 0, 8);
            lean_ctor_set_uint64(nv, 0, (uint64_t)(arg->tid * 10000 + i));
        }
        lean_object *old = lean_native_rt_st_ref_swap(arg->ref, nv);
        lean_native_dec_obj(old, 1);
        lean_object *cur = lean_native_rt_st_ref_get(arg->ref);
        lean_native_dec_obj(cur, 1);
    }
    return NULL;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_init_task_manager();

    /* 1. ST.Ref storing lean_box(0) (nullary ctor) + native heap ctor, exercising all 5 ST.Prim.* shims */
    lean_object *r = lean_native_rt_st_mk_ref(lean_box(0));
    CHECK(!lean_is_scalar(r), "st_mk_ref returns heap ref");
    lean_object *g0 = lean_native_rt_st_ref_get(r);
    CHECK(g0 == lean_box(0), "st_ref_get returns lean_box(0)");

    lean_object *c1 = lean_alloc_ctor(3, 0, 8);
    lean_ctor_set_uint64(c1, 0, 0x1122334455667788ULL);
    lean_object *u1 = lean_native_rt_st_ref_put(r, c1);
    CHECK(u1 == lean_box(0), "st_ref_put returns unit lean_box(0)");

    lean_object *g1 = lean_native_rt_st_ref_get(r);
    CHECK(!lean_is_scalar(g1) && lean_obj_tag(g1) == 3, "st_ref_get returns stored ctor");
    CHECK(lean_ctor_get_uint64(g1, 0) == 0x1122334455667788ULL, "st_ref_get payload matches");
    lean_native_dec_obj(g1, 1);

    lean_object *c2 = lean_alloc_ctor(4, 0, 8);
    lean_ctor_set_uint64(c2, 0, 0xAABBCCDDEEFF0011ULL);
    lean_object *sw = lean_native_rt_st_ref_swap(r, c2);
    CHECK(!lean_is_scalar(sw) && lean_obj_tag(sw) == 3, "st_ref_swap returns previous ctor");
    CHECK(lean_ctor_get_uint64(sw, 0) == 0x1122334455667788ULL, "st_ref_swap payload matches");
    lean_native_dec_obj(sw, 1);

    lean_object *tk = lean_native_rt_st_ref_take(r);
    CHECK(!lean_is_scalar(tk) && lean_obj_tag(tk) == 4, "st_ref_take returns ctor 4");
    CHECK(lean_ctor_get_uint64(tk, 0) == 0xAABBCCDDEEFF0011ULL, "st_ref_take payload matches");
    lean_native_dec_obj(tk, 1);

    lean_object *u2 = lean_native_rt_st_ref_put(r, lean_box(0));
    CHECK(u2 == lean_box(0), "st_ref_put restores lean_box(0)");

    /* 2. 4-thread concurrent ST.Ref swap/get stress with MT-marked ref + Slice 40A @lean_native_dec_obj */
    lean_mark_mt(r);
    pthread_t rtids[4];
    ref_worker_arg_t rwargs[4];
    for (int t = 0; t < 4; t++) {
        rwargs[t].tid = t;
        rwargs[t].ref = r;
        rwargs[t].iters = 1000;
        CHECK(pthread_create(&rtids[t], NULL, st_ref_worker, &rwargs[t]) == 0, "st_ref pthread_create");
    }
    for (int t = 0; t < 4; t++) {
        CHECK(pthread_join(rtids[t], NULL) == 0, "st_ref pthread_join");
    }
    lean_native_dec_obj(r, 1);

    /* 3. Multi-thread IO.Promise.new / resolve / result? (resolved path) */
    lean_object *p1 = lean_native_rt_io_promise_new();
    CHECK(!lean_is_scalar(p1) && lean_obj_tag(p1) == 244, "io_promise_new returns LeanPromise (tag 244)");
    lean_object *t1 = lean_native_rt_io_promise_result_opt(p1);
    CHECK(!lean_is_scalar(t1), "io_promise_result_opt returns Task object");

    pthread_t ptid;
    promise_worker_arg_t parg = { .promise = p1, .payload = 0xDEADBEEF40B00001ULL };
    CHECK(pthread_create(&ptid, NULL, promise_resolver, &parg) == 0, "promise pthread_create");
    lean_object *opt1 = lean_task_get_own(t1);
    CHECK(pthread_join(ptid, NULL) == 0, "promise pthread_join");
    CHECK(!lean_is_scalar(opt1) && lean_obj_tag(opt1) == 1, "resolved promise yields Option.some");
    lean_object *val1 = lean_ctor_get(opt1, 0);
    CHECK(!lean_is_scalar(val1) && lean_obj_tag(val1) == 2, "resolved payload tag == 2");
    CHECK(lean_ctor_get_uint64(val1, 0) == 0xDEADBEEF40B00001ULL, "resolved payload u64 exact");
    lean_native_dec_obj(opt1, 1);
    lean_native_dec_obj(p1, 1);

    /* 4. Dropped unresolved IO.Promise yields Option.none via Slice 40A @lean_native_dec_obj */
    lean_object *p2 = lean_native_rt_io_promise_new();
    CHECK(!lean_is_scalar(p2) && lean_obj_tag(p2) == 244, "p2 is LeanPromise (tag 244)");
    lean_object *t2 = lean_native_rt_io_promise_result_opt(p2);
    lean_native_dec_obj(p2, 1); /* drops promise without resolving -> task completes with Option.none */
    lean_object *opt2 = lean_task_get_own(t2);
    CHECK(lean_is_scalar(opt2) && opt2 == lean_box(0), "dropped promise yields Option.none (lean_box(0))");

    printf("S40B_MT_ST_PROMISE_OK\n");
    return 0;
}
'''


CTOR_TAG_MUTANT_C = r'''
#include <stdint.h>
#include <stdio.h>
extern uint64_t lean_native_ctor_tag_mutant_nonull(void *o);
int main(void) {
    volatile uint64_t t = lean_native_ctor_tag_mutant_nonull(NULL);
    printf("UNEXPECTED_SURVIVE %llu\n", (unsigned long long)t);
    return 0;
}
'''


def emit_slice41_closure_literals_llvm_ir(td: str) -> str:
    """Emit Slice 41 (C1/C2/C4/C5) LLVM IR directly through `LeanNative.Backend.LLVM.emitLLVMOptimized`:
    - C1: real C fn ptr `@lean_closure_fn_1___boxed` (arity 2) and `@lean_closure_fn_2___boxed` (BaseIO world-arg)
    - C2: arity-18 (`> 16`) `@lean_closure_fn_3___boxed(ptr noundef %arg_arr)` (`lean_object**` ABI)
    - C4: string literal (`@lean_mk_string_unchecked`), 1-limb & 2-limb big-Nat (`@lean_big_usize_to_nat`,
          `@lean_cstr_to_nat`), and `taggedPtr` round-trip
    - C5: `findUnsupportedLLVMCallWith? true` verified `== none` before emitting.
    """
    env = os.environ.copy()
    env.setdefault("SANDBOXED_ALLOW_RAW_LAKE", "1")
    snippet_file = Path(td, "emit_s41_probe.lean")
    snippet_file.write_text(
        "import LeanNative.Backend.LLVM\n"
        "import LeanNative.IR.BoxedWrapper\n"
        "open LeanNative.IR LeanNative.IR.RealLCNFBridge LeanNative.Backend.LLVM\n"
        "def mkSum18Body : Nat → LNIRCode\n"
        "  | 0 => .letBind 18 .i32 (.scalar (.var 0)) (mkSum18Body 1)\n"
        "  | i =>\n"
        "    if i < 18 then\n"
        "      .letBind (18 + i) .i32 (.scalar (.binOp .add (.var (17 + i)) (.var i))) (mkSum18Body (i + 1))\n"
        "    else .ret 35\n"
        "def mkStrBytesCode (bytes : List UInt64) (idx : Nat) (acc : List VarId) : LNIRCode :=\n"
        "  match bytes with\n"
        "  | [] =>\n"
        "    let tupTy : LNIRType := .tuple (acc.map fun _ => .i64)\n"
        "    .letBind idx tupTy (.mkTuple acc)\n"
        "      (.letBind (idx + 1) .objPtr (.allocCtor 249 [] [idx]) (.ret (idx + 1)))\n"
        "  | b :: rest =>\n"
        "    .letBind idx .i64 (.scalar (.constU64 b)) (mkStrBytesCode rest (idx + 1) (acc ++ [idx]))\n"
        "def main : IO Unit := do\n"
        "  let dAdd2 : LNIRDecl := {\n"
        "    name := \"s41_add2\",\n"
        "    params := [{ id := 0, name := \"a\", ty := .i32 }, { id := 1, name := \"b\", ty := .i32 }],\n"
        "    retTy := .i32,\n"
        "    body := .letBind 2 .i32 (.scalar (.binOp .add (.var 0) (.var 1))) (.ret 2),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let wAdd2 := mkBoxedWrapperDecl 1 \"s41_add2\" [{ ty := .i32, borrow := false }, { ty := .i32, borrow := false }] .i32\n"
        "  let dMkAddPap : LNIRDecl := {\n"
        "    name := \"s41_mk_add_pap\",\n"
        "    params := [{ id := 0, name := \"fixed\", ty := .taggedPtr }],\n"
        "    retTy := .objPtr,\n"
        "    body :=\n"
        "      .letBind 1 .i64 (.scalar (.constU64 1))\n"
        "        (.letBind 2 .i64 (.scalar (.constU64 2))\n"
        "          (.letBind 3 .i64 (.scalar (.constU64 1))\n"
        "            (.letBind 4 .objPtr (.call \"lean_native_rt_alloc_closure\" [1, 2, 3] .objPtr false)\n"
        "              (.letBind 5 .i64 (.scalar (.constU64 0))\n"
        "                (.letBind 6 .unit (.call \"lean_native_rt_closure_set\" [4, 5, 0] .unit false)\n"
        "                  (.ret 4)))))),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dTaskBody : LNIRDecl := {\n"
        "    name := \"s41_task_body\",\n"
        "    params := [{ id := 0, name := \"x\", ty := .i32 }],\n"
        "    retTy := .i32,\n"
        "    body :=\n"
        "      .letBind 1 .i32 (.scalar (.binOp .mul (.var 0) (.constU64 3)))\n"
        "        (.letBind 2 .i32 (.scalar (.binOp .add (.var 1) (.constU64 7))) (.ret 2)),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let wTask := mkBoxedWrapperDecl 2 \"s41_task_body\" [{ ty := .i32, borrow := false }, { ty := .unit, borrow := false }] .i32 true\n"
        "  let dMkTaskCl : LNIRDecl := {\n"
        "    name := \"s41_mk_task_closure\",\n"
        "    params := [{ id := 0, name := \"fixed\", ty := .taggedPtr }],\n"
        "    retTy := .objPtr,\n"
        "    body :=\n"
        "      .letBind 1 .i64 (.scalar (.constU64 2))\n"
        "        (.letBind 2 .i64 (.scalar (.constU64 2))\n"
        "          (.letBind 3 .i64 (.scalar (.constU64 1))\n"
        "            (.letBind 4 .objPtr (.call \"lean_native_rt_alloc_closure\" [1, 2, 3] .objPtr false)\n"
        "              (.letBind 5 .i64 (.scalar (.constU64 0))\n"
        "                (.letBind 6 .unit (.call \"lean_native_rt_closure_set\" [4, 5, 0] .unit false)\n"
        "                  (.ret 4)))))),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dSum18 : LNIRDecl := {\n"
        "    name := \"s41_sum18\",\n"
        "    params := (List.range 18).map fun i => { id := i, name := s!\"a{i}\", ty := .i32 },\n"
        "    retTy := .i32,\n"
        "    body := mkSum18Body 0,\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let wSum18 := mkBoxedWrapperDecl 3 \"s41_sum18\" (List.replicate 18 { ty := .i32, borrow := false }) .i32\n"
        "  let dMkSum18Cl : LNIRDecl := {\n"
        "    name := \"s41_mk_sum18_closure\",\n"
        "    params := [],\n"
        "    retTy := .objPtr,\n"
        "    body :=\n"
        "      .letBind 1 .i64 (.scalar (.constU64 3))\n"
        "        (.letBind 2 .i64 (.scalar (.constU64 18))\n"
        "          (.letBind 3 .i64 (.scalar (.constU64 0))\n"
        "            (.letBind 4 .objPtr (.call \"lean_native_rt_alloc_closure\" [1, 2, 3] .objPtr false)\n"
        "              (.ret 4)))),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dStrLit : LNIRDecl := {\n"
        "    name := \"s41_str_lit\",\n"
        "    params := [],\n"
        "    retTy := .objPtr,\n"
        "    body := mkStrBytesCode [104, 105, 95, 206, 187, 95, 52, 49, 0] 0 [],\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dBig1 : LNIRDecl := {\n"
        "    name := \"s41_bignat_1limb\",\n"
        "    params := [],\n"
        "    retTy := .objPtr,\n"
        "    body := .letBind 0 .i64 (.scalar (.constU64 0x8000000000003039))\n"
        "      (.letBind 1 .objPtr (.allocCtor 250 [] [0]) (.ret 1)),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dBig2 : LNIRDecl := {\n"
        "    name := \"s41_bignat_2limb\",\n"
        "    params := [],\n"
        "    retTy := .objPtr,\n"
        "    body := .letBind 0 .i64 (.scalar (.constU64 42))\n"
        "      (.letBind 1 .i64 (.scalar (.constU64 64))\n"
        "        (.letBind 2 .objPtr (.allocCtor 250 [] [0, 1]) (.ret 2))),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dTaggedId : LNIRDecl := {\n"
        "    name := \"s41_tagged_id\",\n"
        "    params := [{ id := 0, name := \"x\", ty := .taggedPtr }],\n"
        "    retTy := .taggedPtr,\n"
        "    body := .letBind 1 .taggedPtr (.scalar (.var 0)) (.ret 1),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let dTaggedRt : LNIRDecl := {\n"
        "    name := \"s41_tagged_roundtrip\",\n"
        "    params := [{ id := 0, name := \"x\", ty := .taggedPtr }],\n"
        "    retTy := .taggedPtr,\n"
        "    body := .letBind 1 .taggedPtr (.call \"s41_tagged_id\" [0] .taggedPtr false) (.ret 1),\n"
        "    assurance := .tested\n"
        "  }\n"
        "  let mod : LNIRModule := {\n"
        "    moduleName := \"s41_closure_literals\",\n"
        "    decls := [dAdd2, wAdd2, dMkAddPap, dTaskBody, wTask, dMkTaskCl, dSum18, wSum18, dMkSum18Cl, dStrLit, dBig1, dBig2, dTaggedId, dTaggedRt]\n"
        "  }\n"
        "  if let some (dn, err) := findUnsupportedLLVMCallWith? true mod .x86_64 then\n"
        "    throw <| IO.userError s!\"Slice 41 probe gate failed on {dn}: {err}\"\n"
        "  IO.println (emitLLVMOptimized mod)\n"
    )
    out = subprocess.run(["lake", "env", "lean", "--run", str(snippet_file)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


S41_CLOSURE_LITERALS_PROBE_C = r'''
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern void lean_init_task_manager(void);
extern lean_obj_res lean_io_as_task(lean_obj_arg act, lean_obj_arg prio);
extern lean_obj_res lean_io_wait(lean_obj_arg t);

extern lean_obj_res s41_mk_add_pap(lean_obj_arg fixed);
extern lean_obj_res s41_mk_task_closure(lean_obj_arg fixed);
extern lean_obj_res s41_mk_sum18_closure(void);
extern lean_obj_res s41_str_lit(void);
extern lean_obj_res s41_bignat_1limb(void);
extern lean_obj_res s41_bignat_2limb(void);
extern lean_obj_res s41_tagged_roundtrip(lean_obj_arg x);

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "S41_FAIL: %s\n", msg); return 1; } } while (0)

typedef struct {
    int tid;
    int iters;
    int ok;
} s41_worker_t;

static void *s41_task_thread(void *raw) {
    s41_worker_t *w = (s41_worker_t *)raw;
    w->ok = 1;
    for (int i = 0; i < w->iters; i++) {
        size_t x = (size_t)(w->tid * 100 + i);
        lean_object *cl = s41_mk_task_closure(lean_box(x));
        if (lean_is_scalar(cl) || lean_obj_tag(cl) != LeanClosure) { w->ok = 0; return NULL; }
        lean_object *task = lean_io_as_task(cl, lean_box(0));
        if (lean_is_scalar(task)) { w->ok = 0; return NULL; }
        lean_object *res = lean_io_wait(task);
        if (!lean_is_scalar(res) || lean_unbox(res) != (x * 3 + 7)) { w->ok = 0; return NULL; }
    }
    return NULL;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_init_task_manager();

    /* 1. C1: stock lean_apply_1 on native LLVM-emitted closure */
    lean_object *cl1 = s41_mk_add_pap(lean_box(10));
    CHECK(!lean_is_scalar(cl1) && lean_obj_tag(cl1) == LeanClosure, "cl1 is LeanClosure");
    lean_object *r1 = lean_apply_1(cl1, lean_box(32));
    CHECK(lean_is_scalar(r1) && lean_unbox(r1) == 42, "lean_apply_1(cl1, 32) == 42");

    /* 2. C1: stock lean_apply_n on native LLVM-emitted closure */
    lean_object *cl2 = s41_mk_add_pap(lean_box(100));
    lean_object *arg_n[1] = { lean_box(23) };
    lean_object *r2 = lean_apply_n(cl2, 1, arg_n);
    CHECK(lean_is_scalar(r2) && lean_unbox(r2) == 123, "lean_apply_n(cl2, 1, [23]) == 123");

    /* 3. C2: arity 18 (> 16) boxed wrapper via stock lean_apply_m (`lean_object**` ABI) */
    lean_object *cl18 = s41_mk_sum18_closure();
    CHECK(!lean_is_scalar(cl18) && lean_obj_tag(cl18) == LeanClosure, "cl18 is LeanClosure");
    lean_object *args18[18];
    for (int i = 0; i < 18; i++) args18[i] = lean_box((size_t)(i + 1));
    lean_object *r18 = lean_apply_m(cl18, 18, args18);
    CHECK(lean_is_scalar(r18) && lean_unbox(r18) == 171, "lean_apply_m(cl18, 18, 1..18) == 171");

    /* 4. C1: 4-thread concurrent lean_io_as_task + lean_io_wait over BaseIO world-arg closure */
    pthread_t tids[4];
    s41_worker_t ws[4];
    for (int t = 0; t < 4; t++) {
        ws[t].tid = t;
        ws[t].iters = 25;
        ws[t].ok = 0;
        CHECK(pthread_create(&tids[t], NULL, s41_task_thread, &ws[t]) == 0, "s41 pthread_create");
    }
    for (int t = 0; t < 4; t++) {
        CHECK(pthread_join(tids[t], NULL) == 0, "s41 pthread_join");
        CHECK(ws[t].ok == 1, "4-thread lean_io_as_task + lean_io_wait exact results");
    }

    /* 5. C4: UTF-8 string literal via @lean_mk_string_unchecked ("hi_\xce\xbb_41": 8 bytes, 7 chars) */
    lean_object *s = s41_str_lit();
    CHECK(!lean_is_scalar(s) && lean_obj_tag(s) == LeanString, "s41_str_lit is LeanString");
    CHECK(lean_is_exclusive(s), "s41_str_lit is exclusive");
    CHECK(lean_string_size(s) == 9, "s41_str_lit byte size + NUL == 9");
    CHECK(lean_string_len(s) == 7, "s41_str_lit UTF-8 char len == 7");
    CHECK(strcmp(lean_string_cstr(s), "hi_\xce\xbb_41") == 0, "s41_str_lit exact UTF-8 bytes");
    lean_dec_ref(s);

    /* 6. C4: 1-limb big-Nat via @lean_big_usize_to_nat (2^63 + 12345 = 9223372036854788153) */
    lean_object *b1 = s41_bignat_1limb();
    lean_object *e1 = lean_cstr_to_nat("9223372036854788153");
    CHECK(!lean_is_scalar(b1) && lean_obj_tag(b1) == LeanMPZ, "b1 is LeanMPZ");
    CHECK(lean_nat_dec_eq(b1, e1), "b1 == 2^63 + 12345");
    lean_dec_ref(b1);
    lean_dec_ref(e1);

    /* 7. C4: 2-limb big-Nat via @lean_cstr_to_nat (2^70 + 42 = 1180591620717411303466) */
    lean_object *b2 = s41_bignat_2limb();
    lean_object *e2 = lean_cstr_to_nat("1180591620717411303466");
    CHECK(!lean_is_scalar(b2) && lean_obj_tag(b2) == LeanMPZ, "b2 is LeanMPZ");
    CHECK(lean_nat_dec_eq(b2, e2), "b2 == 2^70 + 42");
    lean_dec_ref(b2);
    lean_dec_ref(e2);

    /* 8. C4: taggedPtr round-trip (both tagged immediate and heap object) */
    CHECK(s41_tagged_roundtrip(lean_box(99)) == lean_box(99), "taggedPtr scalar round-trip");
    lean_object *ho = lean_mk_string("tp");
    lean_object *ho2 = s41_tagged_roundtrip(ho);
    CHECK(ho2 == ho && lean_is_exclusive(ho2), "taggedPtr heap round-trip");
    lean_dec_ref(ho2);

    printf("S41_CLOSURE_LITERALS_OK\n");
    return 0;
}
'''


def emit_h35_p1b_pair_cancel_llvm_ir(td: str) -> str:
    """H3.5-P1b (Phase 3 Slice 3): emit baseline vs certified `pairCancel`-rewritten LLVM IR
    for live 4-thread -O3 MT linearizability verification + live `isExclusive` mutant kill."""
    env = {**os.environ, "SANDBOXED_ALLOW_RAW_LAKE": "1"}
    snippet_file = Path(td, "emit_p1b_probe.lean")
    snippet_file.write_text(
        "import LeanNative.Transform.CodeRewriteCert\n"
        "import LeanNative.Backend.LLVM\n"
        "open LeanNative.IR LeanNative.Transform.CodeRewriteCert LeanNative.Backend.LLVM\n"
        "def main : IO Unit := do\n"
        "  let srcReadBody : LNIRCode :=\n"
        "    .incRef 0 1 (.letBind 1 .i64 (.ctorGetScalar 0 0 .i64) (.decRef 0 1 (.ret 1)))\n"
        "  let (optReadBody, readCert) := runCodeRewriteCertCatalogRc srcReadBody\n"
        "  if countCertRuleFiringsRc readCert != (0, 0, 0, 1) then\n"
        "    throw <| IO.userError s!\"expected (0,0,0,1) firings on srcReadBody, got {countCertRuleFiringsRc readCert}\"\n"
        "  let srcExclBody : LNIRCode :=\n"
        "    .incRef 0 1 (.letBind 1 .i1 (.isExclusive 0) (.decRef 0 1 (.ret 1)))\n"
        "  let (chkExclBody, exclCert) := runCodeRewriteCertCatalogRc srcExclBody\n"
        "  if !exclCert.isEmpty || chkExclBody != srcExclBody then\n"
        "    throw <| IO.userError \"pairCancel unexpectedly fired across isExclusive!\"\n"
        "  let mutExclBody : LNIRCode :=\n"
        "    .letBind 1 .i1 (.isExclusive 0) (.ret 1)\n"
        "  let dSrcRead : LNIRDecl := {\n"
        "    name := \"p1b_src_read\", params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .i64, body := srcReadBody, assurance := .tested }\n"
        "  let dOptRead : LNIRDecl := {\n"
        "    name := \"p1b_opt_read\", params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .i64, body := optReadBody, assurance := .tested }\n"
        "  let dSrcExcl : LNIRDecl := {\n"
        "    name := \"p1b_src_excl\", params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .i1, body := srcExclBody, assurance := .tested }\n"
        "  let dMutExcl : LNIRDecl := {\n"
        "    name := \"p1b_mut_excl\", params := [{ id := 0, name := \"o\", ty := .objPtr }],\n"
        "    retTy := .i1, body := mutExclBody, assurance := .tested }\n"
        "  let mod : LNIRModule := {\n"
        "    moduleName := \"h35_p1b_pair_cancel_probe\",\n"
        "    decls := [dSrcRead, dOptRead, dSrcExcl, dMutExcl] }\n"
        "  if let some (dn, err) := findUnsupportedLLVMCallWith? true mod .x86_64 then\n"
        "    throw <| IO.userError s!\"H3.5-P1b probe gate failed on {dn}: {err}\"\n"
        "  IO.println (emitLLVMOptimized mod)\n"
    )
    out = subprocess.run(["lake", "env", "lean", "--run", str(snippet_file)], cwd=LEAN_DIR,
                         check=True, capture_output=True, text=True, env=env)
    return out.stdout


H35_P1B_PAIR_CANCEL_PROBE_C = r'''
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

extern void lean_initialize_runtime_module(void);
extern uint64_t p1b_src_read(lean_object *o);
extern uint64_t p1b_opt_read(lean_object *o);
extern uint8_t p1b_src_excl(lean_object *o);
extern uint8_t p1b_mut_excl(lean_object *o);

#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "P1B_FAIL: %s\n", msg); return 1; } } while (0)

typedef struct {
    lean_object *shared;
    int iters;
    int ok;
} p1b_worker_t;

static const uint64_t PAYLOAD = 0x123456789ABCDEF0ULL;

static void *p1b_mt_reader(void *raw) {
    p1b_worker_t *w = (p1b_worker_t *)raw;
    w->ok = 1;
    for (int i = 0; i < w->iters; i++) {
        uint64_t a = p1b_src_read(w->shared);
        uint64_t b = p1b_opt_read(w->shared);
        if (a != PAYLOAD || b != PAYLOAD) {
            w->ok = 0;
            return NULL;
        }
    }
    return NULL;
}

int main(void) {
    lean_initialize_runtime_module();

    /* 1. 4-thread -O3 MT linearizability check: caller holds a live MT ref while 4 threads
       hammer baseline (inc+read+dec) and certified pairCancel (read-only) concurrently. */
    lean_object *obj = lean_alloc_ctor(0, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(obj, 0, PAYLOAD);
    lean_mark_mt(obj);
    int rc_before = obj->m_rc;
    CHECK(rc_before < 0, "marked MT object must have negative m_rc");

    pthread_t th[4];
    p1b_worker_t ws[4];
    for (int i = 0; i < 4; i++) {
        ws[i].shared = obj;
        ws[i].iters = 100000;
        ws[i].ok = 0;
        CHECK(pthread_create(&th[i], NULL, p1b_mt_reader, &ws[i]) == 0, "pthread_create");
    }
    for (int i = 0; i < 4; i++) {
        CHECK(pthread_join(th[i], NULL) == 0, "pthread_join");
        CHECK(ws[i].ok == 1, "4-thread pairCancel linearizability mismatch");
    }
    CHECK(obj->m_rc == rc_before, "MT refcount must be exact after 4-thread stress");
    lean_dec(obj);

    /* 2. Live -O3 mutant kill: eliding inc/dec across isExclusive flips exclusivity (0 -> 1)! */
    lean_object *st_obj = lean_alloc_ctor(0, 0, sizeof(uint64_t));
    lean_ctor_set_uint64(st_obj, 0, PAYLOAD);
    CHECK(st_obj->m_rc == 1, "fresh ST ctor must have m_rc == 1");
    uint8_t src_ex = p1b_src_excl(st_obj);
    uint8_t mut_ex = p1b_mut_excl(st_obj);
    CHECK(src_ex == 0, "baseline inc+isExclusive+dec must observe non-exclusive (0)");
    CHECK(mut_ex == 1, "unsound isExclusive-window mutant must flip observed exclusivity to (1)");
    CHECK(st_obj->m_rc == 1, "ST refcount must remain 1 after both calls");
    lean_dec(st_obj);

    printf("H35_P1B_PAIR_CANCEL_PROBE_OK\n");
    return 0;
}
'''


def exported_forwarder_disagreements(exported_fwds: list[dict], protos: dict) -> list[str]:
    """Direct exported `libleanshared` forwarders have no `lean.h` prototype; if one ever
    appears in `lean.h`, require full signature compatibility with it."""
    present = [e for e in exported_fwds if e["sym"] in protos]
    return sig_disagreements(present, protos)


def compile_and_probe(shim: str, entries: list[dict], inc: Path, lib: Path,
                      derived: list[dict] = (), lean_bin_clang: Path | None = None,
                      exported_fwds: list[dict] = ()) -> list[str]:
    done = []
    with tempfile.TemporaryDirectory() as td:
        src, obj = Path(td, "lean_native_rt.c"), Path(td, "lean_native_rt.o")
        src.write_text(shim)
        subprocess.run(["cc", "-c", *CFLAGS, f"-I{inc}", str(src), "-o", str(obj)], check=True)
        done.append("cc -Werror")
        clang_info = find_clang()
        if clang_info:
            clang_bin, clang_extra = clang_info
            subprocess.run([clang_bin, "-c", *CFLAGS, *clang_extra, f"-I{inc}", str(src), "-o",
                            str(Path(td, "c.o"))], check=True)
            done.append("clang -Werror")
        if shutil.which("c++"):
            subprocess.run(["c++", "-x", "c++", "-c", "-Wall", "-Wextra", "-Werror", f"-I{inc}",
                            str(src), "-o", str(Path(td, "cxx.o"))], check=True)
            done.append("c++ -Werror")
        nm = subprocess.run(["nm", "--defined-only", str(obj)], check=True,
                            capture_output=True, text=True).stdout
        defined = {ln.split()[-1] for ln in nm.splitlines() if " T " in ln}
        missing = [e["shim"] for e in entries if e["shim"] not in defined]
        missing += [e["shim"] for e in derived if e["shim"] not in defined]
        missing += [e["shim"] for e in exported_fwds if e["shim"] not in defined]
        if missing:
            fail(f"shim symbols not defined: {missing}")
        done.append(f"nm {len(defined)} T symbols")
        exported = ([e["exported"] for e in derived if "exported" in e] +
                    [e["sym"] for e in exported_fwds] +
                    ["lean_dec_ref_cold", "lean_inc_ref_huge_n", "lean_alloc_object",
                     "lean_free_object", "lean_object_byte_size",
                     "lean_mark_mt", "lean_init_task_manager",
                     "lean_io_as_task", "lean_io_wait",
                     "lean_apply_1", "lean_apply_n", "lean_apply_m",
                     "lean_mk_string_unchecked", "lean_cstr_to_nat", "lean_big_usize_to_nat"])
        if exported:
            dyn = subprocess.run(["nm", "-D", "--defined-only", str(lib / "libleanshared.so")], check=True,
                                 capture_output=True, text=True).stdout
            dyn_t = {ln.split()[-1] for ln in dyn.splitlines() if " T " in ln}
            gone = [s for s in exported if s not in dyn_t]
            if gone:
                fail(f"shims reference symbols libleanshared does not export: {gone}")
            done.append(f"nm -D {len(exported)} exported")
        ll_clang = (str(lean_bin_clang) if lean_bin_clang and lean_bin_clang.exists()
                    else (clang_info[0] if clang_info else None))
        if not ll_clang:
            fail("no clang binary available to compile emitted LLVM @lean_native_dec_obj IR")
        dec_ll, dec_obj = Path(td, "dec_obj.ll"), Path(td, "dec_obj.o")
        dec_ll.write_text(emit_dec_obj_llvm_ir(td))
        subprocess.run([ll_clang, "-c", "-O2", "-Wno-override-module", str(dec_ll), "-o", str(dec_obj)],
                       check=True)
        tramp_c, tramp_o = Path(td, "llvm_trampoline.c"), Path(td, "llvm_trampoline.o")
        tramp_c.write_text(LLVM_TRAMPOLINE_C)
        subprocess.run(["cc", "-c", *CFLAGS, str(tramp_c), "-o", str(tramp_o)], check=True)
        protos = "\n".join(ln for ln in shim.splitlines()
                           if ln.startswith("LEAN_EXPORT") and ln.endswith(");"))
        probe = Path(td, "probe.c")
        probe.write_text(PROBE_C % {"protos": protos})
        exe = Path(td, "probe")
        subprocess.run(["cc", *CFLAGS, f"-I{inc}", str(probe), str(obj), str(dec_obj), f"-L{lib}",
                        "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe)], check=True)
        out = subprocess.run([str(exe)], capture_output=True, text=True)
        if out.returncode != 0 or "ABI_PROBE_OK" not in out.stdout:
            fail(f"ABI probe failed rc={out.returncode} stderr={out.stderr}")
        done.append("ABI probe (+live LLVM dec_obj)")
        # Slice 36 (Batch 2A): 3-mode live cross-boundary allocator stress probes
        hosted_c = Path(td, "hosted_alloc_probe.c")
        hosted_c.write_text(HOSTED_ALLOC_PROBE_C)
        # Mode 1: Hosted (lean_native_rt.o + dec_obj.o + libleanshared.so -> Priority 1)
        exe_m1 = Path(td, "probe_mode1")
        subprocess.run(["cc", *CFLAGS, "-DPROBE_EXPECT_RT=1", f"-I{inc}", str(hosted_c),
                        str(tramp_o), str(obj), str(dec_obj), f"-L{lib}", "-lleanshared",
                        f"-Wl,-rpath,{lib}", "-o", str(exe_m1)], check=True)
        out_m1 = subprocess.run([str(exe_m1)], capture_output=True, text=True)
        if out_m1.returncode != 0 or "MODE1_HOSTED_OK" not in out_m1.stdout:
            fail(f"Slice 36 Mode 1 (hosted) probe failed rc={out_m1.returncode} stderr={out_m1.stderr}")
        # Mode 2: Direct -lleanshared WITHOUT lean_native_rt.o -> Priority 2
        exe_m2 = Path(td, "probe_mode2")
        subprocess.run(["cc", *CFLAGS, "-DPROBE_EXPECT_RT=0", f"-I{inc}", str(hosted_c),
                        str(tramp_o), str(dec_obj), f"-L{lib}", "-lleanshared",
                        f"-Wl,-rpath,{lib}", "-o", str(exe_m2)], check=True)
        out_m2 = subprocess.run([str(exe_m2)], capture_output=True, text=True)
        if out_m2.returncode != 0 or "MODE2_DIRECT_OK" not in out_m2.stdout:
            fail(f"Slice 36 Mode 2 (direct -lleanshared) probe failed rc={out_m2.returncode} stderr={out_m2.stderr}")
        # Mode 3: Standalone (NO libleanshared.so, NO lean_native_rt.o -> Priority 3)
        std_c = Path(td, "standalone_alloc_probe.c")
        std_c.write_text(STANDALONE_ALLOC_PROBE_C)
        exe_m3 = Path(td, "probe_mode3")
        subprocess.run(["cc", *CFLAGS, str(std_c), str(tramp_o), str(dec_obj), "-o", str(exe_m3)],
                       check=True)
        out_m3 = subprocess.run([str(exe_m3)], capture_output=True, text=True)
        if out_m3.returncode != 0 or "MODE3_STANDALONE_OK" not in out_m3.stdout:
            fail(f"Slice 36 Mode 3 (standalone) probe failed rc={out_m3.returncode} stderr={out_m3.stderr}")
        done.append("Slice 36 3-mode alloc stress (10k x3)")
        # H3.5-P1b (Phase 3 Slice 3): live 4-thread -O3 rc_pair_cancel linearizability + isExclusive mutant kill
        p1b_ir = emit_h35_p1b_pair_cancel_llvm_ir(td)
        p1b_ll, p1b_o = Path(td, "h35_p1b_probe.ll"), Path(td, "h35_p1b_probe.o")
        p1b_ll.write_text(p1b_ir)
        subprocess.run([ll_clang, "-c", "-O3", "-Wno-override-module", str(p1b_ll), "-o", str(p1b_o)],
                       check=True)
        p1b_c = Path(td, "h35_p1b_probe.c")
        p1b_c.write_text(H35_P1B_PAIR_CANCEL_PROBE_C)
        exe_p1b = Path(td, "probe_h35_p1b")
        subprocess.run(["cc", *CFLAGS, "-pthread", f"-I{inc}", str(p1b_c), str(p1b_o), str(obj),
                        f"-L{lib}", "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe_p1b)],
                       check=True)
        out_p1b = subprocess.run([str(exe_p1b)], capture_output=True, text=True)
        if out_p1b.returncode != 0 or "H35_P1B_PAIR_CANCEL_PROBE_OK" not in out_p1b.stdout:
            fail(f"H3.5-P1b 4-thread pairCancel probe failed rc={out_p1b.returncode} stderr={out_p1b.stderr}")
        done.append("H3.5-P1b 4-thread -O3 rc_pair_cancel linearizability + isExclusive mutant kill")
        # Slice 38 (Batch 2B, C11 + C6): live C ABI round-trip probe + C6 NULL-guard mutant
        s38_ir = emit_slice38_box_escape_llvm_ir(td)
        s38_ll, s38_o = Path(td, "s38_probe.ll"), Path(td, "s38_probe.o")
        s38_ll.write_text(s38_ir)
        subprocess.run([ll_clang, "-c", "-O2", "-Wno-override-module", str(s38_ll), "-o", str(s38_o)],
                       check=True)
        s38_c = Path(td, "s38_probe.c")
        s38_c.write_text(BOX_AT_ESCAPE_PROBE_C)
        exe_s38 = Path(td, "probe_s38")
        subprocess.run(["cc", *CFLAGS, f"-I{inc}", str(s38_c), str(s38_o), str(obj),
                        f"-L{lib}", "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe_s38)],
                       check=True)
        out_s38 = subprocess.run([str(exe_s38)], capture_output=True, text=True)
        if out_s38.returncode != 0 or "S38_BOX_ESCAPE_OK" not in out_s38.stdout:
            fail(f"Slice 38 box-at-escape C ABI probe failed rc={out_s38.returncode} stderr={out_s38.stderr}")
        # C6 live mutant: strip NULL guard from emitted @lean_native_ctor_tag and confirm crash on NULL
        if "  br i1 %is_null, label %null_ret, label %nonnull" not in s38_ir:
            fail("Slice 38 C6 NULL guard missing from emitted LLVM IR")
        mut_ir = (s38_ir
                  .replace("@lean_native_ctor_tag(ptr %o)", "@lean_native_ctor_tag_mutant_nonull(ptr %o)")
                  .replace("  br i1 %is_null, label %null_ret, label %nonnull", "  br label %nonnull"))
        mut_ll, mut_o = Path(td, "s38_mut.ll"), Path(td, "s38_mut.o")
        mut_ll.write_text(mut_ir)
        subprocess.run([ll_clang, "-c", "-O0", "-Wno-override-module", str(mut_ll), "-o", str(mut_o)],
                       check=True)
        mut_c = Path(td, "s38_mut.c")
        mut_c.write_text(CTOR_TAG_MUTANT_C)
        exe_mut = Path(td, "probe_s38_mut")
        subprocess.run(["cc", *CFLAGS, str(mut_c), str(mut_o), "-o", str(exe_mut)], check=True)
        out_mut = subprocess.run([str(exe_mut)], capture_output=True, text=True)
        if out_mut.returncode == 0 or "UNEXPECTED_SURVIVE" in out_mut.stdout:
            fail(f"Slice 38 C6 NULL-guard mutant unexpectedly survived: rc={out_mut.returncode} out={out_mut.stdout}")
        done.append("Slice 38 box-at-escape C ABI (+C6 NULL-guard mutant killed)")
        # Slice 40A (Batch 2C): live 4-thread MT refcount stress probe against libleanshared.so
        s40a_ir = emit_slice40a_mt_rc_llvm_ir(td)
        s40a_ll, s40a_o = Path(td, "s40a_mt_probe.ll"), Path(td, "s40a_mt_probe.o")
        s40a_ll.write_text(s40a_ir)
        subprocess.run([ll_clang, "-c", "-O3", "-Wno-override-module", str(s40a_ll), "-o", str(s40a_o)],
                       check=True)
        s40a_c = Path(td, "s40a_mt_probe.c")
        s40a_c.write_text(MT_RC_STRESS_PROBE_C)
        exe_s40a = Path(td, "probe_s40a_mt")
        subprocess.run(["cc", *CFLAGS, "-pthread", f"-I{inc}", str(s40a_c), str(s40a_o), str(obj),
                        f"-L{lib}", "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe_s40a)],
                       check=True)
        out_s40a = subprocess.run([str(exe_s40a)], capture_output=True, text=True)
        if out_s40a.returncode != 0 or "S40A_MT_RC_STRESS_OK" not in out_s40a.stdout:
            fail(f"Slice 40A 4-thread MT RC stress probe failed rc={out_s40a.returncode} stderr={out_s40a.stderr}")
        done.append("Slice 40A 4-thread MT RC stress (-O3 inline + inc/dec/dec_obj + huge_n)")
        # Slice 40B (H3.2-MT-ST-TASKS): live multi-thread ST.Ref + IO.Promise C ABI probe
        s40b_c = Path(td, "s40b_mt_st_promise_probe.c")
        s40b_c.write_text(MT_ST_PROMISE_PROBE_C)
        exe_s40b = Path(td, "probe_s40b_mt_st")
        subprocess.run(["cc", *CFLAGS, "-pthread", f"-I{inc}", str(s40b_c), str(s40a_o), str(obj),
                        f"-L{lib}", "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe_s40b)],
                       check=True)
        out_s40b = subprocess.run([str(exe_s40b)], capture_output=True, text=True)
        if out_s40b.returncode != 0 or "S40B_MT_ST_PROMISE_OK" not in out_s40b.stdout:
            fail(f"Slice 40B MT ST.Ref/Promise probe failed rc={out_s40b.returncode} stderr={out_s40b.stderr}")
        done.append("Slice 40B MT ST.Ref + IO.Promise probe (4-thread swap + resolved/dropped promise)")
        # Slice 41 (H3.4-CLOSURE-MFUN-LITERALS-O3, C1/C2/C4/C5): live 4-thread closure m_fun + arity>16 + literals probe
        s41_ir = emit_slice41_closure_literals_llvm_ir(td)
        for req in [
            "@lean_closure_fn_1___boxed",
            "@lean_closure_fn_2___boxed",
            "define dso_local ptr @lean_closure_fn_3___boxed(ptr noundef %arg_arr)",
            "@lean_mk_string_unchecked",
            "@lean_big_usize_to_nat",
            "@lean_cstr_to_nat",
        ]:
            if req not in s41_ir:
                fail(f"Slice 41 emitted LLVM IR missing required fragment: {req}")
        for forb in [
            "@lean_alloc_ctor(i32 249",
            "@lean_alloc_ctor(i32 250",
        ]:
            if forb in s41_ir:
                fail(f"Slice 41 emitted LLVM IR contains forbidden raw literal ctor: {forb}")
        s41_ll, s41_o = Path(td, "s41_probe.ll"), Path(td, "s41_probe.o")
        s41_ll.write_text(s41_ir)
        subprocess.run([ll_clang, "-c", "-O3", "-Wno-override-module", str(s41_ll), "-o", str(s41_o)],
                       check=True)
        s41_c = Path(td, "s41_probe.c")
        s41_c.write_text(S41_CLOSURE_LITERALS_PROBE_C)
        exe_s41 = Path(td, "probe_s41")
        subprocess.run(["cc", *CFLAGS, "-pthread", f"-I{inc}", str(s41_c), str(s41_o), str(obj),
                        f"-L{lib}", "-lleanshared", f"-Wl,-rpath,{lib}", "-o", str(exe_s41)],
                       check=True)
        out_s41 = subprocess.run([str(exe_s41)], capture_output=True, text=True)
        if out_s41.returncode != 0 or "S41_CLOSURE_LITERALS_OK" not in out_s41.stdout:
            fail(f"Slice 41 4-thread closure/literals probe failed rc={out_s41.returncode} stderr={out_s41.stderr}")
        done.append("Slice 41 4-thread closure m_fun + arity18 lean_apply_m + string/bignat/taggedPtr (-O3)")
    return done


def self_test(entries: list[dict], protos: dict) -> None:
    flipped = [dict(e) for e in entries]
    victim = next(e for e in flipped if e["sym"] == "lean_ctor_set")
    victim["args"] = [victim["args"][0], victim["args"][1], "b_lean_obj_arg"]
    ghost = {"sym": "lean_no_such_helper", "shim": "x", "args": [], "ret": "void"}
    if not sig_disagreements(flipped, protos):
        fail("self-test: planted ownership flip on lean_ctor_set not detected")
    if not sig_disagreements([ghost], protos):
        fail("self-test: planted unknown helper not detected")
    owned = {"shim": "lean_native_rt_ptr_eq", "uses": "lean_ptr_addr", "uses_args": ["lean_obj_arg"],
             "args": [], "ret": "uint8_t"}
    if not derived_disagreements([owned], protos):
        fail("self-test: planted owned lean_ptr_addr argument not detected")
    print("[h3-runtime-sig-check] self-test: planted mismatch + unknown helper + derived ownership flip detected")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="refresh the committed shim")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true", help="print a JSON receipt")
    args = ap.parse_args()

    table = json.loads(export("--json"))
    entries = table["entries"]
    shim = export("--emit-shim")
    if export("--emit-shim") != shim:
        fail("shim emission is not deterministic")
    prefix = lean_prefix()
    protos = header_protos((prefix / "include/lean/lean.h").read_text())
    derived = table.get("derived", [])
    exported_fwds = table.get("exported_forwarders", [])
    bad = (sig_disagreements(entries, protos) +
           derived_disagreements(derived, protos) +
           exported_forwarder_disagreements(exported_fwds, protos) +
           sig_disagreements([
               {"sym": "lean_alloc_object", "args": ["size_t"], "ret": "lean_obj_res"},
               {"sym": "lean_free_object", "args": ["lean_obj_arg"], "ret": "void"},
               {"sym": "lean_object_byte_size", "args": ["b_lean_obj_arg"], "ret": "size_t"},
           ], protos))
    alloc_ctor_entry = next((e for e in entries if e["shim"] == "lean_native_rt_alloc_ctor"), None)
    if not alloc_ctor_entry or alloc_ctor_entry["sym"] != "lean_alloc_ctor":
        bad.append("lean_native_rt_alloc_ctor missing from RuntimeTable entries")
    if bad:
        fail("lean.h signature disagreements:\n  " + "\n  ".join(bad))
    if args.self_test:
        self_test(entries, protos)
    if args.write:
        SHIM_PATH.parent.mkdir(parents=True, exist_ok=True)
        SHIM_PATH.write_text(shim)
    elif not SHIM_PATH.exists() or SHIM_PATH.read_text() != shim:
        fail(f"{SHIM_PATH.relative_to(ROOT)} is stale; run with --write")
    done = compile_and_probe(shim, entries, prefix / "include", prefix / "lib/lean", derived,
                             prefix / "bin/clang", exported_fwds)
    receipt = {"entries": len(entries), "derived": len(derived),
               "exported_forwarders": len(exported_fwds), "sig_disagreements": 0, "checks": done}
    print(json.dumps(receipt) if args.json else
          f"[h3-runtime-sig-check] OK: {len(entries)} entries, {len(derived)} derived, " +
          f"{len(exported_fwds)} exported_forwarders, 0 disagreements; " +
          ", ".join(done))


if __name__ == "__main__":
    main()
