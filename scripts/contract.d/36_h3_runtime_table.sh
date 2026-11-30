echo "=== [3c/10] H3.2-0 RuntimeTable: lean.h signature check (R4), shim drift, cc -Werror, ABI probe ==="
# The CI pre-build only builds the executables, none of which import CShim; build its .olean here.
(cd "$ROOT_DIR/lean" && SANDBOXED_ALLOW_RAW_LAKE=1 lake build LeanNative.Runtime.CShim)
python3 "$ROOT_DIR/scripts/h3_runtime_sig_check.py" --self-test
# H3.2-X Gate 2: Init call classes of the con-leche exe_closure (schema check, offline).
python3 "$ROOT_DIR/scripts/h3_init_call_classes.py" --self-test

echo "=== [3c/10] H3.2-S2 String UTF-8 position entries: R1 differential (G3-G5) ==="
# Native leg (lean_string_utf8_* through lean_native_rt_* forwarders) vs LNIR leg
# (evalCodeRt over posRuntimeTable); mutants must be killed (G5).
(cd "$ROOT_DIR/lean" && SANDBOXED_ALLOW_RAW_LAKE=1 lake build LeanNative.Runtime.StringPos)
python3 "$ROOT_DIR/scripts/h3_runtime_diff.py" --mutants --self-test --json
