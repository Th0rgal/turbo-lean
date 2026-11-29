echo "=== [3c/10] H3.2-0 RuntimeTable: lean.h signature check (R4), shim drift, cc -Werror, ABI probe ==="
# The CI pre-build only builds the executables, none of which import CShim; build its .olean here.
(cd "$ROOT_DIR/lean" && SANDBOXED_ALLOW_RAW_LAKE=1 lake build LeanNative.Runtime.CShim)
python3 "$ROOT_DIR/scripts/h3_runtime_sig_check.py" --self-test
