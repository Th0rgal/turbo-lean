echo "=== [10/10] Stage 5 Unwrapped libleanrt.a HeapObj/ABI ASan/LSan/UBSan & TSan Stress Gate ==="
python3 "$ROOT_DIR/scripts/run_heapobj_abi_sanitizers.py" --self-test
if [ "${GITHUB_ACTIONS:-}" = "true" ] || [ "${CI:-}" = "true" ]; then
  python3 "$ROOT_DIR/scripts/run_heapobj_abi_sanitizers.py" --core-bin "$CORE_BIN" --require-tsan
else
  python3 "$ROOT_DIR/scripts/run_heapobj_abi_sanitizers.py" --core-bin "$CORE_BIN"
fi
echo "=== [10/10] H3.1 recursive heap ADTs: native LLVM vs stock Lean under ASan/UBSan/LSan (+ seeded mutants) ==="
python3 "$ROOT_DIR/scripts/h31_native_differential.py" --self-test \
  --lean-native "$(dirname "$CORE_BIN")/lean-native"
