import LeanNative.Runtime.CShim
import LeanNative.Runtime.IntRuntime
import LeanNative.Runtime.ReprNameRuntime
import LeanNative.Runtime.ConvBaEmptyRuntime

/-! `lake env lean --run ../scripts/h3_runtime_table.lean (--json | --emit-shim)` (H3.2-0; H3.2-INT
    appends the six `Int` forwarders, H3.2-REPR-NAME the four `lean.h` forwarders and the derived
    `nbits` shim, H3.2-CONV-BA-EMPTY the `uint8`/`uint32` to `Nat` and empty `ByteArray` forwarders). -/

def main : List String → IO UInt32
  | ["--json"] => IO.print LeanNative.Runtime.emitTableJsonCb *> pure 0
  | ["--emit-shim"] => IO.print LeanNative.Runtime.emitShimCb *> pure 0
  | _ => IO.eprintln "usage: h3_runtime_table.lean (--json | --emit-shim)" *> pure 2
