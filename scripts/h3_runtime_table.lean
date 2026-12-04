import LeanNative.Runtime.CShim
import LeanNative.Runtime.IntRuntime

/-! `lake env lean --run ../scripts/h3_runtime_table.lean (--json | --emit-shim)` (H3.2-0; H3.2-INT
    appends the six `Int` forwarders). -/

def main : List String → IO UInt32
  | ["--json"] => IO.print LeanNative.Runtime.emitTableJsonInt *> pure 0
  | ["--emit-shim"] => IO.print LeanNative.Runtime.emitShimInt *> pure 0
  | _ => IO.eprintln "usage: h3_runtime_table.lean (--json | --emit-shim)" *> pure 2
