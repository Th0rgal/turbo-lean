import LeanNative.Runtime.CShim

/-! `lake env lean --run ../scripts/h3_runtime_table.lean (--json | --emit-shim)` (H3.2-0). -/

def main : List String → IO UInt32
  | ["--json"] => IO.print LeanNative.Runtime.emitTableJson *> pure 0
  | ["--emit-shim"] => IO.print LeanNative.Runtime.emitShim *> pure 0
  | _ => IO.eprintln "usage: h3_runtime_table.lean (--json | --emit-shim)" *> pure 2
