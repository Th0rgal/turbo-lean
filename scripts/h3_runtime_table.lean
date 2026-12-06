import LeanNative.Runtime.CShim
import LeanNative.Runtime.IntRuntime
import LeanNative.Runtime.ReprNameRuntime
import LeanNative.Runtime.ConvBaEmptyRuntime
import LeanNative.Runtime.PanicRuntime
import LeanNative.Runtime.ExprDataRuntime
import LeanNative.Runtime.BaStrRuntime
import LeanNative.Runtime.StrExtRuntime
import LeanNative.Runtime.HostedIoFsRuntime
import LeanNative.Runtime.WaveBContainersRuntime
import LeanNative.Runtime.MtStTasksRuntime

/-! `lake env lean --run ../scripts/h3_runtime_table.lean (--json | --emit-shim)` (H3.2-0; H3.2-INT
    appends the six `Int` forwarders, H3.2-REPR-NAME the four `lean.h` forwarders and the derived
    `nbits` shim, H3.2-CONV-BA-EMPTY the `uint8`/`uint32` to `Nat` and empty `ByteArray` forwarders,
    H3.2-PANIC the `lean_panic_fn_borrowed` forwarder, H3.2-EXPRDATA the three derived `Expr`/`Level`
    data shims, H3.2-PANIC-DEFAULTS the derived `lean_native_rt_panic_fn_nullary` shim,
    H3.2-BA-STR-PTR the nine hosted `ByteArray`/`String` shims, H3.2-STR-BASEIO-C12 the twenty
    extended String / BaseIO / Nat / Array / Expr shims, H3.2-HOSTED-IO-FS the fifteen Wave A
    hosted IO / FS / Process / Sync shims, H3.2-WAVE-B-CONTAINERS the four `ST`-pure container shims,
    H3.2-MT-ST-TASKS the eight hosted 64-bit `ST.Ref` & `IO.Promise` shims). -/

def main : List String → IO UInt32
  | ["--json"] => IO.print LeanNative.Runtime.emitTableJsonMtStTasks *> pure 0
  | ["--emit-shim"] => IO.print LeanNative.Runtime.emitShimMtStTasks *> pure 0
  | _ => IO.eprintln "usage: h3_runtime_table.lean (--json | --emit-shim)" *> pure 2
