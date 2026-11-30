import Std.Data.HashMap
import Lean.Data.Name

/-!
# H3.2-X corpus: external `Init` calls (`docs/H3_RUNTIME_OBJECTS.md` §3.4)

At least one declaration per census qualifier (`Std`, `List`, `IO`, `Nat`, `USize`, `System`,
`Array`, `Lean`, `String`, `Bool`, `Prod`, `ByteArray`). Gate:
`lean-native eval-lcnf --json tests/h3/init_calls.lean` gives `mismatch_count == 0`; a
declaration the proved path cannot lower is skipped, never miscompiled.
-/

namespace H3InitCalls

-- Nat (`@[extern "lean_nat_*"]`, `tableEntry`)
def natCalls (a b : UInt64) : UInt64 := (Nat.add a.toNat b.toNat % 1000).toUInt64

-- USize (`lean_usize_*`)
def usizeCalls (a b : USize) : USize := USize.add a b

-- Bool (`Bool.and`/`Bool.not` are inlined to `cases`)
def boolCalls (a b : Bool) : Bool := Bool.and a (Bool.not b)

-- Prod (`Prod.fst`/`Prod.snd` are structure projections)
def prodCalls (a b : UInt64) : UInt64 := Prod.fst (a, b) + Prod.snd (b, a)

-- List (`List.length` has a Lean body, `leanBody`)
def listCalls (n : UInt64) : UInt64 := ([n, n, n].length).toUInt64 + n

-- Array (`Array.size`/`Array.push` are `lean_array_*`)
def arrayCalls (n : UInt64) : UInt64 := (#[n, n].push n).size.toUInt64

-- `Array.foldl` (Lean body) / `Array.foldlM` (`@[implemented_by]`, `unsupported`)
def arrayFoldCalls (n : UInt64) : UInt64 := #[n, 1, 2].foldl (· + ·) 0

-- String (`lean_string_*`)
def stringCalls (n : UInt64) : UInt64 := ("ab" ++ "c").length.toUInt64 + n

-- ByteArray (`lean_byte_array_*`)
def byteArrayCalls (n : UInt64) : UInt64 := (ByteArray.empty.push n.toUInt8).size.toUInt64

-- Std (`Std.HashMap` has Lean bodies over `Array`)
def stdCalls (n : UInt64) : UInt64 :=
  ((({} : Std.HashMap UInt64 UInt64).insert n 7).getD n 0)

-- Lean (`Name` objects are heap values; `Lean.Name.hash` is classified `unsupported`)
def leanCalls (n : UInt64) : UInt64 := (Lean.Name.mkSimple "x").hash + n

-- System (`System.Platform.numBits` is a Lean body)
def systemCalls (n : UInt64) : UInt64 := System.Platform.numBits.toUInt64 + n

-- IO (`IO.println` is a Lean body over `IO.FS.Handle.putStr`, an `lean_io_prim_*` entry)
def ioCalls (n : UInt64) : IO UInt64 := do
  IO.println s!"{n}"
  return n

end H3InitCalls
