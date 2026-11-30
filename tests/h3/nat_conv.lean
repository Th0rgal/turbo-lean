-- H3.2-N2 corpus (`docs/H3_RUNTIME_OBJECTS.md` §3.1): the four Nat conversions.
-- Every declaration below is an `@h3-target`. The required vectors are
-- `2^64 + 5` wrapping to `5`, and `2^64 - 1` round-tripping.

-- @h3-target
def wrapFive : UInt64 := (2 ^ 64 + 5).toUInt64

-- @h3-target
def roundMax : Nat := (2 ^ 64 - 1).toUInt64.toNat

-- @h3-target
def ofNatWrap (n : Nat) : UInt64 := n.toUInt64

-- @h3-target
def toNatBack (w : UInt64) : Nat := w.toNat

-- @h3-target
def roundTrip (n : Nat) : Nat := n.toUInt64.toNat

-- @h3-target
def usizeWrap (n : Nat) : USize := USize.ofNat n

-- @h3-target
def usizeBack (w : USize) : Nat := w.toNat

-- @h3-target
def usizeRound (n : Nat) : Nat := (USize.ofNat n).toNat

-- @h3-target
def wrapZero : UInt64 := (2 ^ 64).toUInt64

-- @h3-target
def wrapOne : UInt64 := (2 ^ 64 + 1).toUInt64

-- @h3-target
def wrapTwo : UInt64 := (2 ^ 128 + 5).toUInt64

-- @h3-target
def smallStays (n : Nat) : UInt64 := n.toUInt64

-- @h3-target
def bigLimb (n : Nat) : UInt64 := (n * 2 ^ 64 + 7).toUInt64

-- @h3-target
def maxWord : UInt64 := (2 ^ 64 - 1).toUInt64

-- @h3-target
def halfWord : UInt64 := (2 ^ 63).toUInt64

-- @h3-target
def boundary : UInt64 := (2 ^ 63 - 1).toUInt64

-- @h3-target
def zeroWord : UInt64 := (0 : Nat).toUInt64

-- @h3-target
def oneWord : UInt64 := (1 : Nat).toUInt64

-- @h3-target
def tenWord : UInt64 := (10 : Nat).toUInt64

-- @h3-target
def fortyWord : UInt64 := (10 ^ 40).toUInt64

-- @h3-target
def usizeZero : USize := USize.ofNat 0

-- @h3-target
def usizeOne : USize := USize.ofNat 1

-- @h3-target
def usizeMax : USize := USize.ofNat (2 ^ 64 - 1)

-- @h3-target
def usizeHalf : USize := USize.ofNat (2 ^ 63)

-- @h3-target
def usizeWrapBig : USize := USize.ofNat (2 ^ 64 + 5)

-- @h3-target
def usizeBackMax : Nat := (USize.ofNat (2 ^ 64 - 1)).toNat

-- @h3-target
def usizeBackWrap : Nat := (USize.ofNat (2 ^ 64 + 5)).toNat

-- @h3-target
def compose (n : Nat) : UInt64 := (n.toUInt64.toNat + 1).toUInt64

-- @h3-target
def doubleWrap (n : Nat) : Nat := (n.toUInt64.toNat + 2 ^ 64).toUInt64.toNat

-- @h3-target
def addThenWrap (a b : Nat) : UInt64 := (a + b).toUInt64

-- @h3-target
def mulThenWrap (a b : Nat) : UInt64 := (a * b).toUInt64

-- @h3-target
def subThenWrap (a b : Nat) : UInt64 := (a - b).toUInt64

-- @h3-target
def wrapThenAdd (n : Nat) : Nat := n.toUInt64.toNat + 3

-- @h3-target
def wrapThenMul (n : Nat) : Nat := n.toUInt64.toNat * 2

-- @h3-target
def selectWrap (b : Bool) (n : Nat) : UInt64 :=
  (if b then n else n + 2 ^ 64).toUInt64

-- @h3-target
def nestedWrap (n : Nat) : UInt64 := ((n.toUInt64.toNat + 2 ^ 64 + 5).toUInt64)

-- @h3-target
def usizeOfWrapped (n : Nat) : USize := USize.ofNat n.toUInt64.toNat

-- @h3-target
def uintOfUSize (w : USize) : UInt64 := w.toNat.toUInt64

-- @h3-target
def usizeOfUint (w : UInt64) : USize := USize.ofNat w.toNat

-- @h3-target
def chain (n : Nat) : Nat := (USize.ofNat n.toUInt64.toNat).toNat

-- @h3-target
def bigChain (n : Nat) : UInt64 := ((USize.ofNat (n + 2 ^ 64)).toNat + 9).toUInt64

-- @h3-target
def fiveTimes (n : Nat) : UInt64 := (n + n + n + n + n).toUInt64

-- @h3-target
def modStyle (n : Nat) : Nat := (n + 2 ^ 64).toUInt64.toNat

-- @h3-target
def diffWrap (n : Nat) : UInt64 := (n + 2 ^ 65 + 5).toUInt64

-- @h3-target
def justFive : UInt64 := (5 : Nat).toUInt64

-- @h3-target
def justBig : Nat := (2 ^ 64 + 5).toUInt64.toNat

-- @h3-target
def maxBack : Nat := ((2 ^ 64 - 1).toUInt64).toNat

-- @h3-target
def zeroBack : Nat := ((0 : Nat).toUInt64).toNat

-- @h3-target
def identSmall (n : Nat) : Nat := (n.toUInt64).toNat

-- @h3-target
def usizeIdent (n : Nat) : Nat := (USize.ofNat (USize.ofNat n).toNat).toNat

-- @h3-target
def widen (w : USize) : UInt64 := (w.toNat).toUInt64

-- @h3-target
def narrow (w : UInt64) : USize := USize.ofNat (w.toNat)

-- @h3-target
def plusWrap (a b : UInt64) : UInt64 := (a.toNat + b.toNat).toUInt64

-- @h3-target
def timesWrap (a b : UInt64) : UInt64 := (a.toNat * b.toNat).toUInt64

-- @h3-target
def carryWrap (n : Nat) : UInt64 := (n + 2 ^ 64 - 1).toUInt64

-- @h3-target
def overflowMul : UInt64 := ((2 ^ 63) * (2 ^ 63)).toUInt64

-- @h3-target
def twoLimbs : UInt64 := (2 ^ 96 + 13).toUInt64

-- @h3-target
def threeLimbs : UInt64 := (2 ^ 130 + 2 ^ 64 + 4).toUInt64

-- @h3-target
def fortyDigits : UInt64 := ((10 ^ 40) + 2 ^ 64 + 5).toUInt64

-- @h3-target
def boundaryBack : Nat := ((2 ^ 63 - 1).toUInt64).toNat

-- @h3-target
def halfBack : Nat := ((2 ^ 63).toUInt64).toNat

-- @h3-target
def maxMinus : UInt64 := ((2 ^ 64 - 1) - 1).toUInt64

-- @h3-target
def sumMod (a b : Nat) : Nat := (a + b).toUInt64.toNat

-- @h3-target
def prodMod (a b : Nat) : Nat := (a * b).toUInt64.toNat

-- @h3-target
def usizeSum (a b : Nat) : Nat := (USize.ofNat (a + b)).toNat

-- @h3-target
def mixed (n : Nat) : Nat := ((USize.ofNat (n.toUInt64.toNat + 2 ^ 64 + 5)).toNat)

-- @h3-target
def finalWrap : UInt64 := ((2 ^ 64 + 5) * 1 + 0).toUInt64
