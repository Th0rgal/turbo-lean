-- H3.3-C2 corpus (`docs/H3_RUNTIME_OBJECTS.md` §3.5): partial and over-application.
-- 43 decls tagged `-- @h3-target`. A curried 3-arg function is applied 1+1+1, 2+1 and
-- 1+2; over-application returns a closure (`fun x => fun y => …` applied to 2 args);
-- and a PAP of a PAP is applied again. Every call site has arity ≤ 16; the `n > 16`
-- `lean_apply_m` path is covered by `LeanNative.Tests.H3ClosureTests` (`sum18`).

-- @h3-target
def poly3 (a b c : Nat) : Nat := a * 100 + b * 10 + c

-- 1+1+1
-- @h3-target
def pap111_000 : Nat := poly3 0 0 0
-- @h3-target
def pap111_123 : Nat := poly3 1 2 3
-- @h3-target
def pap111_345 : Nat := poly3 3 4 5
-- @h3-target
def pap111_789 : Nat := poly3 7 8 9
-- @h3-target
def pap111_120 : Nat := poly3 12 0 0
-- @h3-target
def pap111_056 : Nat := poly3 0 5 6
-- @h3-target
def pap111_900 : Nat := poly3 9 0 0
-- @h3-target
def pap111_099 : Nat := poly3 0 9 9

-- @h3-target
def staged111 (a b c : Nat) : Nat :=
  let f := poly3
  let f1 := f a
  let f2 := f1 b
  f2 c

-- @h3-target
def staged111_345 : Nat := staged111 3 4 5
-- @h3-target
def staged111_789 : Nat := staged111 7 8 9
-- @h3-target
def staged111_111 : Nat := staged111 1 1 1
-- @h3-target
def staged111_250 : Nat := staged111 2 5 0

-- 2+1
-- @h3-target
def staged21 (a b c : Nat) : Nat :=
  let f := poly3
  let f2 := f a b
  f2 c

-- @h3-target
def staged21_345 : Nat := staged21 3 4 5
-- @h3-target
def staged21_789 : Nat := staged21 7 8 9
-- @h3-target
def staged21_102 : Nat := staged21 1 0 2
-- @h3-target
def staged21_880 : Nat := staged21 8 8 0

-- 1+2
-- @h3-target
def staged12 (a b c : Nat) : Nat :=
  let f := poly3 a
  f b c

-- @h3-target
def staged12_345 : Nat := staged12 3 4 5
-- @h3-target
def staged12_789 : Nat := staged12 7 8 9
-- @h3-target
def staged12_102 : Nat := staged12 1 0 2
-- @h3-target
def staged12_456 : Nat := staged12 4 5 6

-- Over-application returning a closure: `fun x => fun y => x + y` applied to 2 args.
-- @h3-target
def overRet (x y : Nat) : Nat :=
  (fun a => fun b => a + b) x y

-- @h3-target
def overRet_10_5 : Nat := overRet 10 5
-- @h3-target
def overRet_0_0 : Nat := overRet 0 0
-- @h3-target
def overRet_7_8 : Nat := overRet 7 8
-- @h3-target
def overRet_100_1 : Nat := overRet 100 1

-- PAP of a PAP.
-- @h3-target
def add3 (a b c : Nat) : Nat := a + b + c

-- @h3-target
def papOfPap (a b c : Nat) : Nat :=
  let p := add3 a
  let q := p b
  q c

-- @h3-target
def papOfPap_123 : Nat := papOfPap 1 2 3
-- @h3-target
def papOfPap_100 : Nat := papOfPap 10 0 0
-- @h3-target
def papOfPap_555 : Nat := papOfPap 5 5 5
-- @h3-target
def papOfPap_908 : Nat := papOfPap 9 0 8

-- Shared PAP applied twice (the second application must not see a freed closure).
-- @h3-target
def sharedPap (x : Nat) : Nat :=
  let f := fun y => x + y
  f 1 + f 2

-- @h3-target
def sharedPap_10 : Nat := sharedPap 10
-- @h3-target
def sharedPap_0 : Nat := sharedPap 0

-- Higher-order: a PAP passed to a function and applied there.
-- @h3-target
def applyTo (f : Nat → Nat) (z : Nat) : Nat := f z

-- @h3-target
def higherPap (x z : Nat) : Nat := applyTo (fun y => x + y) z

-- @h3-target
def higherPap_10_4 : Nat := higherPap 10 4
-- @h3-target
def higherPap_3_3 : Nat := higherPap 3 3
-- @h3-target
def higherPap_0_9 : Nat := higherPap 0 9
