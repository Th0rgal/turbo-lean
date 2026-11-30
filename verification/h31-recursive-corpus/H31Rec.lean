namespace H31Rec

/-! List-shaped ADT -/
inductive L where
  | nil
  | cons (h : UInt64) (t : L)

@[noinline] def lSum : L → UInt64
  | .nil => 0
  | .cons h t => h + lSum t

@[noinline] def lLen : L → UInt64
  | .nil => 0
  | .cons _ t => 1 + lLen t

@[noinline] def lInc : L → L
  | .nil => .nil
  | .cons h t => .cons (h + 1) (lInc t)

@[noinline] def lBumpHead : L → L
  | .nil => .nil
  | .cons h t => .cons (h * 2) t

@[noinline] def lPush (x : UInt64) (l : L) : L := .cons x l

@[noinline] def lTail : L → L
  | .nil => .nil
  | .cons _ t => t

@[noinline] def lMax : L → UInt64
  | .nil => 0
  | .cons h t => let m := lMax t; if h > m then h else m

@[noinline] def lDouble : L → L
  | .nil => .nil
  | .cons h t => .cons h (.cons h (lDouble t))

/-! Binary tree -/
inductive T where
  | leaf
  | node (l : T) (v : UInt64) (r : T)

@[noinline] def tSum : T → UInt64
  | .leaf => 0
  | .node l v r => tSum l + v + tSum r

@[noinline] def tSize : T → UInt64
  | .leaf => 0
  | .node l _ r => tSize l + 1 + tSize r

@[noinline] def tMirror : T → T
  | .leaf => .leaf
  | .node l v r => .node (tMirror r) v (tMirror l)

@[noinline] def tIncr : T → T
  | .leaf => .leaf
  | .node l v r => .node (tIncr l) (v + 3) (tIncr r)

@[noinline] def tLeftmost : T → UInt64
  | .leaf => 0
  | .node .leaf v _ => v
  | .node l _ _ => tLeftmost l

/-! ConLeche.Expr-style ADT -/
inductive E where
  | lit (n : UInt64)
  | var (i : UInt64)
  | add (a b : E)
  | mul (a b : E)
  | neg (a : E)

@[noinline] def eEval (x : UInt64) : E → UInt64
  | .lit n => n
  | .var _ => x
  | .add a b => eEval x a + eEval x b
  | .mul a b => eEval x a * eEval x b
  | .neg a => 0 - eEval x a

@[noinline] def eSimp : E → E
  | .add (.lit 0) b => eSimp b
  | .mul (.lit 1) b => eSimp b
  | .add a b => .add (eSimp a) (eSimp b)
  | .mul a b => .mul (eSimp a) (eSimp b)
  | .neg a => .neg (eSimp a)
  | e => e

@[noinline] def eDepth : E → UInt64
  | .lit _ | .var _ => 1
  | .add a b | .mul a b => 1 + (let da := eDepth a; let db := eDepth b; if da > db then da else db)
  | .neg a => 1 + eDepth a

@[noinline] def eSwap : E → E
  | .add a b => .add (eSwap b) (eSwap a)
  | .mul a b => .mul (eSwap b) (eSwap a)
  | .neg a => .neg (eSwap a)
  | e => e

/-! Mutual inductive -/
mutual
inductive Ev where
  | zero
  | succ (o : Od)
inductive Od where
  | one
  | succ (e : Ev)
end

mutual
@[noinline] def evVal : Ev → UInt64
  | .zero => 0
  | .succ o => 1 + odVal o
@[noinline] def odVal : Od → UInt64
  | .one => 1
  | .succ e => 1 + evVal e
end


end H31Rec
