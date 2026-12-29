import Formalgo.Lib.IR.Semantics

/-!
# Readable Syntax & Combinators for `AlgoIR` (`Formalgo/Lib/IR/Sugar`)

LLM-generated; not checked by a human.

Provides lightweight, transparent Lean 4 notations and combinators so `AlgoIR` procedures read
like clean imperative pseudocode without hiding the underlying `Expr`/`Stmt` constructors.
-/

namespace Formalgo.Lib.IR

/-- Coerce natural number literals directly to `Expr.lit`. -/
instance (n : ℕ) : OfNat Expr n where
  ofNat := .lit n

/-- Short constructor for a local variable expression. -/
abbrev V (x : Var) : Expr := .var x

/-- Short constructor for a literal expression. -/
abbrev K (n : ℕ) : Expr := .lit n

instance : Add Expr := ⟨.bin .add⟩
instance : Sub Expr := ⟨.bin .sub⟩
instance : Mul Expr := ⟨.bin .mul⟩
instance : Div Expr := ⟨.bin .div⟩

/-- Less-than expression (`1` if `a < b`, `0` otherwise). -/
abbrev Expr.lt (a b : Expr) : Expr := .bin .less a b
/-- Less-or-equal expression (`1` if `a ≤ b`, `0` otherwise). -/
abbrev Expr.le (a b : Expr) : Expr := .bin .le a b
/-- Equality expression (`1` if `a = b`, `0` otherwise). -/
abbrev Expr.eq (a b : Expr) : Expr := .bin .eq a b
/-- Inequality expression (`1` if `a ≠ b`, `0` otherwise). -/
abbrev Expr.ne (a b : Expr) : Expr := .bin .ne a b
/-- Logical conjunction expression. -/
abbrev Expr.and (a b : Expr) : Expr := .bin .and a b
/-- Logical disjunction expression. -/
abbrev Expr.or (a b : Expr) : Expr := .bin .or a b

scoped infixl:50 " <ₑ " => Expr.lt
scoped infixl:50 " ≤ₑ " => Expr.le
scoped infixl:50 " =ₑ " => Expr.eq
scoped infixl:50 " ≠ₑ " => Expr.ne
scoped infixr:35 " &&ₑ " => Expr.and
scoped infixr:30 " ||ₑ " => Expr.or

/-- Sequence a list of statements right-associated. -/
def Stmt.seqList : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.seqList ss)

/-- One-armed conditional (`if cond then body else skip`). -/
abbrev Stmt.when (cond : Expr) (body : Stmt) : Stmt :=
  .ifThenElse cond body .skip

/-- Standard counting loop: `i := 0; while i < n do (body; i := i + 1)`. -/
def Stmt.forRange (i : Var) (n : Expr) (body : Stmt) : Stmt :=
  .seq (.setVar i 0)
    (.whileLoop (V i <ₑ n) (.seq body (.setVar i (V i + 1))))

scoped infixr:20 " ;; " => Stmt.seq
scoped notation:30 x:31 " ←ₑ " e:30 => Stmt.setVar x e
scoped notation:30 x:31 " ←ₐ " "alloc(" len ", " init ")" => Stmt.alloc x len init
scoped notation:30 x:31 " ←ₗ " blk:60 "[" idx "]" => Stmt.load x blk idx
scoped notation:30 blk:60 "[" idx "]" " := " val:30 => Stmt.store blk idx val
scoped notation:30 x:31 " ←# " blk:60 => Stmt.lenOf x blk

end Formalgo.Lib.IR
