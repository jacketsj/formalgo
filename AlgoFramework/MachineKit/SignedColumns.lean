import Engine.FamilyDomain
import MachineKit.SignedFacts
import MachineKit.QuoteValue

/-! Signed coordinates are mathematical integers at the author boundary.
Their implementation uses two columns. Keep the field operations and the
proofs of agreement here, separate from the traversal of finite families. -/

namespace MachineKit.Control.Quote.SignedColumns
open Lean Meta Engine

private theorem branch (f : Int → Nat) (p : Prop) [Decidable p] (x y : Int) :
    f (if p then x else y) = if p then f x else f y := by split <;> rfl

/-- Keep the producer visible outside the index binder. -/
def column {n : Nat} (p : Int → Nat) (v : Fin n → Int) (i : Fin n) : Nat := p (v i)

theorem materialize_update {n : Nat} (p : Int → Nat) (f : Fin n → Int)
    (i : Fin n) (v : Int) :
    Coordinates.materialize (column p (Function.update f i v)) =
      (Coordinates.materialize (column p f)).set i.val (p v) := by
  have h : column p (Function.update f i v) = Function.update (column p f) i (p v) := by
    funext j
    by_cases e : j = i
    · subst j
      simp [column]
    · simp [column,e]
  rw [h,Coordinates.materialize_update]

private theorem at_column {n : Nat} (p : Int → Nat) (v : Fin n → Int) (i : Fin n) :
    p (v i) = Coordinates.read (Coordinates.materialize (column p v)) i.val := by
  change _ = Coordinates.vector n (Coordinates.materialize (fun j => p (v j))) i
  rw [Coordinates.vector_materialize]

def heads : List Name :=
  [``Signed.pos, ``Signed.neg, ``Int.toNat, ``Int.natAbs]

private def dim? (A : Expr) : MetaM (Option Expr) := do
  let t ← whnf A
  unless t.isForall && !t.bindingBody!.hasLooseBVars do return none
  unless (← whnf t.bindingBody!).isConstOf ``Int do return none
  let I ← whnf t.bindingDomain!
  return if I.isAppOfArity ``Fin 1 then some I.appArg! else none

/-- A uniform output code for a scalar or an input-sized array. -/
def domain? (A : Expr) : MetaM (Option Expr) := do
  if (← whnf A).isConstOf ``Int then return some (mkConst ``Signed.domain)
  let some n ← dim? A | return none
  return some (← mkAppM ``Domain.columns #[n,mkConst ``Signed.domain])

/-- Preserve the ordinary output statement when no field needs a view. -/
partial def needed (A : Expr) : MetaM Bool := do
  let t ← whnf A
  if t.isAppOf ``Prod then
    return (← needed t.appFn!.appArg!) || (← needed t.appArg!)
  return (← domain? t).isSome

private def pair (x y : Expr) := mkAppM ``Prod.mk #[x,y]

def represent? (v : Expr) : MetaM (Option Expr) := do
  let A ← whnf (← inferType v)
  if A.isConstOf ``Int then
    return some (← pair (mkApp (mkConst ``Signed.pos) v) (mkApp (mkConst ``Signed.neg) v))
  let some _ ← dim? A | return none
  let field := fun p => do
    let f ← mkAppM ``column #[mkConst p,v]
    mkAppM ``Coordinates.materialize #[f]
  return some (← pair (← field ``Signed.pos) (← field ``Signed.neg))

/-- A single checked equation, to be composed with the ordinary
coordinate compiler. Expose aliases only until the next scalar operation. -/
def equation? (t : Expr) : MetaM (Option Expr) := do
  if t.isAppOf ``Int.toNat then return some (← mkAppM ``Signed.toNat_eq #[t.appArg!])
  if t.isAppOf ``Int.natAbs then return some (← mkAppM ``Signed.abs_eq #[t.appArg!])
  if t.isAppOf ``Eq || t.isAppOf ``LE.le || t.isAppOf ``LT.lt then
    unless (← whnf t.getAppArgs[0]!).isConstOf ``Int do return none
    let law := if t.isAppOf ``Eq then ``Signed.eq_iff
      else if t.isAppOf ``LE.le then ``Signed.le_iff else ``Signed.lt_iff
    let h ← mkAppM law #[t.appFn!.appArg!,t.appArg!]
    return some (← mkAppM ``propext #[h])
  let pos := t.isAppOf ``Signed.pos
  unless pos || t.isAppOf ``Signed.neg do return none
  let choose := fun (a b : Name) => if pos then a else b
  let x ← expose t.appArg! (primitives ++ [``Function.update, ``Finset.sum, ``Neg.neg, ``NatCast.natCast,
    ``Int.ofNat, ``Int.neg, ``Int.add, ``Int.sub, ``Int.mul])
  if x.isAppOf ``ite then
    let args := x.getAppArgs
    return some (← mkAppOptM ``branch #[some t.appFn!,some args[1]!,some args[2]!,
      some args[3]!,some args[4]!])
  if x.isAppOf ``Neg.neg || x.isAppOf ``Int.neg then
    return some (← mkAppM (choose ``Signed.pos_neg ``Signed.neg_neg) #[x.appArg!])
  if x.isAppOf ``NatCast.natCast || x.isAppOf ``Int.ofNat || x.isAppOf ``OfNat.ofNat then
    let n := if x.isAppOf ``OfNat.ofNat then x.appFn!.appArg! else x.appArg!
    return some (← mkAppM (choose ``Signed.pos_natCast ``Signed.neg_natCast) #[n])
  if x.isAppOf ``Finset.sum then
    return some (← mkAppM (choose ``Signed.pos_sum ``Signed.neg_sum) #[x.appArg!])
  let binary := fun a b => do
    return some (← mkAppM (choose a b) #[x.appFn!.appArg!,x.appArg!])
  if x.isAppOf ``HAdd.hAdd || x.isAppOf ``Int.add then
    return ← binary ``Signed.pos_add ``Signed.neg_add
  if x.isAppOf ``HSub.hSub || x.isAppOf ``Int.sub then
    return ← binary ``Signed.pos_sub ``Signed.neg_sub
  if x.isAppOf ``HMul.hMul || x.isAppOf ``Int.mul then
    return ← binary ``Signed.pos_mul ``Signed.neg_mul
  -- A monadic bind inside the condition would access appFn! before
  -- the guard on a projection or variable had been checked.
  unless x.isApp do return none
  if (← dim? (← inferType x.appFn!)).isSome then
    return some (← mkAppM ``at_column #[t.appFn!,x.appFn!,x.appArg!])
  return none

end MachineKit.Control.Quote.SignedColumns
