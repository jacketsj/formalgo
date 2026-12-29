import Engine.MatrixDomain
import Engine.RectanglePlan
import MachineKit.SignedColumns

/-! Rectangular state is read as two indices in the proof. The compiler
flattens those indices only in the representation. No division or
remainder is needed for an entry or a full traversal. -/

namespace MachineKit.Control.Quote.TableViews
open Lean Meta Engine

variable {m n : Nat}

/-- An entry projection can be composed with the entire matrix producer. -/
def project (p : Int → Nat) (v : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :=
  p (v i j)

private theorem at_entry (f : Fin m → Fin n → Nat) (i : Fin m) (j : Fin n) :
    f i j = Rectangle.read n (Rectangle.materialize f) i.val j.val :=
  (Rectangle.read_materialize f i j).symm

private theorem at_projection (p : Int → Nat) (f : Fin m → Fin n → Int)
    (i : Fin m) (j : Fin n) :
    p (f i j) = Rectangle.read n (Rectangle.materialize (project p f)) i.val j.val :=
  at_entry (project p f) i j

theorem tabulate_agrees (f : Fin m → Fin n → Nat) (g : Nat → Nat → Nat)
    (h : ∀ i j, f i j = g i.val j.val) :
    Rectangle.materialize f = Rectangle.tabulate m n g :=
  Rectangle.materialize_eq h

theorem replace_agrees (old f : Fin m → Fin n → Nat) (g : Nat → Nat → Nat)
    (h : ∀ i j, f i j = g i.val j.val) :
    Rectangle.materialize f =
      Rectangle.replace (Rectangle.materialize old) m n g := by
  rw [tabulate_agrees f g h, Rectangle.replace_eq g (by simp)]

-- Return both dimensions and the mathematical scalar type.
private def axes? (A : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← whnf A
  unless t.isForall && !t.bindingBody!.hasLooseBVars do return none
  let s ← whnf t.bindingBody!
  unless s.isForall && !s.bindingBody!.hasLooseBVars do return none
  let i ← whnf t.bindingDomain!
  let j ← whnf s.bindingDomain!
  unless i.isAppOf ``Fin && j.isAppOf ``Fin do return none
  return some (i.appArg!, j.appArg!, ← whnf s.bindingBody!)

def domain? (A : Expr) : MetaM (Option Expr) := do
  let some (m,n,type) ← axes? A | return none
  if type.isConstOf ``Int then
    return some (← mkAppM ``Domain.gridPair #[m,n,mkConst ``Signed.domain])
  if type.isConstOf ``Nat then
    return some (← mkAppOptM ``Domain.grid #[some m,some n,some type,none])
  return none

def represent? (v : Expr) : MetaM (Option Expr) := do
  let some (_,_,type) ← axes? (← inferType v) | return none
  if type.isConstOf ``Nat then return some (← mkAppM ``Rectangle.materialize #[v])
  unless type.isConstOf ``Int do return none
  let entries := fun p => do
    let f ← mkAppM ``project #[mkConst p,v]
    mkAppM ``Rectangle.materialize #[f]
  return some (← mkAppM ``Prod.mk #[← entries ``Signed.pos,← entries ``Signed.neg])

/-- Intercept a full matrix read before a partial application `v i`
can be mistaken for a separately materialized row. -/
def read? (t : Expr) (stops : List Name) : MetaM (Option Expr) := do
  let signed := t.isAppOf ``Signed.pos || t.isAppOf ``Signed.neg
  let x ← if signed then expose t.appArg! (stops ++ [``Neg.neg,``NatCast.natCast])
    else pure t
  unless x.isApp && x.appFn!.isApp do return none
  let f := x.appFn!.appFn!
  -- Most operators are immediately recognizable and never read a matrix.
  if f.getAppFn.isConst && !((part? f).isSome || f.isAppOf ``Nat.iterate) then return none
  let some (_,_,type) ← axes? (← inferType f) | return none
  if signed && type.isConstOf ``Int then
    return some (← mkAppM ``at_projection #[t.appFn!,f,x.appFn!.appArg!,x.appArg!])
  if !signed && type.isConstOf ``Nat then
    return some (← mkAppM ``at_entry #[f,x.appFn!.appArg!,x.appArg!])
  return none

end MachineKit.Control.Quote.TableViews
