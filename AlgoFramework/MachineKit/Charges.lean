import MachineKit.ChargeLaws
import Engine.ExpansionControl
import Engine.OrderedBatch
import MachineKit.InputViews
import MachineKit.PlanRules
import MachineKit.MatchViews
import MachineKit.PrependBatch

/-! The cost component is used only in proofs. Expose the same conditional
in a value and its price before choosing any representation. -/
namespace MachineKit.Control.Quote.Charges
open Lean Meta Engine

private theorem rewriteCall {A B : Type} (f g : A → B) (a b : A → Nat)
    (eq : ∀ x, f x = g x) (fee : ∀ x, a x = b x) :
    Kernel.Expansion (Kernel.call f a) (Kernel.call g b) 1 := by
  rw [funext eq, funext fee]
  exact .refl _

private theorem branch {A B : Type} (g : A → Prop) [DecidablePred g]
    (l r : A → B) (a b : A → Nat) :
    Kernel.Expansion
      (Kernel.call (fun x => if g x then l x else r x) (fun x => if g x then a x else b x))
      (Kernel.branch g (Kernel.call l a) (Kernel.call r b)) 2 where
  run := by
    rintro x _ _ ⟨rfl,rfl⟩
    by_cases h : g x
    · simp only [if_pos h]
      exact ⟨1 + (a x + 1), Or.inl ⟨h, _, Kernel.call_run _ _ _, rfl⟩, by omega⟩
    · simp only [if_neg h]
      exact ⟨1 + (b x + 1), Or.inr ⟨h, _, Kernel.call_run _ _ _, rfl⟩, by omega⟩

private theorem pairIf {A B : Type} (x : A) (p : Prop) [Decidable p] (a b : B) :
    (x, if p then a else b) = if p then (x,a) else (x,b) := by split <;> rfl

private theorem pushMany {A B : Type} (xs : List A) (f : A → B) (ys : List B) :
    ys ++ xs.map f = xs.foldl (fun q a => q ++ [f a]) ys :=
  (OrderedBatch.foldAppend xs f ys).symm

private def normalize (x f : Expr) (ctx : Simp.Context) : MetaM (Expr × Expr) := do
  let heads := [``Charged.value, ``Charged.cost, ``Charged.mk,
    ``List.headD, ``List.head?, ``List.tail, ``List.reverse]
    ++ (← Plans.rules).map Plans.Rule.head
  let v ← Input.reveal (mkApp f x) heads
  let (t,h) ← MatchViews.normalize v
  let (r,_) ← simp t ctx
  return (r.expr, ← mkLambdaFVars #[x] (← mkEqTrans h (← r.getProof)))

/-- Split the whole value and its price at each common decision. This
preserves sharing of the work in an arm even if several projections of
its result are independently encoded later. -/
private partial def separate? (x value time : Expr) : MetaM (Option Expr) := do
  unless value.isAppOfArity ``ite 5 && time.isAppOfArity ``ite 5 do return none
  let a := value.getAppArgs
  let b := time.getAppArgs
  unless ← isDefEq a[1]! b[1]! do return none
  let bind := fun e => mkLambdaFVars #[x] e
  let guard ← bind a[1]!
  let h ← mkAppOptM ``branch #[none,none,some guard,some (← bind a[2]!),
    some (← bind a[3]!),some (← bind a[4]!),some (← bind b[3]!),some (← bind b[4]!)]
  let left ← separate? x a[3]! b[3]!
  let right ← separate? x a[4]! b[4]!
  if left.isNone && right.isNone then return some h
  let identity := fun i => do
    let p ← mkAppM ``Kernel.call #[← bind a[i]!,← bind b[i]!]
    mkAppM ``Kernel.Expansion.refl #[p]
  let l ← left.getDM (identity 3)
  let r ← right.getDM (identity 4)
  let both ← mkAppM ``Kernel.Expansion.branch #[l,r,guard]
  return some (← mkAppM ``Kernel.Expansion.trans #[h,both])

def expand? (f price : Expr) : MetaM (Option Expr) := do
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `i A fun x => do
    let fee ← expose (mkApp price x) [``Charged.cost]
    unless fee.isAppOf ``Charged.cost do return none
    let mut laws : SimpTheorems := {}
    for n in projections ++ [``pairIf, ``pushMany,
        ``OrderedBatch.prependReverse, ``OrderedBatch.prependMap,
        ``List.foldl_filter] do laws ← laws.addConst n
    let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
    let (v,hv) ← normalize x f ctx
    let (t,ht) ← normalize x price ctx
    let bind := fun e => mkLambdaFVars #[x] e
    let h ← mkAppM ``rewriteCall #[f,← bind v,price,← bind t,hv,ht]
    if let some k ← separate? x v t then
      return some (← mkAppM ``Kernel.Expansion.trans #[h,k])
    return some h

end MachineKit.Control.Quote.Charges
