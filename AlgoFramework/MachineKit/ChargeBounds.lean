import MachineKit.Aggregate

/-! Bound a traversal with data-dependent branches by a uniform per-item
charge. This is an optional comparison, after trying the actual sum.
The executable branch and its precise cost remain unchanged. -/

namespace MachineKit.Control.Quote.Work
open Lean Meta Engine

private theorem chooseLe (p : Prop) [Decidable p] {x y a b : Nat}
    (left : x ≤ a) (right : y ≤ b) :
    (if p then x else y) ≤ a + b := by
  split
  · exact Nat.le_trans left (Nat.le_add_right _ _)
  · exact Nat.le_trans right (Nat.le_add_left _ _)

private theorem sumLe {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h a) ih

private theorem choiceMono (p : Prop) [Decidable p] {x y a b : Nat}
    (left : x ≤ a) (right : y ≤ b) :
    (if p then x else y) ≤ if p then a else b := by
  split <;> assumption

/-- Produce a pointwise inequality. It is important to keep this
comparison exact before summing over a domain that can be empty. -/
partial def liftBound? (leaf : Expr → MetaM (Option Expr)) (combine : Bool)
    (term : Expr) : MetaM (Option Expr) := do
  let t := term.headBeta.consumeMData
  if let some h ← leaf t then return some h
  let descend := liftBound? leaf combine
  if t.isAppOf ``List.sum then
    let items := t.appArg!
    unless items.isAppOfArity ``List.map 4 do return none
    let xs := items.appArg!
    let f := items.appFn!.appArg!
    let α := (← whnf (← inferType xs)).appArg!
    return ← withLocalDeclD `item α fun i => do
      let some h ← descend (mkApp f i) | return none
      let g ← mkLambdaFVars #[i] (← inferType h).appArg!
      return some (← mkAppM ``sumLe #[xs, f, g, ← mkLambdaFVars #[i] h])
  let choice := t.isAppOfArity ``ite 5
  let add := t.isAppOf ``Nat.add || t.isAppOf ``HAdd.hAdd
  let mul := t.isAppOf ``Nat.mul || t.isAppOf ``HMul.hMul
  unless choice || add || mul do return none
  let x := t.appFn!.appArg!
  let y := t.appArg!
  let p ← descend x
  let q ← descend y
  unless (choice && combine) || p.isSome || q.isSome do return none
  let a ← p.getDM (mkAppM ``Nat.le_refl #[x])
  let b ← q.getDM (mkAppM ``Nat.le_refl #[y])
  if choice then
    let args := t.getAppArgs
    return some (← mkAppOptM (if combine then ``chooseLe else ``choiceMono)
      #[some args[1]!,some args[2]!,none,none,none,none,some a,some b])
  return some (← mkAppM (if add then ``Nat.add_le_add else ``Nat.mul_le_mul) #[a,b])

/-- Replace a conditional charge by the sum of the two available budgets. -/
def branchBound? (term : Expr) : MetaM (Option Expr) :=
  liftBound? (fun _ => pure none) true term

end MachineKit.Control.Quote.Work
