import MachineKit.QuoteWork
import MachineKit.ResultSize
import Engine.Domain
import MachineKit.BuildStages

/-! A later stage may cost the length of an earlier result. A known
bound on that length is also a valid reservation at the input. Use the
pointwise inequality before taking any asymptotic estimate. -/
namespace MachineKit.Control.Quote.Work
open Lean Meta Engine

-- A coefficient from a storage proof can be a tree of additions and
-- maxima. Evaluating its literal arithmetic first avoids distributing
-- the entire tree over every factor in the caller's bound.
private partial def arithmetic? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← getNatValue? e then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOf ``Nat.succ then return (← arithmetic? e.appArg!).map (· + 1)
  let op : Nat → Nat → Nat ←
    if e.isAppOf ``Nat.add || e.isAppOf ``HAdd.hAdd then pure Nat.add
    else if e.isAppOf ``Nat.mul || e.isAppOf ``HMul.hMul then pure Nat.mul
    else if e.isAppOf ``Nat.max || e.isAppOf ``Max.max then pure Nat.max
    else if e.isAppOf ``Nat.sub || e.isAppOf ``HSub.hSub then pure Nat.sub
    else return none
  let some a ← arithmetic? e.appFn!.appArg! | return none
  let some b ← arithmetic? e.appArg! | return none
  return some (op a b)

private partial def compactCoefficients (e : Expr) : MetaM Expr := do
  if !e.hasFVar && !e.hasLooseBVars then
    if let some n ← arithmetic? e then
      if ← isDefEq e (mkNatLit n) then return mkNatLit n
  if [``HAdd.hAdd,``Nat.add,``HMul.hMul,``Nat.mul,
      ``Nat.max,``Max.max].any (e.isAppOf ·) then
    return mkApp2 e.appFn!.appFn!
      (← compactCoefficients e.appFn!.appArg!) (← compactCoefficients e.appArg!)
  return e

private theorem allow {A B : Type} {p : Kernel A B} {spec : A → B → Prop}
    {cost : A → Nat} (upper : A → Nat) (h : p.Solves spec cost)
    (le : ∀ x, cost x ≤ upper x) : p.Solves spec upper :=
  h.bound le

private theorem allowOn {A B X : Type} {p : Kernel X B} {d : Domain A X}
    {spec : A → B → Prop} {cost : X → Nat} (upper : X → Nat)
    (h : p.SolvesOn d spec cost) (le : ∀ x, cost x ≤ upper x) :
    p.SolvesOn d spec upper :=
  h.bound (fun x => le (d.encode x))

/-- Reserve at entry for traversals whose lengths depend on prior
productions. A failed inference leaves the exact budget available. -/
def initialAllowance? (h : Expr) : MetaM (Option Expr) := do
  let ty ← inferType h
  unless ty.isAppOf ``Kernel.SolvesOn || ty.isAppOf ``Kernel.Solves do return none
  let price ← publicTime ty.appArg!
  unless (price.find? fun e => e.isConstOf ``List.foldl || e.isConstOf ``Nat.iterate ||
      e.isConstOf ``List.sum).isSome do return none
  let A := (← whnf (← inferType price)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let (ctx,sums) ← priceContext
    let raw := (mkApp price x).headBeta
    let first ← observing? do
      let some le ← ResultSize.prices? raw | failure
      pure le
    -- Discharge the guard before simplifying a sum. Its decision may
    -- evaluate an entire prefix, even when neither charge depends on it.
    let first ← first.elim (branchBound? raw) (fun le => pure (some le))
    let term ← match first with
      | none => pure raw
      | some le => pure (← inferType le).appArg!
    let (r,_) ← simp term ctx #[sums]
    let le ← match ← liftBound? foldLengthBound? false r.expr with
      | some h => pure h
      | none =>
        if first.isNone && r.proof?.isNone then return none
        mkAppM ``Nat.le_refl #[r.expr]
    let eq ← r.getProof
    let cost ← mkLambdaFVars #[x] (← compactCoefficients (← inferType le).appArg!)
    let localLe ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[eq], le]
    let proof ← mkLambdaFVars #[x] (← match first with
      | none => pure localLe
      | some prefixLe => mkAppM ``Nat.le_trans #[prefixLe,localLe])
    let op := if ty.isAppOf ``Kernel.SolvesOn then ``allowOn else ``allow
    -- The two allowance lemmas take the parameters of Solves / SolvesOn
    -- in order. Reuse them so elaboration need not rediscover the source
    -- price by expanding a potentially large algorithm.
    let term := mkAppN (mkConst op) (ty.getAppArgs ++ #[cost,h,proof])
    return some (← Build.evidence `allowance term)

end MachineKit.Control.Quote.Work
