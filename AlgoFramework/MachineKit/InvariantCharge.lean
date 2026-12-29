import Engine.Coordinates
import Engine.Rectangle
import MachineKit.Aggregate
import MachineKit.QuoteValue

/-! A charge depending on state may be constant throughout a traversal.
Prove the observation invariant at a single update before pricing its sum. -/

namespace MachineKit.Control.Quote.Work
open Lean Meta

private theorem fixedAlong {S A : Type} (step : S → A → S) (start : S)
    (observe : S → Nat) (stable : ∀ s x, observe (step s x) = observe s)
    (xs : List A) : observe (xs.foldl step start) = observe start := by
  induction xs generalizing start with
  | nil => rfl
  | cons a as ih => exact (ih (step start a)).trans (stable start a)

private theorem uniformSum {A : Type} (xs : List A) (fee : A → Nat) (k : Nat)
    (constant : ∀ i, fee i = k) : (xs.map fee).sum = k * xs.length := by
  rw [funext constant]
  exact Engine.ListWork.constant xs k

-- Dimensions need not be definitionally unchanged. For instance,
-- constructing a replacement with a map preserves the extent by a
-- theorem. Only inspect the shape of the argument to List.length.
private def exposeLengths (lhs : Expr) : MetaM Expr :=
  Meta.transform lhs (pre := fun e => do
    if e.isAppOfArity ``List.length 2 then
      let xs ← expose e.appArg! [``List.map, ``List.reverse, ``List.range,
        ``List.replicate, ``List.set, ``List.append, ``HAppend.hAppend, ``ite,
        ``Engine.Rectangle.tabulate]
      return .continue (some (mkApp e.appFn! xs))
    return .continue)

-- Only distribute observations of shape. Expanding arbitrary consumers
-- of a choice can duplicate a substantial computation in both arms.
private theorem lengthChoice {A : Type} (p : Prop) [Decidable p] (x y : List A) :
    (if p then x else y).length = if p then x.length else y.length :=
  apply_ite List.length p x y

private theorem firstChoice {A B : Type} (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).1 = if p then x.1 else y.1 := apply_ite Prod.fst p x y

private theorem secondChoice {A B : Type} (p : Prop) [Decidable p] (x y : A × B) :
    (if p then x else y).2 = if p then x.2 else y.2 := apply_ite Prod.snd p x y

def simplifySize (lhs : Expr) : MetaM (Expr × Expr) := do
  let t ← exposeLengths lhs
  let mut laws : SimpTheorems := {}
  for n in [``List.length_cons, ``List.length_nil, ``List.length_map, ``List.length_reverse,
      ``List.length_range, ``List.length_replicate, ``List.length_set, ``List.length_append,
      ``Engine.Rectangle.length_tabulate, ``Engine.Coordinates.length_replace,
      ``Engine.Coordinates.length_tabulate,
      ``lengthChoice, ``firstChoice, ``secondChoice, ``ite_self] do
    laws ← laws.addConst n
  let ctx ← Simp.mkContext {failIfUnchanged := false} #[laws]
  let (result,_) ← simp t ctx
  return (result.expr,← result.getProof)

private def stableStep (lhs rhs : Expr) : MetaM Expr := do
  if ← isDefEq lhs rhs then return ← mkEqRefl rhs
  let (result,h) ← simplifySize lhs
  unless ← isDefEq result rhs do failure
  return h

/-- Factor out an observation of an intermediate state that is unchanged
by a single iteration. Other fields can change arbitrarily. -/
private def constantOnPrefix? (xs f : Expr) : MetaM (Option Expr) := do
  let A := (← whnf (← inferType xs)).appArg!
  withLocalDeclD `index A fun i => do
    let fee := (mkApp f i).headBeta.consumeMData
    let some p := fee.find? (fun e => e.isAppOfArity ``List.foldl 5 &&
      !e.hasLooseBVars && e.containsFVar i.fvarId!) | return none
    let step := p.appFn!.appFn!.appArg!
    let seed := p.appFn!.appArg!
    if step.containsFVar i.fvarId! || seed.containsFVar i.fvarId! then return none
    let S ← inferType seed
    let B := (← whnf (← inferType p.appArg!)).appArg!
    let view ← withLocalDeclD `state S fun s => do
      mkLambdaFVars #[s] (fee.replace fun e => if e == p then some s else none)
    if view.containsFVar i.fvarId! then return none
    -- Simp suppresses reduction of projections through definitions.
    -- Restore it locally to test the observation on one actual update.
    observing? <| withConfig (fun c => {c with proj := .yesWithDelta, transparency := .default}) do
      let h ← withLocalDeclD `s S fun s => withLocalDeclD `a B fun a => do
        let value := mkApp view s
        let eq ← stableStep (mkApp view (mkApp2 step s a)).headBeta value
        mkLambdaFVars #[s,a] eq
      let proof ← mkAppM ``fixedAlong #[step,seed,view,h,p.appArg!]
      -- Do the same for the initial observation. A named initializer
      -- can construct multiple fields whose lengths determine the price.
      let initial ← exposeLengths (mkApp view seed).headBeta
      mkAppM ``uniformSum #[xs,f,initial,← mkLambdaFVars #[i] proof]

simproc_decl invariantCharge (@List.sum Nat _ _ _) := fun e => do
  let t := e.appArg!
  unless t.isAppOfArity ``List.map 4 do return .continue
  let some h ← constantOnPrefix? t.appArg! t.appFn!.appArg! | return .continue
  let type ← inferType h
  unless ← isDefEq type.appFn!.appArg! e do return .continue
  return .visit { expr := type.appArg!, proof? := some h }

private theorem fixedAfter {S : Type} (step : S → S) (start : S) (observe : S → Nat)
    (stable : ∀ s, observe (step s) = observe s) (n : Nat) :
    observe (step^[n] start) = observe start := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', stable, ih]

-- A later stage may observe a fixed field or an invariant dimension
-- of an earlier state. Factor through the initial state only after
-- proving that a single update preserves this observation.
private def finalObservation? (e : Expr) : MetaM (Option Expr) := do
  let mut p := if e.isAppOfArity ``List.length 2 then e.appArg! else e
  while let some (_,pair) := part? p do p := pair
  if p.isFVar || !p.isApp || p.hasLooseBVars then return none
  if !(← whnf (← inferType e)).isConstOf ``Nat then return none
  observing? <| withConfig (fun c => {c with proj := .yesWithDelta, transparency := .default}) do
    let t ← expose p ([``Nat.iterate, ``List.foldl, ``List.map, ``List.range,
      ``List.replicate, ``List.reverse, ``List.append] ++ primitives)
    let iter := t.isAppOfArity ``Nat.iterate 4
    unless iter || t.isAppOfArity ``List.foldl 5 do failure
    let step := t.appFn!.appFn!.appArg!
    let seed := if iter then t.appArg! else t.appFn!.appArg!
    let S ← inferType seed
    withLocalDeclD `state S fun s => do
      let view ← mkLambdaFVars #[s] (e.replace fun a => if a == p then some s else none)
      let old := mkApp view s
      if iter then
        let law ← stableStep (mkApp view (mkApp step s)).headBeta old
        mkAppM ``fixedAfter #[step,seed,view,← mkLambdaFVars #[s] law,t.appFn!.appArg!]
      else
        let A := (← whnf (← inferType t.appArg!)).appArg!
        withLocalDeclD `item A fun a => do
          let law ← stableStep (mkApp view (mkApp2 step s a)).headBeta old
          mkAppM ``fixedAlong #[step,seed,view,← mkLambdaFVars #[s,a] law,t.appArg!]

private def finalObservation (e : Expr) : SimpM Simp.Step := do
  let some proof ← finalObservation? e | return .continue
  let ty ← inferType proof
  let initial ← exposeLengths ty.appArg!.headBeta
  unless ← withDefault <| isDefEq ty.appFn!.appArg! e do return .continue
  return .visit {expr := initial, proof? := some proof}

simproc_decl finalFirst (@Prod.fst _ _ _) := finalObservation
simproc_decl finalSecond (@Prod.snd _ _ _) := finalObservation
simproc_decl finalLength (@List.length _ _) := finalObservation

end MachineKit.Control.Quote.Work
