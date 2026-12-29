import Engine.Rules
import Mathlib.Logic.Function.Iterate

namespace Engine.Maintain

theorem foldl {α β : Type*} (f : β → α → β) (s : β) (xs : List α)
    (Inv Post : β → Prop)
    (initial : Inv s)
    (step : ∀ b a, a ∈ xs → Inv b → Inv (f b a))
    (post : ∀ b, Inv b → Post b) : Post (xs.foldl f s) := by
  apply post
  induction xs generalizing s with
  | nil => exact initial
  | cons a xs ih =>
    exact ih (f s a) (step s a (by simp) initial)
      (fun b x hx => step b x (List.mem_cons_of_mem a hx))

theorem repeatNat {α : Type*} (f : α → α) (n : Nat) (s : α)
    (Inv Post : α → Prop) (initial : Inv s)
    (step : ∀ a, Inv a → Inv (f a))
    (post : ∀ a, Inv a → Post a) : Post (Nat.repeat f n s) := by
  apply post
  induction n with
  | zero => exact initial
  | succ n ih => exact step _ ih

theorem iterate {α : Sort*} (f : α → α) (n : Nat) (s : α)
    (Inv Post : α → Prop) (initial : Inv s)
    (step : ∀ a, Inv a → Inv (f a))
    (post : ∀ a, Inv a → Post a) : Post (f^[n] s) := by
  apply post
  induction n generalizing s with
  | zero => exact initial
  | succ n ih => exact ih (f s) (step s initial)

theorem sweepRun (f : Sweep) (fuel i : Nat) (s : Cells)
    (Inv : Nat → Cells → Prop) (Post : Nat × Cells → Prop)
    (initial : Inv i s)
    (step : ∀ j t, j ≠ 0 → Inv j t → Inv (f j t).1 (f j t).2)
    (post : ∀ j t, Inv j t → Post (j, t)) : Post (Sweep.run f fuel i s) := by
  induction fuel generalizing i s with
  | zero => exact post i s initial
  | succ fuel ih =>
    by_cases h : i = 0
    · subst i
      simpa [Sweep.run] using post 0 s initial
    · simpa [Sweep.run, h] using ih (f i s).1 (f i s).2 (step i s h initial)

theorem sweepResult (f : Sweep) (i : Nat) (s : Cells)
    (Inv : Nat → Cells → Prop) (Post : Cells → Prop)
    (initial : Inv i s)
    (step : ∀ j t, j ≠ 0 → Inv j t → Inv (f j t).1 (f j t).2)
    (post : ∀ j t, Inv j t → Post t) : Post (Sweep.result f i s) :=
  sweepRun f s.size i s Inv (fun r => Post r.2) initial step post

theorem sweepResultRank (f : Sweep) (i : Nat) (s : Cells)
    (Inv : Nat → Cells → Prop) (Post : Cells → Prop) (rank : Nat → Cells → Nat)
    (initial : Inv i s)
    (bound : rank i s ≤ s.size)
    (step : ∀ j t, j ≠ 0 → Inv j t → Inv (f j t).1 (f j t).2)
    (decrease : ∀ j t, j ≠ 0 → Inv j t → rank (f j t).1 (f j t).2 < rank j t)
    (post : ∀ t, Inv 0 t → Post t) : Post (Sweep.result f i s) := by
  have run (fuel j : Nat) (t : Cells) (hInv : Inv j t) (hBound : rank j t ≤ fuel) :
      Post (Sweep.run f fuel j t).2 := by
    induction fuel generalizing j t with
    | zero =>
      by_cases h : j = 0
      · subst j
        exact post t hInv
      · have hlt := decrease j t h hInv
        omega
    | succ fuel ih =>
      by_cases h : j = 0
      · subst j
        simpa [Sweep.run] using post t hInv
      · have hlt := decrease j t h hInv
        simpa [Sweep.run, h] using
          ih (f j t).1 (f j t).2 (step j t h hInv) (by omega)
  exact run s.size i s initial bound

open Lean Meta Elab Tactic

private def loopArity : Name → Nat
  | ``List.foldl => 5
  | ``Nat.repeat | ``Nat.iterate | ``Sweep.run => 4
  | ``Sweep.result => 3
  | _ => 0

private def isLoop (e : Expr) (ranked : Bool) : Bool :=
  match e.getAppFn with
  | .const name _ =>
    let arity := loopArity name
    arity > 0 && e.getAppNumArgs == arity && !e.hasLooseBVars &&
      (!ranked || name == ``Sweep.result)
  | _ => false

/--
`maintain Inv` selects the first supported loop application in the goal and
abstracts its matching occurrences to form the postcondition. Use `change` to
expose a loop hidden by a definition, or `intro` when the loop depends on
a variable bound in the goal. The tactic creates `initial`, `step`,
and `post` goals.

Omit `Inv` to use the abstracted postcondition as the invariant and
discharge the `post` goal automatically.

For `List.foldl`, the step assumes the item belongs to the input list.
For `Nat.repeat` and `Nat.iterate`, the step assumes the invariant on the
current state. Use a state predicate for these three loops.

For `Sweep.run` and `Sweep.result`, use an invariant `Nat → Cells → Prop`.
The step assumes a nonzero key and the invariant. The postcondition for
`Sweep.run` receives the final key and cells, while `Sweep.result` exposes
the cells.

`maintain Inv decreasing_by rank` selects a `Sweep.result`. The rank has
type `Nat → Cells → Nat`. The tactic creates goals in the order `initial`,
`bound` (initial rank at most initial cell count), `step`, `decrease` (strict
rank descent under the step assumptions), and `post` (invariant at key zero).
-/
syntax (name := maintain) "maintain" (ppSpace colGt term)? (" decreasing_by " term)? : tactic

elab_rules : tactic
  | `(tactic| maintain $[$invStx]? $[decreasing_by $rankStx]?) => withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some loop := target.find? (fun e => isLoop e rankStx.isSome)
      | if rankStx.isSome then
          throwError "maintain: decreasing_by needs a fully applied Sweep.result in the goal"
        else
          throwError "maintain: expose a fully applied List.foldl, Nat.repeat, Nat.iterate, Sweep.run, or Sweep.result in the goal"
    let .const head _ := loop.getAppFn | unreachable!
    let args := loop.getAppArgs
    let stateType ← inferType loop
    let sweepInv ← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Cells) (mkSort .zero))
    let (rule, inputArgs, invType, tags) ←
      match head with
      | ``List.foldl | ``Nat.repeat | ``Nat.iterate =>
        let rule := if head == ``List.foldl then ``foldl
          else if head == ``Nat.repeat then ``repeatNat else ``iterate
        pure (rule, args.extract (args.size - 3) args.size,
          ← mkArrow stateType (mkSort .zero), #[`initial, `step, `post])
      | ``Sweep.run => pure (``sweepRun, args, sweepInv, #[`initial, `step, `post])
      | _ =>
        if rankStx.isSome then
          pure (``sweepResultRank, args, sweepInv, #[`initial, `bound, `step, `decrease, `post])
        else
          pure (``sweepResult, args, sweepInv, #[`initial, `step, `post])
    let post := Lean.mkLambda `output .default stateType
      (← kabstract target loop)
    let inv ← if let some invStx := invStx then
        elabTermEnsuringType invStx (some invType)
      else if head == ``Sweep.run then
        withLocalDeclD `key (mkConst ``Nat) fun key =>
          withLocalDeclD `cells (mkConst ``Cells) fun cells => do
            let output ← mkAppM ``Prod.mk #[key, cells]
            mkLambdaFVars #[key, cells] (post.beta #[output])
      else if head == ``Sweep.result then
        pure (Lean.mkLambda `key .default (mkConst ``Nat) post)
      else pure post
    let mut appliedArgs := inputArgs ++ #[inv, post]
    if let some rankStx := rankStx then
      let rankType ← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Cells) (mkConst ``Nat))
      let rank ← elabTermEnsuringType rankStx (some rankType)
      appliedArgs := appliedArgs.push rank
    let mut proof ← mkAppM rule appliedArgs
    let mut goals := []
    for tag in tags do
      let .forallE _ obligation _ _ ← whnf (← inferType proof) | unreachable!
      let hole ← mkFreshExprSyntheticOpaqueMVar obligation tag
      goals := hole.mvarId! :: goals
      proof := mkApp proof hole
    unless ← isDefEq (← inferType proof) target do
      throwError "maintain: the inferred postcondition does not recover the goal"
    goal.assign proof
    replaceMainGoal goals.reverse
    if invStx.isNone then
      evalTactic (← `(tactic| case post => intros; assumption))

end Engine.Maintain
