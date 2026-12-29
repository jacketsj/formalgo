import Engine.Prove

/-! Try local reasoning, inferred invariants and structural induction.
Only accept a strategy if it discharges every obligation. -/
namespace Engine.Steps
open Lean Meta Elab Tactic

/-- For a pointwise goal, try the invariant that cells ahead of the
cursor satisfy the postcondition and the others still have their input value.
Each of the resulting proof obligations is checked, including the rank bound. -/
private def inferRegion : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some out := target.find? fun e =>
      e.isAppOfArity ``Cells.get 2 && e.appFn!.appArg!.isAppOfArity ``Sweep.result 3 &&
        !e.hasLooseBVars | failure
  let j := out.appArg!
  let run := out.appFn!.appArg!
  let i := run.appFn!.appArg!
  let s := run.appArg!
  let p := Lean.mkLambda `value .default (mkConst ``Nat) (← kabstract target out)
  let inv ← withLocalDeclD `k (mkConst ``Nat) fun k => withLocalDeclD `t (mkConst ``Cells) fun t => do
    let y := mkApp2 (mkConst ``Cells.get) t j
    let orig := mkApp2 (mkConst ``Cells.get) s j
    let pending := mkAnd (← mkLt (mkNatLit 0) j) (← mkLe j k)
    let eqSize ← mkEq (mkApp (mkConst ``Cells.size) t) (mkApp (mkConst ``Cells.size) s)
    let cell ← mkAppM ``ite #[pending, ← mkEq y orig, p.beta #[y]]
    mkLambdaFVars #[k,t] (mkAnd (← mkLe k i) (mkAnd eqSize cell))
  let invStx ← Term.exprToSyntax inv
  evalTactic (← `(tactic| maintain $invStx decreasing_by (fun k _ => k)))

elab "infer_region" : tactic => inferRegion

/-- Try to prove the goal from local equations. Does not leave partially applied
induction schemes in the goal when proof search fails. -/
elab "prove_steps" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let done ← `(tactic| establish [$ds,*])
  let mut attempts := #[
    ← `(tactic| (maintain <;> $done)),
    ← `(tactic| ((try unfold Engine.Sweep.Ensures); intros; try simp only [$ds,*]
                 intros
                 infer_region <;> $done)),
    done]
  let target ← getMainTarget
  for entry in ← getLCtx do
    if entry.isImplementationDetail || entry.isLet || !target.containsFVar entry.fvarId then continue
    let n := mkIdent entry.userName
    let type ← whnf entry.type
    if type.isAppOf ``List then
      attempts := attempts.push (← `(tactic| by_prefix $n:ident with [$ds,*]))
    if let some name := type.getAppFn.constName? then
      if (← isInductive name) && !(← isProp type) then
        attempts := attempts.push (← `(tactic| (induction $n:ident <;> $done)))
  for tac in attempts do
    let saved ← saveState
    try
      evalTactic (← `(tactic| solve | ($tac:tactic)))
      return
    catch _ => saved.restore
  throwError "prove_steps could not finish. Use maintain with a stronger invariant, by_prefix xs with [...], or establish [...] to inspect the local obligations"

end Engine.Steps
