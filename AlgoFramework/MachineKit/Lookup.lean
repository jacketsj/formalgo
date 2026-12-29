import Lean.Elab.Tactic.Basic
import Lean.Meta.LazyDiscrTree
import Lean.OriginalConstKind

/-!
# Exact lookup of imported theorems

LLM-generated; not checked by a human.

After importing a module with a theorem for the goal, use `by machine_lookup`.
The tactic uses Lean's lazy discrimination tree to find candidates and checks
their complete types by definitional equality. It reports the theorem that
closes the goal. The search depends on the index finding a candidate. It does
not instantiate theorem arguments or prove premises.
-/

namespace MachineKit

open Lean Meta Elab Tactic

private initialize theoremIndex : EnvExtension (IO.Ref (Option (LazyDiscrTree Name))) ←
  registerEnvExtension (IO.mkRef none)

private def indexTheorem (name : Name) (info : ConstantInfo) :
    MetaM (Array (LazyDiscrTree.InitEntry Name)) := do
  if isPrivateName name then return #[]
  let isTheorem ← match info with
    | .thmInfo _ => pure true
    | .axiomInfo _ => do pure (wasOriginallyTheorem (← getEnv) name)
    | _ => pure false
  if !isTheorem then return #[]
  return #[← LazyDiscrTree.InitEntry.fromExpr info.type name]

private def findExactTheorem (target : Expr) : MetaM (Option (Name × Expr)) := do
  let candidates ← LazyDiscrTree.findImportMatches theoremIndex indexTheorem
    (constantsPerTask := 6500) (ty := target)
  for name in candidates.appendResults #[] do
    let proof? ← withNewMCtxDepth do
      let proof ← mkConstWithFreshMVarLevels name
      if ← withTransparency .default (isDefEq (← inferType proof) target) then
        let proof ← instantiateMVars proof
        if !proof.hasMVar then return some proof
      return none
    if let some proof := proof? then return some (name, proof)
  return none

/-- Close the goal by an imported public theorem with a definitionally equal complete type. -/
elab "machine_lookup" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  let some (name, proof) ← findExactTheorem target |
    throwError "machine_lookup found no exact imported theorem for the goal{indentExpr target}"
  closeMainGoal `machine_lookup proof
  logInfo m!"machine_lookup reused {name}"

end MachineKit
