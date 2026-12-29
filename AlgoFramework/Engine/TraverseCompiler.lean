import Engine.TraversalCode
import Engine.Occupancy
import Engine.Normalize
import Lean.Elab.Tactic.Meta

namespace Engine.Access.Traversal
private theorem implementsParts (b t e : Tree) (f g h : Request)
    (hb : b.request = f) (ht : t.request = g) (he : e.request = h) :
    algorithm b t e = mk f g h := by simp only [algorithm, hb, ht, he]

open Formalgo in
theorem inferred (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p)
    (h : (algorithm b t e).Linear) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (code b t e)))).SolvableWithin p.spec
      (fun q => C * MachineKit.length q) := by
  subst p
  exact compileLinear _ b t e rfl h

open Lean Meta

private partial def writes (e : Expr) : Nat :=
  if e.isAppOf ``Tree.put then 1 + writes e.appArg!
  else if e.isAppOf ``Tree.fetch then writes e.appArg!
  else if e.isAppOf ``Tree.branch then max (writes e.appFn!.appArg!) (writes e.appArg!)
  else 0

private def proveLinear (b t e : Expr) : MetaM Expr := do
  let alg := mkApp3 (mkConst ``algorithm) b t e
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``Linear) alg)
  let k := Syntax.mkNumLit (toString (max (writes b) (max (writes t) (writes e))))
  let tac ← `(tactic| (
    apply byOccupancy _ $k:num
    all_goals
      intro n i x a
      repeat' first
      | simp only [algorithm, Tree.request, Tree.denote, Value.select, Value.eval, read_bind,
        write_bind, read_end, pure_end, List.nil_append, List.cons_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        occupied_write, cell_write, Array.size_setIfInBounds, if_pos, if_neg]
      | omega
      | split
    done))
  let ([], _) ← Elab.runTactic goal.mvarId! tac {errToSorry := false} | throwError "unsolved occupancy conditions"
  let proof ← instantiateMVars goal
  if proof.hasSorry || proof.hasMVar then throwError "incomplete occupancy proof"
  return proof

/-- Demand a linear bound. Compilation fails if no such proof is found. -/
def linearSpec (p : Traversal) := p.spec

private def propose (p : Lean.Expr) (linear : Option Lean.Expr) (required := false) : MetaM Lean.Expr := do
  let body ← whnf p
  unless body.isAppOfArity ``Traversal.mk 3 do
    throwError "expected a concrete traversal, got {body}"
  let args := body.getAppArgs
  let (b, hb) ← reflectRequest args[0]!
  let (t, ht) ← reflectRequest args[1]!
  let (e, he) ← reflectRequest args[2]!
  let ok := mkAppN (mkConst ``implementsParts)
    #[b, t, e, args[0]!, args[1]!, args[2]!, hb, ht, he]
  if let some h := linear then
    return mkApp6 (mkConst ``compileLinear) p b t e ok h
  let snapshot ← saveState
  try
    let h ← proveLinear b t e
    logInfo "inferred linear time by counting occupied cells"
    return mkApp6 (mkConst ``inferred) p b t e ok h
  catch err =>
    snapshot.restore
    if required then throwError "could not infer linear time from occupied cells\n{err.toMessageData}"
  logInfo "time bound includes the actual number of visits"
  return mkApp5 (mkConst ``compileAs) p b t e ok

@[machine_frontend Engine.Access.Traversal.spec]
def compile : MachineKit.Frontend := fun s => propose s.appArg! none

@[machine_frontend Engine.Access.Traversal.Linear.spec]
def amortized : MachineKit.Frontend := fun s => propose s.appFn!.appArg! (some s.appArg!)

@[machine_frontend Engine.Access.Traversal.linearSpec]
def requireLinear : MachineKit.Frontend := fun s => propose s.appArg! none true

end Engine.Access.Traversal
