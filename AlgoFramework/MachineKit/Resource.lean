import Engine.Library.HeapTally
import MachineKit.Linker

/-! Additional resource estimates for linked programs. A meter names a
resource and carries a checked trace of the exact kernel selected by the
supplier. This works for ordinary kernels and open clients alike. -/

namespace MachineKit
open Engine

class Meter {A B : Type} (resource : String) (p : Kernel A B) where
  factor : Nat
  tally : Kernel.Tally p factor

namespace Meter
variable {A I S B : Type}

instance [Inhabited A] (key : A → Nat) (start : I → Charged (S × List A))
    (step : I → S → A → Charged (S × List A)) (finish : S → B) :
    Meter "keyComparisons" ((prioritize key start step finish).link
      (Supplier.heap key).value) where
  factor := 2
  tally := (Heap.keyComparisons key).drain start step finish

open Lean Meta Elab

/-- Derive a resource bound on the linked run, leaving the source
theorem and the selected supplier unchanged. -/
def count (resource h : Expr) : MetaM Expr := do
  let h ← Control.Quote.closeClient h
  let t ← inferType h
  let (pos,rule) ←
    if t.isAppOf ``Kernel.RunsFor then pure (3,``Kernel.Tally.runsFor)
    else if t.isAppOf ``Kernel.RunsIn then pure (2,``Kernel.Tally.runsIn)
    else throwError "expected a RunsIn or RunsFor theorem"
  let args := t.getAppArgs
  let p := args[args.size - (pos + 1)]!
  let m ← synthInstance (← mkAppM ``Meter #[resource,p])
  let tally ← mkAppOptM ``Meter.tally #[none,none,some resource,some p,some m]
  mkAppM rule #[tally,h]

elab "build_count " name:ident " for " resource:ident " from " h:term : command =>
  Command.liftTermElabM do
    let e ← Term.elabTerm h none
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars (← count (mkStrLit resource.getId.toString) (← instantiateMVars e))
    let type ← instantiateMVars (← inferType proof)
    let root := (← getCurrNamespace) ++ name.getId
    addDecl (.thmDecl {name := root, type, value := proof, levelParams := []})
    checkDependencies root
    logInfo m!"{root} bounds {resource.getId} on the linked computation"

end Meter
end MachineKit
