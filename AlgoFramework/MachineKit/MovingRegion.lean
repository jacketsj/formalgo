import MachineKit.PackedInvariantRegion
import MachineKit.QuoteInvariantLoop

/-! Checked standalone moving region. When its public result
retires original caller arrays, its exact boundary uses the
existing handle-relocation theorem rather than a fixed scope. -/
namespace MachineKit.Control.Quote
open Lean Meta Elab Term Engine

/-- Lower a concrete moving-array region, including its checked
internal recoding if it has local nonprimitive fields. -/
def movingRegion (p : Lean.Expr) : MetaM Lean.Expr := do
  withOptions (MachineKit.nativeDivision.set · true) do
    let h ← Packing.region? p
    let (q,expand) ← match h with
      | none => pure (p,none)
      | some h => pure ((← inferType h).appArg!,some (← mkAppM ``Kernel.Recode.expansion #[h]))
    let registry ← rules
    withLimit fun limit => do
      let c ← InvariantLoop.compileMovingRegion registry limit q
      if let some e := expand then mkAppM ``Mobile.expandSource #[c,e] else pure c

/-- Expose the existing checked moving region to source clients. -/
elab "compile_moving_region" "(" p:term ")" : term => do
  let p ← Term.elabTerm p none
  Term.synthesizeSyntheticMVarsNoPostponing
  movingRegion (← instantiateMVars p)

end MachineKit.Control.Quote
