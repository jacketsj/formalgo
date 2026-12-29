import MachineKit.Discover
import MachineKit.Model
import Lean.LabelAttribute

/-!
# Open implementation selection

LLM-generated; not checked by a human.

A scoped rule is an explicit choice of implementation. It can be an ordinary
mathematical refinement or a complete machine theorem. Parameters must be
determined by the requested specification. There is no hidden premise search.
-/

/-- Register a mathematical refinement or a machine implementation. -/
register_label_attr machine_rule

namespace MachineKit
open Lean Meta

private structure Match where
  name : Name
  proof : Expr
  source : Option Expr

private def matchRule (s : Expr) (name : Name) : MetaM (Option Match) := withNewMCtxDepth do
  let h ← mkConstWithFreshMVarLevels name
  let (xs, _, t) ← forallMetaTelescope (← inferType h)
  let (target, src) ←
    if t.isAppOf ``Refines then pure (t.appArg!, some t.appFn!.appArg!)
    else if let some claim := claim? t then pure (claim.appFn!.appArg!, none)
    else throwError "{name} must prove Refines or SolvableWithin"
  -- Two contracts can share a definition but have different implementation choices.
  if target.getAppFn.constName? != s.getAppFn.constName? then return none
  unless ← isDefEq target s do return none
  let proof ← instantiateMVars (mkAppN h xs)
  if proof.hasMVar then throwError "cannot infer all parameters of {name} from {s}"
  return some ⟨name, proof, ← src.mapM instantiateMVars⟩

/-- Resolve named contracts before invoking the expression compiler. Build
one composed mathematical proof for the whole path. -/
structure Plan where
  source : Expr
  implementation : Option Expr := none
  refinement : Option Expr := none

private partial def resolveRules (s : Expr) (used : List Name) : MetaM Plan := do
  let mut options := #[]
  for name in ← labelled `machine_rule do
    if let some m ← matchRule s name then options := options.push m
  if options.isEmpty then return {source := s}
  let #[m] := options |
    throwError "ambiguous machine rules for {s}: {options.map (·.name)}"
  if used.contains m.name then throwError "cyclic machine rule {m.name} for {s}"
  logInfo m!"selected {m.name}"
  let some src := m.source | return {source := s, implementation := some m.proof}
  let p ← resolveRules src.consumeMData (m.name :: used)
  let proof ← match p.refinement with
    | some prior => mkAppM ``Refines.trans #[prior, m.proof]
    | none => pure m.proof
  return {p with refinement := some proof}

def plan (s : Expr) : MetaM Plan := resolveRules s []

end MachineKit
