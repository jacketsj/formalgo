import MachineKit.Lookup
import CompilerLab.Word
import Lean.Util.CollectAxioms

/-!
# Find complete implementations by mathematical specification

LLM-generated; not checked by a human.
-/

namespace MachineKit
open Lean Meta Elab

/-- Accept a closed machine claim, possibly with a single existential time constant.
In particular, an implication, a parameterized backend, or an abstract work bound
cannot serve as a finished implementation. -/
def claim? (type : Expr) : Option Expr := do
  let mut t := type.consumeMData
  if t.isAppOfArity ``Exists 2 then
    guard (t.appFn!.appArg!.isConstOf ``Nat && t.appArg!.isLambda)
    t := t.appArg!.bindingBody!.consumeMData
  guard (t.isAppOfArity ``Formalgo.TDMachine.SolvableWithin 17 ||
         t.isAppOfArity ``Formalgo.Semantics.SolvableWithin 17)
  guard !t.appFn!.appArg!.hasLooseBVars
  return t

def checkDependencies (name : Name) : CoreM Unit := do
  let extra := (← collectAxioms name).filter fun n =>
    ![``propext, ``Classical.choice, ``Quot.sound].contains n
  unless extra.isEmpty do throwError "{name} depends on extra axioms {extra}"

private initialize specIndex : EnvExtension (IO.Ref (Option (LazyDiscrTree Name))) ←
  registerEnvExtension (IO.mkRef none)

private def indexSpec (name : Name) (info : ConstantInfo) :
    MetaM (Array (LazyDiscrTree.InitEntry Name)) := do
  if isPrivateName name || !info.levelParams.isEmpty then return #[]
  let some claim := claim? info.type | return #[]
  unless (info matches .thmInfo _) || wasOriginallyTheorem (← getEnv) name do return #[]
  return #[← LazyDiscrTree.InitEntry.fromExpr claim.appFn!.appArg! name]

def providers (s : Expr) : MetaM (Array Name) := do
  let matches' ← LazyDiscrTree.findImportMatches specIndex indexSpec
    (constantsPerTask := 6500) (ty := s)
  let mut found := #[]
  for name in matches'.appendResults #[] do
    let some t := claim? (← getConstInfo name).type | continue
    if ← isDefEq s t.appFn!.appArg! then found := found.push name
  return found

/-- Audit the actual conclusion and transitive axiom dependencies. -/
elab "#machine_check " n:ident : command => Command.liftTermElabM do
  let name ← resolveGlobalConstNoOverload n
  let type := (← getConstInfo name).type
  unless (claim? type).isSome do
    throwError "expected a closed Formalgo SolvableWithin result, got {type}"
  checkDependencies name
  logInfo m!"{name} (standard axioms only){indentExpr type}"

end MachineKit
