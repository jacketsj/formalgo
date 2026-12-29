import Engine.Stage
import Engine.RuleCompiler

namespace Engine
open Access Formalgo

theorem compileStream {S : Type} [Fields S] (f : Transition S) (t : Tree)
    (h : interpret t = pack f) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (t.emit 0)))).SolvableWithin (stream f)
      (fun p => C * MachineKit.length p) := by
  machine_transfer ruleCompiled _ t h
  exact pack_correct f

open Lean Meta

-- Expand the definitions used by a composition, including named fold updates,
-- observations, and combiners. Stop at the primitives that quotation recognizes.
def transitions (f : Expr) (thms : SimpTheorems) : MetaM SimpTheorems := do
  let env ← getEnv
  let mut pending := f.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut rules := thms.addDeclToUnfoldCore ``id
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if [``Access.advance, ``Transition, ``natFields, ``prodFields].contains name then continue
    if let some idx := env.getModuleIdxFor? name then
      let root := env.header.moduleNames[idx.toNat]!.getRoot
      if [`Init, `Lean, `Std, `Mathlib].contains root then continue
    let some (.defnInfo info) := env.find? name | continue
    rules := rules.addDeclToUnfoldCore name
    pending := info.value.getUsedConstants.toList ++ pending
  return rules

@[machine_frontend Engine.stream]
def streamCompiler : MachineKit.Frontend := fun spec => do
  let f := spec.appArg!
  let rule ← mkAppM ``pack #[f]
  let some body ← unfoldDefinition? rule true | throwError "cannot unfold state encoding"
  let mut thms : SimpTheorems := {}
  for name in [``Fields.load, ``Fields.store, ``Fields.width, ``natFields, ``prodFields] do
    thms := thms.addDeclToUnfoldCore name
  thms ← transitions f thms
  let ctx ← Simp.mkContext (simpTheorems := #[thms])
    (congrTheorems := (← getSimpCongrTheorems))
  let (r, _) ← simp body ctx
  let (t,p) ← RuleQuote.reflect r.expr false
  let h ← mkEqTrans p (← mkEqSymm (← r.getProof))
  mkAppM ``compileStream #[f, t, h]

end Engine
