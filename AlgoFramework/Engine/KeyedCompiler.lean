import Engine.Keyed
import Engine.StageCompiler

namespace Engine
open Lean Meta Access

-- Rewrite each field address relative to the last cell of its row. Both
-- side conditions are discharged under the existing row-validity guard.
private theorem fieldAddress (i k j : Nat) (h : k ≤ i) (hj : j ≤ k) :
    i - k + j = i - (k - j) := by omega

private def dischargeAddress : Simp.Discharge := fun e => do
  let e ← instantiateMVars e
  if !e.hasFVar then
    try return ← Simp.dischargeGround e
    catch _ => return none
  for decl in ← getLCtx do
    if decl.type == e then return some decl.toExpr
  if e.isAppOf ``LE.le || e.isAppOf ``Nat.le then
    try
      let g ← mkFreshExprSyntheticOpaqueMVar e
      let ([], _) ← Elab.runTactic g.mvarId! (← `(tactic| omega)) {errToSorry := false}
        | return none
      return some (← instantiateMVars g)
    catch _ => return none
  return none

def keyedSource {I : Type} [Fields I] (f : Transition I) := (keyedPack f).spec

theorem Stage.Implements.keyed {I S : Type} [Fields I] {f : Transition I} {s : Stage S}
    (h : Stage.Implements f s) :
    MachineKit.Refines (keyedSource f) (s.keyed (Fields.width (S := I))) := h.keyedRefines

@[machine_frontend Engine.keyedSource]
def keyedCompiler : MachineKit.Frontend := fun spec => do
  let f := spec.appArg!
  let rule ← mkAppM ``keyedPack #[f]
  let some body ← unfoldDefinition? rule true | throwError "cannot unfold keyed encoding"
  let mut thms : SimpTheorems := {}
  for name in [``Fields.load, ``Fields.store, ``Fields.width, ``natFields, ``prodFields, ``keyedAddress] do
    thms := thms.addDeclToUnfoldCore name
  thms ← transitions f thms
  for name in [``ite_and, ``fieldAddress, ``Nat.sub_zero] do
    thms ← thms.addConst name
  let ctx ← Simp.mkContext (config := {contextual := true}) (simpTheorems := #[thms])
    (congrTheorems := (← getSimpCongrTheorems))
  let (r, _) ← simp body ctx #[← Simp.getSimprocs] (some dischargeAddress)
  let (t,p) ← RuleQuote.reflect r.expr false
  let h ← mkEqTrans p (← mkEqSymm (← r.getProof))
  mkAppM ``ruleCompiled #[rule,t,h]

end Engine

macro "compile_keyed " n:ident " from " h:term : command =>
  `(derive_machine $n from Engine.Stage.Implements.keyed $h
    stage_corollary $n using Engine.Stage.linearRows_of_compiled)
