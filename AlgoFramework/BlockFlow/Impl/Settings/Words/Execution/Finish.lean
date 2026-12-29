import BlockFlow.Impl.Settings.Words.Execution.Range

/-! The terminal draw width and bisection precision are computed
with materialized fractions before the two binary logarithms. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library MachineKit.Control
local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev BitsFrame := ℕ × FinishInput
abbrev RootFrame := (Q × Q × Q) × BitsFrame
abbrev BisFrame := (Q × Q) × BitsFrame

def rootFrame (z : BitsFrame) : RootFrame :=
  let p := z.2.2.1
  let g := z.2.2.2.1
  let r := z.2.2.2.2
  ((hi g *q h p *q q (downPow r) /q q 200,q 1 /q h p,
    lower (error z.2.1) (q 1)),z)
def bisFrame (z : RootFrame) : BisFrame :=
  let r := z.2.2.2.2.2
  (((q 1 +q z.1.1) *q (q (upPow r) +q z.1.2.1),
    z.1.2.2 /q (q 1 +q bound r)),z.2)
def bisInput (z : BisFrame) : Q × BitsFrame := (z.1.1 /q z.1.2,z.2)

def bisRatioPlan : Algorithm (fun z : BitsFrame => (bisRatio z.2,z)) :=
  (((Algorithm.act rootFrame).map bisFrame).map bisInput).congr (fun _ => rfl)
def finishPlan : Algorithm finish :=
  ((bitsPlan.thenDo (bisRatioPlan.thenDo (logPlan.first BitsFrame))).map
    (fun z => (z.2.1,up z.2.2.2.2.2,down z.2.2.2.2.2,z.1,K z.2.2.1,halves z.2.2.1))).congr
    (fun _ => rfl)

-- Sketch: The bis ratio now has three constant-size local
-- arithmetic frames instead of the single original frame.
def finishFee (x : FinishInput) := finishWork x+2
theorem finishPlan_cost (x : FinishInput) : finishPlan.cost x≤finishFee x := by
  change (1+logPlan.cost (bitRatio x))+(3+logPlan.cost (bisRatio x))+1≤_
  have h₁ := logPlan_cost (bitRatio x)
  have h₂ := logPlan_cost (bisRatio x)
  unfold finishFee finishWork
  omega
instance : Growth finishFee := by unfold finishFee; infer_instance
attribute [charge_atom] finishFee

theorem finishSolves : finishPlan.kernel.Solves (fun x y=>y=finish x) finishFee :=
  finishPlan.correct.bound finishPlan_cost

noncomputable def finishTree : InvariantProgram finishPlan.kernel := .infer _
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def finishCode := compile_invariant_region(finishTree)

end BlockFlow.Impl.Settings.Words.Execution
