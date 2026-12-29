import BlockFlow.Impl.Settings.Words.Execution.Parameter

/-! Assemble the actual parameters and geometry from the public
shape with one guarded power and one conditioning logarithm. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library MachineKit.Control

abbrev ParamPrep := PInput × ℕ

def parameterInput (z : ℕ × ℕ × Input) : ParamPrep :=
  let x := z.2.2
  let qu := quality (a x) (ell x)
  ((m x,count x,qu.1,z.1,z.2.1),qu.2)
def paramPlan : Algorithm output :=
  (((HPlan.thenDo condPlan).map parameterInput).thenDo (parameterPlan.first ℕ)).congr
    (fun x => by simp only [parameterInput,parameterOutput_eq,output])

-- Sketch: Replace the original final arithmetic by the charge
-- for preparing the five operands and seven local actions.
def paramFee (x : Input) := paramWork x+7
theorem paramPlan_cost (x : Input) : paramPlan.cost x≤paramFee x := by
  have h := Words.paramPlan_cost x
  change HPlan.cost x+condPlan.cost (H x,x)+1+7≤_
  change HPlan.cost x+condPlan.cost (H x,x)+1≤paramWork x at h
  unfold paramFee
  omega
instance : Growth paramFee := by unfold paramFee; infer_instance
attribute [charge_atom] paramFee

noncomputable def paramTree : InvariantProgram paramPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.infer _) (.infer _)) (.infer _))
    (InvariantProgram.retain parameterCode parameterTree ℕ)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
noncomputable def paramCode := compile_invariant_region(paramTree)

def geometryPlan : Algorithm geometryInput :=
  ((paramPlan.first Input).prepare (fun x : Input => (x,x))).map
    (fun z => (C z.2,z.1.1,geometry (m z.2) (count z.2) z.1.2 z.1.1))
def geometryFee (x : Input) := paramFee x+2
instance : Growth geometryFee := by unfold geometryFee; infer_instance
attribute [charge_atom] geometryFee

-- Sketch: The two retained-frame actions surround the full
-- parameter realization, including the shared dyadic power.
theorem geometryPlan_cost (x : Input) : geometryPlan.cost x≤geometryFee x := by
  change 1+paramPlan.cost x+1≤_
  have h := paramPlan_cost x
  unfold geometryFee
  omega

theorem geometrySolves :
    geometryPlan.kernel.Solves (fun x y=>y=geometryInput x) geometryFee :=
  geometryPlan.correct.bound geometryPlan_cost
noncomputable def geometryTree : InvariantProgram geometryPlan.kernel :=
  .thenDo (.thenDo (.infer _) (InvariantProgram.retain paramCode paramTree Input)) (.infer _)
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
noncomputable def geometryCode := compile_invariant_region(geometryTree)

end BlockFlow.Impl.Settings.Words.Execution
