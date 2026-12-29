import BlockFlow.Impl.Settings.Words.Execution.Parameter

/-! Range calculation with response comparisons on materialized
fraction operands. The variable logarithm and power regions
remain the original publicly bounded plans. -/
namespace BlockFlow.Impl.Settings.Words.Execution
open Engine Engine.Library MachineKit.Control
local infixl:65 " +q " => plus
local infixl:70 " *q " => times
local infixl:70 " /q " => quot

abbrev RFrame := ℕ × PowerFrame
abbrev RBase := (ℕ × ℕ × ℕ × ℕ) × (Q × Q × Q × Q)

def rBase (z : RFrame) : RBase :=
  let x := z.2.2.2.2
  let g := x.2.2
  ((z.2.2.2.1,z.2.2.1,z.2.1,z.1),q (cutoff g),
    q (7*(N g+pCount g+cutoff g)),q 1 /q h x.2.1,q z.2.1)
def rMax1 (z : RBase) : (ℕ × ℕ × ℕ × ℕ) × Q × Q × Q :=
  (z.1,z.2.1,z.2.2.1,higher z.2.2.2.1 z.2.2.2.2)
def rMax2 (z : (ℕ × ℕ × ℕ × ℕ) × Q × Q × Q) : (ℕ × ℕ × ℕ × ℕ) × Q × Q :=
  (z.1,z.2.1,higher z.2.2.1 z.2.2.2)
def rMax3 (z : (ℕ × ℕ × ℕ × ℕ) × Q × Q) : Range :=
  (z.1,higher z.2.1 z.2.2)
def responseOutput (z : RFrame) := rMax3 (rMax2 (rMax1 (rBase z)))
def responsePlan : Algorithm responseOutput :=
  (((Algorithm.act rBase).map rMax1).map rMax2).map rMax3

def rangePrefix := (((upPlan.thenDo downPlan).thenDo upPowerPlan).thenDo downPowerPlan)
def rangePlan : Algorithm range := (rangePrefix.thenDo responsePlan).congr (fun _ => rfl)

-- Sketch: Three materialized comparisons and one operand frame
-- add exactly three events to the original one-action finish.
theorem rangePlan_cost (x : RangeInput) : rangePlan.cost x≤rangeWork x+3 := by
  have h := rangePlanWords_cost x
  change rangePrefix.cost x+4≤rangeWork x+3
  change rangePrefix.cost x+1≤rangeWork x at h
  omega

def rangeFee (x : RangeInput) := rangeWork x+3
instance : Growth rangeFee := by unfold rangeFee; infer_instance
attribute [charge_atom] rangeFee

theorem rangeSolves : rangePlan.kernel.Solves (fun x y=>y=range x) rangeFee :=
  rangePlan.correct.bound rangePlan_cost

noncomputable def rangeTree : InvariantProgram rangePlan.kernel := .infer _
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 4000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def rangeCode := compile_invariant_region(rangeTree)

end BlockFlow.Impl.Settings.Words.Execution
