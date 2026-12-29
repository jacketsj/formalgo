import BlockFlow.Impl.BuildWords.BuilderStorage
import BlockFlow.Impl.BuildWords.BuilderResiduals

/-! Complete retained sparse physical solver-data builder. The only
runtime input is the raw source frame. Every intermediate is computed
by a previously checked local region or an indexed projection. The
result is a checked canonical rational raw payload and a combined
success flag. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

abbrev Prepared := ResidualIn × Coefficients
def prepare (x : Input) : Prepared :=
  ((x,(residualStage x).2),(coefficientStage x).2)
def preparePlan : Algorithm prepare :=
  (residualPlan.thenDo (coefficientPlan.first Residuals)).map
    (fun z => ((z.1.1,z.2),z.1.2))

def records (z : Prepared) : FinishIn :=
  (recordStage (columnStage (cutStage z.1)),z.2)
def recordsPlan : Algorithm records :=
  ((cutPlan.first Coefficients).thenDo (columnPlan.first Coefficients)).thenDo
    (recordPlan.first Coefficients)

def output (x : Input) : PayloadProjection.Output := finishStage (records (prepare x))
def plan : Algorithm output := (preparePlan.thenDo recordsPlan).thenDo finishPlan

def work (x : Input) : Nat :=
  residualWork x+coefficientWork x+1+
    cutWork (prepare x).1+columnWork (cutStage (prepare x).1)+
    recordWork (columnStage (cutStage (prepare x).1))+
    finishWork (records (prepare x))

theorem preparePlan_cost (x : Input) :
    preparePlan.cost x=residualPlan.cost x+coefficientPlan.cost x+1 := by
  unfold preparePlan
  simp only [Algorithm.thenDo,Algorithm.map,Algorithm.first,Algorithm.act]
  rw [show (residualStage x).1=x from rfl]

theorem recordsPlan_cost (z : Prepared) : recordsPlan.cost z=
    cutPlan.cost z.1+columnPlan.cost (cutStage z.1)+recordPlan.cost (columnStage (cutStage z.1)) := by
  unfold recordsPlan
  simp only [Algorithm.thenDo,Algorithm.first]

set_option maxHeartbeats 4000000 in
-- Rewrite the modular cost equalities without unfolding their subprograms.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  have h₁ := residualPlan_cost x
  have h₂ := coefficientPlan_cost x
  have h₃ := cutPlan_cost (prepare x).1
  have h₄ := columnPlan_cost (cutStage (prepare x).1)
  have h₅ := recordPlan_cost (columnStage (cutStage (prepare x).1))
  have h₆ := finishPlan_cost (records (prepare x))
  unfold plan
  simp only [Algorithm.thenDo,preparePlan_cost,recordsPlan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

end BlockFlow.Impl.BuildWords.BuilderFrame
