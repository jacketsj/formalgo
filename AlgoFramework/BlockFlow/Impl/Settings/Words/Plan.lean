import BlockFlow.Impl.Settings.Words.Precision
import BlockFlow.Impl.Settings.Plan

/-! Full primitive settings calculation. Parameters, geometry,
response range and trial precision are constructed once. All
power construction shares one public natural cap. -/

namespace BlockFlow.Impl.Settings.Words
open Engine Engine.Library MachineKit.Control

abbrev Output := Param × Geometry × Counts

def encode (z : SettingsData) : Output :=
  (encodeParam z.param,encodeGeom z.geom,encodeCounts z.trial)

def geometryInput (x : Input) : RangeInput :=
  let z := output x
  (C x,z.1,geometry (m x) (count x) z.2 z.1)
def precisionInput (x : Input) : PrecisionInput :=
  let z := geometryInput x
  (z.2.1,z.2.2,range z)

def settings (x : Input) : Output :=
  let z := precisionInput x
  (z.1,z.2.1,finish (iteration z,z))

def geometryPlanWords : Algorithm geometryInput :=
  ((paramPlan.first Input).prepare (fun x : Input => (x,x))).map
    (fun z => (C z.2,z.1.1,geometry (m z.2) (count z.2) z.1.2 z.1.1))

def precisionPrepare : Algorithm precisionInput :=
  (geometryPlanWords.thenDo ((rangePlanWords.first RangeInput).prepare
    (fun z : RangeInput => (z,z)))).map (fun z => (z.2.2.1,z.2.2.2,z.1))

def plan : Algorithm settings :=
  ((precisionPrepare.thenDo iterationPlanWords).thenDo
    ((finishPlan.first (Param × Geometry)).prepare
      (fun z : FinishInput => (z,z.2.1,z.2.2.1)))).map
    (fun z => (z.2.1,z.2.2,z.1))

def work (x : Input) :=
  paramWork x+rangeWork (geometryInput x)+iterationWork (precisionInput x)+
    finishWork (iteration (precisionInput x),precisionInput x)+6

-- Sketch: Four separately bounded regions and their six
-- constant frame operations.
theorem plan_cost (x : Input) : plan.cost x≤work x := by
  change (1+paramPlan.cost x+1)+(1+rangePlanWords.cost (geometryInput x))+1+
    iterationPlanWords.cost (precisionInput x)+(1+finishPlan.cost
      (iteration (precisionInput x),precisionInput x))+1≤_
  have hp := paramPlan_cost x
  have hr := rangePlanWords_cost (geometryInput x)
  have hi := iterationPlanWords_cost (precisionInput x)
  have hf := finishPlan_cost (iteration (precisionInput x),precisionInput x)
  unfold work
  omega

def sourceShape (x : Input) : BlockFlow.Impl.Sampling.Shape := ⟨m x,ell x,left x,count x⟩

def sourceParam (x : Input) : ParameterData :=
  (parameterPlan (m x) (169*ell x-left x) (count x) (qualityPlan (a x) (ell x)).value.1).value
def sourceGeometry (x : Input) : TrialGeometry :=
  (geometryPlan (m x) (count x) (qualityPlan (a x) (ell x)).value.2 (sourceParam x)).value
def sourceRange (x : Input) : TrialRange := (rangePlan (sourceGeometry x) (sourceParam x)).value

/-- The public scalar cap must cover the actual three dyadic
powers from the original settings preparation. -/
def Adequate (x : Input) : Prop :=
  2^exponent x≤C x ∧ 2^(sourceRange x).up≤C x ∧ 2^(2*(sourceRange x).down)≤C x

/-- Given the already formed exact parameter and geometry
records, the numerical settings continuation has the precise
source trial counts. -/
-- Sketch: Substitute the exact range, iteration and precision
-- bridges on the two retained records.
theorem settings_prepared (x : Input) (p : ParameterData) (g : TrialGeometry)
    (hg : geometryInput x=(C x,encodeParam p,encodeGeom g))
    (hu : 2^(rangePlan g p).value.up≤C x)
    (hd : 2^(2*(rangePlan g p).value.down)≤C x) :
    settings x=(encodeParam p,encodeGeom g,encodeCounts (trialPlan g p).value) := by
  have hr : precisionInput x=(encodeParam p,encodeGeom g,encodeRange (rangePlan g p).value) := by
    unfold precisionInput
    rw [hg]
    dsimp only
    rw [range_source _ _ _ hu hd]
  unfold settings
  rw [hr]
  dsimp only
  rw [iteration_source,finish_source]
  simp only [trialPlan]

-- Sketch: Erase the charged assembly framing, keeping the
-- source parameter and geometry blocks as named computations.
theorem sourceData_eq (x : Input) :
    (settingsPlan (a x) (sourceShape x)).value=
      ⟨sourceParam x,sourceGeometry x,(trialPlan (sourceGeometry x) (sourceParam x)).value⟩ := rfl

theorem solves : plan.kernel.Solves (fun x y => y=settings x) work :=
  plan.correct.bound plan_cost

end BlockFlow.Impl.Settings.Words
