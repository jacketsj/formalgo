import BlockFlow.Impl.Finite.StageWords.Controller.NumericalController
import BlockFlow.Impl.Finite.StageWords.Controller.RefineRegion
import BlockFlow.Impl.Finite.StageWords.Controller.SearchRegion
import BlockFlow.Impl.Finite.StageWords.Controller.PublicMachine
import MachineKit.FixedPolynomialRegion

/-! Complete actual numerical word controller. Shared preparation
measures the retained graph, configuration and bit tape once.
The checked guard uses a fixed polynomial of that measured value;
its degree and coefficient are supplied by the verified mobile
step's metric theorem. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control Formalgo.Lib.IR BlockFlow.MaxFlow

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def publicRegion : VerifiedRegion Public.output :=
  VerifiedRegion.ofBound Public.plan Public.code Public.work Public.plan_cost
noncomputable def sharedPrep := verified_moving_action(fun x : Input=>((x.2.1,x.1.2),x.1,x.2.2))
noncomputable def sharedFinish := verified_moving_action(fun z : Public.Output × Config × List ℕ=>(z.2.1,z.1,z.2.2))
noncomputable def sharedRegion : VerifiedRegion shared :=
  (sharedPrep.thenDo (publicRegion.first (Config × List ℕ))).thenDo sharedFinish

noncomputable def measureCode := compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan Search.Shared).kernel)
noncomputable def measureRegion : VerifiedRegion (fun x : Search.Shared=>(x,RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan Search.Shared) measureCode RawMetricPlan.work (fun _=>le_rfl)
noncomputable def measuredBaseRegion := verified_moving_action(fun z : Search.Shared × RawMetricPlan.Stats=>
  let B := 8*(z.1.1.2.2+max z.2.1 z.2.2+1)
  (B,z.1,B))
noncomputable def baseRegion : VerifiedRegion (fun x : Search.Shared=>(base x,x,base x)) :=
  (measureRegion.thenDo measuredBaseRegion).congr (fun x=>by unfold base metricBase; rw [RawMetricPlan.metric_eq])
noncomputable def capFinish := verified_moving_action(fun z : ℕ × Search.Shared × ℕ =>
  let C := z.1+z.2.2
  ((z.2.1.2.1.2.2.2.2.2,C,8*(C+z.2.2+1)),z.2.1))
abbrev Capped := (ℕ × ℕ × ℕ) × Search.Shared
def zeroPlan : Algorithm (fun z : Capped=>
    (z,List.replicate z.2.2.1.1.2.2.2.length 0)) :=
  Algorithm.appendRowsNat (fun z : Capped=>z.2.2.1.1.2.2.2.length) (fun _=>0)
noncomputable def zeroCode := compile_invariant_region(InvariantProgram.infer zeroPlan.kernel)
noncomputable def zerosRegion := VerifiedRegion.ofBound zeroPlan zeroCode
  (fun z : Capped=>z.2.2.1.1.2.2.2.length+1) (fun _=>le_rfl)
noncomputable def initialFinish := verified_moving_action(fun z : Capped × List ℕ=>
  (z.1.1,z.1.2,(0,z.1.2.2.1.2.2.2.2.1,z.2),0))
noncomputable def prepareRegion (D d : ℕ) : VerifiedRegion (prepare D d) :=
  ((((baseRegion.thenDo ((VerifiedRegion.polynomial D d).first (Search.Shared × ℕ))).thenDo capFinish).thenDo
    zerosRegion).thenDo initialFinish).congr (fun _=>rfl)

/-- Fully assembled, actual mobile numerical search from the
single independently verified raw graph service. -/
noncomputable def region (call : Refine.GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) (D d : ℕ) :
    VerifiedRegion (output call D d) :=
  (sharedRegion.thenDo (prepareRegion D d)).thenDo
    (SearchLoop.region (ThresholdLoop.output (Refine.output call))
      (ThresholdLoop.region (Refine.output call) (Refine.region call p r)))

/-- The code's own polynomial output-size certificate provides
fixed cap-generation coefficients for all source trajectories.
The actual cap is then computed by prepareRegion. -/
-- Sketch: The convenient metric-growth theorem bounds the
-- actual compiled configured step at its exact charged work.
theorem stepMetric_exists (call : Refine.GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) :
    ∃ D d, StepMetric (Refine.output call) D d := by
  let step := Controller.region (Refine.output call) (Refine.region call p r)
  letI := step.growth
  exact (step.code.metricGrowth step.plan.correct).bound

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.NumericalController
