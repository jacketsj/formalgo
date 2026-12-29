import BlockFlow.Impl.Finite.OuterStageData
import BlockFlow.Impl.Finite.OuterLocalWidth

/-! Generate the reduced finite point and its exact rational stage
controls from one shared half-integral starting vector. The
mathematical start and every later legal stage have the exact
represented values. -/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver BlockFlow.Ipm.Start
open BlockFlow.Impl.Finite.Outer

variable (P : Input)

/-- Shared finite starting point and exact stage data. -/
def finiteSeedPlan (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (a : P.Setup) : Charged (PointData P.n P.redEdges P.redEdges × StageData P.redEdges) :=
  (P.startPlan orig cap F).thenDo fun f =>
  (P.startCost f).thenDo fun C2 =>
  (initialPlan P.n P.redEdges H f a.data.upper).thenDo fun p =>
    (StageData.initial f a.data.upper C2.toNat).map fun st => (p,st)

/-- Point component is exactly the same finite initialization as
before, with no repeated start-flow computation. -/
-- Sketch: Project the two independent computations on the shared
-- doubled seed vector.
theorem finiteSeedPlan_point (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (a : P.Setup) : (P.finiteSeedPlan orig cap F H a).value.1 =
      (P.finiteInitialPlan orig cap F H a).value := rfl

/-- Complete starting data has linear graph work. -/
-- Sketch: Sum the shared seed computation, objective scan,
-- finite point conversion and two exact penalty passes.
theorem finiteSeedPlan_cost (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m) (F H : ℕ)
    (a : P.Setup) : (P.finiteSeedPlan orig cap F H a).cost  ≤  P.n+83*P.redEdges+13 := by
  have hs := P.startPlan_cost orig cap F
  simp only [finiteSeedPlan,Charged.thenDo_cost,startCost,Charged.pay_cost,initialPlan_cost,
    Charged.map_cost,StageData.initial_cost]
  omega

variable (F : ℕ) (hF : F  ≤  P.capSum) (hcap : ∀ e, 0 < P.cap e)

/-- Exact stage interpretation in the reduced singleton index order. -/
def StageRep (z : StageData P.redEdges) (phase : Phase) : Prop :=
  let d := P.thresholdProblem F hF hcap
  z.tau.model = (d.schedule.stage phase).tau ∧
    ∀ i : Fin P.redEdges ⊕ Fin P.redEdges ⊕ Fin P.redEdges, z.model.2 i = (d.schedule.stage phase).c i

/-- Lifted reciprocal penalties for the singleton reduced start.
The load penalty equals its original flow penalty. -/
-- Sketch: The lower bound is zero, every multiplicity is one,
-- and the load map is the identity on this reduction.
theorem reduced_start_penalty (i : Fin P.redEdges ⊕ Fin P.redEdges ⊕ Fin P.redEdges) :
    (startStage (P.reduced F hcap) (P.start F) 1).c i =
      (match i with
       | .inl e => 1/P.start F e
       | .inr (.inl e) => 1/((P.reduced F hcap).upper e-P.start F e)
       | .inr (.inr j) => 1/P.start F j) := by
  rcases i with e | (e | j)
  · change 1/(P.start F e-0) = _
    rw [sub_zero]
  · rfl
  · change ((P.reduced F hcap).groupSize j:ℝ)/(P.reduced F hcap).load (P.start F) j = _
    rw [P.reduced_size F hcap,P.reduced_load F hcap]
    norm_num

set_option maxHeartbeats 800000 in
/-- The finite seed's stage data matches the original mathematical
start, including the objective scale computed from true starting
cost and the reciprocal of every lifted coordinate. -/
-- Sketch: Use the doubled seed and its exact objective sum.
-- Strict feasibility gives nonnegative signed seed/slack words,
-- and singleton groups make original load and flow identical.
theorem finiteSeedPlan_stage (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (ho : storedGraph orig=P.G) (hc : vectorFn cap=P.cap)
    (H : ℕ) (a : P.Setup) (ha : Setup.Rep P F a) :
    P.StageRep F hF hcap (P.finiteSeedPlan orig cap F H a).value.2 (.penalty 0) := by
  let d := P.thresholdProblem F hF hcap
  let I := P.reduced F hcap
  let f := (P.startPlan orig cap F).value
  let C2 := (P.startCost f).value
  let st := (StageData.initial f a.data.upper C2.toNat).value
  have hf (e : Fin P.redEdges) : ((f[e.val]:ℤ):ℝ)=2*P.start F e := P.startPlan_entry orig cap ho hc F e
  have hU (e : Fin P.redEdges) : ((a.data.upper[e.val]:ℤ):ℝ)=I.upper e := by
    have he := congrFun ha.grid.upper e
    change a.data.upper[e.val]=_ at he
    rw [he,P.reduced_upper_int F hcap]
  have hp (e : Fin P.redEdges) : 0 ≤ f[e.val] := by
    have hh := (P.start_strict F hcap).1 e
    change 0 < P.start F e ∧ P.start F e<I.upper e at hh
    exact_mod_cast (show 0 ≤ ((f[e.val]:ℤ):ℝ) by rw [hf]; linarith [hh.1])
  have hsl (e : Fin P.redEdges) : 0 ≤ 2*a.data.upper[e.val]-f[e.val] := by
    have hh := (P.start_strict F hcap).1 e
    change 0 < P.start F e ∧ P.start F e<I.upper e at hh
    have h : 0 ≤ ((2*a.data.upper[e.val]-f[e.val]:ℤ):ℝ) := by
      push_cast
      rw [hU,hf]
      linarith [hh.2]
    exact_mod_cast h
  have hc2 : (C2:ℝ)=2*I.totalCost (P.start F) := P.startCost_eq F hcap f hf
  have hC0 : 0 ≤ I.totalCost (P.start F) := by
    rw [←P.reduced_load F hcap (P.start F)]
    exact d.curvature.2.2.1 _ (fun j => liftStart_pos (P.start_strict F hcap) (.inr (.inr j)))
  have hc0 : 0 ≤ C2 := by exact_mod_cast (show 0 ≤ (C2:ℝ) by rw [hc2]; positivity)
  have hcn : (C2.toNat:ℝ) = (C2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc0
  have htau := StageData.initial_tau f a.data.upper C2.toNat
  have hpen := StageData.initial_penalties f a.data.upper C2.toNat hp hsl
  change st.tau.model = (d.schedule.stage (.penalty 0)).tau ∧
    ∀ i : Fin P.redEdges ⊕ Fin P.redEdges ⊕ Fin P.redEdges,
      st.model.2 i = (d.schedule.stage (.penalty 0)).c i
  rw [d.schedule.stage_initial]
  refine ⟨?_,?_⟩
  · rw [show st.tau.model = _ from htau,hcn,hc2]
    change 1/(5*(2+2*I.totalCost (P.start F))) = 1/(10*1*(1+I.totalCost (I.load (P.start F))))
    rw [P.reduced_load F hcap]
    ring
  · intro i
    change st.model.2 i = (startStage (P.reduced F hcap) (P.start F) 1).c i
    rw [P.reduced_start_penalty F hcap i]
    rcases i with e | (e | j)
    · change st.flow[e.val].model=1/P.start F e
      rw [show st.flow[e.val].model = _ from hpen.1 e,hf]
      ring
    · change st.slack[e.val].model=1/(I.upper e-P.start F e)
      rw [show st.slack[e.val].model = _ from hpen.2 e]
      push_cast
      rw [hU,hf,show 2*I.upper e-2*P.start F e=2*(I.upper e-P.start F e) by ring]
      have he := (P.start_strict F hcap).1 e
      have hne : I.upper e-P.start F e≠0 := (sub_pos.mpr he.2).ne'
      field_simp [hne]
    · change st.flow[j.val].model=1/P.start F j
      rw [show st.flow[j.val].model = _ from hpen.1 j,hf]
      ring

/-- Halve the exact represented penalty denominators at the
mathematical transition, preserving the stage contract. -/
-- Sketch: The array update is exact and the scheduled phase
-- rule divides the original penalties by two.
theorem stageRep_halve (z : StageData P.redEdges) (k : ℕ) (hz : P.StageRep F hF hcap z (.penalty k)) :
    P.StageRep F hF hcap z.halve.value (.penalty (k+1)) := by
  let d := P.thresholdProblem F hF hcap
  change _ = (d.schedule.stage (.penalty (k+1))).tau ∧ ∀ i, _ = (d.schedule.stage (.penalty (k+1))).c i
  rw [d.schedule.stage_halve]
  refine ⟨hz.1,?_⟩
  intro i
  rw [StageData.halve_model]
  exact congrArg (fun x : ℝ => x/2) (hz.2 i)

/-- The objective base stage uses zero penalty arrays and keeps tau. -/
-- Sketch: Compare the exact stored drop with the schedule drop rule.
theorem stageRep_drop (z : StageData P.redEdges)
    (hz : P.StageRep F hF hcap z (.penalty (P.thresholdProblem F hF hcap).schedule.halvings)) :
    P.StageRep F hF hcap z.drop.value (.objective 0) := by
  let d := P.thresholdProblem F hF hcap
  change _ = (d.schedule.stage (.objective 0)).tau ∧ ∀ i, _ = (d.schedule.stage (.objective 0)).c i
  rw [d.schedule.stage_drop d.schedule.halvings]
  refine ⟨hz.1,?_⟩
  intro i
  rw [StageData.drop_model]

/-- Objective doubling scales the exact tau numerator; the
penalties remain exactly zero at every objective phase. -/
-- Sketch: The stored objective scale and the scheduled scale
-- each double, and the objective stage has zero penalties.
theorem stageRep_double (z : StageData P.redEdges) (k : ℕ) (hz : P.StageRep F hF hcap z (.objective k)) :
    P.StageRep F hF hcap z.double.value (.objective (k+1)) := by
  let d := P.thresholdProblem F hF hcap
  change _ = (d.schedule.stage (.objective (k+1))).tau ∧ ∀ i, _ = (d.schedule.stage (.objective (k+1))).c i
  rw [d.schedule.stage_double]
  refine ⟨?_,?_⟩
  · change z.double.value.model.1 = _
    rw [StageData.double_model]
    exact congrArg (fun x : ℝ => 2*x) hz.1
  · intro i
    rw [StageData.double_model]
    exact hz.2 i

end BlockFlow.MaxFlow.Input
