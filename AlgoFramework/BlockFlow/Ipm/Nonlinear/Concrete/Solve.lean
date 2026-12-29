import BlockFlow.Ipm.Nonlinear.Concrete.StageEnd
import BlockFlow.Ipm.Driver.SupportInvariant
import BlockFlow.Ipm.Nonlinear.CertifiedSupport
import BlockFlow.Block.Certificate

/-! # Adaptive solve using the concrete exit actions

All randomized refinement distributions are the original conditional
cut and saddle calls. The deterministic stage-end action now returns
the actual computed flow. The generic runner's support invariant
propagates its margin, while its established risk bound and legal
moves give the certified output guarantee. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Start
open BlockFlow.Gen.Curvature BlockFlow.Gen
open scoped ENNReal

variable {I : BlockInstance} (d : Problem I) {a : Nat} (b : d.Backend a)

/-- The original adaptive driver with the deterministic balanced
exit and actual test at each objective-stage end. -/
noncomputable def solve : PMF (Option (ExitResult I)) :=
  startLaw d.bounds d.facts (actions d b)

-- Sketch: Legal transitions establish Solved. The generic
-- support-preservation lemma carries the margin of the actual
-- stage-end outputs to every returned result.
theorem solve_sound {out : ExitResult I} (ho : some out∈(solve d b).support) :
    Solved d.ε d.δ out ∧ Margin (exitMargin d.R) out := by
  let s : ValidState d.schedule (costGrad I.totalCost) d.ε d.δ :=
    ⟨initialState d.schedule (liftStart I d.f0),initial_inv d.bounds d.facts⟩
  exact ⟨runLaw_sound d.bounds d.facts (actions d b) s ho,
    runLaw_preserves d.bounds d.facts (actions d b) (StateMargin (exitMargin d.R))
      (fun _ _ _=>trivial) (stageEnd_margin d b) s trivial ho⟩

-- Sketch: The concrete actions carry the same refinement risk.
-- Introduce the preserved margin event and use the existing cut
-- and saddle retry bounds, whose sum is the target probability.
theorem solve_almost :
    Almost (solve d b)
      (fun out=>∃ sol,out=some sol ∧ Solved d.ε d.δ sol ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1/d.R^a)) := by
  have h := startLaw_preserves_almost d.bounds d.facts (actions d b) (StateMargin (exitMargin d.R))
    (fun _ _ _=>trivial) (stageEnd_margin d b)
  have he := cutRisk_total (f0:=d.f0) (L:=d.L) d.data.two_le a
  have hr := chosenRetries_failure_ennreal (f0:=d.f0) (L:=d.L) d.data.two_le a
  have hR : 0<d.R := zero_lt_two.trans_le d.data.two_le
  apply h.trans
  rw [mul_add]
  apply (add_le_add he hr).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem solve_passes {out : ExitResult I} (ho : some out∈(solve d b).support) :
    Passes (costGrad I.totalCost) d.ε d.δ out :=
  startLaw_passes d.bounds d.facts (actions d b) ho

-- Sketch: The margin is positive, so the solved balanced flow
-- is strictly feasible. Passing the actual certificate comparison
-- gives the original checked certificate predicate.
theorem solve_certified {out : ExitResult I} (ho : some out∈(solve d b).support) :
    I.Certified d.ε d.δ out.flow out.price := by
  obtain ⟨hsol,hm⟩ := solve_sound d b ho
  have hθ : 0<exitMargin d.R := by unfold exitMargin exitScale dyadicScale; positivity
  have hflow : I.StrictlyFeasible out.flow := by
    refine ⟨?_,hsol.1.2⟩
    intro e
    obtain ⟨hl,hh⟩ := hm e
    constructor <;> linarith
  exact ⟨hflow,solve_passes d b ho⟩

-- Sketch: Intersect the successful output event with the checked
-- certificate predicate already proved for the entire support.
theorem solve_certified_almost :
    Almost (solve d b)
      (fun out=>∃ sol,out=some sol ∧ I.Certified d.ε d.δ sol.flow sol.price ∧ Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1/d.R^a)) := by
  refine (solve_almost d b).monoOn ?_
  intro out hs hg
  obtain ⟨sol,rfl,_,hm⟩ := hg
  exact ⟨sol,rfl,solve_certified d b hs,hm⟩

end BlockFlow.Ipm.Nonlinear.Concrete
