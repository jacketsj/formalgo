import BlockFlow.Ipm.Nonlinear.Concrete.ExitCorrect
import BlockFlow.Ipm.Nonlinear.Concrete.ExitTestExact
import BlockFlow.Ipm.Nonlinear.Driver

/-! # Deterministic stage-end controller

Penalty stages advance their prescribed schedule directly.
Objective stages compute the actual balanced candidate and the
actual certificate comparison. A failed test doubles the scale;
a passing test returns the computed candidate. Legal moves and
the exit margin are ensured without choosing a flow or a state
from an existence proof. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Gen.Curvature
open scoped ENNReal

variable {I : BlockInstance} (d : Problem I)

/-- The specified stage-end action, with the margin invariant
attached to its legal transition. -/
noncomputable def stageEnd (p : Phase) (s : IpmState I)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p 0 s) :
    {t : State I // Move d.schedule (costGrad I.totalCost) d.ε d.δ (.active p 0 s) t ∧ StateMargin (exitMargin d.R) t} := by
  cases p with
  | penalty k =>
    have hk : k≤d.schedule.halvings := hs.valid
    by_cases hlt : k<d.schedule.halvings
    · exact ⟨_,.halve k hlt s,trivial⟩
    · have he : k=d.schedule.halvings := by omega
      subst k
      exact ⟨_,.drop s,trivial⟩
  | objective k =>
    let out := exit s
    have hout := exit_ok d k s hs.valid hs.stage_eq hs.ipm (final_accuracy d.bounds hs)
    by_cases he : exitTest I out d.ε d.δ=true
    · have hpass := (exitTest_passes I out d.ε d.δ).mp he
      exact ⟨_,.finish k s out hout.1 hpass,hout.2⟩
    · have hfail : ¬Passes (costGrad I.totalCost) d.ε d.δ out :=
        fun hpass=>he ((exitTest_passes I out d.ε d.δ).mpr hpass)
      have hlt : k<d.schedule.doublings := by
        by_contra hn
        have hk : k≤d.schedule.doublings := hs.valid
        have hh : k=d.schedule.doublings := by omega
        have hcap : 8*I.m ≤ s.st.tau*d.δ := by
          rw [hs.stage_eq,hh]
          exact d.bounds.cap_scale
        exact hfail (passes_at_cap d.eps_pos.le d.eps_le d.delta_pos hs.ipm.1.tau_pos hout.1 hcap)
      exact ⟨_,.double k hlt s out hout.1 hfail,trivial⟩

variable {a : Nat} (b : d.Backend a)

/-- Refinement uses exactly the old conditional draw. The stage-end
field is now the actual deterministic controller. -/
noncomputable def actions : DriverActions d.schedule (costGrad I.totalCost) d.ε d.δ
    (cutRisk d.R a+ENNReal.ofReal ((1/4:ℝ)^chosenRetries d.R a)) where
  refine := fun _ _ _ hs=>(d.boundedStep (hierarchyOracle d.data.two_le d.size a) b hs).val
  refine_almost := fun _ _ _ hs=>(d.boundedStep (hierarchyOracle d.data.two_le d.size a) b hs).property
  stageEnd := fun p s hs=>⟨(stageEnd d p s hs).val,(stageEnd d p s hs).property.1⟩

-- Sketch: The bounded-step law is exactly the old refinement
-- field, so existing logs of adaptive saddle calls can use it
-- without changing their distribution or projection proof.
theorem actions_refine {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p (r+1) s) :
    (actions d b).refine p r s hs=(d.actions b).refine p r s hs := rfl

theorem stageEnd_margin (p : Phase) (s : IpmState I)
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p 0 s) :
    StateMargin (exitMargin d.R) ((actions d b).stageEnd p s hs).val :=
  (stageEnd d p s hs).property.2

end BlockFlow.Ipm.Nonlinear.Concrete
