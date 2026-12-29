import BlockFlow.Ipm.Nonlinear.CertifiedSupport
import BlockFlow.Ipm.Nonlinear.Driver
import BlockFlow.Block.Certificate

/-!
# Checkable certificates of the nonlinear block IPM

Paper Equation (3) and Theorem 1.1. Every returned result has a
strictly feasible flow and its reported vertex prices certify the
objective guarantee. The existing failure bound is unchanged.
-/

namespace BlockFlow.Ipm.Nonlinear.Problem

open Engine BlockFlow.Ipm.Driver BlockFlow.Gen.Curvature BlockFlow.Gen

variable {I : BlockInstance} (d : Problem I) {a : ℕ} (b : d.Backend a)

-- Sketch: The acceptance test is preserved by every legal execution
-- of the action controller, including the margin-preserving exit.
theorem solve_passes {out : ExitResult I}
    (ho : some out ∈ (d.solve b).support) : Passes (costGrad I.totalCost) d.ε d.δ out :=
  startLaw_passes d.bounds d.facts ((d.actions b).withMargin d.bounds d.margin) ho

-- Sketch: The solved flow is balanced and its positive uniform margin
-- makes it strictly feasible. The acceptance test is the certificate
-- inequality on the reported prices.
theorem solve_certified {out : ExitResult I}
    (ho : some out ∈ (d.solve b).support) :
    I.Certified d.ε d.δ out.flow out.price := by
  obtain ⟨hsol, hm⟩ := d.solve_sound b ho
  have hθ : 0 < exitMargin d.R := by unfold exitMargin exitScale dyadicScale; positivity
  have hflow : I.StrictlyFeasible out.flow := by
    refine ⟨?_, hsol.1.2⟩
    intro e
    obtain ⟨hl, hh⟩ := hm e
    constructor <;> linarith
  exact ⟨hflow, d.solve_passes b ho⟩

-- Sketch: Intersect the driver's high-probability successful-output
-- event with the support property of every returned certificate.
theorem solve_certified_almost :
    Almost (d.solve b)
      (fun out => ∃ sol, out = some sol ∧ I.Certified d.ε d.δ sol.flow sol.price ∧
        Margin (exitMargin d.R) sol)
      (ENNReal.ofReal (1 / d.R ^ a)) := by
  refine (d.solve_almost b).monoOn ?_
  intro out hs hg
  obtain ⟨sol, rfl, _, hm⟩ := hg
  exact ⟨sol, rfl, d.solve_certified b hs, hm⟩

end BlockFlow.Ipm.Nonlinear.Problem
