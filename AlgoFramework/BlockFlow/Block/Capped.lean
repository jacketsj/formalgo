import BlockFlow.Ipm.Nonlinear.Cap.Backend
import BlockFlow.Block.Law
import BlockFlow.Ipm.Nonlinear.Concrete.Solve

/-! # Public law with capped local work

The retry controller halts before crossing its budget for expensive
block selections. The acceptance test and the overall probability
guarantee are unchanged.
-/
namespace BlockFlow.Block.Capped

open Ipm.Nonlinear Ipm.Driver

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Allocate all error probabilities using the same input scale. -/
noncomputable def backend : d.Backend a :=
  Cap.backend d _ _ _ _ (Block.width I)

noncomputable def law := Concrete.solve d (backend d a)

-- Sketch: Failure is contained in the complement of the certified event.
theorem failure : law d a none ≤ ENNReal.ofReal (1 / d.R ^ a) := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine le_trans ((law d a).toOuterMeasure.mono ?_) (Concrete.solve_certified_almost d (backend d a))
  rintro x (rfl : x = none)
  simp

theorem certified {out : ExitResult I} (ho : some out ∈ (law d a).support) :
    I.Certified d.ε d.δ out.flow out.price :=
  Concrete.solve_certified d (backend d a) ho

end BlockFlow.Block.Capped
