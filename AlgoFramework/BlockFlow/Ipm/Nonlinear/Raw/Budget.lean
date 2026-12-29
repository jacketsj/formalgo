import BlockFlow.Ipm.Nonlinear.Raw.Trial
import BlockFlow.Ipm.Nonlinear.Work.Price
import BlockFlow.Block.Capped

/-! # Numerical guards for arbitrary samples

The guards check finite counts and the precision requested by each
block. They are independent of the universal cut-quality guarantee.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Loop Driver Gen Work Size

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

abbrev width (I : BlockInstance) := max 1 I.arity

noncomputable def stepScale :=
  hierarchyTrialConstant a * (I.n + I.m) * width I * d.L * (scaleBits d.R : ℝ)^24

theorem stepScale_nonneg : 0 ≤ stepScale d a := by
  have hL := zero_le_one.trans d.curvature.1
  unfold stepScale hierarchyTrialConstant trialConstant
  positivity

-- Sketch: Square the nonnegative sides. The check itself uses
-- only multiplication, addition, integer counts and comparisons.
theorem step_test (K : ℕ) :
    (K : ℝ)^2 * d.ε ≤ (stepScale d a)^2 ↔
      (K : ℝ) ≤ stepScale d a / Real.sqrt d.ε := by
  have he := d.eps_pos
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt d.ε),
    ← sq_le_sq₀ (by positivity : 0 ≤ (K : ℝ) * Real.sqrt d.ε) (stepScale_nonneg d a),
    mul_pow, Real.sq_sqrt he.le]

theorem qualityCert : 0 ≤ cutQuality d.R a :=
  (hierarchyOracle d.data.two_le d.size a).quality_nonneg

variable {s : IpmState I} (h : Ready d s) (cs : Cuts I)

noncomputable abbrev config :=
  settings d h (qualityCert d a) cs (cutOverlap d.R) (width I)

noncomputable abbrev saddle := systemOf d h (qualityCert d a) cs

structure Fits : Prop where
  sparse : CutCoords.Overlap cs (cutOverlap d.R)
  live : ∀ C ∈ cs, C.Nonempty
  steps : ((config d a h cs).b.K : ℝ)^2 * d.ε ≤ (stepScale d a)^2
  precision : ∀ i, (config d a h cs).precision (width I) (saddle d a h cs) i ≤ bitBudget d a

-- Sketch: Every good reply passes all the numerical guards, by
-- the uniform iteration, overlap and local precision estimates.
theorem fits (c : ActiveJob d a) : Fits d a (ready d c.active) c.cuts := by
  refine ⟨c.reply.property.overlap, c.reply.property.nonempty, (step_test d a _).mpr ?_, ?_⟩
  · apply (hierarchy_trial_nearlinear a (width I) (le_max_left _ _) c.toCall).trans
    unfold stepScale
    exact le_of_eq (by ring)
  · intro i
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    exact searchBits_le c.toCall (hierarchy_envelope a c.toCall) (Block.width I) (width_le hm) i

end BlockFlow.Ipm.Nonlinear.Raw
