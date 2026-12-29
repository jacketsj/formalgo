import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgram
import BlockFlow.Applications.Scaling.ServicesBase

set_option linter.all false

/-! # Uniform scale envelope for the high-power search

Every trial scale is at least half the supplied lower bound. Tangent
clipping bounds the starting cost linearly in the reciprocal scale
and the exponent, avoiding a starting cost exponential in the power.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.PowerInput

open BlockFlow BlockFlow.Applications Scaling Scaling.Piecewise Gen

variable {n m J K : ℕ} {N : Network n m} {P : Partition m J K}
    {F : BaseFamily P} {p : ℕ} {L ε : ℝ}
variable (x : PowerInput N F p L ε)

/-- An upper bound on the data scale for all positive queries in the
initial bracket. The base objective at the interior start appears
without being raised to the high power. -/
noncomputable def searchScale (lower : ℝ) : ℝ :=
  let I := Services.baseProblem F N
  max 2 (max (I.R x.start L (ε/2) (ε/16))
    ((K : ℝ) + (p : ℝ) * I.objective x.start / (lower/2)))

-- Sketch: Each nonnegative normalized base value is bounded by its
-- tangent continuation's linear envelope. Summing and using the
-- common positive lower bound on the scale gives the claimed bound.
theorem trial_scale_le {lower r : ℝ} (hl : 0 < lower) (hr : 0 < r)
    (hlo : lower/2 ≤ r) :
    max 2 ((F.problem N p r hr).R x.start L (ε/2) (ε/16)) ≤ x.searchScale lower := by
  let I := Services.baseProblem F N
  have hf : N.Feasible x.start :=
    ⟨fun e => ⟨(x.interior.1 e).1.le,(x.interior.1 e).2.le⟩,x.interior.2⟩
  have hval : (F.problem N p r hr).objective x.start ≤
      (K : ℝ) + (p : ℝ) * I.objective x.start / (lower/2) := by
    rw [F.objective N hr]
    unfold trial
    calc
      _ ≤ ∑ B, (1 + (p : ℝ) * (F.loads N x.start B / r)) :=
        Finset.sum_le_sum fun B _ => growth p (div_nonneg (F.loads_nonneg N hf B) hr.le)
      _ ≤ ∑ B, (1 + (p : ℝ) * (F.loads N x.start B / (lower/2))) := by
        refine Finset.sum_le_sum fun B _ => add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)) _
        exact div_le_div_of_nonneg_left (F.loads_nonneg N hf B) (by positivity) hlo
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one,← Finset.mul_sum,← Finset.sum_div]
        change _ = (K : ℝ) + (p : ℝ) * (∑ B, F.loads N x.start B) / (lower/2)
        ring
  have hR : (F.problem N p r hr).R x.start L (ε/2) (ε/16) ≤
      max (I.R x.start L (ε/2) (ε/16))
        ((K : ℝ) + (p : ℝ) * I.objective x.start / (lower/2)) := by
    unfold BlockInstance.R
    refine max_le ?_ (max_le ?_ ?_)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact hval.trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  exact max_le_max le_rfl hR

/-- The uniform scalar allowance substitutes only the scale bound;
all problem sizes and error parameters are unchanged between queries. -/
noncomputable def searchAllowance (C : ℝ) (d T : ℕ) (lower : ℝ) : ℕ :=
  let I := Services.baseProblem F N
  ⌊C * sizeFactor I (Services.fee p I.arity T) * (L / Real.sqrt (ε/2)) *
      ((blockFactor I : ℝ)+1) * ((scaleBits (x.searchScale lower) : ℝ)+1)^d⌋₊

theorem trial_allowance_le {C : ℝ} (hC : 0 ≤ C) (d T : ℕ)
    {lower r : ℝ} (hl : 0 < lower) (hr : 0 < r) (hlo : lower/2 ≤ r) :
    let I := F.problem N p r hr
    allowance C d I x.start L (ε/2) (ε/16) (Services.fee p I.arity T) ≤
      x.searchAllowance C d T lower := by
  have hb : scaleBits (max 2 ((F.problem N p r hr).R x.start L (ε/2) (ε/16))) ≤
      scaleBits (x.searchScale lower) :=
    (Ipm.Nonlinear.Parameters.scaleBits_le_iff _ _).mpr ((x.trial_scale_le hl hr hlo).trans (le_dyadicScale _))
  have hpow : ((scaleBits (max 2 ((F.problem N p r hr).R x.start L (ε/2) (ε/16))) : ℝ)+1)^d ≤
      ((scaleBits (x.searchScale lower) : ℝ)+1)^d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.add_le_add_right hb 1)) _
  dsimp only [allowance,searchAllowance]
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left hpow (by positivity [x.curvature,x.relative.1])

end Formalgo.Algorithms.BlockConvexFlow.PowerInput
