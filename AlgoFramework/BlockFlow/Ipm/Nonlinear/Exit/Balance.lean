import BlockFlow.Block.Center
import BlockFlow.Ipm.Driver.ExitMargin

/-! # Relative accuracy of the balanced lift

The forest correction is small relative to both shifted flow and
slack. Positivity of the coefficients transfers the edge estimate to
the group loads without a factor depending on the group size.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset Loop Driver CenterGap Certificate Start

variable {I : BlockInstance}

open BlockFlow.Ipm.Exit Gen.ForestRouting

variable {X U : I.Coord → ℝ} {ξ : ℝ}

-- Sketch: Sum absolute errors on each group against its positive coefficients.
theorem load_relative {f : Fin I.m → ℝ} {η : ℝ} (hs : I.OnSlice U)
    (he : ∀ e, |f e - I.lower e - I.flowOf U e| ≤ η * I.flowOf U e) (j : Fin I.J) :
    |I.load f j - I.loadOf U j| ≤ η * I.loadOf U j := by
  have hz : I.loadOf U j = I.P (I.flowOf U) j := sub_eq_zero.mp (hs (.inr (.inr j)))
  rw [hz, BlockInstance.load, BlockInstance.P, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (I.coeff_pos e)]
  exact (mul_le_mul_of_nonneg_left (he e) (I.coeff_pos e).le).trans (le_of_eq (by ring))

-- Sketch: Compare all coordinates first to the exact center, then use
-- both directions of relative closeness to switch the reference to X.
theorem lift_relative (hs : I.OnSlice U) (hu : I.Pos U) (hx : I.Pos X)
    (hξ : 0 ≤ ξ) (hsmall : ξ ≤ 1 / 10)
    (hclose : ∀ i, |X i - U i| ≤ 3 * ξ * X i ∧ |X i - U i| ≤ 3 * ξ * U i)
    (f : Fin I.m → ℝ) (he : ∀ e, |f e - I.lower e - I.flowOf U e| ≤
      6 * ((I.m : ℝ) + 1) * ξ * min (I.flowOf X e) (I.slackOf X e)) :
    ∀ i, |liftStart I f i - X i| ≤ 30 * ((I.m : ℝ) + 1) * ξ * X i := by
  let M := (I.m : ℝ) + 1
  have hm : 1 ≤ M := by unfold M; simp
  have hM : 0 ≤ M := zero_le_one.trans hm
  have double (i) : X i ≤ 2 * U i ∧ U i ≤ 2 * X i := by
    have h := abs_le.mp (hclose i).2
    have h' := abs_le.mp (hclose i).1
    constructor
    · nlinarith [hu i]
    · nlinarith [hx i]
  have edge (e) (i) (hi : min (I.flowOf X e) (I.slackOf X e) ≤ X i) :
      |f e - I.lower e - I.flowOf U e| ≤ 12 * M * ξ * U i := by
    apply (he e).trans
    apply (mul_le_mul_of_nonneg_left (hi.trans (double i).1)
      (show 0 ≤ 6 * M * ξ by positivity)).trans
    exact le_of_eq (by ring)
  have flow (e) := edge e (.inl e) (min_le_left _ _)
  have hU (i) : |liftStart I f i - U i| ≤ 12 * M * ξ * U i := by
    rcases i with e | e | j
    · exact flow e
    · have h := edge e (.inr (.inl e)) (min_le_right _ _)
      have hcap : I.flowOf U e + I.slackOf U e = I.upper e - I.lower e := hs (.inr (.inl e))
      change |I.upper e - f e - I.slackOf U e| ≤ _
      rw [show I.upper e - f e - I.slackOf U e =
        -(f e - I.lower e - I.flowOf U e) by linarith, abs_neg]
      exact h
    · exact load_relative hs flow j
  intro i
  apply (abs_sub_le (liftStart I f i) (U i) (X i)).trans
  rw [abs_sub_comm (U i)]
  have h₁ := mul_le_mul_of_nonneg_left (double i).2 (show 0 ≤ 12 * M * ξ by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm (mul_nonneg hξ (hx i).le)
  change _ ≤ 30 * M * ξ * X i
  linarith only [hU i, (hclose i).1, h₁, h₂, mul_nonneg hξ (hx i).le]

end BlockFlow.Ipm.Nonlinear.Exit
