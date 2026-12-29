import BlockFlow.Gen.Curvature

/-! # Cost control at a local search probe

The reference load can be the stage's baseline. A supporting plane
at the probe bounds the cost in terms of the current residual.
The bound also applies when the probe has very large cost. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open BlockFlow.Gen.Curvature

variable {k : ℕ} {C : (Fin k → ℝ) → ℝ} {X z s g : Fin k → ℝ}
    {L τ G M H N B η : ℝ}

-- Sketch: use bregman_nonneg at X and z, then bound each scaled
-- gradient pairing using the displacement and triangle inequalities.
theorem probe_cost (hc : CurvatureBound L C) (hX : X ∈ posOrthant) (hz : z ∈ posOrthant)
    (ht : 0 ≤ τ) (hG : τ * C X ≤ G) (hM : 0 ≤ M)
    (hs : ∀ j, 0 < s j) (hmove : ∀ j, |z j - X j| ≤ M * s j)
    (hgrad : ∀ j, |s j * (τ * costGrad C z j)| ≤ H + N) :
    τ * C z ≤ G + k * M * (H + N) := by
  have hsupport := mul_nonneg ht (bregman_nonneg hc X z hX hz)
  have hlinear : τ * C z ≤ τ * C X + ∑ j, (τ * costGrad C z j) * (z j-X j) := by
    unfold bregman at hsupport
    have he : τ * (∑ j, costGrad C z j * (X j-z j)) =
        -(∑ j, (τ * costGrad C z j) * (z j-X j)) := by
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [mul_sub,mul_sub,he] at hsupport
    linarith only [hsupport]
  have hsum : (∑ j, (τ * costGrad C z j) * (z j-X j)) ≤ k * M * (H+N) := by
    calc
      _ ≤ ∑ _j : Fin k, M * (H+N) := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ |(τ * costGrad C z j) * (z j-X j)| := le_abs_self _
          _ ≤ |τ * costGrad C z j| * (M * s j) := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hmove j) (abs_nonneg _)
          _ = M * |s j * (τ * costGrad C z j)| := by
            simp only [abs_mul,abs_of_pos (hs j)]
            ring
          _ ≤ M * (H+N) := mul_le_mul_of_nonneg_left (hgrad j) hM
      _ = _ := by simp; ring
  linarith only [hlinear,hG,hsum]

-- Sketch: multiply the circuit error by the local scale and use the
-- margin bound s/z. Split the resulting bound into constant and norm terms.
theorem probe_error (hz : z ∈ posOrthant) (ht : 0 ≤ τ) (hη : 0 ≤ η)
    (hB : 0 ≤ B) (hs : ∀ j, 0 < s j) (hmargin : ∀ j, s j ≤ B * z j)
    (hcost : τ * C z ≤ G + k * M * (H + N))
    (hC : 0 ≤ C z)
    (herr : ∀ j, |g j - costGrad C z j| * z j ≤ η * C z) (j : Fin k) :
    |s j * (τ * (g j - costGrad C z j))| ≤
      η * B * (G + k * M * H) + (η * B * k * M) * N := by
  rw [abs_mul,abs_mul,abs_of_pos (hs j),abs_of_nonneg ht]
  calc
    _ ≤ (B * z j) * (τ * |g j-costGrad C z j|) :=
      mul_le_mul_of_nonneg_right (hmargin j) (mul_nonneg ht (abs_nonneg _))
    _ = (τ * B) * (|g j-costGrad C z j| * z j) := by ring
    _ ≤ (τ * B) * (η * C z) := mul_le_mul_of_nonneg_left (herr j) (mul_nonneg ht hB)
    _ = (η * B) * (τ * C z) := by ring
    _ ≤ (η * B) * (G + k * M * (H+N)) := mul_le_mul_of_nonneg_left hcost (mul_nonneg hη hB)
    _ = _ := by ring

end BlockFlow.Ipm.Nonlinear.Oracle
