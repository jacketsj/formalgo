import BlockFlow.Rbcd.BlockSolver.Inexact
import BlockFlow.Rbcd.BlockSolver.Lipschitz

namespace BlockFlow.Rbcd.BlockSolver.Inexact
open SaddleSystem

variable {S : SaddleSystem} {i : Fin S.q} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}

/-- Near the domain boundary the oracle term can be large. Its relative
error becomes relative residual error plus the cost of the bounded terms. -/
-- Sketch: isolate F/rate in the exact residual, apply abs_H_le_abs
-- and the bound on the right hand side, then sum over the padded axes.
theorem residual_error {R D a b : ℝ} (x y : Space S i) (hx : ‖x‖ ≤ R)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hrhs : ∀ c : Fiber S i, |rhs S i r v c.val| ≤ D)
    (hpad : ∀ j : Bool, |y (.inl j) - residual S i r v x (.inl j)| ≤ a)
    (hcell : ∀ c : Fiber S i, |y (.inr c) - residual S i r v x (.inr c)| ≤
      a + b * |S.F (put S i 0 x) c.val / S.blockRate r v i|) :
    let n : ℝ := (2 + S.blockDim i : ℕ)
    ‖y - residual S i r v x‖ ≤
      n * (a + b * (R+D)) + (n*b) * ‖residual S i r v x‖ := by
  let z := residual S i r v x
  let C := a + b * (R+D) + b * ‖z‖
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hC : a ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity) |>.trans
      (le_add_of_nonneg_right (by positivity))
  have hF (c : Fiber S i) :
      |S.F (put S i 0 x) c.val / S.blockRate r v i| ≤ ‖z‖ + R + D := by
    have he : S.F (put S i 0 x) c.val / S.blockRate r v i =
        z (.inr c) - H (x (.inr c)) + rhs S i r v c.val := by
      change _ = (H (x (.inr c)) +
        (S.F (put S i 0 x) c.val / S.blockRate r v i - rhs S i r v c.val)) -
        H (x (.inr c)) + rhs S i r v c.val
      ring
    rw [he]
    have ht : |z (.inr c) - H (x (.inr c))| ≤
        |z (.inr c)| + |H (x (.inr c))| := by
      simpa [sub_eq_add_neg] using abs_add_le (z (.inr c)) (-H (x (.inr c)))
    exact (abs_add_le _ _).trans ((add_le_add ht (le_refl |rhs S i r v c.val|)).trans
      (add_le_add (add_le_add (abs_coord z _) ((abs_H_le_abs _).trans
        ((abs_coord x _).trans hx))) (hrhs c)))
  have haxis (j : Axis S i) : |(y-z) j| ≤ C := by
    cases j with
    | inl j => exact (hpad j).trans hC
    | inr c =>
      calc
        |(y-z) (.inr c)| ≤ a + b * |S.F (put S i 0 x) c.val / S.blockRate r v i| :=
          hcell c
        _ ≤ a + b * (‖z‖ + R + D) := add_le_add (le_refl a) (mul_le_mul_of_nonneg_left (hF c) hb)
        _ = C := by dsimp [C]; ring
  calc
    ‖y-z‖ ≤ ∑ j : Axis S i, |(y-z) j| := norm_sum _
    _ ≤ ∑ _j : Axis S i, C := Finset.sum_le_sum fun j _ => haxis j
    _ = _ := by
      simp [Axis, Fiber, blockDim, Fintype.card_subtype, C, z]
      ring

end BlockFlow.Rbcd.BlockSolver.Inexact
