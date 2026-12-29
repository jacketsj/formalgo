import SdpBounds.Proofs.RibbonBlueprint

/-!
# Exact summation of the square-and-band estimates

This file isolates the finite algebra at the end of Lemma 3.2.  The analytic
inputs are precisely the two local estimates proved on vertex squares and on
the collar--band--collar rectangles.  No surface or differentiability
assumption is hidden here.

For the paper's choices `P = 2`, `ℓ = 1/4`, and `L = 1 + 2ℓ = 3/2`, the
square-collar contribution is `P / ℓ = 8` and the middle contribution is
`L = 3/2`.  The three-term norm inequality therefore gives

`3 * 8 + 3 * (3/2) = 57/2`.

The strictly positive padded widths retain every edge and satisfy
`aₑ ≤ 2 widthₑ`, so the final constant relative to the original fractional
matching is `57`.
-/

open scoped BigOperators

namespace SdpBounds
namespace SquareBandSummation

open Multigraph

variable {E : Type*} [NormedAddCommGroup E]

/-- The elementary inequality
`‖x + y + z‖² ≤ 3(‖x‖² + ‖y‖² + ‖z‖²)`. -/
theorem normSq_add_add_le_three
    (x y z : E) :
    normSq (x + y + z) ≤
      3 * (normSq x + normSq y + normSq z) := by
  have hnorm : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    exact (norm_add_le (x + y) z).trans
      (add_le_add (norm_add_le x y) le_rfl)
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hxyz : 0 ≤ ‖x + y + z‖ := norm_nonneg _
  have hsum : 0 ≤ ‖x‖ + ‖y‖ + ‖z‖ := by positivity
  have hsquare :
      (‖x‖ + ‖y‖ + ‖z‖) ^ 2 ≤
        3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖),
      sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖z‖ - ‖x‖)]
  unfold normSq
  nlinarith

variable {G : Multigraph}

/-- Edgewise decomposition through the two collar averages. -/
theorem edge_average_decomposition
    (m : G.Vertex → E) (q : G.Dart → E) (e : G.Edge) :
    m (G.source e) - m (G.target e) =
      (m (G.source e) - q (e, false)) +
      (q (e, false) - q (e, true)) +
      (q (e, true) - m (G.target e)) := by
  abel

/-- The exact `57/2` square-and-band estimate for the positive ribbon
widths.  `squareCollar` is equation (7), already summed over all endpoints;
`middle` is equation (8), summed over all edges.  Each of the two energy
sums is allowed to use the entire surface energy, which correctly accounts
for collars appearing in both estimates. -/
theorem weightedEnergy_width_le
    (w : G.EdgeWeight) (hw : ∀ e, 0 ≤ w e)
    (m : G.Vertex → E) (q : G.Dart → E)
    (surfaceEnergy : ℝ) (hE : 0 ≤ surfaceEnergy)
    (squareCollar :
      (∑ e, w e *
        (normSq (m (G.source e) - q (e, false)) +
         normSq (q (e, true) - m (G.target e)))) ≤
        8 * surfaceEnergy)
    (middle :
      (∑ e, w e *
        normSq (q (e, false) - q (e, true))) ≤
        (3 / 2 : ℝ) * surfaceEnergy) :
    G.weightedEnergy w m ≤
      (57 / 2 : ℝ) * surfaceEnergy := by
  calc
    G.weightedEnergy w m
        ≤ ∑ e, w e * (3 *
            (normSq (m (G.source e) - q (e, false)) +
             normSq (q (e, false) - q (e, true)) +
             normSq (q (e, true) - m (G.target e)))) := by
          unfold Multigraph.weightedEnergy
          apply Finset.sum_le_sum
          intro e _
          apply mul_le_mul_of_nonneg_left _ (hw e)
          rw [edge_average_decomposition m q e]
          exact normSq_add_add_le_three _ _ _
    _ = 3 *
          (∑ e, w e *
            (normSq (m (G.source e) - q (e, false)) +
             normSq (q (e, true) - m (G.target e)))) +
        3 *
          (∑ e, w e *
            normSq (q (e, false) - q (e, true))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          ring
    _ ≤ 3 * (8 * surfaceEnergy) +
          3 * ((3 / 2 : ℝ) * surfaceEnergy) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left squareCollar (by norm_num))
            (mul_le_mul_of_nonneg_left middle (by norm_num))
    _ = (57 / 2 : ℝ) * surfaceEnergy := by ring

/-- Passing from the padded positive widths back to the original
fractional-matching weights costs exactly the advertised factor two. -/
theorem weightedEnergy_original_le
    (a w : G.EdgeWeight)
    (_ha : ∀ e, 0 ≤ a e)
    (haw : ∀ e, a e ≤ 2 * w e)
    (m : G.Vertex → E)
    (surfaceEnergy : ℝ)
    (hwidth :
      G.weightedEnergy w m ≤
        (57 / 2 : ℝ) * surfaceEnergy) :
    G.weightedEnergy a m ≤ 57 * surfaceEnergy := by
  calc
    G.weightedEnergy a m
        ≤ 2 * G.weightedEnergy w m := by
          unfold Multigraph.weightedEnergy
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro e _
          have hsq :
              0 ≤ normSq (m (G.source e) - m (G.target e)) :=
            sq_nonneg _
          calc
            a e * normSq (m (G.source e) - m (G.target e))
                ≤ (2 * w e) *
                    normSq (m (G.source e) - m (G.target e)) :=
              mul_le_mul_of_nonneg_right (haw e) hsq
            _ = 2 * (w e *
                    normSq (m (G.source e) - m (G.target e))):= by
              ring
    _ ≤ 2 * ((57 / 2 : ℝ) * surfaceEnergy) :=
      mul_le_mul_of_nonneg_left hwidth (by norm_num)
    _ = 57 * surfaceEnergy := by ring

/-- The fully combined form used by the graph proof. -/
theorem weightedEnergy_original_le_of_local
    (a w : G.EdgeWeight)
    (ha : ∀ e, 0 ≤ a e)
    (haw : ∀ e, a e ≤ 2 * w e)
    (hw : ∀ e, 0 ≤ w e)
    (m : G.Vertex → E) (q : G.Dart → E)
    (surfaceEnergy : ℝ) (hE : 0 ≤ surfaceEnergy)
    (squareCollar :
      (∑ e, w e *
        (normSq (m (G.source e) - q (e, false)) +
         normSq (q (e, true) - m (G.target e)))) ≤
        8 * surfaceEnergy)
    (middle :
      (∑ e, w e *
        normSq (q (e, false) - q (e, true))) ≤
        (3 / 2 : ℝ) * surfaceEnergy) :
    G.weightedEnergy a m ≤ 57 * surfaceEnergy :=
  weightedEnergy_original_le a w ha haw m surfaceEnergy
    (weightedEnergy_width_le w hw m q surfaceEnergy hE
      squareCollar middle)

end SquareBandSummation
end SdpBounds
