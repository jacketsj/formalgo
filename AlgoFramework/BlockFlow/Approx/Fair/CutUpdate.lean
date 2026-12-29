import BlockFlow.Approx.Fair.Uncross
import BlockFlow.Approx.Fair.ResidualBox

/-!
# Changing the current cut

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. After a cheap
residual cut is found the algorithm chooses either intersection or union
with the old cut. Any previously frozen edge crossing the new cut still
crosses in the same orientation, so recomputing the residual box cannot
increase the residual capacity of the new cut.
-/

namespace BlockFlow.Approx.Fair

open Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: In the intersection the previously external endpoint stays outside,
-- while in the union the previously internal endpoint stays inside. If the edge
-- still crosses, the signed forward flow is unchanged, so it remains frozen.
theorem frozen_of_cut_change {c f : Fin m → ℝ} {S X U : Finset (Fin n)} {θ : ℝ} {e : Fin m}
    (hchoice : U = S ∩ X ∨ U = S ∪ X) (he : frozen G c f S θ e)
    (hx : G.Crosses U e) : frozen G c f U θ e := by
  rcases hchoice with rfl | rfl <;>
    rcases he with ⟨ht, hh, hsat⟩ | ⟨hh, ht, hsat⟩ <;>
    simpa [Digraph.Crosses, frozen, ht, hh, hsat] using hx

-- Sketch: Old frozen edges still have zero contribution if they cross the new
-- cut. Other edges keep their directed capacities or newly become frozen, which
-- can only reduce their contributions. Sum this pointwise comparison.
theorem residualBox_cut_change_le {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    {S X U : Finset (Fin n)} (θ : ℝ) (hchoice : U = S ∩ X ∨ U = S ∪ X) :
    residual G (residualBox G c f U θ) U ≤ residual G (residualBox G c f S θ) U := by
  unfold residual
  apply sum_le_sum
  intro e _
  by_cases hcross : G.Crosses U e
  · by_cases hfr : frozen G c f S θ e
    · have hfr' := frozen_of_cut_change G hchoice hfr hcross
      simp [residualBox, hfr, hfr']
    · by_cases hfr' : frozen G c f U θ e
      · have hp := (abs_le.mp (hf e)).2
        have hn := (abs_le.mp (hf e)).1
        simp only [residualBox, hfr, hfr', if_false, if_true]
        split_ifs <;> linarith
      · simp [residualBox, hfr, hfr']
  · by_cases ht : G.tail e ∈ U <;> by_cases hh : G.head e ∈ U <;>
      simp [Digraph.Crosses, ht, hh] at hcross ⊢

-- Sketch: Uncrossing reduces the old residual capacity of the chosen cut to
-- at most three quarters. Changing the box to that cut preserves the bound.
theorem residualBox_uncross_drop {c f : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    {S X : Finset (Fin n)} (θ : ℝ)
    (hX : residual G (residualBox G c f S θ) X ≤ residual G (residualBox G c f S θ) S / 2) :
    residual G (residualBox G c f (uncross G (residualBox G c f S θ) S X) θ)
      (uncross G (residualBox G c f S θ) S X) ≤
      3 / 4 * residual G (residualBox G c f S θ) S := by
  let u := residualBox G c f S θ
  exact (residualBox_cut_change_le G hf θ (uncross_choice G u S X)).trans
    (residual_uncross_le G (residualBox_valid G hf S θ) hX)

end BlockFlow.Approx.Fair
