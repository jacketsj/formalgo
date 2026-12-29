import BlockFlow.Approx.Fair.Threshold
import BlockFlow.Approx.Fair.Sweep

/-!
# Augmenting the flow

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. An augmentation
in the residual box keeps the accumulated flow feasible. For the same
current cut, its outgoing residual capacity drops by at least the net
outflow of the augmentation. The active-boundary row of the residual
primitive ensures a three-quarter contraction despite errors in global
conservation.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: Pair the cut indicator with the net inflow and use the incidence
-- pairing identity. The indicator restricts the sum to the cut.
theorem cutDemand_inflow_eq_pairing (h : Fin m → ℝ) (X : Finset (Fin n)) :
    cutDemand (G.inflow h) X = ∑ e, G.grad (indicator X) e * h e := by
  rw [← G.sum_mul_inflow]
  unfold cutDemand indicator
  symm
  calc
    _ = ∑ v, if v ∈ X then G.inflow h v else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ X <;> simp [hv]
    _ = _ := by rw [← sum_filter]; simp

-- Sketch: An already frozen edge receives zero augmentation. An active edge
-- loses forward capacity h and gains backward capacity h, unless it becomes
-- newly frozen, which only decreases both capacities. The residual box bounds
-- on the augmentation ensure both updated capacities are nonnegative.
theorem residualBox_update_arms {c f h : Fin m → ℝ} {S : Finset (Fin n)} {θ : ℝ}
    (hh : (residualBox G c f S θ).Fits h) (e : Fin m) :
    (residualBox G c (fun e => f e + h e) S θ).fwd e ≤
      (residualBox G c f S θ).fwd e - h e ∧
    (residualBox G c (fun e => f e + h e) S θ).back e ≤
      (residualBox G c f S θ).back e + h e := by
  by_cases hfr : frozen G c f S θ e
  · have hz := residualBox_frozen_zero G hh hfr
    have hfr' : frozen G c (fun e => f e + h e) S θ e := by
      simpa [frozen, hz] using hfr
    simp [residualBox, hfr, hfr', hz]
  · have hb := hh e
    simp only [residualBox, hfr, if_false] at hb
    by_cases hfr' : frozen G c (fun e => f e + h e) S θ e
    · simp only [residualBox, hfr, hfr', if_false, if_true]
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · simp only [residualBox, hfr, hfr', if_false]
      exact ⟨by ring_nf; exact le_rfl, by ring_nf; exact le_rfl⟩

-- Sketch: Sum the directional arm inequalities over crossing edges. A leaving
-- edge's residual changes by at most −h and an entering edge's by at most +h.
-- This is exactly the net inflow on the cut, by the pairing identity.
theorem residualBox_augment_le {c f h : Fin m → ℝ} {S : Finset (Fin n)} {θ : ℝ}
    (hh : (residualBox G c f S θ).Fits h) (X : Finset (Fin n)) :
    residual G (residualBox G c (fun e => f e + h e) S θ) X ≤
      residual G (residualBox G c f S θ) X + cutDemand (G.inflow h) X := by
  rw [cutDemand_inflow_eq_pairing]
  unfold residual
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have ha := residualBox_update_arms G hh e
  by_cases ht : G.tail e ∈ X <;> by_cases hh' : G.head e ∈ X <;>
    simp [Digraph.grad, indicator, ht, hh'] <;> linarith [ha.1, ha.2]

-- Sketch: The progress row guarantees net outflow at least R/2 minus η times
-- the active boundary. That boundary times θ is at most R, so η≤θ/4 leaves
-- outflow at least R/4. Adding this flow therefore reduces R to at most 3R/4.
theorem residualBox_augment_drop {c f h : Fin m → ℝ} (hf : ∀ e, |f e| ≤ c e)
    {S : Finset (Fin n)} {s t : Fin n} (hs : s ∈ S) (ht : t ∉ S)
    {θ η : ℝ} (hη : η ≤ θ / 4) {cuts : List (Finset (Fin n))}
    (hh : Augments G c cuts (residualBox G c f S θ) S
      (target s t (residual G (residualBox G c f S θ) S / 2)) η h) :
    residual G (residualBox G c (fun e => f e + h e) S θ) S ≤
      3 / 4 * residual G (residualBox G c f S θ) S := by
  let u := residualBox G c f S θ
  let R := residual G u S
  have hbound := hh.progress
  change |cutDemand (fun v => target s t (R / 2) v - G.inflow h v) S| ≤
    η * G.boundary u.width S at hbound
  rw [show cutDemand (fun v => target s t (R / 2) v - G.inflow h v) S =
    cutDemand (target s t (R / 2)) S - cutDemand (G.inflow h) S by
      simp [cutDemand, sum_sub_distrib], target_cutDemand, if_pos hs, if_neg ht, zero_sub] at hbound
  have hflow := (abs_le.mp hbound).1
  have hu := residualBox_valid G hf S θ
  have hwidth : 0 ≤ G.boundary u.width S := by
    unfold Digraph.boundary
    apply sum_nonneg
    intro e _
    split_ifs
    · unfold Box.width
      linarith [hu.fwd e, hu.back e]
    · exact le_rfl
  have herror := mul_le_mul_of_nonneg_right hη hwidth
  have hactive : θ * G.boundary u.width S ≤ R := residualBox_active_boundary G c f S θ
  have hp := residualBox_augment_le G hh.fits S
  change _ ≤ R + cutDemand (G.inflow h) S at hp
  change _ ≤ 3 / 4 * R
  linarith

end BlockFlow.Approx.Fair
