import BlockFlow.Approx.Fair.Row

/-!
# L8: recovering absolute cut accuracy

D26. Good normalized error forces the scale itself to be at most
four times the reference boundary, even for a target initially much
larger than the boundary. Zero boundaries require exact balance.
-/

namespace BlockFlow.Approx.Fair.Row

open BlockFlow.Gen.CutCoords

variable {n m : ℕ} {u : Box m} {c h : Fin m → ℝ} {η : ℝ}
    (r : Row n m) (G : Digraph n m) (b : Fin n → ℝ)

-- Sketch: The two upper bounds give a two-sided error estimate.
-- If the denominator vanishes the box forces zero error directly.
theorem error_of_gain (hu : u.Valid c) (hh : u.Fits h) (hw : ∀ e, u.width e ≤ r.cap e)
    (hg : ∀ s, r.gain G b h s ≤ η / 12) :
    |r.error G b h| ≤ η / 4 * r.scale G b := by
  rcases (r.scale_nonneg G b).eq_or_lt with hz | hp
  · have he := r.error_le G b hu hh hw
    rw [← hz, mul_zero] at he ⊢
    exact he
  have habs : |r.error G b h / (3 * r.scale G b)| ≤ η / 12 := by
    apply abs_le.mpr
    constructor
    · simpa [gain] using neg_le.mp (show -(r.error G b h / (3 * r.scale G b)) ≤ η / 12 by
        simpa [gain] using hg false)
    · simpa [gain] using hg true
  rw [abs_div, abs_of_pos (by positivity : 0 < 3 * r.scale G b),
    div_le_iff₀ (by positivity)] at habs
  linarith

-- Sketch: The actual flow on the cut is bounded by twice its
-- capacity. Move the target error to the left if the target
-- determines the scale, then substitute the resulting estimate.
theorem accurate_of_gain (hu : u.Valid c) (hh : u.Fits h) (hw : ∀ e, u.width e ≤ r.cap e)
    (hη : 0 < η) (hη1 : η ≤ 1) (hg : ∀ s, r.gain G b h s ≤ η / 12) :
    Accurate G b h r.cap r.cut η := by
  have he := r.error_of_gain G b hu hh hw hg
  have hf := r.flow_le G hu hh hw
  have htri : |cutDemand b r.cut| ≤ |r.error G b h| + |cutDemand (G.inflow h) r.cut| := by
    have hid : cutDemand b r.cut = r.error G b h + cutDemand (G.inflow h) r.cut := by
      simp [error, cutDemand, Finset.sum_sub_distrib]
    rw [hid]
    exact abs_add_le _ _
  have hbound : r.scale G b ≤ 4 * G.boundary r.cap r.cut := by
    have hsmall : |r.error G b h| ≤ 1 / 4 * r.scale G b :=
      he.trans (mul_le_mul_of_nonneg_right (by linarith) (r.scale_nonneg G b))
    unfold scale at hsmall ⊢
    rcases le_total |cutDemand b r.cut| (G.boundary r.cap r.cut) with hx | hx
    · rw [max_eq_right hx]
      linarith [abs_nonneg (cutDemand b r.cut)]
    · rw [max_eq_left hx] at hsmall ⊢
      linarith [abs_nonneg (cutDemand (G.inflow h) r.cut)]
  exact he.trans ((mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ η / 4)).trans
    (by ring_nf; exact le_rfl))

end BlockFlow.Approx.Fair.Row
