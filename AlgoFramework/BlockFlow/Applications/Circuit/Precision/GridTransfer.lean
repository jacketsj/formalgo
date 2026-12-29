import BlockFlow.Applications.Circuit.Precision.Grid

/-! Transfer a signed normalized adjoint by a nonnegative grid
share. The input adjoint and output remain on the same scale.
The existing signed ratio kernel with scale equal to the share
numerator performs exactly this operation, with logarithmic
software quotient cost. Subtraction permits the negative copy
at quotient gates, while exact additions preserve the shared grid.
-/
namespace BlockFlow.Applications.Circuit.Precision

open Engine.FixedGrid

def transferWords (S : Nat) (a : Parts) (r : Nat) : Parts :=
  ofRatio r a S

theorem transfer_exact (b : Nat) (a : Parts) (r : Nat) :
    Engine.FixedGrid.value (scale b) (transferWords (scale b) a r) =
      gridRound b (Engine.FixedGrid.value (scale b) a*(r/(scale b : ℝ))) := by
  let S := scale b
  let u := raw a/(S : ℝ)
  have hS : (0 : ℝ) < S := by dsimp [S,scale]; positivity
  unfold transferWords
  rw [ofRatio_eq_truncateReal]
  change Engine.FixedGrid.value S (truncateReal r u) =
    Engine.FixedGrid.value S (truncateReal S (u*((r : ℝ)/S)))
  congr 1
  have he : (S : ℝ)*|u*((r : ℝ)/S)| = (r : ℝ)*|u| := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r : ℝ)/S)]
    field_simp [hS.ne']
  by_cases hr : r=0
  · subst r
    simp [truncateReal]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hd : 0 < (r : ℝ)/S := div_pos hr' hS
  by_cases hu : 0 ≤ u
  · have h := mul_nonneg hu hd.le
    simp only [truncateReal,if_pos hu,if_pos h,he]
  · have h : ¬0 ≤ u*((r : ℝ)/S) := not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hu) hd)
    simp only [truncateReal,if_neg hu,if_neg h,he]

theorem transfer_work_bits (b n : Nat) (a : Parts) (r : Nat)
    (hr : r ≤ scale b) (ha : magnitude a ≤ 2^n) :
    ofRatioWork (r,a,scale b) ≤ 4*(b+n)+8 :=
  ofRatio_work_le_bits hr ha

theorem complement_exact (b : Nat) (r : Nat) (hr : r ≤ scale b) :
    ((scale b-r : Nat) : ℝ)/(scale b : ℝ) = 1-(r : ℝ)/(scale b : ℝ) := by
  have hS : (scale b : ℝ) ≠ 0 := by unfold scale; positivity
  rw [Nat.cast_sub hr]
  field_simp [hS]

/-- Once a quantity is on the common grid, rounding is the identity. -/
theorem gridRound_exact (b : Nat) (a : Parts) :
    gridRound b (Engine.FixedGrid.value (scale b) a) =
      Engine.FixedGrid.value (scale b) a := by
  have hS : 0 < scale b := by unfold scale; positivity
  have h := (ratio_grid b a (scale b)).symm
  rw [← show Engine.FixedGrid.value (scale b) a = raw a/(scale b : ℝ) by rfl] at h
  have he : ofRatio (scale b) a (scale b) = Engine.FixedGrid.normalize a := by
    simp [ofRatio,trunc,Engine.FixedGrid.scale,Nat.mul_comm (scale b),
      Nat.mul_div_cancel _ hS]
  rw [he] at h
  exact h.trans (by simp [Engine.FixedGrid.value,raw_normalize])

theorem grid_negate (b : Nat) (a : Parts) :
    Engine.FixedGrid.value (scale b) (negate a) = -Engine.FixedGrid.value (scale b) a := by
  simp [Engine.FixedGrid.value,raw_negate,neg_div]

theorem grid_magnitude (b : Nat) (a : Parts) (hc : canonical a) :
    (magnitude a : ℝ) = (scale b : ℝ)*|Engine.FixedGrid.value (scale b) a| := by
  have hS : 0 < (scale b : ℝ) := by unfold scale; positivity
  rw [magnitude_eq_abs a hc,Engine.FixedGrid.value,abs_div,abs_of_nonneg hS.le]
  field_simp

end BlockFlow.Applications.Circuit.Precision
