import BlockFlow.Approx.Fair.Residual
import BlockFlow.Approx.Trimming

/-!
# L8: normalizing a cut constraint without a small-cut precheck

D26. Use the larger of the requested absolute demand on the cut
and its reference capacity. The directed box supplies at most twice
that capacity. If the denominator vanishes then both the target and
the actual net flow on the cut vanish.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords

variable {n m : ℕ} {u : Box m} {c h : Fin m → ℝ}

-- Sketch: The directed box is contained in the symmetric box of
-- radius twice its half-width.
theorem Box.Fits.width_le (hh : u.Fits h) (hu : u.Valid c) (e : Fin m) :
    |h e| ≤ 2 * u.width e := by
  unfold Box.width
  exact abs_le.mpr ⟨by linarith [(hh e).1, hu.fwd e], by linarith [(hh e).2, hu.back e]⟩

-- Sketch: The bound on the total range dominates the half-width.
theorem Box.Valid.width_le (hu : u.Valid c) (e : Fin m) : u.width e ≤ c e :=
  (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hu.bound e])

/-- One normalized cut measurement, with its own reference capacities. -/
structure Row (n m : ℕ) where
  cut : Finset (Fin n)
  cap : Fin m → ℝ

namespace Row

variable (r : Row n m) (G : Digraph n m) (b : Fin n → ℝ)

/-- Scale of the row. Zero rows are harmless. -/
noncomputable def scale : ℝ := max |cutDemand b r.cut| (G.boundary r.cap r.cut)

/-- Error measured with the net-inflow convention. -/
noncomputable def error (h : Fin m → ℝ) : ℝ :=
  cutDemand (fun v => b v - G.inflow h v) r.cut

/-- A signed measurement in the unit interval in absolute value.
Division by a zero scale returns zero. -/
noncomputable def gain (h : Fin m → ℝ) (sign : Bool) : ℝ :=
  (if sign then 1 else -1) * (r.error G b h / (3 * r.scale G b))

-- Sketch: The absolute target is nonnegative.
theorem scale_nonneg : 0 ≤ r.scale G b :=
  (abs_nonneg _).trans (le_max_left ..)

-- Sketch: Sum the inflow over the cut and bound it by congestion two.
theorem flow_le (hu : u.Valid c) (hh : u.Fits h) (hw : ∀ e, u.width e ≤ r.cap e) :
    |cutDemand (G.inflow h) r.cut| ≤ 2 * G.boundary r.cap r.cut :=
  cutDemand_le_of_routable G r.cap ⟨h, fun _ => rfl, fun e =>
    (hh.width_le hu e).trans (mul_le_mul_of_nonneg_left (hw e) (by norm_num))⟩ _

-- Sketch: The triangle inequality pays one scale for the target
-- and two for the inflow.
theorem error_le (hu : u.Valid c) (hh : u.Fits h) (hw : ∀ e, u.width e ≤ r.cap e) :
    |r.error G b h| ≤ 3 * r.scale G b := by
  rw [error, cutDemand, Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans ?_
  change |cutDemand b r.cut| + |cutDemand (G.inflow h) r.cut| ≤ _
  unfold scale
  generalize hx : |cutDemand b r.cut| = x
  linarith [r.flow_le G hu hh hw, le_max_left x (G.boundary r.cap r.cut),
    le_max_right x (G.boundary r.cap r.cut)]

-- Sketch: Handle zero scale directly. Otherwise divide the error
-- estimate by the positive denominator. Both signs have the same norm.
theorem gain_le (hu : u.Valid c) (hh : u.Fits h) (hw : ∀ e, u.width e ≤ r.cap e)
    (s : Bool) : |r.gain G b h s| ≤ 1 := by
  have hn := r.scale_nonneg G b
  rcases hn.eq_or_lt with hz | hp
  · simp [gain, ← hz]
  have hgain : |r.error G b h / (3 * r.scale G b)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * r.scale G b), div_le_iff₀ (by positivity),
      one_mul]
    exact r.error_le G b hu hh hw
  cases s <;> simpa [gain] using hgain

end Row
end BlockFlow.Approx.Fair
