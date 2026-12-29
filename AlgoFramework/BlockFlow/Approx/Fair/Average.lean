import BlockFlow.Approx.Fair.Row

/-!
# L8: averaging feasible directed augmentations

D26. The box inequalities survive averaging. Each signed row has
an affine gain in the flow, so bounding its cumulative gain suffices.
-/

namespace BlockFlow.Approx.Fair

open BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} {u : Box m}

/-- Arithmetic mean, used only on nonempty lists. -/
noncomputable def meanFlow (xs : List (Fin m → ℝ)) : Fin m → ℝ :=
  (xs.length : ℝ)⁻¹ • xs.sum

-- Sketch: Add the lower and upper inequalities over the responses.
theorem Box.fits_sum (xs : List (Fin m → ℝ)) (hx : ∀ h ∈ xs, u.Fits h) (e : Fin m) :
    xs.length * (-u.back e) ≤ xs.sum e ∧ xs.sum e ≤ xs.length * u.fwd e := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨hl, hr⟩ := ih (fun f hf => hx f (List.mem_cons_of_mem _ hf))
    obtain ⟨hl', hr'⟩ := hx h List.mem_cons_self e
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons, Pi.add_apply]
    constructor <;> linarith

-- Sketch: Divide the sum bounds by the positive list length.
theorem Box.fits_mean (xs : List (Fin m → ℝ)) (hx : ∀ h ∈ xs, u.Fits h)
    (hn : 0 < xs.length) : u.Fits (meanFlow xs) := by
  intro e
  have hp : 0 < (xs.length : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hr⟩ := Box.fits_sum xs hx e
  simp only [meanFlow, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  exact ⟨(le_div_iff₀ hp).mpr (by rwa [mul_comm]), (div_le_iff₀ hp).mpr (by rwa [mul_comm])⟩

namespace Row

variable (r : Row n m) (G : Digraph n m) (b : Fin n → ℝ)

-- Sketch: Expand the sum of affine errors using additivity of inflow.
theorem gain_sum (xs : List (Fin m → ℝ)) (s : Bool) :
    (xs.map (fun h => r.gain G b h s)).sum =
      (if s then 1 else -1) * ((xs.length * cutDemand b r.cut -
        cutDemand (G.inflow xs.sum) r.cut) / (3 * r.scale G b)) := by
  induction xs with
  | nil => simp [cutDemand, Digraph.inflow]
  | cons h xs ih =>
    have hadd : cutDemand (G.inflow (h + xs.sum)) r.cut =
        cutDemand (G.inflow h) r.cut + cutDemand (G.inflow xs.sum) r.cut := by
      simp only [cutDemand, Digraph.inflow_add, sum_add_distrib]
    have herr : r.error G b h = cutDemand b r.cut - cutDemand (G.inflow h) r.cut := by
      simp only [error, cutDemand, sum_sub_distrib]
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, hadd, List.length_cons,
      Nat.cast_succ, gain, herr]
    ring

-- Sketch: The flow of the average is the sum's inflow divided by
-- the count. Multiplication by the positive count cancels this factor.
theorem gain_mean (xs : List (Fin m → ℝ)) (hn : 0 < xs.length) (s : Bool) :
    (xs.length : ℝ) * r.gain G b (meanFlow xs) s =
      (xs.map (fun h => r.gain G b h s)).sum := by
  have hne : (xs.length : ℝ) ≠ 0 := by positivity
  have he : r.error G b (meanFlow xs) = cutDemand b r.cut -
      (xs.length : ℝ)⁻¹ * cutDemand (G.inflow xs.sum) r.cut := by
    simp only [meanFlow, error, cutDemand, Digraph.inflow_smul, sum_sub_distrib, mul_sum]
  rw [gain_sum, gain, he]
  simp only [div_eq_mul_inv]
  field_simp

end Row
end BlockFlow.Approx.Fair
