import Engine.FixedGridSelectedStep
import Engine.FixedGridBounds

/-!
# Live coordinate bounds for repeated finite transitions

The finite root remains in its explicit bracket and the capped
dyadic inverse is bounded by the grid and cap. At zero grid the
malformed-input convention cannot increase the magnitude of a price.
These statements concern the finite source on every input.
-/

namespace Engine.FixedGrid

theorem Dyadic.signed_magnitude (p : Parts) (n : Nat) :
    magnitude (Dyadic.signed p n) = n := by
  unfold Dyadic.signed magnitude
  split <;> simp

theorem Dyadic.inverse_magnitude_le {S : Nat} (hS : 0 < S) (cap : Nat) (p : Parts) :
    magnitude (Dyadic.inverse S cap p) ≤ 2*S*cap := by
  let n := magnitude (normalize p)
  have hmod := Nat.mod_lt n hS
  have he := Nat.mod_add_div n S
  have h : n + S - (n / S) * S ≤ 2*S := by
    rw [Nat.mul_comm (n/S) S]
    omega
  unfold Dyadic.inverse Dyadic.inverseMagnitude Dyadic.inverseLevel
  rw [Dyadic.signed_magnitude]
  exact (Nat.sub_le _ _).trans
    ((Nat.mul_le_mul (Library.cappedPower_le _ _) h).trans_eq (Nat.mul_comm _ _))

theorem Dyadic.forward_zero_le (p : Parts) :
    magnitude (Dyadic.forward 0 p) ≤ magnitude p := by
  unfold Dyadic.forward Dyadic.forwardMagnitude
  rw [Dyadic.signed_magnitude]
  simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
  exact (Nat.div_le_self _ _).trans (normalize_magnitude _)

theorem Dyadic.inverse_zero_le (cap : Nat) (p : Parts) :
    magnitude (Dyadic.inverse 0 cap p) ≤ magnitude p := by
  unfold Dyadic.inverse Dyadic.inverseMagnitude Dyadic.inverseLevel
  rw [Dyadic.signed_magnitude]
  simp only [Nat.div_zero,Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
  have hc : Library.cappedPower 0 cap ≤ 1 := by simp [Library.cappedPower]
  calc
    _ ≤ 1*magnitude (normalize p) := Nat.mul_le_mul_right _ hc
    _ ≤ magnitude p := by simpa using normalize_magnitude p

theorem Equation.autoSolve_magnitude_le (x : Equation.BracketInput) :
    magnitude (Equation.autoSolve x) ≤ 2*x.1*x.1*Equation.powerCap x + x.1*Equation.powerCap x := by
  let l := Equation.loMagnitude x (Library.cappedPower (Equation.down x) (Equation.powerCap x))
  let u := x.1*Library.cappedPower (Equation.up x) (Equation.powerCap x)
  have hl : l ≤ x.1*x.1*Equation.powerCap x :=
    (Equation.loMagnitude_le _ _).trans (Nat.mul_le_mul_left _ (Library.cappedPower_le _ _))
  have hu : u ≤ x.1*Equation.powerCap x := Nat.mul_le_mul_left _ (Library.cappedPower_le _ _)
  have h := Equation.trial_magnitude (Equation.bracket x)
    (GridBracket.search (Equation.accept (Equation.bracket x)) (Equation.span (Equation.bracket x))
      (Equation.depth (Equation.bracket x)))
  change magnitude (Equation.autoSolve x) ≤ 0+l+(u+l) at h
  rw [show 2*x.1*x.1*Equation.powerCap x = 2*(x.1*x.1*Equation.powerCap x) by ring]
  omega

theorem Equation.autoSolve_canonical (x : Equation.BracketInput) :
    canonical (Equation.autoSolve x) := normalize_canonical _

private theorem div_zero_grid (p q : Parts) : div 0 p q = (0,0) := by
  have h := div_magnitude 0 p q
  unfold magnitude at h
  apply Prod.ext <;> omega

/-- The capped predictor has a fixed bound at positive grid and a
nonexpansive convention at zero grid. -/
theorem Price.cachedPredict_magnitude_le (x : Price.CachedInput) :
    magnitude (Price.cachedPredict x) ≤ max (magnitude x.2.1.2.1) (2*x.2.1.1*x.1) := by
  by_cases hp : 0 < x.2.1.1
  · exact (Dyadic.inverse_magnitude_le hp _ _).trans (le_max_right _ _)
  · have h0 : x.2.1.1=0 := by omega
    have hn : magnitude (Price.predictionExponent (Price.cachedPrepare x)) ≤ magnitude x.2.1.2.1 := by
      unfold Price.predictionExponent Price.cachedPrepare
      dsimp only
      rw [h0,div_zero_grid]
      exact (sub_magnitude _ _).trans (by simpa [magnitude] using Dyadic.forward_zero_le x.2.1.2.1)
    unfold Price.cachedPredict
    rw [h0]
    exact ((Dyadic.inverse_zero_le x.1 (Price.predictionExponent (Price.cachedPrepare x))).trans
      hn).trans (le_max_left _ _)

theorem Price.correctPrice_magnitude_le (x : Price.CorrectionInput) :
    magnitude (Price.correctPrice x) ≤ max (magnitude x.2.2.1) (2*x.1*x.2.1) := by
  by_cases hp : 0 < x.1
  · exact (Dyadic.inverse_magnitude_le hp _ _).trans (le_max_right _ _)
  · have h0 : x.1=0 := by omega
    have hn : magnitude (Price.correctionExponent x) ≤ magnitude x.2.2.1 := by
      unfold Price.correctionExponent
      rw [h0,div_zero_grid]
      exact (sub_magnitude _ _).trans (by simpa [magnitude] using Dyadic.forward_zero_le x.2.2.1)
    unfold Price.correctPrice
    rw [h0]
    exact ((Dyadic.inverse_zero_le x.2.1 (Price.correctionExponent x)).trans hn).trans
      (le_max_left _ _)

end Engine.FixedGrid
