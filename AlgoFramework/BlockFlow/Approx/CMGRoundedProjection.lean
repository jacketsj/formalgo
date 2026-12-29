import BlockFlow.Approx.CMGSparseProjectionReplay

/-!
# Normalized sparse replay with uniform rounding error

Keep normalized coordinates on a common fixed grid. During one
matching, accumulate the unnormalized changes from their old
normalized coordinates, then divide each completed coordinate by
its own degree and round. The normalized update is a convex
combination, so every rounding step adds at most its own absolute
error. No error is multiplied by the graph size or history length
except for the additive accumulation over visited matchings.
-/

namespace BlockFlow.Approx

open BlockFlow.Gen.Shortcut Finset

variable {n : ℕ}

/-- Coefficient of the normalized averaged matching update. -/
noncomputable def normalizedWeight (d : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (u v : Fin n) : ℝ := M u v / (2 * d u)

/-- Normalized update in convex combination form. -/
noncomputable def normalizedUpdate (d : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (p : Fin n → ℝ) (u : Fin n) : ℝ :=
  (1 - ∑ v, normalizedWeight d M u v) * p u + ∑ v, normalizedWeight d M u v * p v

-- Sketch: The normalized matching coefficients have nonnegative
-- mass at most one, by the matching degree bound.
theorem normalizedWeight_valid (d : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (hd : ∀ u, 0 < d u) (hM : ∀ u v, 0 ≤ M u v)
    (hdeg : ∀ u, ∑ v, M u v ≤ d u) (u : Fin n) :
    (∀ v, 0 ≤ normalizedWeight d M u v) ∧
    0 ≤ 1 - ∑ v, normalizedWeight d M u v := by
  have hden : 0 < 2 * d u := mul_pos (by norm_num) (hd u)
  refine ⟨fun v => div_nonneg (hM u v) hden.le, ?_⟩
  apply sub_nonneg.mpr
  unfold normalizedWeight
  rw [← sum_div, div_le_one hden]
  linarith [hdeg u, hd u]

-- Sketch: Rewrite the update as a correction to p(u) and pass its
-- common degree denominator outside the matching sum.
theorem normalizedUpdate_eq (d : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (p : Fin n → ℝ) (u : Fin n) :
    normalizedUpdate d M p u =
      p u + ∑ v, normalizedWeight d M u v * (p v - p u) := by
  unfold normalizedUpdate
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

-- Sketch: Nonnegative coefficients sum to one, so the absolute
-- difference of two updated coordinates is bounded by the largest
-- original coordinate difference.
theorem normalizedUpdate_near (d : Fin n → ℝ) (M : Fin n → Fin n → ℝ)
    (p q : Fin n → ℝ) (ρ : ℝ) (hd : ∀ u, 0 < d u) (hM : ∀ u v, 0 ≤ M u v)
    (hdeg : ∀ u, ∑ v, M u v ≤ d u) (hpq : ∀ u, |p u - q u| ≤ ρ) :
    ∀ u, |normalizedUpdate d M p u - normalizedUpdate d M q u| ≤ ρ := by
  intro u
  let w := normalizedWeight d M u
  let a : ℝ := 1 - ∑ v, w v
  obtain ⟨hw, ha⟩ := normalizedWeight_valid d M hd hM hdeg u
  change 0 ≤ a at ha
  unfold normalizedUpdate
  change |(a * p u + ∑ v, w v * p v) - (a * q u + ∑ v, w v * q v)| ≤ ρ
  rw [show (a * p u + ∑ v, w v * p v) - (a * q u + ∑ v, w v * q v) =
    a * (p u - q u) + (∑ v, w v * p v) - (∑ v, w v * q v) by ring]
  rw [add_sub_assoc, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ |a * (p u - q u)| + |∑ v, w v * (p v - q v)| := abs_add_le _ _
    _ ≤ a * ρ + (∑ v, w v * ρ) := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hpq u) ha
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        apply sum_le_sum
        intro v _
        rw [abs_mul, abs_of_nonneg (hw v)]
        exact mul_le_mul_of_nonneg_left (hpq v) (hw v)
    _ = ρ := by unfold a; rw [← sum_mul]; ring

-- Sketch: Projection commutes with the matching update. Normalize
-- its row projection to obtain the convex formula.
theorem fmProj_update_normalized (d : Fin n → ℝ) (F M : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (hd : ∀ u, 0 < d u) :
    fmProj d (fmUpdate d F M) σ = normalizedUpdate d M (fmProj d F σ) := by
  funext u
  rw [fmProj_eq_rowProjection, rowProjection_update, normalizedUpdate_eq, add_div, sum_div]
  congr 1
  · rw [fmProj_eq_rowProjection]
  · apply sum_congr rfl
    intro v _
    rw [fmProj_eq_rowProjection, fmProj_eq_rowProjection]
    unfold normalizedWeight
    ring

/-- The sparse update reads normalized coordinates, accumulates
common-denominator unnormalized increments, divides once per vertex
and passes the quotient to the rounding operation. -/
noncomputable def roundedProjectionUpdate (round : ℝ → ℝ) (d p : Fin n → ℝ)
    (es : List (Arc (Fin n))) (u : Fin n) : ℝ :=
  round ((d u * p u + ∑ v, symMass es u v / 2 * (p v - p u)) / d u)

-- Sketch: Dividing once by the old degree is the normalized
-- matching formula; this equality identifies the mathematical
-- specification of the sparse accumulator.
theorem roundedProjectionUpdate_eq (round : ℝ → ℝ) (d p : Fin n → ℝ)
    (es : List (Arc (Fin n))) (hd : ∀ u, 0 < d u) :
    roundedProjectionUpdate round d p es =
      fun u => round (normalizedUpdate d (symMass es) p u) := by
  funext u
  unfold roundedProjectionUpdate
  congr 1
  rw [normalizedUpdate_eq, add_div, mul_div_cancel_left₀ _ (hd u).ne', sum_div]
  congr 1
  apply sum_congr rfl
  intro v _
  unfold normalizedWeight
  ring

/-- Replay on the fixed grid, rounding after each completed matching. -/
noncomputable def roundedProjectionReplay (round : ℝ → ℝ) (d : Fin n → ℝ)
    (history : List (List (Arc (Fin n)))) (p : Fin n → ℝ) : Fin n → ℝ :=
  history.foldl (roundedProjectionUpdate round d) p

-- Sketch: The old error does not grow in a normalized convex update.
-- Add one rounding error and apply the induction hypothesis.
theorem roundedProjectionReplay_near (round : ℝ → ℝ) (d : Fin n → ℝ)
    (history : List (List (Arc (Fin n)))) (F : Fin n → Fin n → ℝ)
    (σ : Fin n → Bool) (p : Fin n → ℝ) (ρ τ : ℝ)
    (hd : ∀ u, 0 < d u) (hτ : 0 ≤ τ)
    (hr : ∀ x, |round x - x| ≤ τ)
    (hM : ∀ es ∈ history, (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ d u)
    (hp : ∀ u, |p u - fmProj d F σ u| ≤ ρ) :
    ∀ u, |roundedProjectionReplay round d history p u -
        fmProj d (history.foldl (fun f es => fmUpdate d f (symMass es)) F) σ u| ≤
      ρ + history.length * τ := by
  induction history generalizing F p ρ with
  | nil => simpa [roundedProjectionReplay] using hp
  | cons es hist ih =>
    have hs := hM es (by simp)
    have ht : ∀ xs ∈ hist, (∀ u v, 0 ≤ symMass xs u v) ∧ ∀ u, ∑ v, symMass xs u v ≤ d u :=
      fun xs hx => hM xs (List.mem_cons_of_mem es hx)
    let p' := roundedProjectionUpdate round d p es
    let F' := fmUpdate d F (symMass es)
    have hp' : ∀ u, |p' u - fmProj d F' σ u| ≤ ρ + τ := by
      intro u
      rw [show p' = _ from roundedProjectionUpdate_eq round d p es hd, show F' = _ from rfl,
        fmProj_update_normalized d F (symMass es) σ hd]
      let z := normalizedUpdate d (symMass es) p u
      let y := normalizedUpdate d (symMass es) (fmProj d F σ) u
      change |round z - y| ≤ _
      rw [show round z - y = (round z - z) + (z - y) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hr z)
        (normalizedUpdate_near d (symMass es) p (fmProj d F σ) ρ hd hs.1 hs.2 hp u)).trans_eq
          (by ring))
    intro u
    have hh := ih F' p' (ρ + τ) ht hp' u
    change |roundedProjectionReplay round d hist p' u -
      fmProj d (hist.foldl (fun f es => fmUpdate d f (symMass es)) F') σ u| ≤
        ρ + (hist.length + 1 : ℕ) * τ
    exact hh.trans_eq (by push_cast; ring)

-- Sketch: The initial normalized diagonal projection is the sign
-- vector exactly. The replay therefore has accumulated error
-- at most the number of matchings times the rounding precision.
theorem roundedProjectionReplay_sign_near (round : ℝ → ℝ) (d : Fin n → ℝ)
    (history : List (List (Arc (Fin n)))) (σ : Fin n → Bool) (τ : ℝ)
    (hd : ∀ u, 0 < d u) (hτ : 0 ≤ τ) (hr : ∀ x, |round x - x| ≤ τ)
    (hM : ∀ es ∈ history, (∀ u v, 0 ≤ symMass es u v) ∧ ∀ u, ∑ v, symMass es u v ≤ d u) :
    ∀ u, |roundedProjectionReplay round d history (fun v => sgn (σ v)) u -
      fmProj d (historyMatrix d history) σ u| ≤ history.length * τ := by
  have hp : ∀ u, |sgn (σ u) - fmProj d (fmDiagonal d) σ u| ≤ 0 := by
    intro u
    rw [fmProj_eq_rowProjection, rowProjection_diagonal, mul_div_cancel_left₀ _ (hd u).ne']
    simp
  simpa only [zero_add, historyMatrix] using roundedProjectionReplay_near round d history
    (fmDiagonal d) σ (fun v => sgn (σ v)) 0 τ hd hτ hr hM hp

end BlockFlow.Approx
