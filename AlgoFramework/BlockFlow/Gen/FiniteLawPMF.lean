import Engine.Chance
import Engine.Randomized

/-!
# Finite rational tapes as PMFs

The framework's finite-law layer computes exact rational probabilities of
independent draws. The upper-level randomized contracts use PMFs and
`Engine.Almost`. This bridge gives the same probability to every event on an
explicit finite tape under either interface. Used for the LRW cut-matching
failure theorem (App. A.4) and its subsequent composition.
-/

namespace BlockFlow.Gen

open Engine Engine.Independent Finset
open scoped ENNReal

variable {Ω : Type*} [Fintype Ω]

/-- The one-draw PMF associated with a finite rational law. -/
noncomputable def lawPMF (d : Law Ω) : PMF Ω :=
  PMF.ofFintype (fun x => ENNReal.ofReal (d.mass x : ℝ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => Rat.cast_nonneg.mpr (d.nonneg x))]
    rw [← Rat.cast_sum, d.total]
    simp)

-- Sketch: The PMF's individual masses are exactly the cast rational masses.
@[simp] theorem lawPMF_apply (d : Law Ω) (x : Ω) :
    lawPMF d x = ENNReal.ofReal (d.mass x : ℝ) := rfl

/-- PMF on a list of independent draws, with a prescribed length. -/
noncomputable def tapePMF (d : Law Ω) : ℕ → PMF (List Ω)
  | 0 => PMF.pure []
  | n + 1 => (lawPMF d).bind (fun x => (tapePMF d n).map (List.cons x))

-- Sketch: An indicator is nonnegative, and recursive finite expectations preserve
-- nonnegativity because all masses are nonnegative.
private theorem probability_nonneg (d : Law Ω) (n : ℕ) (P : List Ω → Prop) :
    0 ≤ d.probability n P := by
  induction n generalizing P with
  | zero =>
    rw [Law.probability_zero]
    by_cases h : P [] <;> simp [h]
  | succ n ih =>
    rw [Law.probability_succ]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (d.nonneg x) (ih _))

-- Sketch: Induct on the number of draws. At zero draws the law is a point mass at the
-- empty list. At a successor the PMF bind/map event formula matches `Law.probability_succ`,
-- with a finite sum of products. Casting nonnegative masses and probabilities commutes
-- with these sums and products.
theorem tapePMF_event (d : Law Ω) (n : ℕ) (P : List Ω → Prop) :
    (tapePMF d n).toOuterMeasure {xs | P xs} = ENNReal.ofReal (d.probability n P : ℝ) := by
  classical
  induction n generalizing P with
  | zero =>
    rw [tapePMF, PMF.toOuterMeasure_pure_apply, Law.probability_zero]
    by_cases h : P [] <;> simp [h]
  | succ n ih =>
    rw [tapePMF, PMF.toOuterMeasure_bind_apply, tsum_fintype, Law.probability_succ, Rat.cast_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ =>
      Rat.cast_nonneg.mpr (mul_nonneg (d.nonneg x) (probability_nonneg d n _)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (List.cons x) ⁻¹' {xs | P xs} = {xs | P (x :: xs)} := rfl
    rw [hpre, ih, lawPMF_apply, Rat.cast_mul, ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (d.nonneg x))]

-- Sketch: All tapes in the support have the prescribed length: this holds for the empty
-- list and prepending one draw increments the length of every supported tape by one.
theorem tapePMF_length (d : Law Ω) (n : ℕ) {xs : List Ω} (h : xs ∈ (tapePMF d n).support) :
    xs.length = n := by
  induction n generalizing xs with
  | zero => simpa [tapePMF] using congrArg List.length (by simpa [tapePMF] using h : xs = [])
  | succ n ih =>
    rw [tapePMF, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨x, hx⟩ := h
    rw [Set.mem_iUnion] at hx
    obtain ⟨_, hxs⟩ := hx
    rw [PMF.support_map, Set.mem_image] at hxs
    obtain ⟨ys, hys, rfl⟩ := hxs
    simp [ih hys]

-- Sketch: The failure event on explicit tapes has exactly the same mass as in the
-- finite rational calculation, so the rational bound transfers to `Almost`.
theorem tapePMF_almost (d : Law Ω) (n : ℕ) (P : List Ω → Prop) {δ : ℝ}
    (h : (d.probability n (fun xs => ¬P xs) : ℝ) ≤ δ) :
    Almost (tapePMF d n) P (ENNReal.ofReal δ) := by
  unfold Almost
  rw [tapePMF_event]
  exact ENNReal.ofReal_le_ofReal h

end BlockFlow.Gen
