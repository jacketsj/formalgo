import Mathlib

/-! # Derivative comparison across finitely many breakpoints

A continuous real function whose derivative is nonpositive outside
a finite set is nonincreasing between the endpoints. Splitting at
one exceptional point proves the statement without requiring a
derivative there.
-/
namespace BlockFlow.Gen.Piecewise

open Set

-- Sketch: With no exceptions, the ordinary mean value theorem
-- proves the endpoint comparison. An exceptional point in the
-- open interval splits it into two closed intervals. Continuity
-- at that point lets the two comparisons concatenate.
theorem endpoint_le (f d : ℝ → ℝ) (bad : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → HasDerivAt f (d t) t ∧ d t ≤ 0) :
    f b ≤ f a := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact le_rfl
    · have hderiv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (d t) t ∧ d t ≤ 0 :=
        hd t ht (Finset.notMem_empty _)
      obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab' hc
        (fun t ht => (hderiv t ht).1.differentiableAt.differentiableWithinAt)
      have hle := (hderiv t ht).2
      rw [← (hderiv t ht).1.deriv,he,div_le_iff₀ (sub_pos.mpr hab'),zero_mul] at hle
      exact sub_nonpos.mp hle
  | @insert c bad hnot ih =>
    by_cases hm : c ∈ Ioo a b
    · have hleft : f c ≤ f a := by
        apply ih hm.1.le (hc.mono fun t ht => ⟨ht.1,ht.2.trans hm.2.le⟩)
        intro t ht htb
        exact hd t ⟨ht.1,ht.2.trans hm.2⟩
          (by simpa only [Finset.mem_insert,not_or] using And.intro ht.2.ne htb)
      have hright : f b ≤ f c := by
        apply ih hm.2.le (hc.mono fun t ht => ⟨hm.1.le.trans ht.1,ht.2⟩)
        intro t ht htb
        exact hd t ⟨hm.1.trans ht.1,ht.2⟩
          (by simpa only [Finset.mem_insert,not_or] using And.intro ht.1.ne' htb)
      exact hright.trans hleft
    · apply ih hab hc
      intro t ht htb
      exact hd t ht (by
        simp only [Finset.mem_insert,not_or]
        exact ⟨fun h => hm (h ▸ ht),htb⟩)

end BlockFlow.Gen.Piecewise
