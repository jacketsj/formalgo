import Engine.GridBracketRobust

/-! Robust root search of an increasing scalar function on integer grid
indices. The initial bracket is a mathematical approximate sign bracket. Rounded
observations may misclassify a point within the supplied error radius,
including the original endpoints. Bisection keeps an approximate sign
bracket and pays for the final finite grid spacing. -/

namespace Engine.GridRoot
open GridBracket

private theorem iterate_signs (accept : Nat → Bool) (f : Nat → ℝ) (err : ℝ)
    (hi n : Nat) (hlo : f 0 ≤ err) (hhi : -err ≤ f hi)
    (accepted : ∀ i ≤ hi, accept i = true → -err ≤ f i)
    (rejected : ∀ i ≤ hi, accept i = false → f i ≤ err) :
    f (iterate accept n 0 hi).1 ≤ err ∧ -err ≤ f (iterate accept n 0 hi).2 := by
  induction n with
  | zero => exact ⟨hlo, hhi⟩
  | succ n ih =>
    have hm := iterate_mem accept n 0 hi (Nat.zero_le _)
    have hmid := (mid_mem _ hm.2.1).2.trans hm.2.2
    rw [show iterate accept (n+1) 0 hi = step accept (iterate accept n 0 hi) by
      simp [iterate, Function.iterate_succ_apply']]
    dsimp only [step]
    by_cases ht : accept (mid (iterate accept n 0 hi)) = true
    · rw [if_pos ht]
      exact ⟨ih.1, accepted _ hmid ht⟩
    · rw [if_neg ht]
      exact ⟨rejected _ hmid (Bool.eq_false_iff.mpr ht), ih.2⟩

/-- The selected upper endpoint lies in the initial bracket and its
absolute residual is bounded by the observation error plus the final
bracket width times the Lipschitz constant. No monotonicity of the
implemented test is required, and both endpoints may be misclassified
within their observation errors. -/
theorem residual (accept : Nat → Bool) (f : Nat → ℝ) (err L : ℝ)
    (S hi n : Nat) (hS : 0 < S) (_herr : 0 ≤ err) (hL : 0 ≤ L)
    (hlo : f 0 ≤ err) (hhi : -err ≤ f hi)
    (accepted : ∀ i ≤ hi, accept i = true → -err ≤ f i)
    (rejected : ∀ i ≤ hi, accept i = false → f i ≤ err)
    (lip : ∀ i j : Nat, i ≤ j → j ≤ hi → f j - f i ≤ L * point S (j-i)) :
    let i := search accept hi n
    i ≤ hi ∧ |f i| ≤ err + L * ((((hi:ℝ)/2^n)+1)/S) := by
  let i := search accept hi n
  have hs := search_le accept hi n
  refine ⟨hs, ?_⟩
  change |f i| ≤ _
  have hwidth : 0 ≤ (((hi:ℝ)/2^n)+1)/S := by positivity
  have hbudget : err ≤ err + L * ((((hi:ℝ)/2^n)+1)/S) := by
    linarith [mul_nonneg hL hwidth]
  by_cases h0 : accept 0 = true
  · have he : i = 0 := by simp [i,search,h0]
    rw [he,abs_le]
    constructor
    · linarith [accepted 0 (Nat.zero_le _) h0]
    · linarith
  · let s := iterate accept n 0 hi
    have he : i = s.2 := by simp [i,search,h0,s]
    have hm := iterate_mem accept n 0 hi (Nat.zero_le _)
    have hsign := iterate_signs accept f err hi n hlo hhi accepted rejected
    have hd := lip s.1 s.2 hm.2.1 hm.2.2
    have hw := iterate_width accept n 0 hi (Nat.zero_le _)
    have hw' : point S (s.2-s.1) ≤ (((hi:ℝ)/2^n)+1)/S := by
      apply div_le_div_of_nonneg_right _ (show (0 : ℝ) ≤ S by exact_mod_cast hS.le)
      simpa [s,width] using hw
    rw [he,abs_le]
    have hl : f s.1 ≤ err := hsign.1
    have hu : -err ≤ f s.2 := hsign.2
    exact ⟨by linarith, by
      linarith [hd.trans (mul_le_mul_of_nonneg_left hw' hL)]⟩

end Engine.GridRoot
