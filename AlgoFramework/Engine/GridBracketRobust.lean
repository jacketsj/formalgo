import Engine.GridBracket

/-! A bounded grid search with approximate comparisons. Endpoint facts
remain useful even when the approximate predicate changes its decisions
near the target. The returned accepted value lies in a specified upper
range, and a nonzero result also has a lower range certificate. -/

namespace Engine.GridBracket

noncomputable def point (S i : Nat) : ℝ := (i : ℝ) / S

theorem point_nonneg (S i : Nat) : 0 ≤ point S i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem point_mono (S : Nat) {i j : Nat} (h : i ≤ j) : point S i ≤ point S j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem point_sub (S : Nat) {i j : Nat} (h : i ≤ j) :
    point S j - point S i = point S (j - i) := by
  simp [point, Nat.cast_sub h, sub_div]

/-- The approximate test classifies equality as accepted. An accepted
endpoint lies below the target plus the estimation error; a rejected
endpoint lies above the target minus that error. -/
theorem threshold_test (S hi : Nat) (f : ℝ → ℝ) (estimate : Nat → ℝ)
    (target err : ℝ) (h : ∀ i ≤ hi, |estimate i - f (point S i)| ≤ err) :
    let accept := fun i => decide (estimate i ≤ target)
    (∀ i ≤ hi, accept i = true → f (point S i) ≤ target + err) ∧
      (∀ i ≤ hi, accept i = false → target - err ≤ f (point S i)) := by
  constructor
  · intro i hi ha
    have he := (abs_le.mp (h i hi)).1
    have ht : estimate i ≤ target := of_decide_eq_true ha
    linarith
  · intro i hi hf
    have he := (abs_le.mp (h i hi)).2
    have ht : ¬estimate i ≤ target := of_decide_eq_false hf
    linarith [lt_of_not_ge ht]

/-- The same accepted result specification applies to the zero branch and
the bounded-search branch. The lower bound is required only for a nonzero
result, and follows from the rejected endpoint and the remaining width. -/
theorem robust_search (accept : Nat → Bool) (S hi n : Nat) (hS : 0 < S)
    (f : ℝ → ℝ) (target err L lower upper : ℝ) (hL : 0 ≤ L)
    (hhi : accept hi = true)
    (accepted : ∀ i ≤ hi, accept i = true → f (point S i) ≤ target + err)
    (rejected : ∀ i ≤ hi, accept i = false → target - err ≤ f (point S i))
    (lip : ∀ i j : Nat, i ≤ j → j ≤ hi →
      f (point S i) - f (point S j) ≤ L * (point S j - point S i))
    (hupper : target + err ≤ upper)
    (hlower : lower ≤ target - err - L * ((((hi : ℝ) / 2 ^ n) + 1) / S)) :
    let result := search accept hi n
    result ≤ hi ∧ f (point S result) ≤ upper ∧
      (0 < result → lower ≤ f (point S result)) := by
  let result := search accept hi n
  have hr := search_le accept hi n
  have ha := search_accepted accept hi n hhi
  refine ⟨hr, (accepted result hr ha).trans hupper, ?_⟩
  intro hpos
  have hf : accept 0 = false := by
    by_contra h
    have ht := Bool.eq_true_of_not_eq_false h
    have hz : result = 0 := by simp [result, search, ht]
    omega
  let s := iterate accept n 0 hi
  have hr' : result = s.2 := by simp [result, search, hf, s]
  have hm := iterate_mem accept n 0 hi (Nat.zero_le _)
  have hl := (iterate_endpoints accept n 0 hi hf hhi).1
  have hlow : target - err ≤ f (point S s.1) := rejected s.1 (hm.2.1.trans hm.2.2) hl
  have hd := lip s.1 s.2 hm.2.1 hm.2.2
  rw [point_sub S hm.2.1] at hd
  have hw := iterate_width accept n 0 hi (Nat.zero_le _)
  have hw' : (↑(s.2 - s.1) : ℝ) ≤ (hi : ℝ) / 2 ^ n + 1 := by
    simpa [s, width] using hw
  have hcap : L * point S (s.2 - s.1) ≤ L * ((((hi : ℝ) / 2 ^ n) + 1) / S) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hw' (by exact_mod_cast hS.le)) hL
  change lower ≤ f (point S result)
  rw [hr']
  linarith [hd.trans hcap]

end Engine.GridBracket
