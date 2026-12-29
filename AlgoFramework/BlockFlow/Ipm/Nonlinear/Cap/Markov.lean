import BlockFlow.Ipm.Nonlinear.Cap.Count

/-! # A fixed trial cap with explicit loss of success probability -/
namespace BlockFlow.Ipm.Nonlinear.Cap

open Engine.Stochastic Engine.Independent Finset

variable {Ω C : Type} [Fintype Ω] [Nonempty Ω] (P : Process Ω C) (fee : C → Ω → ℕ)

/-- Budget for n steps with conditional expected charge at most a. -/
noncomputable def limit (n : ℕ) (a : ℝ) := ⌊4 * n * a⌋₊

-- Sketch: On the excess event the charge is at least b+1. Average
-- this pointwise inequality before transferring to uniform functions.
theorem excess {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ s, P.stop s = false → ∑ x, ((Law.uniform Ω).mass x : ℝ) * fee s x ≤ a)
    (n : ℕ) (s : C) :
    (Law.uniform (Fin n → Ω)).event
      (fun g => limit n a < spent P fee (List.ofFn g) s) ≤ 1 / 4 := by
  classical
  let b := limit n a
  let d := Law.uniform Ω
  let Q := fun xs => b < spent P fee xs s
  rw [Algo.event_uniform_fun_gen n Q]
  have h : ((b : ℚ) + 1) * d.probability n Q ≤
      d.average n (fun xs => (spent P fee xs s : ℚ)) := by
    unfold Law.probability
    rw [← Law.average_scale]
    apply Law.average_mono
    intro xs _
    by_cases hx : Q xs
    · rw [Law.indicator, if_pos hx, mul_one]
      exact_mod_cast (show b + 1 ≤ spent P fee xs s from hx)
    · rw [Law.indicator, if_neg hx, mul_zero]
      positivity
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  have hf' : 4 * n * a < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have he := h'.trans (average_spent P fee d ha hf n s)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_left _ (show 0 < (b : ℝ) + 1 by positivity)
  linarith only [hf', he]

end BlockFlow.Ipm.Nonlinear.Cap
