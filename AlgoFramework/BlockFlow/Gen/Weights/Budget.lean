import BlockFlow.Gen.Weights.Run

/-!
# L1: explicit iteration count for multiplicative weights

The response count is at most one more than the binary ceiling
logarithm of the number of signed constraints, times the rounded
inverse square learning rate. A certificate can stop the run early.
-/

namespace BlockFlow.Gen.Weights

variable {ρ : ℝ}

/-- Number of responses allowed, with a nonzero first batch. -/
noncomputable def rounds (n : ℕ) (ρ : ℝ) : ℕ :=
  (Nat.clog 2 n + 1) * ⌈1 / ρ ^ 2⌉₊

-- Sketch: Both factors are strictly positive.
theorem rounds_pos (n : ℕ) (hρ : 0 < ρ) : 0 < rounds n ρ := by
  unfold rounds
  positivity

-- Sketch: Bound n by its dyadic ceiling and use log 2 ≤ 1.
theorem log_le_clog (n : ℕ) (hn : 0 < n) : Real.log n ≤ (Nat.clog 2 n : ℝ) := by
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (Real.log_le_log (by positivity) hle).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) htwo

-- Sketch: Each whole batch pays for a unit of log mass.
theorem rounds_budget (n : ℕ) (hn : 0 < n) (hρ : 0 < ρ) :
    Real.log n ≤ (rounds n ρ : ℝ) * ρ ^ 2 := by
  have hbatch : 1 ≤ (⌈1 / ρ ^ 2⌉₊ : ℝ) * ρ ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < ρ ^ 2)).mp (Nat.le_ceil _)
  unfold rounds
  rw [Nat.cast_mul, mul_assoc]
  exact (log_le_clog n hn).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans
    (le_mul_of_one_le_right (by positivity) hbatch))

namespace Game

variable {I A B : Type} [Fintype I] (d : Game I A B)

/-- Start all weights at one and use the explicit iteration limit. -/
noncomputable def solve (ρ : ℝ) : B ⊕ List A :=
  d.run ρ (rounds (Fintype.card I) ρ) (fun _ => 1)

/-- Either a certificate or a nonempty list with small average payoff. -/
def Answer (ρ : ℝ) (good : A → Prop) (cert : B → Prop) : B ⊕ List A → Prop
  | .inl b => cert b
  | .inr xs => xs.length = rounds (Fintype.card I) ρ ∧ 0 < xs.length ∧
      (∀ a ∈ xs, good a) ∧ ∀ i, d.total xs i ≤ xs.length * (3 * ρ)

variable {d} {good : A → Prop} {cert : B → Prop}

-- Sketch: At unit initial weights the logarithmic upper bound
-- consists of one batch for the initial mass and two for losses.
theorem Contract.solve_answer [Nonempty I] (h : d.Contract good cert) (hρ : 0 < ρ)
    (hr : ρ ≤ 1 / 2) : d.Answer ρ good cert (d.solve ρ) := by
  let n := Fintype.card I
  have hm : ∑ _ : I, (1 : ℝ) ≤ (n : ℝ) := by simp [n]
  have hruns := h.run_result hρ hr (rounds n ρ) _ (fun _ => zero_lt_one) hm
  change d.Result ρ good cert n (rounds n ρ) (fun _ => 1) (d.solve ρ) at hruns
  cases he : d.solve ρ with
  | inl b => rw [he] at hruns; exact hruns
  | inr xs =>
    rw [he] at hruns
    obtain ⟨hl, hx, hi⟩ := hruns
    refine ⟨hl, hl.symm ▸ rounds_pos n hρ, hx, ?_⟩
    intro i
    have hw := hi i
    rw [Real.log_one, zero_add] at hw
    rw [hl]
    apply le_of_mul_le_mul_left _ hρ
    linarith [rounds_budget n Fintype.card_pos hρ]

end Game
end BlockFlow.Gen.Weights
