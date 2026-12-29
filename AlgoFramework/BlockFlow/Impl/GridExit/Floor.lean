import BlockFlow.Spec.Eval

/-!
# D12: exact floor on a common dyadic grid

Compute the integer floor of μx by a fixed sequence of
integer-bracket halvings. The scalar is opaque: request the
known rational midpoint divided by μ as a constant and
compare it with x through OpRet. No scalar arithmetic occurs
in the method. Midpoint arithmetic and bracket updates are
exact integer operations, bounded locally per step.
-/

namespace BlockFlow.Impl.GridExit

open Engine BlockFlow.Spec

/-- Search a known integer bracket, keeping its lower endpoint
when the midpoint comparison fails. The number of steps is fixed
by the caller. -/
def floorBracketM {V : Type} (μ : ℕ) (x : V) :
    ℕ → ℤ → ℤ → Method (OpRet V) ℤ
  | 0, lo, _ => pure lo
  | k + 1, lo, hi => do
    let mid := (lo + hi) / 2
    let z ← Method.ask (R := OpRet V) (.const ((mid : ℚ) / (μ : ℚ)))
    let below : Bool ← Method.ask (R := OpRet V) (.le z x)
    if below then floorBracketM μ x k mid hi
    else floorBracketM μ x k lo mid

/-- Every possible scalar reply path uses exactly two scalar asks
per bracket halving, irrespective of comparison choices. -/
-- Sketch: Apply Within to the constant request, comparison and
-- two recursive branches with the same fixed allowance.
theorem floorBracketM_within {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ)
    (hCost : ℕ) :
    (floorBracketM μ x k lo hi).Within (opFee hCost) (2 * k) := by
  induction k generalizing lo hi with
  | zero => exact Method.within_pure _ _
  | succ k ih =>
    unfold floorBracketM
    dsimp only
    refine ((Method.within_ask (R := OpRet V) _ (opFee hCost)).bind (m := 1 + 2 * k) ?_).mono ?_
    · intro z
      refine (Method.within_ask (R := OpRet V) (.le z x) (opFee hCost)).bind ?_
      intro below
      cases below
      · exact ih lo ((lo + hi) / 2)
      · exact ih ((lo + hi) / 2) hi
    · simp only [opFee, Nat.mul_succ]; omega

/-- The exact total request count on arbitrary reply paths. -/
-- Sketch: Both branches of each halving have the same remaining
-- request count, and the two scalar requests have fee one.
theorem floorBracketM_accounts {V : Type} (μ : ℕ) (x : V) (k : ℕ) (lo hi : ℤ)
    (hCost : ℕ) :
    (floorBracketM μ x k lo hi).Accounts (opFee hCost) (fun _ t => t = 2 * k) := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    unfold floorBracketM
    simp only [Method.accounts_bind, Method.Accounts, Method.ask, opFee]
    intro z below
    cases below
    · exact (ih lo ((lo + hi) / 2)).weaken (fun _ t ht => by omega)
    · exact (ih ((lo + hi) / 2) hi).weaken (fun _ t ht => by omega)

/-- When the integer bracket width is an even power of two,
the midpoint halves that width exactly. -/
-- Sketch: Euclidean division by the positive integer two and
-- the power successor identity determine the midpoint.
theorem floorBracket_mid (lo hi : ℤ) (k : ℕ)
    (hw : hi - lo = (2 : ℤ) ^ (k + 1)) :
    (lo + hi) / 2 - lo = (2 : ℤ) ^ k ∧
      hi - (lo + hi) / 2 = (2 : ℤ) ^ k := by
  rw [pow_succ] at hw
  omega

/-- Exact evaluation returns the floor of μx whenever the bracket
contains μx with an excluded upper endpoint and has the prescribed
power-of-two width. -/
-- Sketch: Clear the denominator in the exact midpoint comparison,
-- halve the bracket and induct. Width one implies the mathematical
-- integer floor is the remaining lower endpoint.
theorem floorBracketM_eval (μ : ℕ) (x : ℝ) (k : ℕ) (lo hi : ℤ)
    (hμ : 0 < μ) (hlo : (lo : ℝ) ≤ (μ : ℝ) * x)
    (hhi : (μ : ℝ) * x < (hi : ℝ)) (hw : hi - lo = (2 : ℤ) ^ k) :
    evalExact (floorBracketM μ x k lo hi) = ⌊(μ : ℝ) * x⌋ := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  induction k generalizing lo hi with
  | zero =>
    simp only [floorBracketM, evalExact_pure]
    have he : hi = lo + 1 := by simp at hw; omega
    rw [he, Int.cast_add, Int.cast_one] at hhi
    exact (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm
  | succ k ih =>
    let mid := (lo + hi) / 2
    obtain ⟨hl, hh⟩ := floorBracket_mid lo hi k hw
    change mid - lo = (2 : ℤ) ^ k at hl
    change hi - mid = (2 : ℤ) ^ k at hh
    simp only [floorBracketM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast]
    change evalExact (if decide ((mid : ℝ) / μ ≤ x) then
      floorBracketM μ x k mid hi else floorBracketM μ x k lo mid) = _
    by_cases h : (mid : ℝ) / μ ≤ x
    · rw [if_pos (decide_eq_true h)]
      exact ih mid hi (by simpa [mul_comm] using (div_le_iff₀ hμ').mp h) hhi hh
    · rw [if_neg (by simp [h])]
      exact ih lo mid hlo (by simpa [mul_comm] using (lt_div_iff₀ hμ').mp (lt_of_not_ge h)) hl

/-- The linked D12 method supplies the exact integer floor contract. -/
-- Sketch: Determinism of exact scalar replies identifies the
-- method result with floorBracketM_eval.
theorem floorBracketM_correct (μ : ℕ) (x : ℝ) (k : ℕ) (lo hi : ℤ)
    (hμ : 0 < μ) (hlo : (lo : ℝ) ≤ (μ : ℝ) * x)
    (hhi : (μ : ℝ) * x < (hi : ℝ)) (hw : hi - lo = (2 : ℤ) ^ k) :
    ((floorBracketM μ x k lo hi).link exact).Ensures
      (fun z => z = ⌊(μ : ℝ) * x⌋) := by
  rw [link_exact_iff]
  exact floorBracketM_eval μ x k lo hi hμ hlo hhi hw

end BlockFlow.Impl.GridExit
