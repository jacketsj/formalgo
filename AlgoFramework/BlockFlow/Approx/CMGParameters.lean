import BlockFlow.Approx.CMGProcessTail

/-!
# Explicit parameters for the cut-matching tail bound

LRW App. A.4, using the discrete projections of D18. Choose λ with the
logarithmic sign-tail bound, and choose a small potential threshold ζ depending
only on the number of vertices. The exact round count is a product of a
logarithmic contraction batch and the number of halvings required to reach
ζδ. All logarithms in the count use integer ceiling logarithms.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen Engine Engine.Independent Finset

variable {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}

/-- A logarithmic projection-tail parameter, expressed as an integer. -/
def cmgLambdaNat (n : ℕ) : ℕ := 2 * (3 * Nat.clog 2 (n + 1) + 3)

/-- The real parameter used by the sign-tail estimate. -/
noncomputable def cmgLambda (n : ℕ) : ℝ := (cmgLambdaNat n : ℝ)

-- Sketch: The logarithm is nonnegative, and the constant part alone exceeds one.
theorem cmgLambda_ge_one (n : ℕ) : 1 ≤ cmgLambda n := by
  unfold cmgLambda cmgLambdaNat
  exact_mod_cast (by omega : 1 ≤ 2 * (3 * Nat.clog 2 (n + 1) + 3))

-- Sketch: e⁻¹ ≤ 1/2. With k = clog₂(n+1), n ≤ 2^k and λ/2 = 3k+3, so
-- n³ exp(-λ/2) ≤ (2^k)^3 (1/2)^(3k+3) = 1/8. For n≥1,
-- (n²+n)·2 exp(-λ/2) ≤ 4n² exp(-λ/2) ≤ 1/(2n).
theorem cmgLambda_tail (n : ℕ) :
    ((n : ℝ) ^ 2 + n) * (2 * Real.exp (-cmgLambda n / 2)) ≤ 1 / (2 * n) := by
  by_cases hn : n = 0
  · simp [hn]
  let k := Nat.clog 2 (n + 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hNk : n + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (by omega : n ≤ 2 ^ k)
  have hexp : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith [Real.add_one_le_exp 1])
  have harg : -cmgLambda n / 2 = ((3 * k + 3 : ℕ) : ℝ) * (-1) := by
    unfold cmgLambda cmgLambdaNat k
    push_cast
    ring
  have ht : Real.exp (-cmgLambda n / 2) ≤ (1 / 2 : ℝ) ^ (3 * k + 3) := by
    rw [harg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp _
  have htree : (n : ℝ) ^ 3 * Real.exp (-cmgLambda n / 2) ≤ 1 / 8 := by
    calc
      _ ≤ ((2 : ℝ) ^ k) ^ 3 * (1 / 2 : ℝ) ^ (3 * k + 3) :=
        mul_le_mul (pow_le_pow_left₀ hn0.le hN _) ht (Real.exp_pos _).le (by positivity)
      _ = 1 / 8 := by
        rw [pow_add, Nat.mul_comm 3 k, pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow, ← mul_pow]
        norm_num
  rw [le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
  have hn2 : (n : ℝ) ^ 2 + n ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ (2 * (n : ℝ) ^ 2) * (2 * Real.exp (-cmgLambda n / 2)) * (2 * n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn2 (by positivity)) (by positivity)
    _ = 8 * ((n : ℝ) ^ 3 * Real.exp (-cmgLambda n / 2)) := by ring
    _ ≤ 1 := by linarith

/-- The threshold for the exact common-distribution mixing argument. -/
noncomputable def cmgZeta (n : ℕ) : ℝ := (1 / (2 * ((n : ℝ) + 1))) ^ 2

-- Sketch: Its denominator is positive.
theorem cmgZeta_pos (n : ℕ) : 0 < cmgZeta n := by
  unfold cmgZeta
  positivity

-- Sketch: The square root is 1/(2(n+1)), so n times the square root is at most one half.
theorem cmgZeta_small (n : ℕ) : (n : ℝ) * Real.sqrt (cmgZeta n) ≤ 1 / 2 := by
  unfold cmgZeta
  rw [Real.sqrt_sq (by positivity), ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity :
    0 < 2 * ((n : ℝ) + 1))]
  linarith

/-- A round budget for failure probability δ and weight D=d(A). It comprises an
integer number of halvings of the initial potential bound nD. -/
noncomputable def cmgRoundBudget (n : ℕ) (D δ : ℝ) : ℕ :=
  max 3 ((138240 * cmgLambdaNat n) * halvingsFor ((n : ℝ) * D) (cmgZeta n * δ))

-- Sketch: The prescribed budget is at least three, as needed by the cut bound.
theorem cmgRoundBudget_ge (n : ℕ) (D δ : ℝ) : 3 ≤ cmgRoundBudget n D δ := le_max_left _ _

-- Sketch: The projection parameter is a natural number cast to ℝ, so the ceiling in
-- `cmgProcess_failure_le_of_rounds` is exactly the integer batch size used by the budget.
theorem cmgProcess_failure_le_budget (C : CMGContext G c) (policy : CMGRoundPolicy C)
    {δ : ℝ} (hδ : 0 < δ) (hT : cmgRoundBudget n (C.volume C.A) δ ≤ C.T) :
    ((Law.uniform (Fin n → Bool)).probability C.T
      (fun xs => ¬ CMGResult C ((cmgProcess C policy).run xs (CMGState.initial C)).removed) : ℝ) ≤
      δ := by
  apply cmgProcess_failure_le_of_rounds C policy (cmgLambda_ge_one n) (cmgZeta_pos n) hδ
    (cmgLambda_tail n) (cmgZeta_small n)
  have hceil : ⌈138240 * cmgLambda n⌉₊ = 138240 * cmgLambdaNat n := by
    unfold cmgLambda
    rw [show (138240 : ℝ) * cmgLambdaNat n = ((138240 * cmgLambdaNat n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast _
  rw [hceil]
  exact (le_max_right 3 _).trans hT

-- Sketch: When u/(ζδ)≤2^k, its ceiling is also at most 2^k, so at most k halvings
-- suffice. This expresses the second logarithmic factor of the round count explicitly.
theorem cmgRoundBudget_le_of_ratio (n : ℕ) (D δ : ℝ) (k : ℕ)
    (h : (n : ℝ) * D / (cmgZeta n * δ) ≤ (2 : ℝ) ^ k) :
    cmgRoundBudget n D δ ≤ max 3 (138240 * cmgLambdaNat n * k) := by
  have hceil : ⌈(n : ℝ) * D / (cmgZeta n * δ)⌉₊ ≤ 2 ^ k := by
    exact Nat.ceil_le.mpr (by exact_mod_cast h)
  have hhalves : halvingsFor ((n : ℝ) * D) (cmgZeta n * δ) ≤ k :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hceil
  exact max_le_max le_rfl (Nat.mul_le_mul_left _ hhalves)


-- Sketch: For n≤B and D≤(B+1)^a, the initial potential bound is at most (B+1)^(a+1).
-- Since 1/ζ = 4(n+1)², the target δ = 1/(B+1)^r gives a ratio at most
-- 4(B+1)^(a+r+3). This is dominated by 2^(2 + clog₂(B+1)(a+r+3)), so the two
-- integer logarithmic factors explicitly bound the number of rounds.
theorem cmgRoundBudget_polylog (n B a r : ℕ) {D : ℝ} (hD0 : 0 ≤ D)
    (hn : n ≤ B) (hD : D ≤ ((B : ℝ) + 1) ^ a) :
    cmgRoundBudget n D (1 / ((B : ℝ) + 1) ^ r) ≤
      max 3 (138240 * cmgLambdaNat B * (2 + Nat.clog 2 (B + 1) * (a + r + 3))) := by
  let X : ℝ := (B : ℝ) + 1
  let L := Nat.clog 2 (B + 1)
  have hX : 0 < X := by dsimp [X]; positivity
  have hnX : (n : ℝ) + 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.add_le_add_right hn 1
  have hX2 : X ≤ (2 : ℝ) ^ L := by
    dsimp [X, L]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (B + 1)
  have hratio : (n : ℝ) * D / (cmgZeta n * (1 / X ^ r)) ≤ (2 : ℝ) ^ (2 + L * (a + r + 3)) := by
    calc
      _ = (n : ℝ) * D * (2 * ((n : ℝ) + 1)) ^ 2 * X ^ r := by
        unfold cmgZeta
        field_simp [hX.ne']
      _ ≤ X * X ^ a * (2 * X) ^ 2 * X ^ r := by
        gcongr
        linarith
      _ = 4 * X ^ (a + r + 3) := by
        rw [pow_add, pow_add]
        ring
      _ ≤ 4 * ((2 : ℝ) ^ L) ^ (a + r + 3) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX.le hX2 _) (by norm_num)
      _ = _ := by rw [pow_add (2 : ℝ) 2, pow_mul]; norm_num
  have hbudget := cmgRoundBudget_le_of_ratio n D (1 / X ^ r) _ hratio
  apply hbudget.trans
  apply max_le_max le_rfl
  have hlam : cmgLambdaNat n ≤ cmgLambdaNat B := by
    unfold cmgLambdaNat
    have hlog := Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1)
    omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlam)

-- Sketch: The degree of each vertex counts a subset of m edges, each of capacity at most W.
-- The sum over A has at most n such terms.
theorem cmg_volume_le (C : CMGContext G c) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ e, c e ≤ W) :
    C.volume C.A ≤ (n : ℝ) * m * W := by
  have hdeg : ∀ v, C.weight v ≤ (m : ℝ) * W := by
    intro v
    unfold CMGContext.weight dW
    split_ifs
    · unfold degIn
      calc
        _ ≤ ∑ e : Fin m, c e := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun e _ _ => (C.cap_pos e).le)
        _ ≤ ∑ _ : Fin m, W := Finset.sum_le_sum (fun e _ => hW e)
        _ = (m : ℝ) * W := by simp [nsmul_eq_mul]
    · positivity
  unfold CMGContext.volume BlockFlow.Gen.CutCoords.cutDemand
  calc
    _ ≤ ∑ v ∈ C.A, (m : ℝ) * W := Finset.sum_le_sum (fun v _ => hdeg v)
    _ ≤ ∑ _ : Fin n, (m : ℝ) * W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

-- Sketch: If n,m and all capacities are at most B+1, the total weight is at most
-- (B+1)³. The preceding bound with a=3 gives the usual O((r+1) log²(B+1)) schedule.
theorem cmgRoundBudget_polylog_cap (C : CMGContext G c) (B r : ℕ)
    (hn : n ≤ B) (hm : m ≤ B) (hc : ∀ e, c e ≤ (B : ℝ) + 1) :
    cmgRoundBudget n (C.volume C.A) (1 / ((B : ℝ) + 1) ^ r) ≤
      max 3 (138240 * cmgLambdaNat B * (2 + Nat.clog 2 (B + 1) * (3 + r + 3))) := by
  apply cmgRoundBudget_polylog n B 3 r (C.volume_nonneg _) hn
  refine (cmg_volume_le C ((B : ℝ) + 1) (by positivity) hc).trans ?_
  have hn' : (n : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ B + 1)
  have hm' : (m : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ B + 1)
  calc
    _ ≤ ((B : ℝ) + 1) * ((B : ℝ) + 1) * ((B : ℝ) + 1) := by gcongr
    _ = _ := by ring

end BlockFlow.Approx
