import Engine.Conditional
import Bench.Cover
import Bench.Padding
import Workshop.Simultaneous
import Mathlib.Data.List.MinMax

open scoped BigOperators

namespace RoundingClient

/-- Sampling blocks of size n need only this many repetitions. -/
def blocks (n : ℕ) : ℕ := Nat.log 2 n + 2

def draws (n : ℕ) : ℕ := n * blocks n

/-- Twice the rounded expected load plus a logarithmic additive allowance. -/
def loadBound (n : ℕ) (K : ℚ) : ℕ := 2 * ⌈K * (blocks n : ℚ)⌉₊ + blocks n

private theorem pow_le_exp (u : ℝ) (T : ℕ) (h : 0 ≤ 1 + u) :
    (1 + u) ^ T ≤ Real.exp ((T : ℝ) * u) := by
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ h
  simpa [add_comm] using Real.add_one_le_exp u

theorem explicit_failure {n : ℕ} (hn : 0 < n) {K : ℚ} (hK : 0 ≤ K) :
    (n : ℚ) * ((1 - 1 / (n : ℚ)) ^ draws n +
      (1 + K / (n : ℚ)) ^ draws n / 2 ^ (loadBound n K + 1)) < 1 := by
  let L := blocks n
  let C := ⌈K * (L : ℚ)⌉₊
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKR : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hceil : (K : ℝ) * L ≤ (C : ℝ) := by
    exact_mod_cast (Nat.le_ceil (K * (L : ℚ)))
  have hL : (0 : ℝ) ≤ L := by positivity
  have hC : (0 : ℝ) ≤ C := by positivity
  have logLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have logUpper : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hm : (1 - 1 / (n : ℝ)) ^ draws n ≤ 1 / 2 ^ L := by
    have hb : (0 : ℝ) ≤ 1 + -(1 / (n : ℝ)) := by
      have := (div_le_iff₀ hnR).mpr (show (1 : ℝ) ≤ 1 * n by simpa)
      linarith
    have he : (draws n : ℝ) * -(1 / (n : ℝ)) = -(L : ℝ) := by
      change ((n * L : ℕ) : ℝ) * -(1 / (n : ℝ)) = _
      push_cast
      field_simp
    have hpow := pow_le_exp (-(1 / (n : ℝ))) (draws n) hb
    rw [he, ← sub_eq_add_neg] at hpow
    refine hpow.trans ?_
    rw [one_div, ← Real.exp_log (show 0 < (2 : ℝ) ^ L by positivity), ← Real.exp_neg,
      Real.log_pow]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left logUpper hL])
  have ho : (1 + (K : ℝ) / (n : ℝ)) ^ draws n / 2 ^ (loadBound n K + 1) ≤ 1 / 2 ^ L := by
    have he : (draws n : ℝ) * ((K : ℝ) / (n : ℝ)) = (K : ℝ) * L := by
      change ((n * L : ℕ) : ℝ) * ((K : ℝ) / (n : ℝ)) = _
      push_cast
      field_simp
    have hpow := pow_le_exp ((K : ℝ) / (n : ℝ)) (draws n) (by positivity)
    rw [he] at hpow
    have upper : Real.exp ((K : ℝ) * L) ≤ 2 ^ (2 * C) := by
      rw [← Real.exp_log (show 0 < (2 : ℝ) ^ (2 * C) by positivity), Real.log_pow]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left logLower hC]
    have hden : (0 : ℝ) < 2 ^ (loadBound n K + 1) := by positivity
    refine (div_le_iff₀ hden).mpr ((hpow.trans upper).trans ?_)
    have ht : loadBound n K + 1 = L + (2 * C + 1) := by
      change 2 * C + L + 1 = _
      omega
    rw [ht, pow_add, one_div, inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ L ≠ 0),
      pow_succ]
    linarith [show (0 : ℝ) ≤ 2 ^ (2 * C) by positivity]
  have hcard : (2 : ℝ) * n < 2 ^ L := by
    have hbase : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hnat : 2 * n < 2 ^ L := by
      change 2 * n < 2 ^ (Nat.log 2 n + 1 + 1)
      rw [pow_succ, mul_comm 2 n]
      omega
    exact_mod_cast hnat
  have hreal : (n : ℝ) * ((1 - 1 / (n : ℝ)) ^ draws n +
      (1 + (K : ℝ) / (n : ℝ)) ^ draws n / 2 ^ (loadBound n K + 1)) < 1 := by
    calc
      _ ≤ (n : ℝ) * (1 / 2 ^ L + 1 / 2 ^ L) :=
        mul_le_mul_of_nonneg_left (add_le_add hm ho) hnR.le
      _ = (2 * n : ℝ) / 2 ^ L := by ring
      _ < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using hcard)
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact hreal

theorem loadBound_le (n : ℕ) {K : ℚ} (hK : 1 ≤ K) :
    (loadBound n K : ℚ) ≤ 3 * K * blocks n + 2 := by
  have hceil : (⌈K * (blocks n : ℚ)⌉₊ : ℚ) ≤ K * blocks n + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by positivity))).le
  have hs := mul_le_mul_of_nonneg_right hK (show (0 : ℚ) ≤ blocks n by positivity)
  unfold loadBound
  push_cast
  linarith

/-- Integer-grid fractional cover data yield an explicit logarithmic-overlap
sparse cover with the same radius and all balls covered. -/
theorem grid_cover {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r Δ K : ℚ) (hK : 0 ≤ K)
    (x y : Fin n → Fin n → ℕ)
    (hx : ∀ i v, x i v ≤ D) (hy : ∀ i j, y i j ≤ D)
    (consistent : ∀ i j v, d j v ≤ r → y i j ≤ x i v)
    (support : ∀ i v, 0 < x i v → d i v ≤ Δ)
    (budget : ∀ v, (∑ i, (x i v : ℚ)) ≤ K * D)
    (cover : ∀ j, (D : ℚ) ≤ ∑ i, (y i j : ℚ)) :
    ∃ clusters : Fin n → Finset (Fin n),
      (∀ i v, v ∈ clusters i → d i v ≤ Δ) ∧
      (∀ j, ∃ i, ∀ v, d j v ≤ r → v ∈ clusters i) ∧
      ∀ v, (Finset.univ.filter (fun i => v ∈ clusters i)).card ≤ loadBound n K :=
  CoverTrial.sparse_cover_grid hn hD d r Δ K (draws n) (loadBound n K)
    x y hx hy consistent support budget cover (explicit_failure hn hK)


open Engine.Independent Workshop.Moment

section Simultaneous

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

private theorem probability_nonneg (d : Law Ω) (p : Ω → Bool) : 0 ≤ hitProbability d p := by
  apply Finset.sum_nonneg
  intro x _
  cases p x <;> simp [d.nonneg]

private theorem probability_le_one (d : Law Ω) (p : Ω → Bool) : hitProbability d p ≤ 1 := by
  rw [← d.total]
  apply Finset.sum_le_sum
  intro x _
  cases p x <;> simp [d.nonneg]

private theorem simultaneous_bound {n : ℕ} (hn : 0 < n) (size : Fintype.card I = n)
    {K : ℚ} (hK : 0 ≤ K) (d : Law Ω) (hit load : I → Ω → Bool)
    (lower : ∀ i, 1 / (n : ℚ) ≤ hitProbability d (hit i))
    (upper : ∀ i, hitProbability d (load i) ≤ K / (n : ℚ)) :
    (∑ i, ((1 - hitProbability d (hit i)) ^ draws n +
      (1 + hitProbability d (load i)) ^ draws n / 2 ^ (loadBound n K + 1))) < 1 := by
  refine lt_of_le_of_lt (b := ∑ _ : I, ((1 - 1 / (n : ℚ)) ^ draws n +
      (1 + K / (n : ℚ)) ^ draws n / 2 ^ (loadBound n K + 1))) (Finset.sum_le_sum ?_) ?_
  · intro i _
    exact add_le_add
      (pow_le_pow_left₀ (sub_nonneg.mpr (probability_le_one d (hit i)))
        (sub_le_sub_left (lower i) 1) _)
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by linarith [probability_nonneg d (load i)])
          (by linarith [upper i]) _) (by positivity))
  · simpa only [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul] using explicit_failure hn hK

/-- Uniform pointwise probability bounds suffice for simultaneous coverage
and bounded load with the explicit sample size. -/
theorem simultaneous {n : ℕ} (hn : 0 < n) (size : Fintype.card I = n)
    {K : ℚ} (hK : 0 ≤ K) (d : Law Ω) (hit load : I → Ω → Bool)
    (lower : ∀ i, 1 / (n : ℚ) ≤ hitProbability d (hit i))
    (upper : ∀ i, hitProbability d (load i) ≤ K / (n : ℚ)) :
    ∃ xs : List Ω, xs.length = draws n ∧
      ∀ i, 1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ loadBound n K := by
  exact Workshop.Simultaneous.exists_simultaneous d hit load (draws n) (loadBound n K)
    (simultaneous_bound hn size hK d hit load lower upper)

omit [Fintype Ω] in
private theorem miss_indicator (event : Ω → Bool) (xs : List Ω) :
    (xs.map fun x => if event x then (0 : ℚ) else 1).prod =
      if hits event xs = 0 then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    cases hz : event z <;> simp [hits, hz, ih]

def charge (hit load : I → Ω → Bool) (B : ℕ) (xs : List Ω) : ℚ :=
  ∑ i, ((xs.map fun x => if hit i x then (0 : ℚ) else 1).prod +
    if B < hits (load i) xs then 1 else 0)

theorem deterministic_simultaneous {n : ℕ} (hn : 0 < n) (size : Fintype.card I = n)
    {K : ℚ} (hK : 0 ≤ K) (d : Law Ω) (hit load : I → Ω → Bool)
    (lower : ∀ i, 1 / (n : ℚ) ≤ hitProbability d (hit i))
    (upper : ∀ i, hitProbability d (load i) ≤ K / (n : ℚ))
    (a : Ω) (as : List Ω) (enumerates : ∀ x, x ∈ a :: as) :
    let xs := select d a as (draws n) (charge hit load (loadBound n K))
    xs.length = draws n ∧ ∀ i, 1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ loadBound n K := by
  let B := loadBound n K
  let xs := select d a as (draws n) (charge hit load B)
  have avg : d.average (draws n) (charge hit load B) < 1 := by
    unfold charge
    rw [d.average_sum]
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (simultaneous_bound hn size hK d hit load lower upper)
    intro i _
    rw [d.average_add, d.average_prod]
    have eq : (∑ x, d.mass x * (if hit i x then 0 else 1)) = 1 - hitProbability d (hit i) := by
      rw [hitProbability, ← d.total, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      cases hit i x <;> simp [d.total]
    rw [eq]
    exact add_le_add le_rfl (tail_le d (load i) (draws n) B)
  obtain ⟨hlen, hle⟩ := select_spec d a as enumerates (draws n) (charge hit load B)
  refine ⟨hlen, ?_⟩
  intro i
  by_contra bad
  change ¬(1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ B) at bad
  have single : (1 : ℚ) ≤
      (xs.map fun x => if hit i x then (0 : ℚ) else 1).prod +
      if B < hits (load i) xs then 1 else 0 := by
    rw [miss_indicator]
    by_cases hi : hits (hit i) xs = 0
    · simp only [hi, if_true, le_add_iff_nonneg_right]
      split <;> norm_num
    · have ho : B < hits (load i) xs := by
        by_contra! h
        exact bad ⟨by omega, h⟩
      simp [hi, ho]
  have sum := Finset.single_le_sum (s := (Finset.univ : Finset I))
    (f := fun i => (xs.map fun x => if hit i x then (0 : ℚ) else 1).prod +
      if B < hits (load i) xs then 1 else 0) (fun j _ => by
      rw [miss_indicator]
      split <;> split <;> norm_num) (Finset.mem_univ i)
  exact (not_le_of_gt (hle.trans_lt avg)) (single.trans sum)

end Simultaneous

end RoundingClient
