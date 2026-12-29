import Engine.Estimator
import Applications.Rounding

open scoped BigOperators

namespace EstimatorClient

open Engine.Independent Workshop.Moment RoundingClient

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def missFactor (hit : Ω → Bool) (x : Ω) : ℚ := if hit x then 0 else 1

def loadFactor (load : Ω → Bool) (x : Ω) : ℚ := if load x then 2 else 1

def mean (d : Law Ω) (f : Ω → ℚ) : ℚ := ∑ x, d.mass x * f x

def term (d : Law Ω) (f : Ω → ℚ) (scale : ℚ) (pref : List Ω) (T : ℕ) : ℚ :=
  scale * (pref.map f).prod * mean d f ^ T

/-- Closed-form remaining miss and load charges. -/
def estimate (d : Law Ω) (hit load : I → Ω → Bool) (B : ℕ)
    (pref : List Ω) (T : ℕ) : ℚ :=
  ∑ i, (term d (missFactor (hit i)) 1 pref T +
    term d (loadFactor (load i)) (1 / 2 ^ (B+1)) pref T)

private theorem term_step (d : Law Ω) (f : Ω → ℚ) (scale : ℚ)
    (pref : List Ω) (T : ℕ) :
    (∑ x, d.mass x * term d f scale (x :: pref) T) = term d f scale pref (T+1) := by
  calc
    _ = ∑ x, (d.mass x * f x) * (scale * (pref.map f).prod * mean d f ^ T) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [term, List.map_cons, List.prod_cons]
      ring
    _ = _ := by rw [← Finset.sum_mul]; simp only [term, mean, pow_succ]; ring

theorem estimate_step (d : Law Ω) (hit load : I → Ω → Bool) (B : ℕ)
    (pref : List Ω) (T : ℕ) :
    (∑ x, d.mass x * estimate d hit load B (x :: pref) T) =
      estimate d hit load B pref (T+1) := by
  simp only [estimate, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_add, Finset.sum_add_distrib, term_step]

private theorem miss_mean (d : Law Ω) (p : Ω → Bool) :
    mean d (missFactor p) = 1 - hitProbability d p := by
  unfold mean hitProbability
  rw [← d.total, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : p x <;> simp [missFactor, h, d.total]

private theorem load_mean (d : Law Ω) (p : Ω → Bool) :
    mean d (loadFactor p) = 1 + hitProbability d p := by
  unfold mean hitProbability
  rw [← d.total, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : p x <;> simp [loadFactor, h, d.total]; ring

omit [Fintype Ω] in
private theorem miss_prod (p : Ω → Bool) (xs : List Ω) :
    (xs.map (missFactor p)).prod = if hits p xs = 0 then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [missFactor, hits, h, ih]

omit [Fintype Ω] in
private theorem load_prod (p : Ω → Bool) (xs : List Ω) :
    (xs.map (loadFactor p)).prod = (2 : ℚ) ^ hits p xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [loadFactor, hits, h, ih, pow_succ']

theorem estimate_initial (d : Law Ω) (hit load : I → Ω → Bool) (B T : ℕ) :
    estimate d hit load B [] T = ∑ i, ((1 - hitProbability d (hit i)) ^ T +
      (1 + hitProbability d (load i)) ^ T / 2 ^ (B+1)) := by
  simp [estimate, term, miss_mean, load_mean, div_eq_mul_inv, mul_comm]

theorem estimate_terminal (d : Law Ω) (hit load : I → Ω → Bool) (B : ℕ)
    (xs : List Ω) (h : estimate d hit load B xs 0 < 1) :
    ∀ i, 1 ≤ hits (hit i) xs ∧ hits (load i) xs ≤ B := by
  have he : estimate d hit load B xs 0 =
      ∑ i, ((if hits (hit i) xs = 0 then (1 : ℚ) else 0) +
        2 ^ hits (load i) xs / 2 ^ (B+1)) := by
    simp [estimate, term, miss_prod, load_prod, div_eq_mul_inv, mul_comm]
  rw [he] at h
  intro i
  have single : ((if hits (hit i) xs = 0 then (1 : ℚ) else 0) +
      2 ^ hits (load i) xs / 2 ^ (B+1)) < 1 :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun j =>
      (if hits (hit j) xs = 0 then (1 : ℚ) else 0) + 2 ^ hits (load j) xs / 2 ^ (B+1))
      (fun j _ => by split <;> positivity) (Finset.mem_univ i)).trans_lt h
  have miss : hits (hit i) xs ≠ 0 := by
    intro hz
    have hpos : (0 : ℚ) ≤ 2 ^ hits (load i) xs / 2 ^ (B+1) := by positivity
    simp only [hz, if_true] at single
    linarith
  refine ⟨by omega, ?_⟩
  by_contra! hOver
  have growth : (2 : ℚ) ^ (B+1) ≤ 2 ^ hits (load i) xs :=
    pow_le_pow_right₀ (by norm_num) hOver
  simp only [miss, if_false, zero_add] at single
  exact (not_lt_of_ge ((le_div_iff₀ (by positivity)).mpr (by simpa using growth))) single

def sample (d : Law Ω) (hit load : I → Ω → Bool) (a : Ω) (as : List Ω)
    (n : ℕ) (K : ℚ) : List Ω :=
  Engine.Estimator.select (estimate d hit load (loadBound n K)) a as (draws n) []

theorem sample_spec {n : ℕ} (hn : 0 < n) (size : Fintype.card I = n)
    {K : ℚ} (hK : 0 ≤ K) (d : Law Ω) (hit load : I → Ω → Bool)
    (lower : ∀ i, 1 / (n : ℚ) ≤ hitProbability d (hit i))
    (upper : ∀ i, hitProbability d (load i) ≤ K / (n : ℚ))
    (a : Ω) (as : List Ω) (enumerates : ∀ x, x ∈ a :: as) :
    (sample d hit load a as n K).length = draws n ∧
      ∀ i, 1 ≤ hits (hit i) (sample d hit load a as n K) ∧
        hits (load i) (sample d hit load a as n K) ≤ loadBound n K := by
  have p0 (p : Ω → Bool) : 0 ≤ hitProbability d p := by
    apply Finset.sum_nonneg
    intro x _
    cases p x <;> simp [d.nonneg]
  have p1 (p : Ω → Bool) : hitProbability d p ≤ 1 := by
    rw [← d.total]
    apply Finset.sum_le_sum
    intro x _
    cases p x <;> simp [d.nonneg]
  have init : estimate d hit load (loadBound n K) [] (draws n) < 1 := by
    rw [estimate_initial]
    refine lt_of_le_of_lt (b := ∑ _ : I, ((1 - 1 / (n : ℚ)) ^ draws n +
      (1 + K / (n : ℚ)) ^ draws n / 2 ^ (loadBound n K + 1))) (Finset.sum_le_sum ?_) ?_
    · intro i _
      exact add_le_add
        (pow_le_pow_left₀ (sub_nonneg.mpr (p1 (hit i))) (sub_le_sub_left (lower i) 1) _)
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by linarith [p0 (load i)]) (by linarith [upper i]) _) (by positivity))
    · simpa only [Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul] using explicit_failure hn hK
  obtain ⟨hlen, hlast⟩ := Engine.Estimator.select_spec d
    (estimate d hit load (loadBound n K)) a as enumerates
    (fun pref T => (estimate_step d hit load (loadBound n K) pref T).le) (draws n) []
  exact ⟨by simpa [sample] using hlen, estimate_terminal d hit load _ _ (hlast.trans_lt init)⟩

end EstimatorClient
