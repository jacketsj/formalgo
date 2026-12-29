import Trials.Labels
import Bench.Metric

open scoped BigOperators

namespace RoundingTrial

variable {Ω : Type*} [Fintype Ω]

/-- Integrate over independent draws of a finite weighted sample space. -/
def independent (w : Ω → ℚ) : ℕ → (List Ω → ℚ) → ℚ
  | 0, f => f []
  | n + 1, f => ∑ x, w x * independent w n (fun xs => f (x :: xs))

def avoid (hit : Ω → Bool) : List Ω → ℚ
  | [] => 1
  | x :: xs => if hit x then 0 else avoid hit xs

/-- Count the event of exactly one good round with all other rounds avoiding a hit. -/
def uniqueGood (good hit : Ω → Bool) : List Ω → ℚ
  | [] => 0
  | x :: xs => if good x then avoid hit xs else if hit x then 0 else uniqueGood good hit xs

def mass (w : Ω → ℚ) (event : Ω → Bool) : ℚ :=
  ∑ x, if event x then w x else 0

private theorem independent_zero (w : Ω → ℚ) (n : ℕ) :
    independent w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [independent, ih]

theorem avoid_probability (w : Ω → ℚ) (hit : Ω → Bool) (T : ℕ) :
    independent w T (avoid hit) = (mass w (fun x => !hit x)) ^ T := by
  induction T with
  | zero => simp [independent, avoid]
  | succ n ih =>
    rw [pow_succ, mul_comm, mass, Finset.sum_mul]
    simp only [independent]
    apply Finset.sum_congr rfl
    intro x _
    cases h : hit x <;> simp [avoid, h, ih, mass, independent_zero]

theorem unique_probability (w : Ω → ℚ) (good hit : Ω → Bool)
    (subset : ∀ x, good x = true → hit x = true) (T : ℕ) :
    independent w (T + 1) (uniqueGood good hit) =
      (T + 1 : ℚ) * mass w good * (mass w (fun x => !hit x)) ^ T := by
  let g := mass w good
  let a := mass w (fun x => !hit x)
  have step (n : ℕ) :
      independent w (n + 1) (uniqueGood good hit) =
        g * a ^ n + a * independent w n (uniqueGood good hit) := by
    simp only [independent, g, a, mass, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases hg : good x
    · cases hh : hit x <;> simp [uniqueGood, hg, hh, independent_zero]
    · have hh := subset x hg
      simp [uniqueGood, hg, hh, avoid_probability, mass]
  induction T with
  | zero => simp [independent, uniqueGood, avoid, mass]
  | succ n ih =>
    rw [step, ih]
    change g * a ^ (n + 1) + a * ((n + 1 : ℚ) * g * a ^ n) =
      ((n + 1 : ℕ) + 1 : ℚ) * g * a ^ (n + 1)
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private theorem avoids_complement (w : Ω → ℚ) (hit : Ω → Bool)
    (total : ∑ x, w x = 1) : mass w (fun x => !hit x) = 1 - mass w hit := by
  have h : mass w (fun x => !hit x) + mass w hit = 1 := by
    rw [mass, mass, ← Finset.sum_add_distrib, ← total]
    apply Finset.sum_congr rfl
    intro x _
    cases hit x <;> simp
  linarith

/-- Two applications of Bernoulli's inequality give the uniform quarter bound,
including the one-center case with exponent zero. -/
theorem quarter_bound {n : ℕ} (hn : 0 < n) :
    (1 / 4 : ℚ) ≤ (1 - 1 / (n : ℚ)) ^ (n - 1) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  let k := (n - 1) / 2
  let l := (n - 1) - k
  have hk : 2 * k ≤ n := by dsimp [k]; omega
  have hl : 2 * l ≤ n := by dsimp [l, k]; omega
  have split : n - 1 = k + l := by dsimp [k, l]; omega
  have half (m : ℕ) (hm : 2 * m ≤ n) : (1 / 2 : ℚ) ≤ (1 - 1 / (n : ℚ)) ^ m := by
    have hm' : (2 : ℚ) * m ≤ n := by exact_mod_cast hm
    have hfrac : (m : ℚ) / n ≤ 1 / 2 := by
      apply (div_le_iff₀ hnq).mpr
      linarith
    have hsmall : 1 / (n : ℚ) ≤ 1 := (div_le_iff₀ hnq).mpr (by simpa using (show (1 : ℚ) ≤ n by exact_mod_cast hn))
    have hb := one_add_mul_le_pow (a := -(1 / (n : ℚ))) (by linarith) m
    rw [← sub_eq_add_neg] at hb
    calc
      (1 / 2 : ℚ) ≤ 1 + (m : ℚ) * -(1 / (n : ℚ)) := by rw [mul_neg, ← div_eq_mul_one_div]; linarith
      _ ≤ _ := hb
  rw [split, pow_add]
  calc
    (1 / 4 : ℚ) = (1 / 2) * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul (half k hk) (half l hl) (by norm_num) (by linarith [half k hk])

theorem padding_probability (w : Ω → ℚ) (good hit : Ω → Bool)
    (total : ∑ x, w x = 1) (subset : ∀ x, good x = true → hit x = true)
    {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : 0 ≤ q)
    (goodLower : q / n ≤ mass w good) (hitUpper : mass w hit ≤ 1 / n) :
    q / 4 ≤ independent w n (uniqueGood good hit) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnq : (0 : ℚ) < T + 1 := by positivity
  have hg := (div_le_iff₀ hnq).mp (by simpa [Nat.cast_succ] using goodLower)
  have ha : 1 - 1 / ((T : ℚ) + 1) ≤ mass w (fun x => !hit x) := by
    rw [avoids_complement w hit total]
    push_cast at hitUpper
    linarith
  have ha0 : (0 : ℚ) ≤ 1 - 1 / ((T : ℚ) + 1) := by
    have := (div_le_iff₀ hnq).mpr (show (1 : ℚ) ≤ 1 * (T + 1) by linarith [show (0 : ℚ) ≤ T by positivity])
    linarith
  have hp := pow_le_pow_left₀ ha0 ha T
  have hquarter := quarter_bound hn
  push_cast at hquarter
  rw [Nat.succ_eq_add_one, unique_probability w good hit subset]
  simpa [mul_assoc, div_eq_mul_inv] using
    (mul_le_mul (show q ≤ (T + 1 : ℚ) * mass w good by linarith)
      (hquarter.trans hp) (by norm_num : (0 : ℚ) ≤ 1 / 4) (by linarith : 0 ≤ (T + 1 : ℚ) * mass w good))

theorem sparse_miss_probability (w : Ω → ℚ) (good : Ω → Bool) (T : ℕ)
    (total : ∑ x, w x = 1) {n : ℕ}
    (hg : 1 / (n : ℚ) ≤ mass w good) (hg' : mass w good ≤ 1) :
    independent w T (avoid good) ≤ (1 - 1 / (n : ℚ)) ^ T := by
  rw [avoid_probability, avoids_complement w good total]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hg') (sub_le_sub_left hg 1) T

/-- A finite threshold sample is a uniform center paired with a uniform grid point. -/
def gridWeight (n D : ℕ) (_ : Fin n × Fin D) : ℚ := 1 / ((n : ℚ) * D)

private theorem gridTotal {n D : ℕ} (hn : 0 < n) (hD : 0 < D) :
    (∑ z : Fin n × Fin D, gridWeight n D z) = 1 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  simp [gridWeight, Fintype.card_prod]
  field_simp

private theorem gridCut {n D : ℕ} (c : Fin n → ℕ) (hc : ∀ i, c i ≤ D) :
    mass (gridWeight n D) (fun z => decide (z.2.val < c z.1)) =
      (∑ i, (c i : ℚ)) / ((n : ℚ) * D) := by
  classical
  rw [mass, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [decide_eq_true_eq]
  change (∑ t : Fin D, if t.val < c i then 1 / ((n : ℚ) * D) else 0) = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
  congr 1
  by_cases h : c i < D
  · have eq : Finset.univ.filter (fun t : Fin D => t.val < c i) =
        Finset.Iio (⟨c i, h⟩ : Fin D) := by
      ext t
      simp [Fin.lt_def]
    rw [eq, Fin.card_Iio]
  · have eq : c i = D := by have := hc i; omega
    subst eq
    simp [Fin.is_lt]

theorem mass_mono (w : Ω → ℚ) (nonneg : ∀ z, 0 ≤ w z) (a b : Ω → Bool)
    (imp : ∀ z, a z = true → b z = true) : mass w a ≤ mass w b := by
  apply Finset.sum_le_sum
  intro z _
  cases ha : a z
  · cases b z <;> simp [nonneg]
  · simp [imp z ha]

variable {V : Type*} [Fintype V]

/-- A draw captures a point when the sampled threshold is below its y-value.
A hit occurs when this happens at any point in the target ball. -/
noncomputable def gridHit {n D : ℕ} (y : Fin n → V → ℕ) (ball : V → Prop)
    (z : Fin n × Fin D) : Bool := by
  classical
  exact decide (∃ v, ball v ∧ z.2.val < y z.1 v)

theorem grid_padding {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (y : Fin n → V → ℕ) (ball : V → Prop) (j : V) (hj : ball j)
    (x : Fin n → ℕ) (hx : ∀ i, x i ≤ D)
    (consistent : ∀ i v, ball v → y i v ≤ x i)
    {q : ℚ} (hq : 0 ≤ q) (hy : q * D ≤ ∑ i, (y i j : ℚ))
    (budget : ∑ i, (x i : ℚ) ≤ D) :
    q / 4 ≤ independent (gridWeight n D) n
      (uniqueGood (fun z => decide (z.2.val < y z.1 j)) (gridHit y ball)) := by
  classical
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  refine padding_probability _ _ _ (gridTotal hn hD) ?_ hn hq ?_ ?_
  · intro z hz
    exact by simpa [gridHit] using (show ∃ v, ball v ∧ z.2.val < y z.1 v from ⟨j, hj, of_decide_eq_true hz⟩)
  · rw [gridCut _ (fun i => (consistent i j hj).trans (hx i))]
    calc
      q / (n : ℚ) = (q * D) / ((n : ℚ) * D) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hy (by positivity)
  · calc
      _ ≤ mass (gridWeight n D) (fun z => decide (z.2.val < x z.1)) := by
        apply mass_mono _ (fun _ => by unfold gridWeight; positivity)
        intro z hz
        obtain ⟨v, hv, ht⟩ : ∃ v, ball v ∧ z.2.val < y z.1 v := by simpa [gridHit] using hz
        exact decide_eq_true (ht.trans_le (consistent z.1 v hv))
      _ = _ := gridCut x hx
      _ ≤ (D : ℚ) / ((n : ℚ) * D) := div_le_div_of_nonneg_right budget (by positivity)
      _ = 1 / (n : ℚ) := by field_simp

/-- Initially assign each point the center of the first draw that captures it. -/
def firstCenter {n D : ℕ} (y : Fin n → V → ℕ) (v : V) : List (Fin n × Fin D) → Option (Fin n)
  | [] => none
  | z :: zs => if z.2.val < y z.1 v then some z.1 else firstCenter y v zs

private theorem avoid_unassigned {n D : ℕ} (y : Fin n → V → ℕ) (ball : V → Prop)
    (zs : List (Fin n × Fin D)) (h : avoid (gridHit y ball) zs = 1) :
    ∀ v, ball v → firstCenter y v zs = none := by
  classical
  induction zs with
  | nil => simp [firstCenter]
  | cons z zs ih =>
    cases hh : gridHit y ball z
    · have noHit : ¬ ∃ v, ball v ∧ z.2.val < y z.1 v := by simpa [gridHit] using hh
      intro v hv
      have nc : ¬ z.2.val < y z.1 v := fun hc => noHit ⟨v, hv, hc⟩
      exact by simpa [firstCenter, nc] using ih (by simpa [avoid, hh] using h) v hv
    · simp [avoid, hh] at h

theorem unique_good_center {n D : ℕ} (y : Fin n → V → ℕ) (ball : V → Prop)
    (j : V) (zs : List (Fin n × Fin D))
    (h : uniqueGood (fun z => decide (z.2.val < y z.1 j)) (gridHit y ball) zs = 1) :
    ∃ i, firstCenter y j zs = some i ∧
      ∀ v i', ball v → firstCenter y v zs = some i' → i' = i := by
  classical
  induction zs with
  | nil => simp [uniqueGood] at h
  | cons z zs ih =>
    by_cases hg : z.2.val < y z.1 j
    · have ha : avoid (gridHit y ball) zs = 1 := by simpa [uniqueGood, hg] using h
      refine ⟨z.1, by simp [firstCenter, hg], ?_⟩
      intro v i' hv heq
      by_cases hc : z.2.val < y z.1 v
      · simpa [firstCenter, hc, eq_comm] using heq
      · simp [firstCenter, hc, avoid_unassigned y ball zs ha v hv] at heq
    · cases hh : gridHit y ball z
      · have noHit : ¬ ∃ v, ball v ∧ z.2.val < y z.1 v := by simpa [gridHit] using hh
        obtain ⟨i, hi, hrest⟩ := ih (by simpa [uniqueGood, hg, hh] using h)
        refine ⟨i, by simpa [firstCenter, hg] using hi, ?_⟩
        intro v i' hv heq
        have hc : ¬ z.2.val < y z.1 v := fun hcap => noHit ⟨v, hv, hcap⟩
        exact hrest v i' hv (by simpa [firstCenter, hc] using heq)
      · simp [uniqueGood, hg, hh] at h

theorem grid_sparse_miss {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (c : Fin n → ℕ) (hc : ∀ i, c i ≤ D) (cover : (D : ℚ) ≤ ∑ i, (c i : ℚ))
    (T : ℕ) :
    independent (gridWeight n D) T (avoid (fun z => decide (z.2.val < c z.1))) ≤
      (1 - 1 / (n : ℚ)) ^ T := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  apply sparse_miss_probability _ _ _ (gridTotal hn hD)
  · rw [gridCut c hc]
    calc
      1 / (n : ℚ) = (D : ℚ) / ((n : ℚ) * D) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right cover (by positivity)
  · calc
      _ ≤ mass (gridWeight n D) (fun _ => true) :=
        mass_mono _ (fun _ => by unfold gridWeight; positivity) _ _ (by simp)
      _ = 1 := by simpa [mass] using gridTotal hn hD

theorem independent_mono (w : Ω → ℚ) (nonneg : ∀ z, 0 ≤ w z)
    (T : ℕ) {f g : List Ω → ℚ} (compare : ∀ zs, f zs ≤ g zs) :
    independent w T f ≤ independent w T g := by
  induction T generalizing f g with
  | zero => exact compare []
  | succ T ih =>
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left (ih (fun zs => compare (z :: zs))) (nonneg z)

omit [Fintype Ω] in
private theorem avoid_binary (hit : Ω → Bool) (zs : List Ω) :
    avoid hit zs = 0 ∨ avoid hit zs = 1 := by
  induction zs with
  | nil => exact Or.inr rfl
  | cons z zs ih => cases h : hit z <;> simp [avoid, h, ih]

omit [Fintype Ω] in
private theorem unique_binary (good hit : Ω → Bool) (zs : List Ω) :
    uniqueGood good hit zs = 0 ∨ uniqueGood good hit zs = 1 := by
  induction zs with
  | nil => exact Or.inl rfl
  | cons z zs ih =>
    cases hg : good z <;> cases hh : hit z <;> simp [uniqueGood, hg, hh, ih, avoid_binary]

open Classical in
/-- The probability of being a core under the first-capture assignment. -/
theorem metric_core_probability {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r : ℚ) (j : Fin n) (hj : d j j ≤ r)
    (y : Fin n → Fin n → ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i ≤ D)
    (consistent : ∀ i v, d j v ≤ r → y i v ≤ x i)
    {q : ℚ} (hq : 0 ≤ q) (hy : q * D ≤ ∑ i, (y i j : ℚ))
    (budget : ∑ i, (x i : ℚ) ≤ D) :
    q / 4 ≤ independent (gridWeight n D) n (fun zs =>
      if ∃ i, MetricTrial.Core d r (fun v => firstCenter y v zs) i j then 1 else 0) := by
  classical
  refine (grid_padding hn hD y (fun v => d j v ≤ r) j hj x hx consistent hq hy budget).trans ?_
  apply independent_mono _ (fun _ => by unfold gridWeight; positivity)
  intro zs
  rcases unique_binary (fun z => decide (z.2.val < y z.1 j))
      (gridHit y (fun v => d j v ≤ r)) zs with h | h
  · rw [h]
    split <;> norm_num
  · obtain ⟨i, hi, hball⟩ := unique_good_center y (fun v => d j v ≤ r) j zs h
    have core : MetricTrial.Core d r (fun v => firstCenter y v zs) i j :=
      ⟨hi, fun v i' hv ha => hball v i' hv ha⟩
    rw [h, if_pos ⟨i, core⟩]

end RoundingTrial
