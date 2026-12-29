import Bench.Rounding

open scoped BigOperators

namespace CoverTrial

open RoundingTrial

variable {Ω : Type*} [Fintype Ω]

private theorem total_grid {n D : ℕ} (hn : 0 < n) (hD : 0 < D) :
    (∑ z : Fin n × Fin D, gridWeight n D z) = 1 := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  simp [gridWeight, Fintype.card_prod]
  field_simp

private theorem grid_mass {n D : ℕ} (c : Fin n → ℕ) (hc : ∀ i, c i ≤ D) :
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

private theorem expect_const (w : Ω → ℚ) (total : ∑ z, w z = 1)
    (T : ℕ) (c : ℚ) : independent w T (fun _ => c) = c := by
  induction T with
  | zero => rfl
  | succ T ih => simp [independent, ih, ← Finset.sum_mul, total]

private theorem expect_scale (w : Ω → ℚ) (T : ℕ) (c : ℚ) (f : List Ω → ℚ) :
    independent w T (fun zs => c * f zs) = c * independent w T f := by
  induction T generalizing f with
  | zero => rfl
  | succ T ih =>
    simp only [independent, ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring

private theorem expect_add (w : Ω → ℚ) (T : ℕ) (f g : List Ω → ℚ) :
    independent w T (fun zs => f zs + g zs) = independent w T f + independent w T g := by
  induction T generalizing f g with
  | zero => rfl
  | succ T ih => simp [independent, ih, mul_add, Finset.sum_add_distrib]

private theorem expect_sum {I : Type*} (w : Ω → ℚ) (T : ℕ)
    (total : ∑ z, w z = 1) (s : Finset I) (f : I → List Ω → ℚ) :
    independent w T (fun zs => ∑ i ∈ s, f i zs) = ∑ i ∈ s, independent w T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact expect_const w total T 0
  | @insert i s hi ih => simp [Finset.sum_insert hi, expect_add, ih]

private theorem expect_mono_length (w : Ω → ℚ) (nonneg : ∀ z, 0 ≤ w z)
    (T : ℕ) {f g : List Ω → ℚ} (compare : ∀ zs, zs.length = T → f zs ≤ g zs) :
    independent w T f ≤ independent w T g := by
  induction T generalizing f g with
  | zero => exact compare [] rfl
  | succ T ih =>
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_left
      (ih (fun zs h => compare (z :: zs) (by simp [h]))) (nonneg z)

private def hits (event : Ω → Bool) : List Ω → ℕ
  | [] => 0
  | z :: zs => (if event z then 1 else 0) + hits event zs

theorem moment (w : Ω → ℚ) (total : ∑ z, w z = 1) (event : Ω → Bool) (T : ℕ) :
    independent w T (fun zs => (2 : ℚ) ^ hits event zs) = (1 + mass w event) ^ T := by
  induction T with
  | zero => simp [independent, hits]
  | succ T ih =>
    have heq : 1 + mass w event = ∑ z, (w z + if event z then w z else 0) := by
      rw [Finset.sum_add_distrib, total, mass]
    rw [pow_succ, mul_comm, heq, Finset.sum_mul, ← heq]
    simp only [independent]
    apply Finset.sum_congr rfl
    intro z _
    cases h : event z
    · simp [hits, h, ih]
    · simp [hits, h, pow_add, expect_scale, ih]
      ring

omit [Fintype Ω] in
private theorem avoid_nonneg (hit : Ω → Bool) (zs : List Ω) : 0 ≤ avoid hit zs := by
  induction zs with
  | nil => norm_num [avoid]
  | cons z zs ih =>
    cases h : hit z <;> simp [avoid, h, ih]

omit [Fintype Ω] in
private theorem avoid_eq_one (hit : Ω → Bool) (zs : List Ω)
    (h : ∀ z ∈ zs, hit z ≠ true) : avoid hit zs = 1 := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have hz : hit z = false := Bool.eq_false_iff.mpr (h z (by simp))
    simp [avoid, hz, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

open Classical in
/-- One explicit choice of parameters satisfies the conclusion whenever the
sum of the ball failure and overlap failure bounds is below one. -/
theorem sparse_cover_grid {n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    (d : Fin n → Fin n → ℚ) (r Δ K : ℚ) (T B : ℕ)
    (x y : Fin n → Fin n → ℕ)
    (hx : ∀ i v, x i v ≤ D)
    (hy : ∀ i j, y i j ≤ D)
    (consistent : ∀ i j v, d j v ≤ r → y i j ≤ x i v)
    (support : ∀ i v, 0 < x i v → d i v ≤ Δ)
    (budget : ∀ v, (∑ i, (x i v : ℚ)) ≤ K * D)
    (cover : ∀ j, (D : ℚ) ≤ ∑ i, (y i j : ℚ))
    (failure : (n : ℚ) * ((1 - 1 / (n : ℚ)) ^ T +
      (1 + K / (n : ℚ)) ^ T / 2 ^ (B + 1)) < 1) :
    ∃ clusters : Fin n → Finset (Fin n),
      (∀ i v, v ∈ clusters i → d i v ≤ Δ) ∧
      (∀ j, ∃ i, ∀ v, d j v ≤ r → v ∈ clusters i) ∧
      ∀ v, (Finset.univ.filter (fun i => v ∈ clusters i)).card ≤ B := by
  classical
  let w := gridWeight n D
  let xHit (v : Fin n) (z : Fin n × Fin D) := decide (z.2.val < x z.1 v)
  let yHit (j : Fin n) (z : Fin n × Fin D) := decide (z.2.val < y z.1 j)
  let bad (v : Fin n) (zs : List (Fin n × Fin D)) : ℚ :=
    if B < hits (xHit v) zs then 1 else 0
  have nonneg (z) : 0 ≤ w z := by dsimp [w, gridWeight]; positivity
  have total := total_grid hn hD
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have overlap (v : Fin n) :
      independent w T (bad v) ≤ (1 + K / (n : ℚ)) ^ T / 2 ^ (B + 1) := by
    have p0 : 0 ≤ mass w (xHit v) := by
      apply Finset.sum_nonneg
      intro z _
      split
      · exact nonneg z
      · exact le_rfl
    have p : mass w (xHit v) ≤ K / (n : ℚ) := by
      rw [grid_mass _ (fun i => hx i v)]
      calc
        _ ≤ (K * D) / ((n : ℚ) * D) := div_le_div_of_nonneg_right (budget v) (by positivity)
        _ = _ := by field_simp
    have markov (zs) : bad v zs ≤ (1 / (2 : ℚ) ^ (B + 1)) * 2 ^ hits (xHit v) zs := by
      by_cases h : B < hits (xHit v) zs
      · have power : (2 : ℚ) ^ (B + 1) ≤ 2 ^ hits (xHit v) zs :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [bad, if_pos h, one_div, ← div_eq_inv_mul]
        exact (le_div_iff₀ (by positivity)).mpr (by simpa using power)
      · simp [bad, h]
    calc
      _ ≤ independent w T (fun zs => (1 / (2 : ℚ) ^ (B + 1)) * 2 ^ hits (xHit v) zs) :=
        independent_mono w nonneg T markov
      _ ≤ _ := by
        rw [expect_scale, moment w total]
        have hp := pow_le_pow_left₀ (show 0 ≤ 1 + mass w (xHit v) by linarith)
          (show 1 + mass w (xHit v) ≤ 1 + K / (n : ℚ) by linarith) T
        simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1 / (2 : ℚ) ^ (B + 1))
  have miss (j : Fin n) := grid_sparse_miss hn hD (fun i => y i j) (fun i => hy i j) (cover j) T
  have good : ∃ zs : List (Fin n × Fin D),
      zs.length = T ∧ (∀ j, ∃ z ∈ zs, yHit j z = true) ∧ ∀ v, hits (xHit v) zs ≤ B := by
    by_contra no
    have lower (zs) (length : List.length zs = T) : (1 : ℚ) ≤ (∑ j, avoid (yHit j) zs) + ∑ v, bad v zs := by
      by_cases h : ∀ j, ∃ z ∈ zs, yHit j z = true
      · have hv : ∃ v, B < hits (xHit v) zs := by
          by_contra nh
          exact no ⟨zs, length, h, fun v => Nat.le_of_not_gt (fun hh => nh ⟨v, hh⟩)⟩
        obtain ⟨v, hv⟩ := hv
        have h₁ : (1 : ℚ) ≤ ∑ u, bad u zs := by
          simpa [bad, hv] using Finset.single_le_sum
            (f := fun u => bad u zs) (fun i _ => by unfold bad; split <;> positivity) (Finset.mem_univ v)
        have h₂ : 0 ≤ ∑ j, avoid (yHit j) zs :=
          Finset.sum_nonneg fun j _ => avoid_nonneg (yHit j) zs
        linarith
      · push Not at h
        obtain ⟨j, hj⟩ := h
        have hm := avoid_eq_one (yHit j) zs hj
        have h₁ : (1 : ℚ) ≤ ∑ i, avoid (yHit i) zs := by
          rw [← hm]
          exact Finset.single_le_sum (fun i _ => avoid_nonneg (yHit i) zs) (Finset.mem_univ j)
        have h₂ : 0 ≤ ∑ v, bad v zs := Finset.sum_nonneg fun v _ => by
          unfold bad
          split <;> positivity
        linarith
    have le := expect_mono_length w nonneg T lower
    rw [expect_const w total, expect_add, expect_sum w T total, expect_sum w T total] at le
    have bound₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ => miss j
    have bound₂ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun v _ => overlap v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bound₁ bound₂
    rw [mul_add] at failure
    linarith
  obtain ⟨zs, _, allBalls, allVertices⟩ := good
  let chosen (seq : List (Fin n × Fin D)) (v : Fin n) : Finset (Fin n) :=
    (seq.filter (xHit v)).toFinset.image Prod.fst
  have card (seq : List (Fin n × Fin D)) (v : Fin n) :
      (chosen seq v).card ≤ hits (xHit v) seq := by
    calc
      _ ≤ ((seq.filter (xHit v)).toFinset).card := Finset.card_image_le
      _ ≤ (seq.filter (xHit v)).length := List.toFinset_card_le _
      _ = _ := by
        induction seq with
        | nil => rfl
        | cons z seq ih => cases h : xHit v z <;> simp [hits, h, ih, Nat.add_comm]
  let clusters (i : Fin n) := Finset.univ.filter (fun v => i ∈ chosen zs v)
  have member (i v : Fin n) : v ∈ clusters i ↔ i ∈ chosen zs v := by simp [clusters]
  refine ⟨clusters, ?_, ?_, ?_⟩
  · intro i v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ((member i v).mp hv)
    have capture : z.2.val < x z.1 v := by simpa [xHit] using (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
    exact support z.1 v (by omega)
  · intro j
    obtain ⟨z, hz, hcap⟩ := allBalls j
    have hycap : z.2.val < y z.1 j := of_decide_eq_true hcap
    refine ⟨z.1, fun v hv => (member _ _).mpr ?_⟩
    exact Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hz, decide_eq_true (hycap.trans_le (consistent _ _ _ hv))⟩), rfl⟩
  · intro v
    have eq : Finset.univ.filter (fun i => v ∈ clusters i) = chosen zs v := by
      ext i
      simp [member]
    rw [eq]
    exact (card zs v).trans (allVertices v)

end CoverTrial
