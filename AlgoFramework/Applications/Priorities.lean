import Bench.Trees
import Mathlib.NumberTheory.Harmonic.Bounds
import Engine.Independent

open scoped BigOperators

namespace PriorityTrial

open TreapTrial TreapTrial.Tree Engine.Independent

/-- The list of nodes whose keys are compared in ordinary BST search. -/
def visited (q : ℕ) : Tree → List (ℕ × ℕ)
  | empty => []
  | node k p l r =>
    (k,p) :: if q < k then visited q l else if k < q then visited q r else []

theorem visited_has (q : ℕ) (t : Tree) {e} (he : e ∈ visited q t) : Has e t := by
  induction t with
  | empty => simp [visited] at he
  | node k p l r il ir =>
    simp only [visited, List.mem_cons] at he
    rcases he with he | he
    · exact Or.inl he
    · split at he
      · exact Or.inr (Or.inl (il he))
      · split at he
        · exact Or.inr (Or.inr (ir he))
        · simp at he

theorem visited_distinct (q : ℕ) (t : Tree) (h : Valid t) : (visited q t).Nodup := by
  induction t with
  | empty => simp [visited]
  | node k p l r il ir =>
    obtain ⟨vl, vr, bl, br⟩ := h
    simp only [visited, List.nodup_cons]
    split
    · exact ⟨fun hm => Nat.lt_irrefl k (bl _ (visited_has q l hm)).1, il vl⟩
    · split
      · exact ⟨fun hm => Nat.lt_irrefl k (br _ (visited_has q r hm)).1, ir vr⟩
      · simp

/-- A visited key has minimum priority throughout the interval between it and
the query. This implication works for both successful and unsuccessful searches. -/
theorem visited_interval_min (q : ℕ) (t : Tree) (h : Valid t)
    {e f : ℕ × ℕ} (he : e ∈ visited q t) (hf : Has f t)
    (low : min e.1 q ≤ f.1) (high : f.1 ≤ max e.1 q) : e.2 ≤ f.2 := by
  induction t with
  | empty => simp [visited] at he
  | node k p l r il ir =>
    obtain ⟨vl, vr, bl, br⟩ := h
    simp only [visited, List.mem_cons] at he
    rcases he with rfl | he
    · rcases hf with rfl | hf | hf
      · exact le_rfl
      · exact (bl _ hf).2
      · exact (br _ hf).2
    · split at he
      · rename_i hq
        have hek := (bl _ (visited_has q l he)).1
        rcases hf with rfl | hf | hf
        · omega
        · exact il vl he hf
        · have := (br _ hf).1
          omega
      · split at he
        · rename_i hq
          have hek := (br _ (visited_has q r he)).1
          rcases hf with rfl | hf | hf
          · omega
          · have := (bl _ hf).1
            omega
          · exact ir vr he hf
        · simp at he

/-- Each comparison costs one unit, including a successful final comparison. -/
def compareCount (q : ℕ) (t : Tree) : ℕ := (visited q t).length

/-- A rank assignment realizes a treap when it has precisely the specified
key-priority pairs. -/
def Realizes {n : ℕ} (rank : Fin n → Fin n) (t : Tree) : Prop :=
  Valid t ∧ ∀ e, Has e t ↔ ∃ i : Fin n, e = (i.val, (rank i).val)

def interval {n : ℕ} (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k => min i.val j.val ≤ k.val ∧ k.val ≤ max i.val j.val

def minimum {n : ℕ} (rank : Fin n → Fin n) (i j : Fin n) : Prop :=
  ∀ k ∈ interval i j, rank i ≤ rank k

open Classical in
theorem comparison_bound {n : ℕ} (rank : Fin n → Fin n) (t : Tree)
    (h : Realizes rank t) (j : Fin n) :
    (compareCount j.val t : ℚ) ≤ ∑ i : Fin n, if minimum rank i j then 1 else 0 := by
  classical
  let s := (visited j.val t).toFinset
  have hc : s.card = compareCount j.val t :=
    List.toFinset_card_of_nodup (visited_distinct _ _ h.1)
  let a := Finset.univ.filter fun i : Fin n => minimum rank i j
  have sub : s ⊆ a.image (fun i : Fin n => (i.val, (rank i).val)) := by
    intro e he
    have hv := List.mem_toFinset.mp he
    obtain ⟨i, rfl⟩ := (h.2 _).mp (visited_has _ _ hv)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro k hk
    obtain ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
    exact visited_interval_min _ _ h.1 hv ((h.2 _).mpr ⟨k, rfl⟩) lo hi
  have hcard := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun i k h => Fin.ext (congrArg Prod.fst h)), hc] at hcard
  calc
    _ ≤ (a.card : ℚ) := by exact_mod_cast hcard
    _ = _ := by simp [a]


def wins {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ k ∈ s, p i ≤ p k

open Classical in
private theorem win_sum {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (p : Equiv.Perm (Fin n)) : (∑ i ∈ s, if wins s p i then (1 : ℚ) else 0) = 1 := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s p hs
  rw [Finset.sum_eq_single i]
  · exact if_pos hmin
  · intro k hk hne
    have hw : ¬ wins s p k := by
      intro h
      exact hne (p.injective (le_antisymm (h i hi) (hmin k hk)))
    simp [hw]
  · exact fun h => (h hi).elim

open Classical in
private theorem win_symmetric {n : ℕ} (s : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ s) (hj : j ∈ s) :
    (∑ p : Equiv.Perm (Fin n), if wins s p i then (1 : ℚ) else 0) =
      ∑ p : Equiv.Perm (Fin n), if wins s p j then (1 : ℚ) else 0 := by
  let sw := Equiv.swap i j
  let E : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight sw
  have swap_mem (k) (hk : k ∈ s) : sw k ∈ s := by
    by_cases hki : k = i
    · subst k
      simpa [sw] using hj
    · by_cases hkj : k = j
      · subst k
        simpa [sw] using hi
      · simpa [sw, Equiv.swap_apply_of_ne_of_ne hki hkj] using hk
  calc
    _ = (∑ p : Equiv.Perm (Fin n), if wins s (E p) i then (1 : ℚ) else 0) :=
      (Equiv.sum_comp E _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      congr 1
      apply propext
      change (∀ k ∈ s, p (sw i) ≤ p (sw k)) ↔ (∀ k ∈ s, p j ≤ p k)
      have ei : sw i = j := Equiv.swap_apply_left i j
      rw [ei]
      constructor
      · intro h k hk
        have h' := h (sw k) (swap_mem k hk)
        simpa [sw] using h'
      · intro h k hk
        exact h (sw k) (swap_mem k hk)

open Classical in
theorem uniform_minimum {n : ℕ} (s : Finset (Fin n)) {i : Fin n} (hi : i ∈ s) :
    (∑ p : Equiv.Perm (Fin n), if wins s p i then (1 : ℚ) else 0) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℚ) = 1 / (s.card : ℚ) := by
  let W (k : Fin n) := ∑ p : Equiv.Perm (Fin n), if wins s p k then (1 : ℚ) else 0
  have h : (s.card : ℚ) * W i = Fintype.card (Equiv.Perm (Fin n)) := calc
    _ = ∑ k ∈ s, W i := by simp
    _ = ∑ k ∈ s, W k := Finset.sum_congr rfl fun k hk => win_symmetric s hi hk
    _ = ∑ p : Equiv.Perm (Fin n), ∑ k ∈ s, if wins s p k then (1 : ℚ) else 0 := Finset.sum_comm
    _ = _ := by simp [win_sum s ⟨i, hi⟩]
  have hs : (s.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨i, hi⟩)
  have hp : (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≠ 0 := by positivity
  change W i / _ = _
  field_simp
  linarith

open Classical in
/-- Uniformly random priorities, expressed as a single draw of a permutation. -/
noncomputable def uniformRanks (n : ℕ) : Law (Equiv.Perm (Fin n)) :=
  Law.ofWeights (fun _ => 1) (fun _ => zero_le_one) (by simp; positivity)

open Classical in
/-- Expected comparisons in any valid treap realizing the drawn priorities.
The sum ranges over the reciprocals of the lengths of key intervals. -/
theorem expected_comparisons {n : ℕ} (trees : Equiv.Perm (Fin n) → Tree)
    (realizes : ∀ p : Equiv.Perm (Fin n), Realizes p (trees p)) (j : Fin n) :
    (uniformRanks n).average 1 (fun (ps : List (Equiv.Perm (Fin n))) => match ps with
      | p :: _ => (compareCount j.val (trees p) : ℚ)
      | [] => 0) ≤ ∑ i : Fin n, 1 / ((interval i j).card : ℚ) := by
  classical
  rw [Law.average_succ]
  simp only [Law.average_zero]
  calc
    _ ≤ ∑ p : Equiv.Perm (Fin n), (uniformRanks n).mass p *
        ∑ i : Fin n, if wins (interval i j) p i then (1 : ℚ) else 0 :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (comparison_bound p (trees p) (realizes p) j)
          ((uniformRanks n).nonneg p)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i ∈ interval i j := by simp [interval]
      have hm (p) : (uniformRanks n).mass p = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
        simp [uniformRanks]
      simp only [hm]
      rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div]
      exact uniform_minimum _ hi


theorem interval_card {n : ℕ} (i j : Fin n) :
    (interval i j).card = max i.val j.val + 1 - min i.val j.val := by
  have ordered (a b : Fin n) :
      (Finset.univ.filter fun k : Fin n => a.val ≤ k.val ∧ k.val ≤ b.val).card =
        b.val + 1 - a.val := by
    have eq : (Finset.univ.filter fun k : Fin n => a.val ≤ k.val ∧ k.val ≤ b.val) =
        Finset.Icc a b := by
      apply Finset.ext
      intro k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      rfl
    rw [eq, Fin.card_Icc]
  obtain h | h := le_total i.val j.val
  · simpa only [interval, min_eq_left h, max_eq_right h] using ordered i j
  · simpa only [interval, min_eq_right h, max_eq_left h] using ordered j i

open Classical in
/-- The expected comparison bound with the integer interval lengths expanded. -/
theorem expected_comparisons_by_rank {n : ℕ} (trees : Equiv.Perm (Fin n) → Tree)
    (realizes : ∀ p : Equiv.Perm (Fin n), Realizes p (trees p)) (j : Fin n) :
    (uniformRanks n).average 1 (fun (ps : List (Equiv.Perm (Fin n))) => match ps with
      | p :: _ => (compareCount j.val (trees p) : ℚ)
      | [] => 0) ≤
      ∑ i : Fin n, 1 / ((max i.val j.val + 1 - min i.val j.val : ℕ) : ℚ) := by
  simpa only [interval_card] using expected_comparisons trees realizes j


/-- Insert consecutive keys with their specified priorities. -/
def build {n : ℕ} (rank : Fin n → Fin n) : List (Fin n) → Tree
  | [] => empty
  | i :: is => (TreapTrial.insert i.val (rank i).val (build rank is)).result

theorem build_spec {n : ℕ} (rank : Fin n → Fin n) (is : List (Fin n)) (h : is.Nodup) :
    Valid (build rank is) ∧ ∀ e, Has e (build rank is) ↔
      ∃ i ∈ is, e = (i.val, (rank i).val) := by
  induction is with
  | nil => simp [build, Valid, Has]
  | cons i is ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp h
    obtain ⟨valid, mem⟩ := ih hs
    have fresh (e) (he : Has e (build rank is)) : e.1 ≠ i.val := by
      obtain ⟨k, hk, rfl⟩ := (mem e).mp he
      exact fun eq => hi (Fin.ext eq ▸ hk)
    obtain ⟨⟨out, outMem⟩, _⟩ := TreapTrial.insert_spec i.val (rank i).val _ valid fresh
    refine ⟨out, fun e => (outMem e).trans ?_⟩
    rw [mem]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨i, by simp, rfl⟩
      · exact ⟨k, List.mem_cons_of_mem _ hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hk, rfl⟩

def permutationTree {n : ℕ} (p : Equiv.Perm (Fin n)) : Tree :=
  build p (List.finRange n)

theorem permutationTree_realizes {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Realizes p (permutationTree p) := by
  obtain ⟨hv, hm⟩ := build_spec p (List.finRange n) (List.nodup_finRange n)
  exact ⟨hv, fun e => by simpa [permutationTree, List.mem_finRange] using hm e⟩

private theorem harmonic_side {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℕ)
    (range : ∀ i ∈ s, f i < n) (inj : Set.InjOn f ↑s) :
    (∑ i ∈ s, 1 / ((f i : ℚ) + 1)) ≤ harmonic n := by
  rw [← Finset.sum_image (f := fun k : ℕ => 1 / ((k : ℚ) + 1)) inj]
  simp only [harmonic, Nat.cast_add, Nat.cast_one, one_div]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (range i hi)
  · intros
    positivity

theorem interval_harmonic {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, 1 / ((interval i j).card : ℚ)) ≤ 2 * harmonic n := by
  classical
  let s := Finset.univ.filter fun i : Fin n => i.val ≤ j.val
  let t := Finset.univ.filter fun i : Fin n => ¬ i.val ≤ j.val
  have split (f : Fin n → ℚ) : (∑ i ∈ s, f i) + (∑ i ∈ t, f i) = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← split]
  have left : (∑ i ∈ s, 1 / ((interval i j).card : ℚ)) ≤ harmonic n := by
    refine Eq.trans_le ?_ (harmonic_side s (fun i => j.val - i.val) ?_ ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      have eq : (interval i j).card = j.val - i.val + 1 := by
        rw [interval_card, max_eq_right h, min_eq_left h]
        omega
      rw [eq, Nat.cast_add, Nat.cast_one]
    · intro i _
      have := j.isLt
      omega
    · intro a ha b hb eq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by dsimp at eq; omega)
  have right : (∑ i ∈ t, 1 / ((interval i j).card : ℚ)) ≤ harmonic n := by
    refine Eq.trans_le ?_ (harmonic_side t (fun i => i.val - j.val) ?_ ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2)
      have eq : (interval i j).card = i.val - j.val + 1 := by
        rw [interval_card, max_eq_left h, min_eq_right h]
        omega
      rw [eq, Nat.cast_add, Nat.cast_one]
    · intro i _
      have := i.isLt
      omega
    · intro a ha b hb eq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by dsimp at eq; omega)
  linarith

noncomputable def expectedSearch {n : ℕ} (j : Fin n) : ℚ :=
  (uniformRanks n).average 1 (fun ps => match ps with
    | p :: _ => (compareCount j.val (permutationTree p) : ℚ)
    | [] => 0)

theorem expectedSearch_le_harmonic {n : ℕ} (j : Fin n) :
    expectedSearch j ≤ 2 * harmonic n :=
  (expected_comparisons permutationTree permutationTree_realizes j).trans (interval_harmonic j)

theorem expectedSearch_le_log {n : ℕ} (j : Fin n) :
    (expectedSearch j : ℝ) ≤ 2 * (1 + Real.log n) := by
  calc
    _ ≤ 2 * (harmonic n : ℝ) := by exact_mod_cast expectedSearch_le_harmonic j
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by norm_num)

end PriorityTrial
