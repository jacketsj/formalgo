import Mathlib

open scoped BigOperators

namespace Labels

structure LP (n m s : ℕ) where
  sets : Fin s → Finset (Fin m)
  allowed : Fin n → Fin m → Prop
  x : Fin n → Fin m → ℚ
  y : Fin n → Fin s → ℚ
  xNonneg : ∀ l v, 0 ≤ x l v
  yNonneg : ∀ l i, 0 ≤ y l i
  supported : ∀ l v, 0 < x l v → allowed l v
  consistent : ∀ l i v, v ∈ sets i → y l i ≤ x l v

variable {n m s : ℕ}

def feasible (p : LP n m s) (K q : ℚ) : Prop :=
  (∀ v, (∑ l, p.x l v) ≤ K) ∧ ∀ i, q ≤ ∑ l, p.y l i

private theorem average_witness (hn : 0 < n) (f : Fin n → ℚ) (q : ℚ)
    (hf : q ≤ ∑ l, f l) : ∃ l, q / (n : ℚ) ≤ f l := by
  by_contra! h
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : (∑ l, f l) < ∑ _l : Fin n, q / (n : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hnonempty (fun l _ => h l)
  have heq : (∑ _l : Fin n, q / (n : ℚ)) = q := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnq]
  rw [heq] at hsum
  exact (not_lt_of_ge hf) hsum

def sparseRound (p : LP n m s) (v : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun l => 1 / (n : ℚ) ≤ p.x l v)

/-- The number of labels per object grows by at most the label alphabet size. -/
theorem sparseRound_spec (p : LP n m s) (hn : 0 < n) {K : ℚ}
    (hp : feasible p K 1) :
    (∀ v l, l ∈ sparseRound p v → p.allowed l v) ∧
    (∀ i, ∃ l, ∀ v ∈ p.sets i, l ∈ sparseRound p v) ∧
    ∀ v, ((sparseRound p v).card : ℚ) ≤ (n : ℚ) * K := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · intro v l hl
    exact p.supported l v ((div_pos zero_lt_one hnq).trans_le (Finset.mem_filter.mp hl).2)
  · intro i
    obtain ⟨l, hl⟩ := average_witness hn (fun l => p.y l i) 1 (hp.2 i)
    exact ⟨l, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.trans (p.consistent l i v hv)⟩⟩
  · intro v
    have hs : (∑ _l ∈ sparseRound p v, 1 / (n : ℚ)) ≤ K := calc
      (∑ _l ∈ sparseRound p v, 1 / (n : ℚ)) ≤ ∑ l ∈ sparseRound p v, p.x l v :=
        Finset.sum_le_sum (fun _ hl => (Finset.mem_filter.mp hl).2)
      _ ≤ ∑ l, p.x l v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => p.xNonneg l v)
      _ ≤ K := hp.1 v
    have hc : ((sparseRound p v).card : ℚ) / (n : ℚ) ≤ K := by
      simpa [nsmul_eq_mul, div_eq_mul_inv] using hs
    simpa [mul_comm] using (div_le_iff₀ hnq).mp hc

private theorem fallback_exists (p : LP n m s) (hn : 0 < n)
    (hx : ∀ v, ∑ l, p.x l v = 1) (v : Fin m) : ∃ l, p.allowed l v := by
  obtain ⟨l, hl⟩ := average_witness hn (fun l => p.x l v) 1 (hx v).ge
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  exact ⟨l, p.supported l v ((div_pos zero_lt_one hnq).trans_le hl)⟩

/-- Choose a uniform seed label. Each vertex uses the seed if allowed, and
otherwise uses a fixed allowed fallback. The cardinality quotient measures
probability in this uniform finite sample space. -/
theorem padding (p : LP n m s) (hn : 0 < n) {q : ℚ} (hq : 0 < q)
    (hy : ∀ i, q ≤ ∑ l, p.y l i) (hx : ∀ v, ∑ l, p.x l v = 1) :
    ∃ assign : Fin n → Fin m → Fin n,
      (∀ seed v, p.allowed (assign seed v) v) ∧
      ∀ i, ∃ good : Finset (Fin n),
        (∀ seed ∈ good, ∃ l, ∀ v ∈ p.sets i, assign seed v = l) ∧
        1 / (n : ℚ) ≤ (good.card : ℚ) / (n : ℚ) := by
  classical
  let fallback (v : Fin m) := Classical.choose (fallback_exists p hn hx v)
  let assign (seed : Fin n) (v : Fin m) := if p.allowed seed v then seed else fallback v
  refine ⟨assign, ?_, ?_⟩
  · intro seed v
    by_cases h : p.allowed seed v
    · simp [assign, h]
    · simp only [assign, if_neg h]
      exact Classical.choose_spec (fallback_exists p hn hx v)
  · intro i
    obtain ⟨l, hl⟩ := average_witness hn (fun l => p.y l i) q (hy i)
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    refine ⟨{l}, ?_, by simp⟩
    intro seed hs
    have he : seed = l := Finset.mem_singleton.mp hs
    subst seed
    refine ⟨l, fun v hv => ?_⟩
    have ha : p.allowed l v :=
      p.supported l v ((div_pos hq hnq).trans_le (hl.trans (p.consistent l i v hv)))
    simp [assign, ha]

end Labels
