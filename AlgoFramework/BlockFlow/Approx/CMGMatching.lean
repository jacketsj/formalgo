import BlockFlow.Approx.FlowMatrix

/-!
# Cut-matching: the matching of a round (LRW App. A, "Constructing the matching") — task X4f

From a round flow (sources `src`, sinks `snk` with disjoint supports, congestion `κ`), the pair
decomposition (X4a) gives a matching `cM` (symmetrized): degrees `src + snk`, routable with
congestion `2κ`, supported on source–sink pairs. And the separation inequality used in the
potential analysis (LRW eq. (pot-red-4)).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

-- Sketch: `pair_decomp_nonneg` gives M (row sums src, column sums snk, PairRoutable κ); cM u v :=
-- M u v + M v u. Degrees: Σ_v M u v = src u and Σ_v M v u = snk u. Support: M u v ≠ 0 forces
-- src u > 0 and snk v > 0 (a positive row/column entry with nonnegative entries). Routability:
-- the pair (u,v) of cM uses M's (u,v) flow plus the reversed (v,u) flow; per edge the totals
-- add up to at most 2κ c e.
theorem round_matching_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 ≤ c e)
    {src snk : Fin n → ℝ} (hsrc : ∀ v, 0 ≤ src v) (hsnk : ∀ v, 0 ≤ snk v) {κ : ℝ} (hκ : 0 ≤ κ)
    (hf : Routable G c (fun v => snk v - src v) κ) :
    ∃ cM : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ cM u v) ∧ (∀ u v, cM u v = cM v u) ∧
      (∀ u, ∑ v, cM u v = src u + snk u) ∧
      (∀ u v, cM u v ≠ 0 → (0 < src u ∧ 0 < snk v) ∨ (0 < snk u ∧ 0 < src v)) ∧
      PairRoutable G c cM (2 * κ) := by
  obtain ⟨M, hM0, hrow, hcol, f, hfdiv, hfedge⟩ :=
    pair_decomp_nonneg G c hc hsrc hsnk hκ hf
  refine ⟨fun u v => M u v + M v u, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; exact add_nonneg (hM0 u v) (hM0 v u)
  · intro u v; dsimp only; ring
  · intro u
    dsimp only
    rw [Finset.sum_add_distrib, hrow u, hcol u]
  · intro u v huv
    change M u v + M v u ≠ 0 at huv
    have hcase : M u v ≠ 0 ∨ M v u ≠ 0 := by
      by_contra h
      push Not at h
      exact huv (by rw [h.1, h.2, add_zero])
    rcases hcase with h | h
    · have hpos : 0 < M u v := lt_of_le_of_ne (hM0 u v) (Ne.symm h)
      have hle : M u v ≤ ∑ w, M u w :=
        Finset.single_le_sum (fun w _ => hM0 u w) (Finset.mem_univ v)
      have hsu : 0 < src u := by rw [← hrow u]; linarith
      have hle' : M u v ≤ ∑ w, M w v :=
        Finset.single_le_sum (fun w _ => hM0 w v) (Finset.mem_univ u)
      have ht : 0 < snk v := by rw [← hcol v]; linarith
      exact Or.inl ⟨hsu, ht⟩
    · have hpos : 0 < M v u := lt_of_le_of_ne (hM0 v u) (Ne.symm h)
      have hle : M v u ≤ ∑ w, M w u :=
        Finset.single_le_sum (fun w _ => hM0 w u) (Finset.mem_univ v)
      have hsu : 0 < snk u := by rw [← hcol u]; linarith
      have hle' : M v u ≤ ∑ w, M v w :=
        Finset.single_le_sum (fun w _ => hM0 v w) (Finset.mem_univ u)
      have ht : 0 < src v := by rw [← hrow v]; linarith
      exact Or.inr ⟨hsu, ht⟩
  · refine ⟨fun u v e => f u v e - f v u e, ?_, ?_⟩
    · intro u v w
      dsimp only
      have hsub : (fun e => f u v e - f v u e) = f u v + (-1 : ℝ) • f v u := by
        funext e; simp [sub_eq_add_neg]
      rw [hsub, G.inflow_add, G.inflow_smul, hfdiv, hfdiv]
      unfold pairDemand
      have hpv : ((if w = u then (1 : ℝ) else 0) - (if w = v then (1 : ℝ) else 0)) =
          -((if w = v then (1 : ℝ) else 0) - (if w = u then (1 : ℝ) else 0)) := by
        by_cases h1 : w = u <;> by_cases h2 : w = v <;> simp [h1, h2]
      rw [hpv]
      ring
    · intro e
      have hbound : ∀ u v, |f u v e - f v u e| ≤ |f u v e| + |f v u e| := by
        intro u v
        calc |f u v e - f v u e| = |f u v e + (-f v u e)| := by rw [sub_eq_add_neg]
          _ ≤ |f u v e| + |-f v u e| := abs_add_le _ _
          _ = |f u v e| + |f v u e| := by rw [abs_neg]
      calc ∑ u, ∑ v, |f u v e - f v u e|
          ≤ ∑ u, ∑ v, (|f u v e| + |f v u e|) := by
            apply Finset.sum_le_sum
            intro u _
            apply Finset.sum_le_sum
            intro v _
            exact hbound u v
        _ = (∑ u, ∑ v, |f u v e|) + (∑ u, ∑ v, |f v u e|) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.sum_add_distrib]
        _ = 2 * ∑ u, ∑ v, |f u v e| := by
            have hswap : (∑ u, ∑ v, |f v u e|) = ∑ u, ∑ v, |f u v e| := by
              rw [Finset.sum_comm]
            rw [hswap]; ring
        _ ≤ 2 * (κ * c e) := by
            exact mul_le_mul_of_nonneg_left (hfedge e) (by norm_num)
        _ = (2 * κ) * c e := by ring

-- Sketch: Specialize the induced-subgraph lemma to strictly positive capacities.
theorem round_matching (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {src snk : Fin n → ℝ} (hsrc : ∀ v, 0 ≤ src v) (hsnk : ∀ v, 0 ≤ snk v) {κ : ℝ} (hκ : 0 ≤ κ)
    (hf : Routable G c (fun v => snk v - src v) κ) :
    ∃ cM : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ cM u v) ∧ (∀ u v, cM u v = cM v u) ∧
      (∀ u, ∑ v, cM u v = src u + snk u) ∧
      (∀ u v, cM u v ≠ 0 → (0 < src u ∧ 0 < snk v) ∨ (0 < snk u ∧ 0 < src v)) ∧
      PairRoutable G c cM (2 * κ) :=
  round_matching_nonneg G c (fun e => (hc e).le) hsrc hsnk hκ hf

-- Sketch: each nonzero term pairs u ∈ L with v ∈ R (both orders); separation gives
-- (p u − p v)² ≥ (p u − η)² for u ∈ L, v ∈ R (same sign of p u − η and η − p v); sum over the
-- ordered pairs with u ∈ L, using Σ_v cM u v = deg u, and the symmetric (v,u) terms are ≥ 0.
/-- Separation inequality (LRW eq. (pot-red-4), first two steps). -/
private lemma cmg_sep_sq_le {x y η : ℝ}
    (h : (x ≤ η ∧ η ≤ y) ∨ (y ≤ η ∧ η ≤ x)) :
    (x - η) ^ 2 ≤ (x - y) ^ 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hdiff : (x - y) ^ 2 - (x - η) ^ 2 = (η - y) * (2 * x - y - η) := by ring
    have h1' : η - y ≤ 0 := by linarith
    have h2' : 2 * x - y - η ≤ 0 := by linarith
    have hprod : 0 ≤ (η - y) * (2 * x - y - η) :=
      mul_nonneg_of_nonpos_of_nonpos h1' h2'
    linarith
  · nlinarith [sq_nonneg (x - y - (x - η))]

theorem matching_sep (cM : Fin n → Fin n → ℝ) (hM0 : ∀ u v, 0 ≤ cM u v)
    (L R : Finset (Fin n)) (hsupp : ∀ u v, cM u v ≠ 0 → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (p : Fin n → ℝ) (η : ℝ)
    (hsep : (∀ u ∈ L, ∀ v ∈ R, p u ≤ η ∧ η ≤ p v) ∨ (∀ u ∈ L, ∀ v ∈ R, p v ≤ η ∧ η ≤ p u)) :
    ∑ u ∈ L, (∑ v, cM u v) * (p u - η) ^ 2 ≤ ∑ u, ∑ v, cM u v * (p u - p v) ^ 2 := by
  have hrow : ∀ u ∈ L, (∑ v, cM u v) * (p u - η) ^ 2 ≤
      ∑ v, cM u v * (p u - p v) ^ 2 := by
    intro u hu
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro v _
    by_cases huv : cM u v = 0
    · simp [huv]
    · have hsup := hsupp u v huv
      have hbetween : (p u ≤ η ∧ η ≤ p v) ∨ (p v ≤ η ∧ η ≤ p u) := by
        rcases hsep with h1 | h2
        · rcases hsup with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
          · exact Or.inl (h1 u huL v hvR)
          · exact Or.inr (h1 v hvL u huR)
        · rcases hsup with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
          · exact Or.inr (h2 u huL v hvR)
          · exact Or.inl (h2 v hvL u huR)
      exact mul_le_mul_of_nonneg_left (cmg_sep_sq_le hbetween) (hM0 u v)
  calc ∑ u ∈ L, (∑ v, cM u v) * (p u - η) ^ 2
      ≤ ∑ u ∈ L, ∑ v, cM u v * (p u - p v) ^ 2 := Finset.sum_le_sum hrow
    _ ≤ ∑ u : Fin n, ∑ v, cM u v * (p u - p v) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x _; simp
      · intro x _ _
        exact Finset.sum_nonneg (fun v _ => mul_nonneg (hM0 x v) (sq_nonneg _))

end BlockFlow.Approx
