import BlockFlow.Approx.CMGMatrix
import BlockFlow.Approx.Trimming

/-!
# Small potential implies mixing using a common distribution

LRW App. A.1, Lemma A.2. `fm_close` gives entrywise closeness of active rows to
`fmMean d F At`. Their common lower envelope has almost unit mass when the
potential is small. After normalization it is a shared distribution, usable
by every active row with bounded scaling. Routing all zero-sum demand toward
this distribution makes the aggregate inflow there zero. The argument works
also for an induced graph represented by zero capacities off that graph.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

-- Sketch: Exchange the vertex-indexed sum with the edge sum in the definition of inflow.
private theorem inflow_sum (G : Digraph n m) (f : Fin n → Fin m → ℝ) (v : Fin n) :
    G.inflow (fun e => ∑ u, f u e) v = ∑ u, G.inflow (f u) v := by
  unfold Digraph.inflow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;>
    simp [hh, ht, Finset.sum_neg_distrib]

-- Sketch: Route b(u) to the same distribution q(v) from each active vertex u, using its
-- F(u,v) commodity flow scaled by −b(u) q(v) / F(u,v). The bound on q gives |scale| ≤ 2
-- (including F = 0), and the destination inflows cancel because b has sum zero.
/-- A common distribution dominated by twice each normalized active row implies mixing. -/
theorem fm_mixes_common (G : Digraph n m) (c : Fin m → ℝ) (d : Fin n → ℝ)
    (F : Fin n → Fin n → ℝ) (At : Finset (Fin n)) {κ : ℝ}
    (hFr : PairRoutable G c F κ) (hF : ∀ u v, 0 ≤ F u v)
    (q : Fin n → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hqsum : ∑ v, q v = 1)
    (hq : ∀ u ∈ At, ∀ v, d u * q v ≤ 2 * F u v) :
    Mixes G c (fun v => if v ∈ At then d v else 0) (2 * κ) := by
  classical
  intro b hb0 hb
  have hbout : ∀ u, u ∉ At → b u = 0 := by
    intro u hu
    exact abs_eq_zero.mp (le_antisymm (by simpa [hu] using hb u) (abs_nonneg _))
  let a : Fin n → Fin n → ℝ := fun u v => -b u * q v / F u v
  have habs : ∀ u v, |a u v| ≤ 2 := by
    intro u v
    by_cases hu : u ∈ At
    · by_cases hFz : F u v = 0
      · simp [a, hFz]
      · have hFpos : 0 < F u v := lt_of_le_of_ne (hF u v) (Ne.symm hFz)
        unfold a
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (hq0 v), abs_of_pos hFpos,
          div_le_iff₀ hFpos]
        exact (mul_le_mul_of_nonneg_right (by simpa [hu] using hb u) (hq0 v)).trans (hq u hu v)
    · simp [a, hbout u hu]
  have haF : ∀ u v, a u v * F u v = -b u * q v := by
    intro u v
    by_cases hFz : F u v = 0
    · by_cases hu : u ∈ At
      · have hbound := mul_le_mul_of_nonneg_right
          (show |b u| ≤ d u by simpa [hu] using hb u) (hq0 v)
        have hqbound := hq u hu v
        rw [hFz] at hqbound
        have hz : |b u| * q v = 0 := le_antisymm (hbound.trans (by simpa using hqbound))
          (mul_nonneg (abs_nonneg _) (hq0 v))
        rcases mul_eq_zero.mp hz with hbu | hqv
        · simp [hFz, abs_eq_zero.mp hbu]
        · simp [hFz, hqv]
      · simp [hbout u hu, hFz]
    · unfold a
      field_simp
  obtain ⟨f, hfdiv, hfedge⟩ := hFr
  let g : Fin m → ℝ := fun e => ∑ u, ∑ v, a u v * f u v e
  refine ⟨g, ?_, ?_⟩
  · intro w
    have hsum : G.inflow g w = ∑ u, ∑ v, (-b u * q v) * pairDemand u v w := by
      unfold g
      rw [inflow_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [inflow_sum]
      apply Finset.sum_congr rfl
      intro v _
      change G.inflow (a u v • f u v) w = _
      rw [G.inflow_smul, hfdiv, ← mul_assoc, haF]
    rw [hsum]
    unfold pairDemand
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsum1 : (∑ u, ∑ v, -b u * q v * (if w = v then 1 else 0)) = 0 := by
      rw [Finset.sum_comm]
      have hterm : ∀ v, (∑ u, -b u * q v * (if w = v then 1 else 0)) = 0 := by
        intro v
        rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
        unfold ZeroSum at hb0
        rw [hb0]
        simp
      simp only [hterm, Finset.sum_const_zero]
    have hsum2 : (∑ u, ∑ v, -b u * q v * (if w = u then 1 else 0)) = -b w := by
      have hterm : ∀ u, (∑ v, -b u * q v * (if w = u then 1 else 0)) =
          -b u * (if w = u then 1 else 0) := by
        intro u
        rw [← Finset.sum_mul, ← Finset.mul_sum, hqsum, mul_one]
      simp_rw [hterm]
      simp
    rw [hsum1, hsum2, zero_sub, neg_neg]
  · intro e
    calc
      |g e| ≤ ∑ u, ∑ v, |a u v * f u v e| := by
        unfold g
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ u, ∑ v, 2 * |f u v e| := by
        apply Finset.sum_le_sum
        intro u _
        apply Finset.sum_le_sum
        intro v _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (habs u v) (abs_nonneg _)
      _ = 2 * (∑ u, ∑ v, |f u v e|) := by simp_rw [Finset.mul_sum]
      _ ≤ 2 * (κ * c e) := mul_le_mul_of_nonneg_left (hfedge e) (by norm_num)
      _ = (2 * κ) * c e := by ring

-- Sketch: Subtract √ζ from each coordinate of the weighted mean and truncate at zero.
-- The remaining mass Q is at least 1 − n√ζ ≥ 1/2. Every active normalized row dominates
-- this lower envelope by `fm_close`, so its normalization satisfies `fm_mixes_common`.
/-- Small potential certifies mixing within the capacity vector of the pair routing. -/
theorem fm_mixes_small_potential (G : Digraph n m) (c : Fin m → ℝ)
    (d : Fin n → ℝ) (hd : ∀ v, 1 ≤ d v) (F : Fin n → Fin n → ℝ)
    (At : Finset (Fin n)) (hF : ∀ u v, 0 ≤ F u v) (hrow : ∀ u, ∑ v, F u v = d u)
    {κ ζ : ℝ} (hFr : PairRoutable G c F κ) (hψ : fmPot d F At ≤ ζ)
    (hsmall : (n : ℝ) * Real.sqrt ζ ≤ 1 / 2) :
    Mixes G c (fun v => if v ∈ At then d v else 0) (2 * κ) := by
  by_cases hAt : At.Nonempty
  · let μ := fmMean d F At
    let g : Fin n → ℝ := fun v => max 0 (μ v - Real.sqrt ζ)
    let Q := ∑ v, g v
    have hg0 : ∀ v, 0 ≤ g v := fun v => le_max_left _ _
    have hQ : 1 / 2 ≤ Q := by
      have hμ := fmMean_sum d (fun v => lt_of_lt_of_le zero_lt_one (hd v)) F hrow At hAt
      have hsum : ∑ v : Fin n, (μ v - Real.sqrt ζ) ≤ Q :=
        Finset.sum_le_sum (fun v _ => le_max_right _ _)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      change ∑ v, μ v = 1 at hμ
      linarith
    have hQpos : 0 < Q := by linarith
    let q : Fin n → ℝ := fun v => g v / Q
    have hq0 : ∀ v, 0 ≤ q v := fun v => div_nonneg (hg0 v) hQpos.le
    have hqsum : ∑ v, q v = 1 := by
      unfold q
      rw [← Finset.sum_div]
      exact div_self hQpos.ne'
    apply fm_mixes_common G c d F At hFr hF q hq0 hqsum
    intro u hu v
    have hclose := (abs_le.mp (fm_close d hd F At hψ u hu v)).1
    change -(d u * Real.sqrt ζ) ≤ F u v - d u * μ v at hclose
    have hg : d u * g v ≤ F u v := by
      unfold g
      rcases le_total 0 (μ v - Real.sqrt ζ) with h | h
      · rw [max_eq_right h]
        nlinarith
      · rw [max_eq_left h, mul_zero]
        exact hF u v
    unfold q
    rw [← mul_div_assoc, div_le_iff₀ hQpos]
    nlinarith [mul_nonneg (hF u v) (show 0 ≤ Q - 1 / 2 by linarith)]
  · have hEmpty : At = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAt
    intro b _ hb
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro v
      have h : |b v| ≤ 0 := by simpa [hEmpty] using hb v
      simp [Digraph.inflow, abs_eq_zero.mp (le_antisymm h (abs_nonneg _))]
    · intro e
      obtain ⟨f, _, hf⟩ := hFr
      have hnonneg : 0 ≤ κ * c e :=
        (Finset.sum_nonneg (fun u _ => Finset.sum_nonneg
          (fun v _ => abs_nonneg (f u v e)))).trans (hf e)
      rw [abs_zero, mul_assoc]
      exact mul_nonneg (by norm_num) hnonneg

end BlockFlow.Approx
