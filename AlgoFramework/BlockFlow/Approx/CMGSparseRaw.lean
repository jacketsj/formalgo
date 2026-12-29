import BlockFlow.Approx.Repair.FairRestrict
import BlockFlow.Approx.CMGContext

/-!
# Raw round routing before source pruning

LRW Appendix A. Instead of materializing a path-pruned flow and then
performing another decomposition, keep the original fair-pair flow
restricted to surviving edges and scaled by 1/(12φ). Its signed
imbalance supplies endpoint amounts. The surviving active left sources
have surplus supply at least d/24, and positive sink amounts occur
only on surviving active right vertices at most d.
-/

namespace BlockFlow.Approx

open Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- The raw scaled original flow, removing the vertices selected by the fair cut. -/
noncomputable def roundRawFlow (A : Finset (Fin n)) (φ : ℝ) (S : Finset (Fin (n + 3)))
    (f : Fin (m + (n + (n + n))) → ℝ) : Fin m → ℝ := (1 / (12 * φ) : ℝ) • Repair.restrictOrig G (trimB A S) f

/-- Supply from negative net inflow after restriction. -/
noncomputable def roundRawSource (f : Fin m → ℝ) (v : Fin n) : ℝ := max (-G.inflow f v) 0

/-- Absorption from positive net inflow after restriction. -/
noncomputable def roundRawSink (f : Fin m → ℝ) (v : Fin n) : ℝ := max (G.inflow f v) 0

/-- Source mass that the sparse matching must retain after pruning. -/
noncomputable def roundWanted (P : Fin n → ℕ) (A Ap Ar B : Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ (Ap \ Ar) \ B then dW G c P A v / 24 else 0

-- Sketch: Positive and negative parts reconstruct the original signed imbalance.
theorem roundRaw_balance (f : Fin m → ℝ) (v : Fin n) :
    G.inflow f v = roundRawSink G f v - roundRawSource G f v := by
  unfold roundRawSink roundRawSource
  rcases le_total (G.inflow f v) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

-- Sketch: The original fair flow is capacity-bounded inside A. Deleting
-- cut vertices forces zero on every lost edge, so the scaled flow respects
-- the induced surviving graph with congestion 1/(12φ).
theorem roundRaw_cap {P : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c P A Ap Ar ε φ S f) (e : Fin m) :
    |roundRawFlow G A φ S f e| ≤ (1 / (12 * φ)) * indCap G c (A \ trimB A S) e := by
  have hscale : 0 ≤ (1 / (12 * φ) : ℝ) := div_nonneg (by norm_num) (mul_nonneg (by norm_num) h.hφ.le)
  have hcap := Repair.restrictOrig_cap G c h.fair (trimB A S) e
  change |(1 / (12 * φ)) * Repair.restrictOrig G (trimB A S) f e| ≤ _
  rw [abs_mul, abs_of_nonneg hscale]
  apply mul_le_mul_of_nonneg_left _ hscale
  by_cases hV : G.tail e ∈ A \ trimB A S ∧ G.head e ∈ A \ trimB A S
  · have hA : G.tail e ∈ A ∧ G.head e ∈ A := ⟨(mem_sdiff.mp hV.1).1, (mem_sdiff.mp hV.2).1⟩
    simpa [indCap, hA, hV] using hcap
  · rw [indCap, if_neg hV]
    by_cases hB : G.tail e ∈ trimB A S ∨ G.head e ∈ trimB A S
    · simp [Repair.restrictOrig, hB]
    · have hnA : ¬ (G.tail e ∈ A ∧ G.head e ∈ A) := by
        rintro ⟨ht, hh⟩
        exact hV ⟨mem_sdiff.mpr ⟨ht, fun h => hB (Or.inl h)⟩,
          mem_sdiff.mpr ⟨hh, fun h => hB (Or.inr h)⟩⟩
      rw [indCap, if_neg hnA] at hcap
      exact hcap

-- Sketch: The retained fair flow's upper imbalance estimate has source term
-- sw/(1+ε) and loss γd. On surviving left vertices their difference is at least
-- φd/2, elsewhere it is nonnegative. The t-edge weight bounds all remaining
-- positive imbalance. Scaling gives d/24 supply and at most d sink mass.
theorem roundRaw_supply {P : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c P A Ap Ar ε φ S f) (v : Fin n) :
    (0 ≤ roundWanted G c P A Ap Ar (trimB A S) v ∧
      roundWanted G c P A Ap Ar (trimB A S) v ≤ roundRawSource G (roundRawFlow G A φ S f) v) ∧
      (0 ≤ roundRawSink G (roundRawFlow G A φ S f) v ∧
        roundRawSink G (roundRawFlow G A φ S f) v ≤
          if v ∈ Ar \ trimB A S then dW G c P A v else 0) := by
  let B := trimB A S
  let g := Repair.restrictOrig G B f
  let a : ℝ := 1 / (12 * φ)
  let d := dW G c P A v
  have hd : 0 ≤ d := x4e_dW_nonneg G c h.hc P A v
  have ha : 0 < a := div_pos (by norm_num) (mul_pos (by norm_num) h.hφ)
  have hε : ε ≤ 1 := by linarith [h.hε1]
  have hα : 0 < 1 + ε := by linarith [h.hε0]
  have happ : G.inflow (roundRawFlow G A φ S f) v = a * G.inflow g v := G.inflow_smul a g v
  let src := roundWanted G c P A Ap Ar B v
  let snk : ℝ := if v ∈ Ar \ B then d else 0
  have hsrc0 : 0 ≤ src := by
    unfold src roundWanted
    split_ifs
    · exact div_nonneg hd (by norm_num)
    · exact le_rfl
  have hsnk0 : 0 ≤ snk := by
    unfold snk
    split_ifs
    · exact hd
    · exact le_rfl
  have hup : a * G.inflow g v ≤ snk - src := by
    by_cases hv : v ∈ A \ B
    · have hb := Repair.restrictOrig_inflow_le G c h.fair hv
      have hboundary : 0 ≤ capTo G (indCap G c A) B v / (1 + ε) := div_nonneg
        (cmg_capTo_nonneg G _ (cmg_indCap_nonneg G c (fun e => (h.hc e).le) A) B v) hα.le
      have hs : 0 ≤ ε * φ * d := mul_nonneg (mul_nonneg h.hε0.le h.hφ.le) hd
      have hφd : 0 ≤ φ * d := mul_nonneg h.hφ.le hd
      have hγd : ε * φ / 2 * d ≤ φ * d / 2 := by
        have := mul_le_mul_of_nonneg_right hε hφd
        nlinarith
      have hratio : ε * φ / 2 * d ≤ ε * φ * d / (1 + ε) := by
        rw [le_div_iff₀ hα]
        have hε2 : 1 + ε ≤ 2 := by linarith
        have hm := mul_le_mul_of_nonneg_right hε2 hs
        nlinarith
      change G.inflow g v ≤ ε * φ / 2 * d + (if v ∈ Ar then 12 * φ * d else 0) -
        ((if v ∈ Ap \ Ar then φ * d else 0) + ε * φ * d) / (1 + ε) -
        capTo G (indCap G c A) B v / (1 + ε) at hb
      have hB : v ∉ B := (mem_sdiff.mp hv).2
      by_cases hleft : v ∈ Ap \ Ar
      · have hnotAr : v ∉ Ar := (mem_sdiff.mp hleft).2
        have he : (φ * d + ε * φ * d) / (1 + ε) = φ * d := by field_simp [hα.ne']
        rw [if_neg hnotAr, if_pos hleft, he] at hb
        have hlo : G.inflow g v ≤ -(φ * d / 2) := by linarith
        have hscaled := mul_le_mul_of_nonneg_left hlo ha.le
        have haeq : a * (-(φ * d / 2)) = -(d / 24) := by unfold a; field_simp [h.hφ.ne']; ring
        rw [haeq] at hscaled
        have hmem : v ∈ (Ap \ Ar) \ B := mem_sdiff.mpr ⟨hleft, hB⟩
        simp only [snk, show v ∉ Ar \ B from fun hv => hnotAr (mem_sdiff.mp hv).1,
          if_false, src, roundWanted, hmem, if_true, zero_sub]
        exact hscaled
      · rw [if_neg hleft, zero_add] at hb
        have hlo : G.inflow g v ≤ if v ∈ Ar then 12 * φ * d else 0 := by linarith
        have hscaled := mul_le_mul_of_nonneg_left hlo ha.le
        have hsrcz : src = 0 := by simp [src, roundWanted, hleft]
        rw [hsrcz, sub_zero]
        by_cases hAr : v ∈ Ar
        · have hmem : v ∈ Ar \ B := mem_sdiff.mpr ⟨hAr, hB⟩
          rw [if_pos hAr] at hscaled
          have he : a * (12 * φ * d) = d := by unfold a; field_simp [h.hφ.ne']
          rw [he] at hscaled
          simpa [snk, hmem] using hscaled
        · simp [hAr] at hscaled
          simpa [snk, hAr] using hscaled
    · have hz := Repair.restrictOrig_zero_outside G c h.fair B hv
      have hsrcz : ¬ v ∈ (Ap \ Ar) \ B := by
        intro hm
        exact hv (mem_sdiff.mpr ⟨h.hApA (mem_sdiff.mp (mem_sdiff.mp hm).1).1, (mem_sdiff.mp hm).2⟩)
      have hsnkz : ¬ v ∈ Ar \ B := by
        intro hm
        exact hv (mem_sdiff.mpr ⟨h.hApA (h.hArAp (mem_sdiff.mp hm).1), (mem_sdiff.mp hm).2⟩)
      simp [g, hz, src, roundWanted, hsrcz, snk, hsnkz]
  change (0 ≤ src ∧ src ≤ max (-G.inflow (roundRawFlow G A φ S f) v) 0) ∧
    (0 ≤ max (G.inflow (roundRawFlow G A φ S f) v) 0 ∧
      max (G.inflow (roundRawFlow G A φ S f) v) 0 ≤ snk)
  rw [happ]
  refine ⟨⟨hsrc0, ?_⟩, le_max_right _ _, max_le (by linarith) hsnk0⟩
  by_cases hm : v ∈ (Ap \ Ar) \ B
  · have hnot : v ∉ Ar := (mem_sdiff.mp (mem_sdiff.mp hm).1).2
    have hz : snk = 0 := by simp [snk, hnot]
    rw [hz] at hup
    exact (show src ≤ -(a * G.inflow g v) by linarith).trans (le_max_left _ _)
  · have hz : src = 0 := by simp [src, roundWanted, hm]
    rw [hz]
    exact le_max_right _ _

end BlockFlow.Approx
