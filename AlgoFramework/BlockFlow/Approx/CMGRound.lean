import BlockFlow.Approx.Trimming
import BlockFlow.Approx.CMGRound.Basic

/-!
# Cut-matching: one round's set and flow from a fair pair (LRW App. A, "Max-flow/min-cut call")
— task X4e

Pure mathematics about ANY `(1+ε)`-fair pair on `H = G[A, γ, s, t]` with the cut-matching round
parameters: `d = dW` (`deg_{∂P_top ∪ ∂A}` on `A`), `γ = εφ/2`, `s = φ d|_{A_{t−1} ∖ Aʳ} + εφ d`,
`t = 12φ d|_{Aʳ}`. The round outputs `S_t = S ∩ A` (`trimB`) and the flow `f_t`.
Source: `briefs/sources/LRW25_appendix.tex.txt` §A.2.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

/-- One cut-matching round: a `(1+ε)`-fair pair with the round parameters. `Ap = A_{t−1}`,
`Ar = Aʳ_t` (`Aˡ_t = Ap ∖ Ar`). -/
structure RoundSetting (Ptop : Fin n → ℕ) (A Ap Ar : Finset (Fin n)) (ε φ : ℝ)
    (S : Finset (Fin (n + 3))) (f : Fin (m + (n + (n + n))) → ℝ) : Prop where
  hc : ∀ e, 0 < c e
  hApA : Ap ⊆ A
  hArAp : Ar ⊆ Ap
  hε0 : 0 < ε
  hε1 : ε ≤ 1 / 18
  hφ : 0 < φ
  fair : FairPair (auxGraph G)
    (auxCap G c Ptop A (ε * φ / 2)
      (fun v => (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) + ε * φ * dW G c Ptop A v)
      (fun v => if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0))
    (Fin.natAdd n 1) (Fin.natAdd n 2) (1 + ε) S f

-- Sketch (LRW Claim in §A.2): δ_H S ≥ δ_{G[A]} S_t + φ d((Ap∖Ar) ∖ S_t) (s-edges leaving S);
-- δ_H S ≤ (1+ε) δ_H {s} = (1+ε)(φ d(Ap∖Ar) + εφ d(A)) (`fair_mincut`, S' = {s}); subtract.
-- Second: 12φ d(S_t ∩ Ar) ≤ δ_H S ≤ (1+ε)² φ d(A), so d(S_t ∩ Ar) ≤ d(A)/10; with d(Ar) ≥ d(Ap)/2,
-- d(S_t) ≤ d(A)/10 + d(Ap)/2 ≤ 0.6 d(A). (S_t ⊆ A by `trimB`.)
/-- Condition (i) of a round. -/
theorem round_cut {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f)
    (hhalf : cutDemand (dW G c Ptop A) Ap / 2 ≤ cutDemand (dW G c Ptop A) Ar) :
    G.boundary (indCap G c A) (trimB A S) ≤
        φ * cutDemand (dW G c Ptop A) (trimB A S ∩ Ap) +
          3 * ε * φ * cutDemand (dW G c Ptop A) A ∧
      cutDemand (dW G c Ptop A) (trimB A S ∩ Ap) ≤ 0.6 * cutDemand (dW G c Ptop A) A := by
  classical
  let sw : Fin n → ℝ := fun v =>
    (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) + ε * φ * dW G c Ptop A v
  let tw : Fin n → ℝ := fun v => if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0
  let γ : ℝ := ε * φ / 2
  let cap := auxCap G c Ptop A γ sw tw
  let St := trimB A S
  have hfair : FairPair (auxGraph G) cap (Fin.natAdd n 1) (Fin.natAdd n 2) (1 + ε) S f := by
    simpa only [cap, sw, tw, γ] using h.fair
  have hdW : ∀ v, 0 ≤ dW G c Ptop A v := fun v => x4e_dW_nonneg G c h.hc Ptop A v
  have hφ0 : 0 ≤ φ := le_of_lt h.hφ
  have hε0' : 0 ≤ ε := le_of_lt h.hε0
  have hγ0 : 0 ≤ γ := by
    dsimp only [γ]
    exact div_nonneg (mul_nonneg hε0' hφ0) (by norm_num)
  have hsw : ∀ v, 0 ≤ sw v := by
    intro v
    dsimp only [sw]
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg hφ0 (hdW v)
      · exact le_rfl
    · exact mul_nonneg (mul_nonneg hε0' hφ0) (hdW v)
  have htw : ∀ v, 0 ≤ tw v := by
    intro v
    dsimp only [tw]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) hφ0) (hdW v)
    · exact le_rfl
  have hcap_nonneg : ∀ e, 0 ≤ cap e := by
    intro e
    exact x4e_auxCap_nonneg G c h.hc Ptop A hγ0 hsw htw e
  have hα : (1 : ℝ) ≤ 1 + ε := by linarith
  have hs_ne_t : (Fin.natAdd n 1 : Fin (n + 3)) ≠ Fin.natAdd n 2 :=
    x4e_natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 2)
  have hmin : (auxGraph G).boundary cap S ≤
      (1 + ε) * (auxGraph G).boundary cap {Fin.natAdd n 1} :=
    fair_mincut (auxGraph G) cap hα hcap_nonneg hfair {Fin.natAdd n 1}
      (by simp) (by simp [hs_ne_t])
  have hsing : (auxGraph G).boundary cap {Fin.natAdd n 1} = ∑ v ∈ A, sw v := by
    simpa only [cap, γ] using x4e_boundary_singleton_s G c Ptop A γ sw tw
  have hswsum : (∑ v ∈ A, sw v) =
      φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
        ε * φ * cutDemand (dW G c Ptop A) A := by
    dsimp only [sw, cutDemand]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_mem]
      have hsub : Ap \ Ar ⊆ A := fun v hv => h.hApA (Finset.mem_sdiff.mp hv).1
      have hinter : A ∩ (Ap \ Ar) = Ap \ Ar := by
        ext v
        constructor
        · intro hv; exact (Finset.mem_inter.mp hv).2
        · intro hv; exact Finset.mem_inter.mpr ⟨hsub hv, hv⟩
      rw [hinter, Finset.mul_sum]
    · rw [Finset.mul_sum]
  have hbound_upper : (auxGraph G).boundary cap S ≤
      (1 + ε) * (φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
        ε * φ * cutDemand (dW G c Ptop A) A) := by
    calc (auxGraph G).boundary cap S
        ≤ (1 + ε) * (auxGraph G).boundary cap {Fin.natAdd n 1} := hmin
      _ = (1 + ε) * (∑ v ∈ A, sw v) := by rw [hsing]
      _ = _ := by rw [hswsum]
  obtain ⟨hsS, htS, hfcap, hcons, hfedge⟩ := hfair
  have hsplit : (auxGraph G).boundary cap S =
      (∑ e : Fin m, (if (auxGraph G).Crosses S (x4e_oEdge n m e)
        then cap (x4e_oEdge n m e) else 0)) +
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_xEdge n m v)
        then cap (x4e_xEdge n m v) else 0)) +
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_sEdge n m v)
        then cap (x4e_sEdge n m v) else 0)) +
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_tEdge n m v)
        then cap (x4e_tEdge n m v) else 0)) := by
    unfold Digraph.boundary
    exact x4e_sum_edges (fun e =>
      if (auxGraph G).Crosses S e then cap e else 0)
  have hOeq : (∑ e : Fin m, (if (auxGraph G).Crosses S (x4e_oEdge n m e)
        then cap (x4e_oEdge n m e) else 0)) =
      G.boundary (indCap G c A) St := by
    simpa only [cap, γ, St] using x4e_boundary_orig G c Ptop A γ sw tw S
  have hSeq : (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_sEdge n m v)
        then cap (x4e_sEdge n m v) else 0)) =
      ∑ v ∈ A \ St, sw v := by
    simpa only [cap, γ, St] using x4e_boundary_s G c Ptop A γ sw tw S hsS
  have hTeq : (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_tEdge n m v)
        then cap (x4e_tEdge n m v) else 0)) =
      ∑ v ∈ St, tw v := by
    simpa only [cap, γ, St] using x4e_boundary_t G c Ptop A γ sw tw S htS
  have hTX_nonneg : 0 ≤
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_xEdge n m v)
        then cap (x4e_xEdge n m v) else 0)) := by
    apply Finset.sum_nonneg
    intro v _
    split_ifs with hc
    · exact hcap_nonneg _
    · exact le_rfl
  have hTT_nonneg : 0 ≤
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_tEdge n m v)
        then cap (x4e_tEdge n m v) else 0)) := by
    apply Finset.sum_nonneg
    intro v _
    split_ifs with hc
    · exact hcap_nonneg _
    · exact le_rfl
  have hTO_nonneg : 0 ≤
      (∑ e : Fin m, (if (auxGraph G).Crosses S (x4e_oEdge n m e)
        then cap (x4e_oEdge n m e) else 0)) := by
    apply Finset.sum_nonneg
    intro e _
    split_ifs with hc
    · exact hcap_nonneg _
    · exact le_rfl
  have hTS_nonneg : 0 ≤
      (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_sEdge n m v)
        then cap (x4e_sEdge n m v) else 0)) := by
    apply Finset.sum_nonneg
    intro v _
    split_ifs with hc
    · exact hcap_nonneg _
    · exact le_rfl
  have hsub_ApAr : Ap \ Ar ⊆ A := fun v hv => h.hApA (Finset.mem_sdiff.mp hv).1
  have hsub_diff : (Ap \ Ar) \ St ⊆ A \ St := by
    intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    exact ⟨hsub_ApAr hv.1, hv.2⟩
  have hSge : φ * cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) ≤
      ∑ v ∈ A \ St, sw v := by
    have hpoint : ∀ v ∈ A \ St,
        (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) ≤ sw v := by
      intro v _
      dsimp only [sw]
      have h1 : 0 ≤ φ * dW G c Ptop A v := mul_nonneg hφ0 (hdW v)
      have h2 : 0 ≤ ε * φ * dW G c Ptop A v :=
        mul_nonneg (mul_nonneg hε0' hφ0) (hdW v)
      by_cases hv : v ∈ Ap \ Ar
      · rw [if_pos hv]; linarith
      · rw [if_neg hv]; linarith
    calc φ * cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St)
        = ∑ v ∈ (Ap \ Ar) \ St, φ * dW G c Ptop A v := by
          unfold cutDemand
          rw [Finset.mul_sum]
      _ = ∑ v ∈ (Ap \ Ar) \ St,
            (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mem_sdiff] at hv
          rw [if_pos hv.1]
      _ ≤ ∑ v ∈ A \ St,
            (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub_diff
          intro v _ _
          split_ifs
          · exact mul_nonneg hφ0 (hdW v)
          · exact le_rfl
      _ ≤ ∑ v ∈ A \ St, sw v := Finset.sum_le_sum hpoint
  have hlower : G.boundary (indCap G c A) St +
      φ * cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) ≤
      (auxGraph G).boundary cap S := by
    rw [hsplit, hOeq, hSeq]
    linarith [hTX_nonneg, hTT_nonneg, hSge]
  have hAd_nonneg : 0 ≤ cutDemand (dW G c Ptop A) A :=
    x4e_cutDemand_nonneg hdW A
  have hcdAP_le_Ad : cutDemand (dW G c Ptop A) (Ap \ Ar) ≤
      cutDemand (dW G c Ptop A) A :=
    x4e_cutDemand_mono hdW hsub_ApAr
  -- splitting `Ap \ Ar` into the part kept in `St` and the part outside `St`
  have hcdAP_split : cutDemand (dW G c Ptop A) (Ap \ Ar) =
      cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) +
        cutDemand (dW G c Ptop A) ((Ap \ Ar) ∩ St) := by
    have hsub : (Ap \ Ar) ∩ St ⊆ Ap \ Ar := Finset.inter_subset_left
    have h := x4e_cutDemand_sdiff_add hdW hsub
    have hEq : (Ap \ Ar) \ ((Ap \ Ar) ∩ St) = (Ap \ Ar) \ St := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hEq] at h
    linarith
  have hcdInter_le : cutDemand (dW G c Ptop A) ((Ap \ Ar) ∩ St) ≤
      cutDemand (dW G c Ptop A) (St ∩ Ap) := by
    apply x4e_cutDemand_mono hdW
    intro v hv
    rw [Finset.mem_inter] at hv ⊢
    exact ⟨hv.2, (Finset.mem_sdiff.mp hv.1).1⟩
  have hcdAP_le_split : cutDemand (dW G c Ptop A) (Ap \ Ar) ≤
      cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) +
        cutDemand (dW G c Ptop A) (St ∩ Ap) := by
    linarith [hcdAP_split, hcdInter_le]
  -- conjunct 1
  have hE_le1 : ε ≤ 1 := by linarith [h.hε1]
  have hstep1 : (1 + ε) * (φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
        ε * φ * cutDemand (dW G c Ptop A) A) ≤
      φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
        3 * ε * φ * cutDemand (dW G c Ptop A) A := by
    have hPAd : 0 ≤ φ * cutDemand (dW G c Ptop A) A :=
      mul_nonneg hφ0 hAd_nonneg
    have hEPAd : 0 ≤ ε * φ * cutDemand (dW G c Ptop A) A :=
      mul_nonneg (mul_nonneg hε0' hφ0) hAd_nonneg
    have h1 : ε * φ * cutDemand (dW G c Ptop A) (Ap \ Ar) ≤
        ε * φ * cutDemand (dW G c Ptop A) A := by
      have := mul_le_mul_of_nonneg_left hcdAP_le_Ad (mul_nonneg hε0' hφ0)
      nlinarith
    have h2 : ε * ε * φ * cutDemand (dW G c Ptop A) A ≤
        ε * φ * cutDemand (dW G c Ptop A) A := by
      have hE2 : ε * ε ≤ ε := by nlinarith [hε0', hE_le1]
      have := mul_le_mul_of_nonneg_right hE2 hPAd
      nlinarith
    nlinarith [h1, h2, hPAd, hEPAd]
  have hcdAP_le_diff : φ * cutDemand (dW G c Ptop A) (Ap \ Ar) ≤
      φ * cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) +
        φ * cutDemand (dW G c Ptop A) (St ∩ Ap) := by
    have := mul_le_mul_of_nonneg_left hcdAP_le_split hφ0
    nlinarith
  have hconj1 : G.boundary (indCap G c A) St ≤
      φ * cutDemand (dW G c Ptop A) (St ∩ Ap) +
        3 * ε * φ * cutDemand (dW G c Ptop A) A := by
    have h1 : G.boundary (indCap G c A) St +
        φ * cutDemand (dW G c Ptop A) ((Ap \ Ar) \ St) ≤
        φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
          3 * ε * φ * cutDemand (dW G c Ptop A) A :=
      le_trans hlower (le_trans hbound_upper hstep1)
    linarith
  -- conjunct 2
  have hcdSAr_bound : cutDemand (dW G c Ptop A) (St ∩ Ar) ≤
      ((1 + ε) ^ 2 / 12) * cutDemand (dW G c Ptop A) A := by
    have htwsum : (∑ v ∈ St, tw v) =
        12 * φ * cutDemand (dW G c Ptop A) (St ∩ Ar) := by
      dsimp only [tw, cutDemand]
      rw [Finset.sum_ite_mem]
      rw [Finset.mul_sum]
    have hTge : 12 * φ * cutDemand (dW G c Ptop A) (St ∩ Ar) ≤
        (auxGraph G).boundary cap S := by
      rw [hsplit, hTeq, ← htwsum]
      linarith [hTO_nonneg, hTX_nonneg, hTS_nonneg]
    have hinner : φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
        ε * φ * cutDemand (dW G c Ptop A) A ≤
        (1 + ε) * (φ * cutDemand (dW G c Ptop A) A) := by
      have := mul_le_mul_of_nonneg_left hcdAP_le_Ad hφ0
      have hEPAd : 0 ≤ ε * φ * cutDemand (dW G c Ptop A) A :=
        mul_nonneg (mul_nonneg hε0' hφ0) hAd_nonneg
      nlinarith
    have hupper2 : (auxGraph G).boundary cap S ≤
        (1 + ε) ^ 2 * (φ * cutDemand (dW G c Ptop A) A) := by
      calc (auxGraph G).boundary cap S
          ≤ (1 + ε) * (φ * cutDemand (dW G c Ptop A) (Ap \ Ar) +
              ε * φ * cutDemand (dW G c Ptop A) A) := hbound_upper
        _ ≤ (1 + ε) * ((1 + ε) * (φ * cutDemand (dW G c Ptop A) A)) := by
            exact mul_le_mul_of_nonneg_left hinner (by linarith)
        _ = (1 + ε) ^ 2 * (φ * cutDemand (dW G c Ptop A) A) := by ring
    have hpos : 0 < 12 * φ := mul_pos (by norm_num) h.hφ
    have h1 : cutDemand (dW G c Ptop A) (St ∩ Ar) ≤
        (1 + ε) ^ 2 * cutDemand (dW G c Ptop A) A / 12 := by
      have hmul : cutDemand (dW G c Ptop A) (St ∩ Ar) * (12 * φ) ≤
          ((1 + ε) ^ 2 * cutDemand (dW G c Ptop A) A / 12) * (12 * φ) := by
        calc cutDemand (dW G c Ptop A) (St ∩ Ar) * (12 * φ)
            = 12 * φ * cutDemand (dW G c Ptop A) (St ∩ Ar) := by ring
          _ ≤ (auxGraph G).boundary cap S := hTge
          _ ≤ (1 + ε) ^ 2 * (φ * cutDemand (dW G c Ptop A) A) := hupper2
          _ = ((1 + ε) ^ 2 * cutDemand (dW G c Ptop A) A / 12) * (12 * φ) := by
              field_simp
      exact le_of_mul_le_mul_right hmul hpos
    calc cutDemand (dW G c Ptop A) (St ∩ Ar)
        ≤ (1 + ε) ^ 2 * cutDemand (dW G c Ptop A) A / 12 := h1
      _ = ((1 + ε) ^ 2 / 12) * cutDemand (dW G c Ptop A) A := by ring
  have hratio : (1 + ε) ^ 2 / 12 ≤ (1 : ℝ) / 10 := by
    nlinarith only [hε0', h.hε1]
  have hcdSAr_le10 : cutDemand (dW G c Ptop A) (St ∩ Ar) ≤
      (1 / 10) * cutDemand (dW G c Ptop A) A := by
    calc cutDemand (dW G c Ptop A) (St ∩ Ar)
        ≤ ((1 + ε) ^ 2 / 12) * cutDemand (dW G c Ptop A) A := hcdSAr_bound
      _ ≤ (1 / 10) * cutDemand (dW G c Ptop A) A :=
          mul_le_mul_of_nonneg_right hratio hAd_nonneg
  have hcdStAp_le_sum : cutDemand (dW G c Ptop A) (St ∩ Ap) ≤
      cutDemand (dW G c Ptop A) (St ∩ Ar) +
        cutDemand (dW G c Ptop A) (Ap \ Ar) := by
    have hsub_union : St ∩ Ap ⊆ (St ∩ Ar) ∪ (Ap \ Ar) := by
      intro v hv
      rw [Finset.mem_inter] at hv
      by_cases hvAr : v ∈ Ar
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv.1, hvAr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv.2, hvAr⟩)
    have hdisj : Disjoint (St ∩ Ar) (Ap \ Ar) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
    have hunion : cutDemand (dW G c Ptop A) ((St ∩ Ar) ∪ (Ap \ Ar)) =
        cutDemand (dW G c Ptop A) (St ∩ Ar) +
          cutDemand (dW G c Ptop A) (Ap \ Ar) := by
      unfold cutDemand
      exact Finset.sum_union hdisj
    calc cutDemand (dW G c Ptop A) (St ∩ Ap)
        ≤ cutDemand (dW G c Ptop A) ((St ∩ Ar) ∪ (Ap \ Ar)) :=
          x4e_cutDemand_mono hdW hsub_union
      _ = _ := hunion
  have hcdApAr_le_half : cutDemand (dW G c Ptop A) (Ap \ Ar) ≤
      (1 / 2) * cutDemand (dW G c Ptop A) A := by
    have hsdiff : cutDemand (dW G c Ptop A) (Ap \ Ar) +
        cutDemand (dW G c Ptop A) Ar = cutDemand (dW G c Ptop A) Ap :=
      x4e_cutDemand_sdiff_add hdW h.hArAp
    have hcdAp_le_A : cutDemand (dW G c Ptop A) Ap ≤
        cutDemand (dW G c Ptop A) A := x4e_cutDemand_mono hdW h.hApA
    linarith [hhalf, hsdiff, hcdAp_le_A]
  have hconj2 : cutDemand (dW G c Ptop A) (St ∩ Ap) ≤
      0.6 * cutDemand (dW G c Ptop A) A := by
    have h1 : cutDemand (dW G c Ptop A) (St ∩ Ap) ≤
        (1 / 10) * cutDemand (dW G c Ptop A) A +
          (1 / 2) * cutDemand (dW G c Ptop A) A := by
      linarith [hcdStAp_le_sum, hcdSAr_le10, hcdApAr_le_half]
    have h2 : (1 / 10 : ℝ) * cutDemand (dW G c Ptop A) A +
          (1 / 2) * cutDemand (dW G c Ptop A) A =
        0.6 * cutDemand (dW G c Ptop A) A := by ring
    calc cutDemand (dW G c Ptop A) (St ∩ Ap)
        ≤ (1 / 10) * cutDemand (dW G c Ptop A) A +
            (1 / 2) * cutDemand (dW G c Ptop A) A := h1
      _ = 0.6 * cutDemand (dW G c Ptop A) A := h2
  exact ⟨hconj1, hconj2⟩

end BlockFlow.Approx
