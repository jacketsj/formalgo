import BlockFlow.Approx.Routing
import BlockFlow.Approx.HierBalance

/-!
# LRW Lemma 4.6 (task X1d)

Frozen (manager-written). Source: `briefs/sources/LRW25_sec3_4.tex.txt`. Index shift: the paper's
levels `1..L` are our `0..L-1` (paper level `i` = our `i-1`).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma step_degIn_nonneg (hc : ∀ e, 0 < c e) (F : Fin m → Prop) [DecidablePred F]
    (v : Fin n) : 0 ≤ degIn G c F v := by
  unfold degIn
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

private lemma step_boundary_nonneg (hc : ∀ e, 0 < c e) (S : Finset (Fin n)) :
    0 ≤ G.boundary c S := by
  unfold Digraph.boundary
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact le_of_lt (hc e)
  · exact le_rfl

private lemma step_cutDemand_sub (f g : Fin n → ℝ) (C : Finset (Fin n)) :
    cutDemand (fun v => f v - g v) C = cutDemand f C - cutDemand g C := by
  unfold cutDemand
  rw [Finset.sum_sub_distrib]

private lemma step_cutDemand_smul (a : ℝ) (f : Fin n → ℝ) (C : Finset (Fin n)) :
    cutDemand (fun v => a * f v) C = a * cutDemand f C := by
  unfold cutDemand
  rw [Finset.mul_sum]

private lemma step_mem_refCluster_self (P : ℕ → Fin n → ℕ) (L k : ℕ) (v : Fin n) :
    v ∈ refCluster P L k v := by
  simp [refCluster]

private lemma step_refCluster_eq_of_mem {P : ℕ → Fin n → ℕ} {L k : ℕ} {u v : Fin n}
    (h : u ∈ refCluster P L k v) :
    refCluster P L k u = refCluster P L k v := by
  have h' : ∀ j, k ≤ j → j < L → P j u = P j v := by
    simpa [refCluster] using h
  ext x
  simp only [refCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx j hj1 hj2
    exact (hx j hj1 hj2).trans (h' j hj1 hj2)
  · intro hx j hj1 hj2
    exact (hx j hj1 hj2).trans (h' j hj1 hj2).symm

private lemma step_refCluster_subset_cluster (P : ℕ → Fin n → ℕ) (L k : ℕ) (hk : k < L)
    (u : Fin n) : refCluster P L k u ⊆ cluster (P k) u := by
  intro x hx
  have hx' : ∀ j, k ≤ j → j < L → P j x = P j u := by
    simpa [refCluster] using hx
  simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx' k (le_refl k) hk

private lemma step_cutDemand_cluster_eq_zero_of_refCluster
    (P : ℕ → Fin n → ℕ) (L k : ℕ) (hk : k < L) (f : Fin n → ℝ)
    (hf : ∀ v, cutDemand f (refCluster P L k v) = 0) :
    ∀ w, cutDemand f (cluster (P k) w) = 0 := by
  classical
  intro w
  set C := cluster (P k) w
  have hmaps : ∀ u ∈ C, refCluster P L k u ∈ C.image (fun u => refCluster P L k u) := by
    intro u hu
    exact Finset.mem_image_of_mem _ hu
  unfold cutDemand
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  apply Finset.sum_eq_zero
  intro R hR
  rcases Finset.mem_image.mp hR with ⟨u, huC, rfl⟩
  have hfiber : C.filter (fun x => refCluster P L k x = refCluster P L k u) =
      refCluster P L k u := by
    ext x
    constructor
    · intro hx
      have hx' := Finset.mem_filter.mp hx
      have hEq : refCluster P L k x = refCluster P L k u := hx'.2
      have hxself : x ∈ refCluster P L k x := step_mem_refCluster_self P L k x
      rwa [hEq] at hxself
    · intro hxR
      have hEq : refCluster P L k x = refCluster P L k u :=
        step_refCluster_eq_of_mem hxR
      have hxC : x ∈ C := by
        have hxclu : x ∈ cluster (P k) u := step_refCluster_subset_cluster P L k hk u hxR
        have hu' : P k u = P k w := by
          simpa [C, cluster] using huC
        simp only [C, cluster, Finset.mem_filter, Finset.mem_univ, true_and] at hxclu ⊢
        rw [hxclu, hu']
      exact Finset.mem_filter.mpr ⟨hxC, hEq⟩
  rw [hfiber]
  exact hf u

-- Sketch (paper proof of Lemma 4.6): t(v) = s(C)·degR(i+1)(v)/δC on each cluster C of R≥(i+1)
-- (`sum_degR_cluster`; t(C) = s(C)); apply `balance` to (s − t)/2 (|·| ≤ degR i by `degR_mono`),
-- double the flow (8Lβ); the leftover 2y has y(C) = 0 on clusters of P(i+1) and
-- |y| ≤ 4Lβ·deg_{∂P_i ∪ ∂C} on C, so Hyp.mixing routes y/(4Lβ) with congestion α; scale by 8Lβ;
-- total 8Lβ + 8Lαβ ≤ 16Lαβ.
theorem step {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β)
    (i : ℕ) (hi : i + 1 < L) {s : Fin n → ℝ}
    (hs : ∀ v, |s v| ≤ degIn G c (CrossR G P L i) v)
    (hsC : ∀ v, |cutDemand s (refCluster P L (i + 1) v)| ≤
      G.boundary c (refCluster P L (i + 1) v)) :
    ∃ t : Fin n → ℝ, (∀ v, |t v| ≤ degIn G c (CrossR G P L (i + 1)) v) ∧
      (∀ v, cutDemand (fun u => s u - t u) (refCluster P L (i + 1) v) = 0) ∧
      Routable G c (fun v => s v - t v) (16 * L * α * β) := by
  classical
  have hLpos : 0 < L := by omega
  have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hβpos : (0 : ℝ) < β := lt_of_lt_of_le (by norm_num) h.one_le_β
  let dR1 : Fin n → ℝ := fun v => degIn G c (CrossR G P L (i + 1)) v
  let R : Fin n → Finset (Fin n) := fun v => refCluster P L (i + 1) v
  let δ : Fin n → ℝ := fun v => G.boundary c (R v)
  let t : Fin n → ℝ := fun v =>
    if δ v = 0 then 0 else cutDemand s (R v) * dR1 v / δ v
  -- Bound on t
  have ht_bound : ∀ v, |t v| ≤ dR1 v := by
    intro v
    have hdR1_nonneg : 0 ≤ dR1 v :=
      step_degIn_nonneg G c hc (CrossR G P L (i + 1)) v
    have hδ_nonneg : 0 ≤ δ v := step_boundary_nonneg G c hc (R v)
    by_cases h0 : δ v = 0
    · dsimp only [t]
      rw [if_pos h0, abs_zero]
      exact hdR1_nonneg
    · have hδpos : 0 < δ v := lt_of_le_of_ne hδ_nonneg (Ne.symm h0)
      have hsR : |cutDemand s (R v)| ≤ δ v := by
        simpa [R, δ] using hsC v
      dsimp only [t]
      rw [if_neg h0, abs_div, abs_mul, abs_of_nonneg hdR1_nonneg, abs_of_pos hδpos]
      rw [div_le_iff₀ hδpos]
      calc
        |cutDemand s (R v)| * dR1 v ≤ δ v * dR1 v :=
          mul_le_mul_of_nonneg_right hsR hdR1_nonneg
        _ = dR1 v * δ v := by ring
  -- Balance of s - t on R≥(i+1)
  have ht_bal : ∀ v, cutDemand (fun u => s u - t u) (R v) = 0 := by
    intro v
    have hsumdeg : ∑ u ∈ R v, dR1 u = δ v := by
      simpa [R, δ, dR1] using sum_degR_cluster G c P L (i + 1) v
    have htC : cutDemand t (R v) = cutDemand s (R v) := by
      have hδ_nonneg : 0 ≤ δ v := step_boundary_nonneg G c hc (R v)
      by_cases h0 : δ v = 0
      · have hs_zero : cutDemand s (R v) = 0 := by
          have hsR : |cutDemand s (R v)| ≤ δ v := by
            simpa [R, δ] using hsC v
          have hle : |cutDemand s (R v)| ≤ 0 := by simpa [h0] using hsR
          exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
        have htzero : cutDemand t (R v) = 0 := by
          unfold cutDemand
          apply Finset.sum_eq_zero
          intro u hu
          have hRu : R u = R v := step_refCluster_eq_of_mem hu
          have hδu : δ u = 0 := by
            rw [show δ u = δ v by dsimp [δ]; rw [hRu], h0]
          dsimp only [t]
          rw [if_pos hδu]
        rw [htzero, hs_zero]
      · have hδpos : 0 < δ v := lt_of_le_of_ne hδ_nonneg (Ne.symm h0)
        have hb0 : G.boundary c (R v) ≠ 0 := by simpa [δ] using h0
        have hsum_t : ∑ u ∈ R v, t u = cutDemand s (R v) := by
          have hcongr : ∀ u ∈ R v, t u =
              cutDemand s (R v) * dR1 u / G.boundary c (R v) := by
            intro u hu
            have hRu : R u = R v := step_refCluster_eq_of_mem hu
            have hδu : δ u = δ v := by dsimp [δ]; rw [hRu]
            have hsu : cutDemand s (R u) = cutDemand s (R v) := by rw [hRu]
            dsimp only [t]
            rw [if_neg (by rw [hδu]; exact h0)]
            rw [hsu]
            change cutDemand s (R v) * dR1 u / δ u =
              cutDemand s (R v) * dR1 u / δ v
            rw [hδu]
          unfold cutDemand
          rw [Finset.sum_congr rfl hcongr]
          rw [← Finset.sum_div]
          rw [← Finset.mul_sum]
          rw [hsumdeg]
          change cutDemand s (R v) * G.boundary c (R v) / G.boundary c (R v) =
            cutDemand s (R v)
          field_simp [hb0]
        unfold cutDemand
        rw [hsum_t]
        rfl
    rw [step_cutDemand_sub]
    rw [htC]
    ring
  -- x = (s - t)/2 satisfies the bound for balance
  let x : Fin n → ℝ := fun v => (1 / 2 : ℝ) * (s v - t v)
  have hx_bound : ∀ v, |x v| ≤ degIn G c (CrossR G P L i) v := by
    intro v
    have hdR1_le : dR1 v ≤ degIn G c (CrossR G P L i) v :=
      degR_mono G c P L i hc v
    have htri : |s v - t v| ≤ |s v| + |t v| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (s v) (-t v)
    have hdegnonneg : 0 ≤ degIn G c (CrossR G P L i) v :=
      step_degIn_nonneg G c hc (CrossR G P L i) v
    dsimp only [x]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : (1 / 2 : ℝ) * |s v - t v| ≤ (1 / 2 : ℝ) * (|s v| + |t v|) :=
      mul_le_mul_of_nonneg_left htri (by norm_num)
    have h2 : (1 / 2 : ℝ) * (|s v| + |t v|) ≤ degIn G c (CrossR G P L i) v := by
      have hs' := hs v
      have ht' := ht_bound v
      have hsum : |s v| + |t v| ≤ 2 * degIn G c (CrossR G P L i) v := by
        have := add_le_add hs' ht'
        linarith
      linarith
    linarith
  -- Apply balance to x
  obtain ⟨y, hy_bound, hy_bal, hy_flow⟩ :=
    balance G c hc h i hi (x := x) hx_bound
  -- x is balanced on clusters of P(i+1)
  have hsub_cluster_zero : ∀ C : Clusters (P (i + 1)), cutDemand (fun v => s v - t v) C.1 = 0 := by
    intro C
    rcases C.2 with ⟨w, hw⟩
    have hallw : ∀ w, cutDemand (fun v => s v - t v) (cluster (P (i + 1)) w) = 0 :=
      step_cutDemand_cluster_eq_zero_of_refCluster P L (i + 1) hi
        (fun v => s v - t v) ht_bal
    rw [hw]
    exact hallw w
  have hx_bal : ∀ C : Clusters (P (i + 1)), cutDemand x C.1 = 0 := by
    intro C
    have hx_eq : x = fun v => (1 / 2 : ℝ) * (s v - t v) := rfl
    rw [hx_eq, step_cutDemand_smul]
    rw [hsub_cluster_zero C]
    ring
  have hy_balC : ∀ C : Clusters (P (i + 1)), cutDemand y C.1 = 0 := by
    intro C
    have hxy := hy_bal C
    have hsub := step_cutDemand_sub x y C.1
    have hx0 := hx_bal C
    rw [hsub, hx0] at hxy
    linarith
  -- Flow for (s - t) - 2y from doubling the balance flow
  have hflow1 : Routable G c (fun v => (s v - t v) - 2 * y v) (8 * L * β) := by
    have hscaled := route_scale G c 2 (by norm_num : (0 : ℝ) ≤ 2) hy_flow
    have hcongr : ∀ v, 2 * (x v - y v) = (s v - t v) - 2 * y v := by
      intro v
      dsimp only [x]
      ring
    have hflow := route_congr G c hcongr hscaled
    have hbound_eq : 2 * (4 * (L : ℝ) * β) = 8 * L * β := by ring
    -- rewrite the congestion
    rcases hflow with ⟨f, hfdiv, hfb⟩
    refine ⟨f, hfdiv, ?_⟩
    intro e
    have h := hfb e
    rwa [hbound_eq] at h
  -- Flow for 2y from mixing
  let h4pos : 0 < (4 : ℝ) * L * β := by positivity
  let b : Clusters (P (i + 1)) → Fin n → ℝ := fun C v =>
    (if v ∈ C.1 then y v else 0) / (4 * L * β)
  have hsum_ite (C : Finset (Fin n)) :
      (∑ v : Fin n, if v ∈ C then y v else 0) = cutDemand y C := by
    unfold cutDemand
    rw [Finset.sum_ite_mem]
    simp
  have hb_cond : ∀ C : Clusters (P (i + 1)),
      ZeroSum (b C) ∧ ∀ v, |b C v| ≤ mixWeight G c (P i) C.1 v := by
    intro C
    constructor
    · unfold ZeroSum
      have hdiv : (∑ v : Fin n, b C v) =
          (∑ v : Fin n, if v ∈ C.1 then y v else 0) / (4 * L * β) := by
        dsimp only [b]
        rw [Finset.sum_div]
      rw [hdiv, hsum_ite, hy_balC C]
      simp
    · intro v
      by_cases hv : v ∈ C.1
      · have hmix : mixWeight G c (P i) C.1 v =
            degIn G c (fun e => CrossP G (P i) e ∨ CrossS G C.1 e) v := by
          unfold mixWeight
          simp [hv]
        rw [hmix]
        have hbval : b C v = y v / (4 * L * β) := by dsimp only [b]; simp [hv]
        rw [hbval, abs_div, abs_of_pos h4pos]
        have hyv := hy_bound v
        -- Compare deg_{P(i+1)}(v) with deg_{CrossS C}(v)
        have hdegPnext_le :
            degIn G c (CrossP G (P (i + 1))) v ≤
              degIn G c (CrossS G C.1) v := by
          rcases C.2 with ⟨w, hw⟩
          have hvC : v ∈ cluster (P (i + 1)) w := by simpa [hw] using hv
          have hvw : P (i + 1) v = P (i + 1) w := by
            simpa [cluster] using hvC
          unfold degIn
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            rcases he with ⟨hcP, hinc⟩
            refine ⟨?_, hinc⟩
            change P (i + 1) (G.tail e) ≠ P (i + 1) (G.head e) at hcP
            change G.Crosses C.1 e
            rcases hinc with ⟨ht, hhne⟩ | ⟨hh, htne⟩
            · left
              refine ⟨?_, ?_⟩
              · rw [ht]; exact hv
              · intro hmem
                rw [hw] at hmem
                have hmem' : P (i + 1) (G.head e) = P (i + 1) w := by
                  simpa [cluster] using hmem
                have htailw : P (i + 1) (G.tail e) = P (i + 1) w := by
                  rw [ht]; exact hvw
                exact hcP (htailw.trans hmem'.symm)
            · right
              refine ⟨?_, ?_⟩
              · intro hmem
                rw [hw] at hmem
                have hmem' : P (i + 1) (G.tail e) = P (i + 1) w := by
                  simpa [cluster] using hmem
                have hheadw : P (i + 1) (G.head e) = P (i + 1) w := by
                  rw [hh]; exact hvw
                exact hcP (hmem'.trans hheadw.symm)
              · rw [hh]; exact hv
          · intro e _ _
            exact le_of_lt (hc e)
        have hdegPi_le :
            degIn G c (CrossP G (P i)) v ≤
              degIn G c (fun e => CrossP G (P i) e ∨ CrossS G C.1 e) v := by
          unfold degIn
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨Or.inl he.1, he.2⟩
          · intro e _ _
            exact le_of_lt (hc e)
        have hdegC_le :
            degIn G c (CrossS G C.1) v ≤
              degIn G c (fun e => CrossP G (P i) e ∨ CrossS G C.1 e) v := by
          unfold degIn
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨Or.inr he.1, he.2⟩
          · intro e _ _
            exact le_of_lt (hc e)
        let ORdeg := degIn G c (fun e => CrossP G (P i) e ∨ CrossS G C.1 e) v
        have hORnonneg : 0 ≤ ORdeg :=
          step_degIn_nonneg G c hc (fun e => CrossP G (P i) e ∨ CrossS G C.1 e) v
        have hfac_le : 2 * L * β * degIn G c (CrossP G (P (i + 1))) v ≤
            2 * L * β * degIn G c (CrossS G C.1) v :=
          mul_le_mul_of_nonneg_left hdegPnext_le (by positivity)
        have hbound2 : |y v| ≤ 2 * ORdeg + 2 * L * β * ORdeg := by
          have h1 := hyv
          have h2 : 2 * degIn G c (CrossP G (P i)) v ≤ 2 * ORdeg :=
            mul_le_mul_of_nonneg_left hdegPi_le (by norm_num)
          have h3 : 2 * L * β * degIn G c (CrossP G (P (i + 1))) v ≤
              2 * L * β * ORdeg := by
            calc
              _ ≤ 2 * L * β * degIn G c (CrossS G C.1) v := hfac_le
              _ ≤ 2 * L * β * ORdeg :=
                mul_le_mul_of_nonneg_left hdegC_le (by positivity)
          linarith
        have hLβ_one : 1 ≤ L * β := by
          have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
          have hβ1 : (1 : ℝ) ≤ β := h.one_le_β
          calc
            (1 : ℝ) = 1 * 1 := by ring
            _ ≤ L * β := mul_le_mul hL1 hβ1 (by norm_num) (by linarith)
        have hcoeff : 2 + 2 * L * β ≤ 4 * L * β := by nlinarith
        have hy_le_or : |y v| ≤ 4 * L * β * ORdeg := by
          have hcoeff' : 2 * ORdeg + 2 * L * β * ORdeg = (2 + 2 * L * β) * ORdeg := by ring
          rw [hcoeff'] at hbound2
          calc
            |y v| ≤ (2 + 2 * L * β) * ORdeg := hbound2
            _ ≤ (4 * L * β) * ORdeg :=
              mul_le_mul_of_nonneg_right hcoeff hORnonneg
        rw [div_le_iff₀ h4pos]
        calc
          |y v| ≤ 4 * L * β * ORdeg := hy_le_or
          _ = ORdeg * (4 * L * β) := by ring
      · have hbval : b C v = 0 := by dsimp only [b]; simp [hv]
        have hmix : mixWeight G c (P i) C.1 v = 0 := by
          unfold mixWeight
          simp [hv]
        rw [hbval, hmix, abs_zero]
  have hmixflow : Routable G c (fun v => ∑ C : Clusters (P (i + 1)), b C v) α :=
    h.mixing i hi b hb_cond
  have hsum_b : ∀ v, (∑ C : Clusters (P (i + 1)), b C v) = y v / (4 * L * β) := by
    intro v
    let Cv : Clusters (P (i + 1)) := ⟨cluster (P (i + 1)) v, ⟨v, rfl⟩⟩
    rw [Finset.sum_eq_single Cv]
    · have hvmem : v ∈ Cv.1 := by
        simp [Cv, cluster]
      dsimp only [b]
      simp [hvmem]
    · intro C _ hCne
      have hvnot : v ∉ C.1 := by
        intro hv
        apply hCne
        rcases C.2 with ⟨w, hw⟩
        apply Subtype.ext
        change C.1 = Cv.1
        rw [hw]
        show cluster (P (i + 1)) w = cluster (P (i + 1)) v
        have hvw : P (i + 1) w = P (i + 1) v := by
          have hv' : v ∈ cluster (P (i + 1)) w := by simpa [hw] using hv
          have hv'' : P (i + 1) v = P (i + 1) w := by simpa [cluster] using hv'
          exact hv''.symm
        unfold cluster
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu; rw [hu, hvw]
        · intro hu; rw [hu, ← hvw]
      dsimp only [b]
      simp [hvnot]
    · intro h; exact absurd (Finset.mem_univ Cv) h
  have hamix_congr : ∀ v,
      (∑ C : Clusters (P (i + 1)), b C v) = y v / (4 * L * β) := hsum_b
  have hmixflow' : Routable G c (fun v => y v / (4 * L * β)) α :=
    route_congr G c (fun v => hsum_b v) hmixflow
  have hflow2 : Routable G c (fun v => 2 * y v) (8 * L * α * β) := by
    let r : ℝ := 8 * L * β
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hscaled := route_scale G c r hr hmixflow'
    have hcongr : ∀ v, r * (y v / (4 * L * β)) = 2 * y v := by
      intro v
      dsimp [r]
      field_simp [ne_of_gt hLposR, ne_of_gt hβpos]
      ring
    have hflow := route_congr G c hcongr hscaled
    have hbound_le : r * α ≤ 8 * L * α * β := by
      dsimp [r]; nlinarith
    exact route_mono G c (fun e => (hc e).le) hbound_le hflow
  -- Combine the flows
  have hadd := route_add G c hflow1 hflow2
  have hfinal_congr : ∀ v, ((s v - t v) - 2 * y v) + 2 * y v = s v - t v := by
    intro v; ring
  have hfinal := route_congr G c (fun v => hfinal_congr v) hadd
  have hineq : 8 * L * β + 8 * L * α * β ≤ 16 * L * α * β := by
    have h8Lβ_nonneg : 0 ≤ 8 * L * β := by positivity
    calc
      8 * L * β + 8 * L * α * β = 8 * L * β * (1 + α) := by ring
      _ ≤ 8 * L * β * (2 * α) :=
        mul_le_mul_of_nonneg_left (by linarith [h.one_le_α]) h8Lβ_nonneg
      _ = 16 * L * α * β := by ring
  have hfinal' := route_mono G c (fun e => (hc e).le) hineq hfinal
  exact ⟨t, ht_bound, ht_bal, hfinal'⟩

end BlockFlow.Approx
