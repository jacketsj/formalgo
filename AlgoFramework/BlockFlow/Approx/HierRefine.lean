import BlockFlow.Approx.Hierarchy

/-!
# LRW Claims 4.3–4.4: structure of the refinements (task X1a)

Frozen (manager-written). Source: `briefs/sources/LRW25_sec3_4.tex.txt`. Index shift: the paper's
levels `1..L` are our `0..L-1` (paper level `i` = our `i-1`).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma degIn_ite (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    degIn G c F v =
      ∑ e : Fin m,
        if F e ∧ ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
        then c e else 0 := by
  rw [degIn]
  simp only [Finset.sum_filter]

private lemma crossR_step (P : ℕ → Fin n → ℕ) (L i : ℕ) (e : Fin m)
    (h : CrossR G P L (i + 1) e) : CrossR G P L i e := by
  rcases h with ⟨j, hj, hne⟩
  refine ⟨j, ?_, hne⟩
  simp only [Finset.mem_Ico] at hj ⊢
  omega

private lemma mem_refCluster_iff (P : ℕ → Fin n → ℕ) (L i : ℕ) (u v : Fin n) :
    u ∈ refCluster P L i v ↔ ∀ j, i ≤ j → j < L → P j u = P j v := by
  simp [refCluster]

-- Sketch: `CrossR (i+1) e → CrossR i e`; capacities are positive.
theorem degR_mono (P : ℕ → Fin n → ℕ) (L i : ℕ) (hc : ∀ e, 0 < c e) (v : Fin n) :
    degIn G c (CrossR G P L (i + 1)) v ≤ degIn G c (CrossR G P L i) v := by
  classical
  rw [degIn, degIn]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨crossR_step G P L i e he.1, he.2⟩
  · intro e _ _
    exact le_of_lt (hc e)

-- Sketch (Claim 4.4): an edge crossing `R≥i` but not `R≥i+1` separates its endpoints at level `i`.
theorem degR_diff (P : ℕ → Fin n → ℕ) (L i : ℕ) (hc : ∀ e, 0 < c e) (hi : i < L) (v : Fin n) :
    degIn G c (CrossR G P L i) v - degIn G c (CrossR G P L (i + 1)) v ≤
      degIn G c (CrossP G (P i)) v := by
  classical
  let inc : Fin m → Prop := fun e =>
    (G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v)
  let A : Finset (Fin m) := Finset.univ.filter (fun e => CrossR G P L i e ∧ inc e)
  let B : Finset (Fin m) := Finset.univ.filter (fun e => CrossR G P L (i + 1) e ∧ inc e)
  let D : Finset (Fin m) := Finset.univ.filter (fun e => CrossP G (P i) e ∧ inc e)
  have hBA : B ⊆ A := by
    intro e he
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨crossR_step G P L i e he.1, he.2⟩
  have hD : A \ B ⊆ D := by
    intro e he
    have heAB := Finset.mem_sdiff.mp he
    have heA : e ∈ A := heAB.1
    have hnotB : e ∉ B := heAB.2
    have heR : CrossR G P L i e ∧ inc e := by simpa [A] using heA
    rcases heR with ⟨hR, hinc⟩
    have hcrossi : CrossP G (P i) e := by
      rcases hR with ⟨j, hj, hne⟩
      have hj' : i ≤ j ∧ j < L := by simpa using hj
      by_contra heq
      have hjne : i + 1 ≤ j := by
        have hij : i ≠ j := by
          intro hij
          subst hij
          exact hne (by simpa [CrossP] using not_not.mp heq)
        omega
      have hmem : e ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨j, by simp only [Finset.mem_Ico]; exact ⟨hjne, hj'.2⟩, hne⟩, hinc⟩
      exact hnotB hmem
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hcrossi, hinc⟩
  have hAdecomp :
      (∑ e ∈ A, c e) = (∑ e ∈ A \ B, c e) + (∑ e ∈ B, c e) := by
    rw [Finset.sum_sdiff hBA]
  have hdegA : degIn G c (CrossR G P L i) v = ∑ e ∈ A, c e := by
    rw [degIn_ite G c (CrossR G P L i) v, ← Finset.sum_filter]
  have hdegB : degIn G c (CrossR G P L (i + 1)) v = ∑ e ∈ B, c e := by
    rw [degIn_ite G c (CrossR G P L (i + 1)) v, ← Finset.sum_filter]
  have hdegD : degIn G c (CrossP G (P i)) v = ∑ e ∈ D, c e := by
    rw [degIn_ite G c (CrossP G (P i)) v, ← Finset.sum_filter]
  rw [hdegA, hdegB, hdegD, hAdecomp]
  have hsum_ite : ∀ S : Finset (Fin m), (∑ e ∈ S, c e) =
      ∑ e : Fin m, if e ∈ S then c e else 0 := by
    intro S
    rw [Finset.sum_ite_mem]
    simp
  have hle : (∑ e ∈ A \ B, c e) ≤ ∑ e ∈ D, c e := by
    rw [hsum_ite (A \ B), hsum_ite D]
    apply Finset.sum_le_sum
    intro e _
    by_cases heAB : e ∈ A \ B
    · have heD : e ∈ D := hD heAB
      simp [heAB, heD, le_of_lt (hc e)]
    · by_cases heD : e ∈ D
      · simp [heAB, heD, le_of_lt (hc e)]
      · simp [heAB, heD]
  linarith

private lemma degIn_cluster_coeff (P : ℕ → Fin n → ℕ) (L i : ℕ) (v : Fin n)
    (e : Fin m) :
    (∑ u ∈ refCluster P L i v,
        (if CrossR G P L i e ∧
            ((G.tail e = u ∧ G.head e ≠ u) ∨ (G.head e = u ∧ G.tail e ≠ u))
         then c e else 0)) =
      (if G.Crosses (refCluster P L i v) e then c e else 0) := by
  classical
  set C := refCluster P L i v
  set t := G.tail e with ht
  set h := G.head e with hh
  change (∑ u ∈ C,
      (if CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))
       then c e else 0)) =
    (if G.Crosses C e then c e else 0)
  by_cases hth : t = h
  · have hcond : ∀ u : Fin n,
        ¬ (CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))) := by
      intro u ⟨_, hinc⟩
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (by rw [← hth, h1])
      · exact h2 (by rw [hth, h1])
    have htailhead : G.tail e = G.head e := by
      rw [← ht, ← hh]
      exact hth
    have hcrosses : ¬ G.Crosses C e := by
      intro hc
      rcases hc with ⟨htC', hhC'⟩ | ⟨htC', hhC'⟩
      · exact hhC' (by rwa [htailhead] at htC')
      · exact htC' (by rwa [← htailhead] at hhC')
    rw [Finset.sum_eq_zero (fun u _ => by simp [hcond u]), if_neg hcrosses]
  · by_cases htC : t ∈ C
    · by_cases hhC : h ∈ C
      · have hnotR : ¬ CrossR G P L i e := by
          rintro ⟨j, hj, hne⟩
          have hj' : i ≤ j ∧ j < L := by simpa using hj
          have htmem := (mem_refCluster_iff P L i t v).mp htC j hj'.1 hj'.2
          have hhmem := (mem_refCluster_iff P L i h v).mp hhC j hj'.1 hj'.2
          have hne' : P j t ≠ P j h := by simpa [ht, hh] using hne
          exact hne' (htmem.trans hhmem.symm)
        have hsumzero : ∀ u ∈ C,
            (if CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))
             then c e else 0) = 0 := by
          intro u _
          simp [hnotR]
        have hcrosses : ¬ G.Crosses C e := by
          intro hc
          rcases hc with ⟨_, hhC'⟩ | ⟨htC', _⟩
          · exact hhC' (by rwa [hh] at hhC)
          · exact htC' (by rwa [ht] at htC)
        rw [Finset.sum_eq_zero hsumzero, if_neg hcrosses]
      · have hR : CrossR G P L i e := by
          have hnotmem : ¬ (∀ j, i ≤ j → j < L → P j h = P j v) := by
            intro hall
            exact hhC ((mem_refCluster_iff P L i h v).mpr hall)
          push Not at hnotmem
          rcases hnotmem with ⟨j, hj1, hj2, hne⟩
          refine ⟨j, by simp only [Finset.mem_Ico]; exact ⟨hj1, hj2⟩, ?_⟩
          have htmem := (mem_refCluster_iff P L i t v).mp htC j hj1 hj2
          rw [← ht, ← hh, htmem]
          exact Ne.symm hne
        have hsum :
            (∑ u ∈ C,
              (if CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))
               then c e else 0)) = c e := by
          trans (if CrossR G P L i e ∧ ((t = t ∧ h ≠ t) ∨ (h = t ∧ t ≠ t))
              then c e else 0)
          · apply Finset.sum_eq_single t
            · intro u hu hune
              have hnotcond : ¬ (CrossR G P L i e ∧
                  ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))) := by
                intro ⟨_, hinc⟩
                rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hune h1.symm
                · exact hhC (by rw [h1]; exact hu)
              simp [hnotcond]
            · intro htnot
              exact absurd htC htnot
          · simp [hR, hth, Ne.symm hth]
        have hcrosses : G.Crosses C e :=
          Or.inl ⟨by simpa [ht] using htC, by simpa [hh] using hhC⟩
        rw [hsum, if_pos hcrosses]
    · by_cases hhC : h ∈ C
      · have hR : CrossR G P L i e := by
          have hnotmem : ¬ (∀ j, i ≤ j → j < L → P j t = P j v) := by
            intro hall
            exact htC ((mem_refCluster_iff P L i t v).mpr hall)
          push Not at hnotmem
          rcases hnotmem with ⟨j, hj1, hj2, hne⟩
          refine ⟨j, by simp only [Finset.mem_Ico]; exact ⟨hj1, hj2⟩, ?_⟩
          have hhmem := (mem_refCluster_iff P L i h v).mp hhC j hj1 hj2
          rw [← ht, ← hh, hhmem]
          exact hne
        have hsum :
            (∑ u ∈ C,
              (if CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))
               then c e else 0)) = c e := by
          trans (if CrossR G P L i e ∧ ((t = h ∧ h ≠ h) ∨ (h = h ∧ t ≠ h))
              then c e else 0)
          · apply Finset.sum_eq_single h
            · intro u hu hune
              have hnotcond : ¬ (CrossR G P L i e ∧
                  ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))) := by
                intro ⟨_, hinc⟩
                rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact htC (by rw [h1]; exact hu)
                · exact hune h1.symm
              simp [hnotcond]
            · intro hhnot
              exact absurd hhC hhnot
          · simp [hR, hth]
        have hcrosses : G.Crosses C e :=
          Or.inr ⟨by simpa [ht] using htC, by simpa [hh] using hhC⟩
        rw [hsum, if_pos hcrosses]
      · have hsumzero : ∀ u ∈ C,
            (if CrossR G P L i e ∧ ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))
             then c e else 0) = 0 := by
          intro u hu
          have hnotcond : ¬ (CrossR G P L i e ∧
              ((t = u ∧ h ≠ u) ∨ (h = u ∧ t ≠ u))) := by
            intro ⟨_, hinc⟩
            rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact htC (by rw [h1]; exact hu)
            · exact hhC (by rw [h1]; exact hu)
          simp [hnotcond]
        have hcrosses : ¬ G.Crosses C e := by
          intro hc
          rcases hc with ⟨htC', _⟩ | ⟨_, hhC'⟩
          · exact htC (by simpa [ht] using htC')
          · exact hhC (by simpa [hh] using hhC')
        rw [Finset.sum_eq_zero hsumzero, if_neg hcrosses]

-- Sketch: the edges of `∂C` for a cluster `C` of `R≥i` are exactly the edges with one endpoint in
-- `C` that cross `R≥i`; summing degrees over `C` counts each once.
theorem sum_degR_cluster (P : ℕ → Fin n → ℕ) (L i : ℕ) (v : Fin n) :
    ∑ u ∈ refCluster P L i v, degIn G c (CrossR G P L i) u = G.boundary c (refCluster P L i v) := by
  classical
  set C := refCluster P L i v
  change ∑ u ∈ C, degIn G c (CrossR G P L i) u =
    ∑ e : Fin m, if G.Crosses C e then c e else 0
  calc
    ∑ u ∈ C, degIn G c (CrossR G P L i) u
        = ∑ u ∈ C, ∑ e : Fin m,
            if CrossR G P L i e ∧
              ((G.tail e = u ∧ G.head e ≠ u) ∨ (G.head e = u ∧ G.tail e ≠ u))
            then c e else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          rw [degIn_ite G c (CrossR G P L i) u]
    _ = ∑ e : Fin m, ∑ u ∈ C,
            if CrossR G P L i e ∧
              ((G.tail e = u ∧ G.head e ≠ u) ∨ (G.head e = u ∧ G.tail e ≠ u))
            then c e else 0 := Finset.sum_comm
    _ = ∑ e : Fin m, if G.Crosses C e then c e else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          exact degIn_cluster_coeff G c P L i v e

-- Sketch: `R≥(L-1)` is the partition `P (L-1)`.
theorem crossR_top (P : ℕ → Fin n → ℕ) (L : ℕ) (hL : 0 < L) (e : Fin m) :
    CrossR G P L (L - 1) e ↔ CrossP G (P (L - 1)) e := by
  constructor
  · rintro ⟨j, hj, hne⟩
    simp only [Finset.mem_Ico] at hj
    have hj_eq : j = L - 1 := by omega
    subst hj_eq
    exact hne
  · intro hne
    exact ⟨L - 1, by simp only [Finset.mem_Ico]; omega, hne⟩


end BlockFlow.Approx
