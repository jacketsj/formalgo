import BlockFlow.Approx.Routing
import BlockFlow.Approx.HierStep

/-!
# LRW Lemmas 4.7/4.5, Lemma 4.2, Theorem 4.1, bridge to G5 (task X1e)

Frozen (manager-written). Source: `briefs/sources/LRW25_sec3_4.tex.txt`. Index shift: the paper's
levels `1..L` are our `0..L-1` (paper level `i` = our `i-1`).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma main_routable_bound {b : Fin n → ℝ} {r s : ℝ} (hb : Routable G c b r)
    (h : r = s) : Routable G c b s := by
  rcases hb with ⟨f, hfdiv, hfb⟩
  refine ⟨f, hfdiv, ?_⟩
  intro e
  rw [← h]
  exact hfb e

private lemma main_cutDemand_sub (f g : Fin n → ℝ) (C : Finset (Fin n)) :
    cutDemand (fun v => f v - g v) C = cutDemand f C - cutDemand g C := by
  unfold cutDemand
  rw [Finset.sum_sub_distrib]

private lemma main_refCluster_eq_of_mem {P : ℕ → Fin n → ℕ} {L k : ℕ} {u v : Fin n}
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

private lemma main_refCluster_subset (P : ℕ → Fin n → ℕ) (L i j : ℕ) (hij : i ≤ j)
    (v : Fin n) : refCluster P L i v ⊆ refCluster P L j v := by
  intro u hu
  have hu' : ∀ k, i ≤ k → k < L → P k u = P k v := by
    simpa [refCluster] using hu
  simp only [refCluster, Finset.mem_filter, Finset.mem_univ, true_and]
  intro k hk1 hk2
  exact hu' k (le_trans hij hk1) hk2

private lemma main_refCluster_mem_cutFamily (P : ℕ → Fin n → ℕ) (L i : ℕ) (v : Fin n)
    (hi : i < L) : refCluster P L i v ∈ cutFamily P L := by
  unfold cutFamily
  apply Finset.mem_image.mpr
  refine ⟨(i, v), ?_, rfl⟩
  simp [Finset.mem_range, hi]

private lemma main_cutDemand_zero_of_refine {P : ℕ → Fin n → ℕ} {L a b : ℕ}
    (hab : a ≤ b) {f : Fin n → ℝ}
    (hf : ∀ v, cutDemand f (refCluster P L a v) = 0) :
    ∀ v, cutDemand f (refCluster P L b v) = 0 := by
  classical
  intro w
  set C := refCluster P L b w
  have hmaps : ∀ u ∈ C, refCluster P L a u ∈ C.image (fun u => refCluster P L a u) := by
    intro u hu
    exact Finset.mem_image_of_mem _ hu
  unfold cutDemand
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  apply Finset.sum_eq_zero
  intro R hR
  rcases Finset.mem_image.mp hR with ⟨u, huC, rfl⟩
  have hfiber : C.filter (fun x => refCluster P L a x = refCluster P L a u) =
      refCluster P L a u := by
    ext x
    constructor
    · intro hx
      have hx' := Finset.mem_filter.mp hx
      have hEq : refCluster P L a x = refCluster P L a u := hx'.2
      have hxself : x ∈ refCluster P L a x := by simp [refCluster]
      rwa [hEq] at hxself
    · intro hxR
      have hEq : refCluster P L a x = refCluster P L a u := main_refCluster_eq_of_mem hxR
      have hxC : x ∈ C := by
        have hx' : x ∈ refCluster P L b u := main_refCluster_subset P L a b hab u hxR
        have hu' : refCluster P L b u = refCluster P L b w := main_refCluster_eq_of_mem huC
        rw [hu'] at hx'
        exact hx'
      exact Finset.mem_filter.mpr ⟨hxC, hEq⟩
  rw [hfiber]
  exact hf u

private lemma main_crossR_zero_iff (P : ℕ → Fin n → ℕ) {L : ℕ} (hL : 0 < L)
    (h0 : Function.Injective (P 0)) (e : Fin m) :
    CrossR G P L 0 e ↔ G.tail e ≠ G.head e := by
  constructor
  · rintro ⟨j, hj, hne⟩ hth
    exact hne (by rw [hth])
  · intro hne
    refine ⟨0, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      exact ⟨le_refl 0, hL⟩
    · intro heq
      exact hne (h0 heq)

private lemma main_degR0_eq_boundary (P : ℕ → Fin n → ℕ) {L : ℕ} (hL : 0 < L)
    (h0 : Function.Injective (P 0)) (v : Fin n) :
    degIn G c (CrossR G P L 0) v = G.boundary c {v} := by
  classical
  have hdeg : degIn G c (CrossR G P L 0) v =
      ∑ e : Fin m, if CrossR G P L 0 e ∧
        ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
        then c e else 0 := by
    rw [degIn]
    simp only [Finset.sum_filter]
  rw [hdeg]
  unfold Digraph.boundary
  apply Finset.sum_congr rfl
  intro e _
  have hcr := main_crossR_zero_iff G P hL h0 e
  by_cases hinc : ((G.tail e = v ∧ G.head e ≠ v) ∨ (G.head e = v ∧ G.tail e ≠ v))
  · have hne : G.tail e ≠ G.head e := by
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro h; exact h2 (by rw [← h, h1])
      · intro h; exact h2 (by rw [h, h1])
    have hcross : G.Crosses {v} e := by
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨by simpa using h1, by simpa using h2⟩
      · right
        exact ⟨by simpa using h2, by simpa using h1⟩
    rw [if_pos ⟨hcr.mpr hne, hinc⟩, if_pos hcross]
  · have hcross : ¬ G.Crosses {v} e := by
      intro hc
      apply hinc
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        exact ⟨by simpa using h1, by simpa using h2⟩
      · right
        exact ⟨by simpa using h2, by simpa using h1⟩
    rw [if_neg (fun h => hinc h.2), if_neg hcross]

private lemma main_degIn_congr (F F' : Fin m → Prop) [DecidablePred F] [DecidablePred F']
    (h : ∀ e, F e ↔ F' e) (v : Fin n) :
    degIn G c F v = degIn G c F' v := by
  classical
  rw [degIn, degIn]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he; exact ⟨(h e).mp he.1, he.2⟩
  · intro he; exact ⟨(h e).mpr he.1, he.2⟩

private lemma main_iter (P : ℕ → Fin n → ℕ) {L : ℕ} {α β : ℝ}
    (hc : ∀ e, 0 < c e) (h : Hyp G c P L α β) (b : Fin n → ℝ)
    (hb0 : ∀ v, |b v| ≤ degIn G c (CrossR G P L 0) v)
    (hcut : ∀ C ∈ cutFamily P L, |cutDemand b C| ≤ G.boundary c C) :
    ∀ m, m < L →
      ∃ bm : Fin n → ℝ,
        (∀ v, |bm v| ≤ degIn G c (CrossR G P L m) v) ∧
        (∀ j, m ≤ j → j < L → ∀ v,
          cutDemand bm (refCluster P L j v) = cutDemand b (refCluster P L j v)) ∧
        Routable G c (fun v => b v - bm v) ((m : ℝ) * (16 * L * α * β)) := by
  intro m
  induction m with
  | zero =>
      intro hm
      refine ⟨b, ?_, ?_, ?_⟩
      · exact hb0
      · intro j _ _ v
        rfl
      · refine ⟨fun _ => 0, ?_, ?_⟩
        · intro v
          simp [Digraph.inflow]
        · intro e
          simp
  | succ m ih =>
      intro hm
      have hmL : m < L := by omega
      obtain ⟨bm, hbm_bound, hbm_agree, hbm_flow⟩ := ih hmL
      have hsC : ∀ v, |cutDemand bm (refCluster P L (m + 1) v)| ≤
          G.boundary c (refCluster P L (m + 1) v) := by
        intro v
        rw [hbm_agree (m + 1) (by omega) hm v]
        exact hcut _ (main_refCluster_mem_cutFamily P L (m + 1) v hm)
      obtain ⟨t, ht_bound, ht_bal, ht_flow⟩ :=
        step G c hc h m hm (s := bm) hbm_bound hsC
      refine ⟨t, ?_, ?_, ?_⟩
      · exact ht_bound
      · intro j hmj hjL v
        have hzero_j : ∀ w,
            cutDemand (fun u => bm u - t u) (refCluster P L j w) = 0 :=
          main_cutDemand_zero_of_refine (P := P) (L := L) (a := m + 1) (b := j)
            (by omega : m + 1 ≤ j) ht_bal
        have hsub := main_cutDemand_sub bm t (refCluster P L j v)
        have hz := hzero_j v
        rw [hz] at hsub
        have heq : cutDemand t (refCluster P L j v) =
            cutDemand bm (refCluster P L j v) := by linarith
        rw [heq, hbm_agree j (by omega) hjL v]
      · have hadd := route_add G c hbm_flow ht_flow
        have hcongr : ∀ v, (b v - bm v) + (bm v - t v) = b v - t v := by
          intro v; ring
        have hflow := route_congr G c hcongr hadd
        have hbound_eq : (m : ℝ) * (16 * L * α * β) + 16 * L * α * β =
            ((m + 1 : ℕ) : ℝ) * (16 * L * α * β) := by
          push_cast; ring
        exact main_routable_bound G c hflow hbound_eq

-- Sketch (Lemma 4.7/4.5): b₀ = b (|b v| ≤ deg v = degR 0 v since singletons are in the family);
-- iterate `step` for i = 0..L-2 with s = b_i (its cluster sums equal those of b by induction,
-- since each step balances every cluster of R≥(i+1), and R≥(i+1) refines R≥(j+1) for j ≥ i);
-- sum the L-1 flows (congestion (L-1)·16Lαβ ≤ 16L²αβ); b' = b_{L-1}, bounded by degR (L-1) =
-- deg_{∂P(L-1)} (`crossR_top`).
-- Sketch: LRW Section 4 (`briefs/sources/LRW25_sec3_4.tex.txt`): Claims 4.3–4.4 (structure of
-- the refinements), Lemma 4.6 (one iteration: spread, Claim 4.8 via Subclaims 4.9–4.11 on path
-- decompositions, then mixing), Lemma 4.7 (induction producing f_i, b_i), Lemma 4.5 (sum). Split
-- into private lemmas; the path-decomposition steps may be replaced by fractional arguments
-- (flow conservation + scaling) where convenient.
/-- **LRW Lemma 4.2 (pseudo-congestion-approximator).** -/
theorem pseudo_quality {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (hc : ∀ e, 0 < c e)
    (h : Hyp G c P L α β) (b : Fin n → ℝ) (hb : ZeroSum b)
    (hcut : ∀ C ∈ cutFamily P L, |cutDemand b C| ≤ G.boundary c C) :
    ∃ b' : Fin n → ℝ, (∀ v, |b' v| ≤ degIn G c (CrossP G (P (L - 1))) v) ∧
      Routable G c (fun v => b v - b' v) (16 * L ^ 2 * α * β) := by
  have hL : 0 < L := h.pos_L
  have hb0 : ∀ v, |b v| ≤ degIn G c (CrossR G P L 0) v := by
    intro v
    have hR0 : refCluster P L 0 v = ({v} : Finset (Fin n)) := by
      ext u
      simp only [refCluster, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hu
        exact h.singletons (hu 0 (le_refl 0) hL)
      · intro huv
        subst huv
        intro j _ _
        rfl
    have hmem : refCluster P L 0 v ∈ cutFamily P L :=
      main_refCluster_mem_cutFamily P L 0 v hL
    have hbv := hcut (refCluster P L 0 v) hmem
    have hcutv : cutDemand b (refCluster P L 0 v) = b v := by
      rw [hR0]
      unfold cutDemand
      simp
    have hbd : G.boundary c (refCluster P L 0 v) =
        degIn G c (CrossR G P L 0) v := by
      rw [hR0]
      exact (main_degR0_eq_boundary G c P hL h.singletons v).symm
    rw [hcutv, hbd] at hbv
    exact hbv
  obtain ⟨bm, hbm_bound, _, hbm_flow⟩ :=
    main_iter G c P hc h b hb0 hcut (L - 1) (by omega)
  refine ⟨bm, ?_, ?_⟩
  · intro v
    have hb := hbm_bound v
    have hcongr : degIn G c (CrossR G P L (L - 1)) v =
        degIn G c (CrossP G (P (L - 1))) v :=
      main_degIn_congr G c (CrossR G P L (L - 1)) (CrossP G (P (L - 1)))
        (fun e => crossR_top G P L hL e) v
    rwa [hcongr] at hb
  · have hC_nonneg : 0 ≤ 16 * L * α * β := by
      have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have hα : 0 ≤ α := le_trans (by norm_num) h.one_le_α
      have hβ : 0 ≤ β := le_trans (by norm_num) h.one_le_β
      positivity
    have hcast_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.sub_le L 1
    have hbound_le : ((L - 1 : ℕ) : ℝ) * (16 * L * α * β) ≤ 16 * L ^ 2 * α * β := by
      calc
        ((L - 1 : ℕ) : ℝ) * (16 * L * α * β) ≤ (L : ℝ) * (16 * L * α * β) :=
          mul_le_mul_of_nonneg_right hcast_le hC_nonneg
        _ = 16 * L ^ 2 * α * β := by ring
    exact route_mono G c (fun e => (hc e).le) hbound_le hbm_flow

-- Sketch: `pseudo_quality`; a single top cluster has no crossing edges, so `b' = 0`.
/-- **LRW Theorem 4.1.** -/
theorem quality {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (hc : ∀ e, 0 < c e)
    (h : Hyp G c P L α β) (htop : ∀ u v, P (L - 1) u = P (L - 1) v)
    (b : Fin n → ℝ) (hb : ZeroSum b)
    (hcut : ∀ C ∈ cutFamily P L, |cutDemand b C| ≤ G.boundary c C) :
    Routable G c b (16 * L ^ 2 * α * β) := by
  obtain ⟨b', hb'bound, hb'flow⟩ := pseudo_quality G c hc h b hb hcut
  have hb'zero : ∀ v, b' v = 0 := by
    intro v
    have hle := hb'bound v
    have hdeg0 : degIn G c (CrossP G (P (L - 1))) v = 0 := by
      unfold degIn
      have hnone : ∀ e, ¬ CrossP G (P (L - 1)) e :=
        fun e he => he (htop (G.tail e) (G.head e))
      simp [hnone]
    have hle0 : |b' v| ≤ 0 := by rwa [hdeg0] at hle
    exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  have hba : ∀ v, b v - b' v = b v := by
    intro v
    rw [hb'zero v, sub_zero]
  exact route_congr G c hba hb'flow

-- Sketch: given a flow f routing d with |f e| ≤ q c e: d(S) = Σ_{v∈S} inflow f v = net flow
-- into S = Σ over edges crossing S of ±f e (internal edges cancel), so |d(S)| ≤ q · w(∂S).
/-- **Bridge to G5**: routability of every cut-bounded demand gives `CongestionGuarantee`. -/
theorem toGuarantee {𝒞 : List (Finset (Fin n))} {q : ℝ} (hc : ∀ e, 0 < c e)
    (hroute : ∀ b : Fin n → ℝ, ZeroSum b →
      (∀ C ∈ 𝒞, |cutDemand b C| ≤ G.boundary c C) → Routable G c b q) :
    CongestionGuarantee G c 𝒞 q := by
  intro b hb hcut S
  obtain ⟨f, hfdiv, hfb⟩ := hroute b hb hcut
  have hpair := G.sum_mul_inflow (indicator S) f
  have hlhs : ∑ v, indicator S v * G.inflow f v = cutDemand b S := by
    unfold cutDemand indicator
    calc
      ∑ v : Fin n, (if v ∈ S then (1 : ℝ) else 0) * G.inflow f v
          = ∑ v : Fin n, if v ∈ S then b v else 0 := by
            apply Finset.sum_congr rfl
            intro v _
            by_cases hv : v ∈ S
            · simp [hv, hfdiv v]
            · simp [hv]
      _ = ∑ v ∈ S, b v := by
            rw [Finset.sum_ite_mem]
            simp
  have hgrad : ∀ e, |G.grad (indicator S) e * f e| ≤
      if G.Crosses S e then q * c e else 0 := by
    intro e
    by_cases hcros : G.Crosses S e
    · rw [if_pos hcros]
      have hg : |G.grad (indicator S) e| = 1 := by
        unfold Digraph.grad indicator
        rcases hcros with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have htail : (if G.tail e ∈ S then (1 : ℝ) else 0) = 1 := by simp [h1]
          have hhead : (if G.head e ∈ S then (1 : ℝ) else 0) = 0 := by simp [h2]
          rw [hhead, htail]
          norm_num
        · have htail : (if G.tail e ∈ S then (1 : ℝ) else 0) = 0 := by simp [h1]
          have hhead : (if G.head e ∈ S then (1 : ℝ) else 0) = 1 := by simp [h2]
          rw [hhead, htail]
          norm_num
      rw [abs_mul, hg, one_mul]
      exact hfb e
    · rw [if_neg hcros]
      have hg : G.grad (indicator S) e = 0 := by
        unfold Digraph.grad indicator
        unfold Digraph.Crosses at hcros
        by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp_all
      simp [hg]
  have hbound : |cutDemand b S| ≤ ∑ e, if G.Crosses S e then q * c e else 0 := by
    calc
      |cutDemand b S| = |∑ e, G.grad (indicator S) e * f e| := by
        rw [← hpair, hlhs]
      _ ≤ ∑ e, |G.grad (indicator S) e * f e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, if G.Crosses S e then q * c e else 0 :=
        Finset.sum_le_sum (fun e _ => hgrad e)
  have hsum : (∑ e : Fin m, if G.Crosses S e then q * c e else 0) =
      q * G.boundary c S := by
    unfold Digraph.boundary
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hcros : G.Crosses S e <;> simp [hcros]
  rwa [hsum] at hbound


end BlockFlow.Approx
