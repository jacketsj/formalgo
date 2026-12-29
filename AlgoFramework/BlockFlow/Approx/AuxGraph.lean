import BlockFlow.Approx.Routing
import BlockFlow.Approx.AuxTerminals
import BlockFlow.Approx.AuxClaim
import BlockFlow.Approx.AuxContract
import BlockFlow.Approx.AuxDirect

/-!
# I1: the auxiliary graph `G[A, γ, s, t]` and its congestion approximator (task X2)

LRW Definition 5.3 and Lemma 5.5 (source: `briefs/sources/LRW25_sec5_6.tex.txt`, §5.1).
Vertices: all of `V` (vertices outside `A` are isolated) plus `x, s, t` (`Fin (n + 3)`; `x = n`,
`s = n+1`, `t = n+2`). Edges: the edges of `G` (capacity kept inside `A`, `0` otherwise), then for
each `v ∈ V` an edge `x–v` (capacity `γ · deg_{∂P_top ∪ ∂A}(v)` for `v ∈ A`), `s–v` (`sw v`) and
`t–v` (`tw v`), all `0` outside `A`. `P_top` is the last level of the partitions.

Lemma 5.5: under the pseudo-approximator hypotheses (LRW Lemma 4.2, our `Hyp`) and assumption
(⋆) with constant `β'`, the family `{C ∩ A} ∪ {{x}, {s}, {t}} ∪ {{v} : v ∉ A}` is a congestion
approximator of the auxiliary graph with quality `1 + (1 + 2β' + 2γ)(κ + 1)/γ`,
`κ = 16 L² α β`.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

private lemma x2_degIn_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) : 0 ≤ degIn G c F v := by
  unfold degIn
  exact Finset.sum_nonneg fun e _ => le_of_lt (hc e)

private lemma x2_castAdd_ne_natAdd (v : Fin n) (k : Fin 3) :
    Fin.castAdd 3 v ≠ Fin.natAdd n k := by
  intro h
  have hv : (Fin.castAdd 3 v).val = (Fin.natAdd n k).val := congrArg Fin.val h
  simp at hv
  omega

private lemma x2_auxCap_eq_zero_of_crosses_single_out (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) {v : Fin n}
    (hv : v ∉ A) (e : Fin (m + (n + (n + n))))
    (hcross : (auxGraph G).Crosses {Fin.castAdd 3 v} e) :
    auxCap G c Ptop A γ sw tw e = 0 := by
  classical
  revert hcross
  refine Fin.addCases (motive := fun e =>
    (auxGraph G).Crosses {Fin.castAdd 3 v} e →
      auxCap G c Ptop A γ sw tw e = 0) (fun eo => ?_) (fun rest => ?_) e
  · intro hcross
    simp only [auxCap, Fin.addCases_left]
    have hnotboth : ¬ (G.tail eo ∈ A ∧ G.head eo ∈ A) := by
      rintro ⟨htA, hhA⟩
      unfold Digraph.Crosses at hcross
      simp only [auxGraph, Fin.addCases_left, Finset.mem_singleton] at hcross
      rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hte : G.tail eo = v := Fin.castAdd_inj.mp h1
        exact hv (hte ▸ htA)
      · have hhe : G.head eo = v := Fin.castAdd_inj.mp h2
        exact hv (hhe ▸ hhA)
    simp [hnotboth]
  · refine Fin.addCases (motive := fun rest =>
      (auxGraph G).Crosses {Fin.castAdd 3 v} (Fin.natAdd m rest) →
        auxCap G c Ptop A γ sw tw (Fin.natAdd m rest) = 0) (fun w => ?_) (fun rest2 => ?_) rest
    · -- x-edge
      intro hcross
      simp only [auxCap, Fin.addCases_left, Fin.addCases_right]
      unfold Digraph.Crosses at hcross
      simp only [auxGraph, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton,
        x2_castAdd_ne_natAdd] at hcross
      -- hcross : (head = castAdd v) in one of branches
      have hw : w = v := by
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (x2_castAdd_ne_natAdd v 0 h1.symm).elim
        · exact Fin.castAdd_inj.mp h2
      simp [hw, hv]
    · refine Fin.addCases (motive := fun rest2 =>
        (auxGraph G).Crosses {Fin.castAdd 3 v} (Fin.natAdd m (Fin.natAdd n rest2)) →
          auxCap G c Ptop A γ sw tw (Fin.natAdd m (Fin.natAdd n rest2)) = 0)
        (fun w => ?_) (fun w => ?_) rest2
      · -- s-edge
        intro hcross
        simp only [auxCap, Fin.addCases_left, Fin.addCases_right]
        unfold Digraph.Crosses at hcross
        simp only [auxGraph, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton,
          x2_castAdd_ne_natAdd] at hcross
        have hw : w = v := by
          rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (x2_castAdd_ne_natAdd v 1 h1.symm).elim
          · exact Fin.castAdd_inj.mp h2
        simp [hw, hv]
      · -- t-edge
        intro hcross
        simp only [auxCap, Fin.addCases_right]
        unfold Digraph.Crosses at hcross
        simp only [auxGraph, Fin.addCases_right, Finset.mem_singleton,
          x2_castAdd_ne_natAdd] at hcross
        have hw : w = v := by
          rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (x2_castAdd_ne_natAdd v 2 h1.symm).elim
          · exact Fin.castAdd_inj.mp h2
        simp [hw, hv]

private lemma x2_boundary_single_out (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) {v : Fin n} (hv : v ∉ A) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.castAdd 3 v} = 0 := by
  classical
  unfold Digraph.boundary
  apply Finset.sum_eq_zero
  intro e _
  by_cases hcross : (auxGraph G).Crosses {Fin.castAdd 3 v} e
  · rw [if_pos hcross]
    exact x2_auxCap_eq_zero_of_crosses_single_out G c Ptop A γ sw tw hv e hcross
  · rw [if_neg hcross]

private lemma x2_cutDemand_eq_inter (bt : Fin n → ℝ) (hbt : ∀ v, v ∉ A → bt v = 0)
    (C : Finset (Fin n)) :
    cutDemand bt C = cutDemand bt (C ∩ A) := by
  classical
  unfold cutDemand
  symm
  apply Finset.sum_subset
  · intro v hv
    exact (Finset.mem_inter.mp hv).1
  · intro v hvC hvNot
    have hvA : v ∉ A := by
      intro hvA
      exact hvNot (Finset.mem_inter.mpr ⟨hvC, hvA⟩)
    exact hbt v hvA

-- Sketch (assembly): vertices outside A have zero demand (singleton cuts, zero capacity);
-- `aux_terminals` gives bt (flow f₁, congestion 1); `aux_claim` bounds its cut sums by K·δ_G C with
-- K = 1 + 2β' + 2γ; `pseudo_quality` on bt/K gives b' (|b'| ≤ deg_{∂P_top}) and a flow in G routing
-- bt − K b' (congestion Kκ); `aux_contract` moves it to H (congestion Kκ/γ; x-demand
-- −K·b'(V∖A)); `aux_direct` with r = K b'|_A (congestion K/γ; x-demand −K·b'(A)); b'(V) = 0, so
-- the x-demands cancel; add the three flows: 1 + Kκ/γ + K/γ.
/-- **LRW Lemma 5.5.** -/
theorem aux_quality (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    {P : ℕ → Fin n → ℕ} {L : ℕ} {α β : ℝ} (h : Hyp G c P L α β)
    (A : Finset (Fin n)) {γ β' : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ' : 1 ≤ β')
    (sw tw : Fin n → ℝ) (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (hstar : ∀ C ∈ cutFamily P L,
      cutDemand sw (C ∩ A) + cutDemand tw (C ∩ A) + γ * G.boundary c (C ∩ A) ≤
        β' * G.boundary c C)
    (b : Fin (n + 3) → ℝ) (hb : ZeroSum b)
    (hcut : ∀ D ∈ auxFamily P L A,
      |cutDemand b D| ≤ (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw) D) :
    Routable (auxGraph G) (auxCap G c (P (L - 1)) A γ sw tw) b
      (1 + (1 + 2 * β' + 2 * γ) * (16 * L ^ 2 * α * β + 1) / γ) := by
  classical
  let Ptop : Fin n → ℕ := P (L - 1)
  let cap := auxCap G c Ptop A γ sw tw
  let H := auxGraph G
  have hL : 0 < L := h.pos_L
  have hγ : 0 ≤ γ := le_of_lt hγ0
  let K : ℝ := 1 + 2 * β' + 2 * γ
  have hKpos : 0 < K := by
    dsimp [K]
    nlinarith [hβ', hγ0]
  have hK : 0 ≤ K := le_of_lt hKpos
  -- membership helpers for auxFamily
  have hfam_term : ∀ k : Fin 3, ({Fin.natAdd n k} : Finset (Fin (n + 3))) ∈ auxFamily P L A := by
    intro k
    simp only [auxFamily, Finset.mem_union]
    left; right
    fin_cases k <;> simp
  have hfam_out : ∀ v : Fin n, v ∉ A →
      ({Fin.castAdd 3 v} : Finset (Fin (n + 3))) ∈ auxFamily P L A := by
    intro v hv
    simp only [auxFamily, Finset.mem_union]
    right
    apply Finset.mem_image.mpr
    refine ⟨v, ?_, rfl⟩
    simp [hv]
  -- terminal bounds
  have hx : ∀ k : Fin 3, |b (Fin.natAdd n k)| ≤
      H.boundary cap {Fin.natAdd n k} := by
    intro k
    have := hcut {Fin.natAdd n k} (hfam_term k)
    simpa [cutDemand, cap, H] using this
  -- outside-A demand vanishes
  have hout : ∀ v, v ∉ A → b (Fin.castAdd 3 v) = 0 := by
    intro v hv
    have hmem := hcut {Fin.castAdd 3 v} (hfam_out v hv)
    have hbd : (auxGraph G).boundary (auxCap G c (P (L - 1)) A γ sw tw) {Fin.castAdd 3 v} = 0 :=
      x2_boundary_single_out G c (P (L - 1)) A γ sw tw hv
    have hcv : cutDemand b {Fin.castAdd 3 v} = b (Fin.castAdd 3 v) := by
      simp [cutDemand]
    rw [hcv, hbd] at hmem
    exact abs_eq_zero.mp (le_antisymm hmem (abs_nonneg _))
  -- terminals flow
  obtain ⟨bt, hbt_out, hclose, hbt_zero, hflow1⟩ :=
    aux_terminals G c Ptop A hγ hsw htw hc b hb hx hout
  -- claim: bt cut sums bounded by K δ_G
  have hbt_claim : ∀ C ∈ cutFamily P L, |cutDemand bt (C ∩ A)| ≤ K * G.boundary c C := by
    intro C hC
    have hmem : ((C ∩ A).map (Fin.castAddEmb 3)) ∈ auxFamily P L A := by
      simp only [auxFamily, Finset.mem_union]
      left; left
      exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
    have hcc := aux_claim G c hc hL A hγ hsw htw hstar b bt hclose C hC
      (by simpa [cap, H, Ptop] using hcut _ hmem)
    simpa [K, Ptop] using hcc
  -- pseudo-approximator on bt / K
  let d0 : Fin n → ℝ := fun v => bt v / K
  have hd0_zero : ZeroSum d0 := by
    unfold ZeroSum
    dsimp [d0]
    rw [← Finset.sum_div]
    have hz : ∑ v, bt v = 0 := hbt_zero
    rw [hz]
    simp
  have hd0_cut : ∀ C ∈ cutFamily P L, |cutDemand d0 C| ≤ G.boundary c C := by
    intro C hC
    have hzeroC := x2_cutDemand_eq_inter bt hbt_out C
    have hdem : cutDemand d0 C = cutDemand bt C / K := by
      unfold cutDemand
      dsimp [d0]
      rw [Finset.sum_div]
    rw [hdem, hzeroC]
    have hcl := hbt_claim C hC
    rw [abs_div, abs_of_pos hKpos]
    have : |cutDemand bt (C ∩ A)| / K ≤ (K * G.boundary c C) / K :=
      div_le_div_of_nonneg_right hcl hK
    calc |cutDemand bt (C ∩ A)| / K ≤ (K * G.boundary c C) / K := this
      _ = G.boundary c C := by field_simp [ne_of_gt hKpos]
  obtain ⟨tvec, htvec_bound, htvec_flow⟩ :=
    pseudo_quality G c hc h d0 hd0_zero hd0_cut
  let u : Fin n → ℝ := fun v => K * tvec v
  have hu_bound : ∀ v, |u v| ≤ K * degIn G c (CrossP G Ptop) v := by
    intro v
    have hb' := htvec_bound v
    calc
      |u v| = |K * tvec v| := rfl
      _ = K * |tvec v| := by rw [abs_mul, abs_of_pos hKpos]
      _ ≤ K * degIn G c (CrossP G Ptop) v := mul_le_mul_of_nonneg_left hb' hK
  -- flow on G routing bt - u with congestion K * κ
  let κ : ℝ := 16 * L ^ 2 * α * β
  have hflow_u0 : Routable G c (fun v => d0 v - tvec v) κ := htvec_flow
  have hflow_scale := route_scale G c K hK hflow_u0
  have hdu_eq : ∀ v, K * (d0 v - tvec v) = bt v - u v := by
    intro v
    dsimp [d0, u]
    field_simp [ne_of_gt hKpos]
  have hdu : Routable G c (fun v => bt v - u v) (K * κ) := by
    have hcong := route_congr (G := G) (c := c) (b := fun v => K * (d0 v - tvec v))
      (d := fun v => bt v - u v) (α := K * κ) hdu_eq hflow_scale
    simpa [mul_comm] using hcong
  have hκ_nonneg : 0 ≤ K * κ := by
    have hα : 0 ≤ α := le_trans (by norm_num) h.one_le_α
    have hβ : 0 ≤ β := le_trans (by norm_num) h.one_le_β
    have hκ0 : 0 ≤ κ := by
      dsimp [κ]
      positivity
    exact mul_nonneg hK hκ0
  -- sum of u vanishes
  have hsum_u : ∑ v, u v = 0 := by
    rcases hdu with ⟨fu, hfu, _⟩
    have hsumd : ∑ v, (bt v - u v) = 0 := by
      rw [← G.sum_inflow fu]
      apply Finset.sum_congr rfl
      intro v _
      exact (hfu v).symm
    rw [Finset.sum_sub_distrib] at hsumd
    have hz : ∑ v, bt v = 0 := hbt_zero
    linarith
  -- auxiliary graph flows
  let d : Fin n → ℝ := fun v => bt v - u v
  have hdu_d : Routable G c d (K * κ) := hdu
  have hflow2 := aux_contract G c hc Ptop A hγ0 hγ1 hsw htw hκ_nonneg d hdu_d
  let r : Fin n → ℝ := fun v => if v ∈ A then u v else 0
  have hrA : ∀ v, v ∉ A → r v = 0 := by
    intro v hv
    dsimp [r]
    simp [hv]
  have hr_bound : ∀ v, |r v| ≤ K * degIn G c (CrossP G Ptop) v := by
    intro v
    dsimp [r]
    by_cases hv : v ∈ A
    · simp [hv, hu_bound v]
    · simp [hv]
      exact mul_nonneg hK (x2_degIn_nonneg G c hc _ v)
  have hflow3 := aux_direct G c hc Ptop A hγ0 hK hsw htw r hrA hr_bound
  -- combine flows
  have hadd12 := route_add (G := H) (c := cap) hflow1 hflow2
  have hadd123 := route_add (G := H) (c := cap) hadd12 hflow3
  -- pointwise demand equality
  have hs_eq : (∑ v : Fin n, r v) =
      ∑ u_1 ∈ univ.filter (fun u_1 => u_1 ∉ A), d u_1 := by
    have hbt_sum_not : ∑ u_1 ∈ univ.filter (fun u_1 : Fin n => u_1 ∉ A), bt u_1 = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact hbt_out v (Finset.mem_filter.mp hv).2
    have hsR : (∑ v : Fin n, r v) = ∑ v ∈ A, u v := by
      dsimp [r]
      simpa using (Finset.sum_ite_mem (Finset.univ : Finset (Fin n)) A u)
    have hsD : (∑ v ∈ univ.filter (fun u_1 : Fin n => u_1 ∉ A), d v) =
        - ∑ v ∈ univ.filter (fun u_1 : Fin n => u_1 ∉ A), u v := by
      dsimp [d]
      rw [Finset.sum_sub_distrib, hbt_sum_not, zero_sub]
    have hsplit : (∑ v ∈ A, u v) +
        ∑ v ∈ univ.filter (fun u_1 : Fin n => u_1 ∉ A), u v = 0 := by
      rw [← hsum_u]
      rw [← Finset.sum_union]
      · congr 1
        ext v
        by_cases hv : v ∈ A <;> simp [hv]
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (Finset.mem_filter.mp hx').2 hx
    rw [hsR, hsD]
    linarith
  have hdem_eq : ∀ w, ((b w - liftD bt w) +
      (liftD (fun v => if v ∈ A then d v else 0) w +
        atX (∑ u_1 ∈ univ.filter (fun u_1 => u_1 ∉ A), d u_1) w)) +
      (liftD r w - atX (∑ v, r v) w) = b w := by
    intro w
    refine Fin.addCases (motive := fun w => ((b w - liftD bt w) +
      (liftD (fun v => if v ∈ A then d v else 0) w +
        atX (∑ u_1 ∈ univ.filter (fun u_1 => u_1 ∉ A), d u_1) w)) +
      (liftD r w - atX (∑ v, r v) w) = b w) (fun v => ?_) (fun k => ?_) w
    · simp only [liftD, atX, Fin.addCases_left, Fin.addCases_right]
      dsimp [d, r]
      by_cases hv : v ∈ A
      · simp only [if_pos hv]
        ring
      · simp only [if_neg hv, zero_sub, sub_zero]
        rw [hbt_out v hv]
        ring
    · simp only [liftD, atX, Fin.addCases_left, Fin.addCases_right]
      fin_cases k
      · simp only [if_true]
        rw [hs_eq]
        ring
      · simp
      · simp
  have hflow_all : Routable H cap b (1 + K * κ / γ + K / γ) := by
    have hfun : (fun w => ((b w - liftD bt w) +
        (liftD (fun v => if v ∈ A then d v else 0) w +
          atX (∑ u_1 ∈ univ.filter (fun u_1 => u_1 ∉ A), d u_1) w)) +
        (liftD r w - atX (∑ v, r v) w)) = b := by
      funext w
      exact hdem_eq w
    have hc0 := route_congr (G := H) (c := cap)
      (b := fun w => ((b w - liftD bt w) +
        (liftD (fun v => if v ∈ A then d v else 0) w +
          atX (∑ u_1 ∈ univ.filter (fun u_1 => u_1 ∉ A), d u_1) w)) +
        (liftD r w - atX (∑ v, r v) w))
      (d := b) (α := 1 + K * κ / γ + K / γ)
      (fun w => by exact hdem_eq w) hadd123
    exact hc0
  -- congestion arithmetic
  have hcongr_bound : 1 + K * κ / γ + K / γ =
      1 + (1 + 2 * β' + 2 * γ) * (16 * L ^ 2 * α * β + 1) / γ := by
    dsimp [K, κ]
    ring
  rw [hcongr_bound] at hflow_all
  exact hflow_all

end BlockFlow.Approx
