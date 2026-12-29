import BlockFlow.Approx.CMGCert

/-!
# Cut-matching: the round flow `f_t` (LRW Claim `clm:properties-ft`) — task X4e2

Split out of `CMGRound` so the proof can reuse X4h's certificate machinery
(`CMGCert`, `CMGCert/Subflow`): the argument is the same path-pruning, with the s-edge inflow of
`Aˡ = Ap ∖ Ar` as path starts instead of the crossing edges.

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)

private lemma x4e2_inflow_mul {n m : ℕ} (G : Digraph n m) (a : ℝ) (f : Fin m → ℝ) (v : Fin n) :
    G.inflow (fun e => a * f e) v = a * G.inflow f v := by
  unfold Digraph.inflow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private lemma x4e2_max_sub (b : ℝ) : max b 0 - max (-b) 0 = b := by
  rcases le_total b 0 with hb | hb
  · have hneg : 0 ≤ -b := by linarith
    rw [max_eq_right hb, max_eq_left hneg]
    ring
  · have hneg : -b ≤ 0 := by linarith
    rw [max_eq_left hb, max_eq_right hneg]
    ring

private lemma x4e2_inflow_split_B {n m : ℕ} (G : Digraph n m) (A B : Finset (Fin n))
    (f : Fin m → ℝ) {v : Fin n} (hv : v ∈ A \ B) (hBsub : B ⊆ A)
    (hzero : ∀ e, ¬ (G.tail e ∈ A ∧ G.head e ∈ A) → f e = 0) :
    G.inflow f v =
      (∑ e, if ((G.tail e = v ∧ G.head e ∈ B) ∨ (G.head e = v ∧ G.tail e ∈ B))
        then ((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0))
        else 0) +
      G.inflow (fun e => if G.tail e ∈ A \ B ∧ G.head e ∈ A \ B then f e else 0) v := by
  unfold Digraph.inflow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
  by_cases hh : G.head e = v
  · by_cases ht : G.tail e = v
    · simp [hh, ht, hvB, hv]
    · have hheadAB : G.head e ∈ A \ B := by simpa [hh] using hv
      have hheadNotB : G.head e ∉ B := by simpa [hh] using hvB
      by_cases htailB : G.tail e ∈ B
      · have htailA : G.tail e ∈ A := hBsub htailB
        have hnotInt : ¬ (G.tail e ∈ A \ B ∧ G.head e ∈ A \ B) := by
          intro h; exact (Finset.mem_sdiff.mp h.1).2 htailB
        simp [hh, ht, htailB, htailA, hheadAB, hheadNotB, hnotInt]
      · by_cases htailA : G.tail e ∈ A
        · have htailAB : G.tail e ∈ A \ B :=
            Finset.mem_sdiff.mpr ⟨htailA, htailB⟩
          simp [hh, ht, htailB, htailA, htailAB, hheadAB, hheadNotB, hvA, hvB, hv]
        · have hz : f e = 0 := hzero e (fun h => htailA h.1)
          have htailNotB : G.tail e ∉ B := fun h => htailA (hBsub h)
          have hnotInt : ¬ (G.tail e ∈ A \ B ∧ G.head e ∈ A \ B) := by
            intro h; exact htailA (Finset.mem_sdiff.mp h.1).1
          simp [hh, ht, htailNotB, htailA, hnotInt, hz, hvB]
  · by_cases ht : G.tail e = v
    · have htailAB : G.tail e ∈ A \ B := by simpa [ht] using hv
      have htailNotB : G.tail e ∉ B := by simpa [ht] using hvB
      by_cases hheadB : G.head e ∈ B
      · have hheadA : G.head e ∈ A := hBsub hheadB
        have hnotInt : ¬ (G.tail e ∈ A \ B ∧ G.head e ∈ A \ B) := by
          intro h; exact (Finset.mem_sdiff.mp h.2).2 hheadB
        simp [hh, ht, hheadB, hheadA, htailAB, htailNotB, hnotInt]
      · by_cases hheadA : G.head e ∈ A
        · have hheadAB : G.head e ∈ A \ B :=
            Finset.mem_sdiff.mpr ⟨hheadA, hheadB⟩
          simp [hh, ht, hheadB, hheadA, hheadAB, htailAB, htailNotB, hvA, hvB, hv]
        · have hz : f e = 0 := hzero e (fun h => hheadA h.2)
          have hheadNotB : G.head e ∉ B := fun h => hheadA (hBsub h)
          have hnotInt : ¬ (G.tail e ∈ A \ B ∧ G.head e ∈ A \ B) := by
            intro h; exact hheadA (Finset.mem_sdiff.mp h.2).1
          simp [hh, ht, hheadNotB, hheadA, hnotInt, hz, hvB]
    · simp [hh, ht]

private lemma x4e2_pb_ge {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) {v : Fin n}
    (hv : v ∈ A \ trimB A S) :
    capTo G (indCap G c A) (trimB A S) v / (1 + ε) ≤
      ∑ e, if ((G.tail e = v ∧ G.head e ∈ trimB A S) ∨
              (G.head e = v ∧ G.tail e ∈ trimB A S))
            then ((if G.head e = v then f (x4e_oEdge n m e) else 0) -
                  (if G.tail e = v then f (x4e_oEdge n m e) else 0))
            else 0 := by
  classical
  let B : Finset (Fin n) := trimB A S
  let α : ℝ := 1 + ε
  have hαpos : 0 < α := by have := h.hε0; dsimp [α]; linarith
  have hv' : v ∈ A \ B := hv
  have hvA : v ∈ A := (Finset.mem_sdiff.mp hv').1
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hv').2
  have hBsub : B ⊆ A := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hnotS : Fin.castAdd 3 v ∉ S := by
    intro hS
    exact hvB (Finset.mem_filter.mpr ⟨hvA, hS⟩)
  rcases h.fair with ⟨hsS, htS, hcap, hcons, hfair⟩
  have hsumCap :
      capTo G (indCap G c A) B v / α =
        ∑ e, if ((G.tail e = v ∧ G.head e ∈ B ∧ v ∉ B) ∨
                (G.head e = v ∧ G.tail e ∈ B ∧ v ∉ B))
              then (indCap G c A e) / α else 0 := by
    unfold capTo
    rw [Finset.sum_div]
    rw [Finset.sum_filter]
  rw [show (1 + ε) = α from rfl, hsumCap]
  apply Finset.sum_le_sum
  intro e _
  by_cases hBinc : ((G.tail e = v ∧ G.head e ∈ B) ∨
      (G.head e = v ∧ G.tail e ∈ B))
  · have hcond : ((G.tail e = v ∧ G.head e ∈ B ∧ v ∉ B) ∨
        (G.head e = v ∧ G.tail e ∈ B ∧ v ∉ B)) := by
      rcases hBinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2, hvB⟩
      · exact Or.inr ⟨h1, h2, hvB⟩
    rw [if_pos hcond, if_pos hBinc]
    have hbothA : G.tail e ∈ A ∧ G.head e ∈ A := by
      rcases hBinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨h1 ▸ hvA, hBsub h2⟩
      · refine ⟨hBsub h2, h1 ▸ hvA⟩
    have hind : indCap G c A e = c e := by
      simp [indCap, hbothA]
    rw [hind]
    rcases hBinc with ⟨htv, hheadB⟩ | ⟨hhv, htailB⟩
    · have hheadS : Fin.castAdd 3 (G.head e) ∈ S :=
        (Finset.mem_filter.mp hheadB).2
      have hneq : G.head e ≠ v := by
        intro h; exact hvB (h ▸ hheadB)
      have hfairB := (hfair (x4e_oEdge n m e)).2
        (by simpa [x4e_head_oEdge] using hheadS)
        (by simpa [x4e_tail_oEdge, htv] using hnotS)
      have hlem : c e / α ≤ - f (x4e_oEdge n m e) := by
        have htmp := hfairB
        rw [x4e_auxCap_oEdge, if_pos hbothA] at htmp
        simpa [α] using htmp
      have hif : ((if G.head e = v then f (x4e_oEdge n m e) else 0) -
          (if G.tail e = v then f (x4e_oEdge n m e) else 0)) =
          - f (x4e_oEdge n m e) := by
        simp [htv, hneq]
      rw [hif]
      exact hlem
    · have htailS : Fin.castAdd 3 (G.tail e) ∈ S :=
        (Finset.mem_filter.mp htailB).2
      have hneq : G.tail e ≠ v := by
        intro h; exact hvB (h ▸ htailB)
      have hfairF := (hfair (x4e_oEdge n m e)).1
        (by simpa [x4e_tail_oEdge] using htailS)
        (by simpa [x4e_head_oEdge, hhv] using hnotS)
      have hlem : c e / α ≤ f (x4e_oEdge n m e) := by
        have htmp := hfairF
        rw [x4e_auxCap_oEdge, if_pos hbothA] at htmp
        simpa [α] using htmp
      have hif : ((if G.head e = v then f (x4e_oEdge n m e) else 0) -
          (if G.tail e = v then f (x4e_oEdge n m e) else 0)) =
          f (x4e_oEdge n m e) := by
        simp [hhv, hneq]
      rw [hif]
      exact hlem
  · have hcond : ¬ ((G.tail e = v ∧ G.head e ∈ B ∧ v ∉ B) ∨
        (G.head e = v ∧ G.tail e ∈ B ∧ v ∉ B)) := by
      rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact hBinc (Or.inl ⟨h1, h2⟩)
      · exact hBinc (Or.inr ⟨h1, h2⟩)
    rw [if_neg hcond, if_neg hBinc]

private lemma x4e2_inflow_support {n m : ℕ} (G : Digraph n m) (f : Fin m → ℝ)
    (V : Finset (Fin n)) (hsupp : ∀ e, f e ≠ 0 → G.tail e ∈ V ∧ G.head e ∈ V)
    {v : Fin n} (hv : v ∉ V) : G.inflow f v = 0 := by
  unfold Digraph.inflow
  apply Finset.sum_eq_zero
  intro e _
  by_cases hhead : G.head e = v
  · have hf0 : f e = 0 := by
      by_contra hne
      exact hv (hhead ▸ (hsupp e hne).2)
    simp [hhead, hf0]
  · by_cases htail : G.tail e = v
    · have hf0 : f e = 0 := by
        by_contra hne
        exact hv (htail ▸ (hsupp e hne).1)
      simp [htail, hf0]
    · simp [hhead, htail]

-- Sketch (LRW Claim `clm:properties-ft`): every v ∈ A ∖ S_t receives ≥ c_H({v},S)/2 ≥
-- (φ d|_{Ap∖Ar} + εφ d)(v)/2 from S (`fair_receives`); restrict f to edges of G[A ∖ S_t]: the
-- x-edge changes the net flow by ≤ εφ d(v)/2, so v ∈ Aˡ ∖ S_t is a source of ≥ φ d(v)/2 and no
-- vertex of A ∖ S_t becomes a sink except through t-edges (≤ 12φ d(v), only on Ar; WLOG no flow
-- out of t, by cycle/path cancellation); scale by 1/(12φ); prune sources to exactly d(v)/24
-- (`subflow`, X0).
/-- Condition (ii) of a round: the flow `f_t` (congestion `1/(12φ)` on `G[A ∖ S_t]`). -/
theorem round_flow {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) :
    ∃ snk : Fin n → ℝ,
      (∀ v, 0 ≤ snk v ∧ snk v ≤ (if v ∈ Ar \ trimB A S then dW G c Ptop A v else 0)) ∧
      Routable G (indCap G c (A \ trimB A S))
        (fun v => snk v - (if v ∈ (Ap \ Ar) \ trimB A S then dW G c Ptop A v / 24 else 0))
        (1 / (12 * φ)) := by
  classical
  let B : Finset (Fin n) := trimB A S
  let V : Finset (Fin n) := A \ B
  let α : ℝ := 1 + ε
  let γ : ℝ := ε * φ / 2
  let sw : Fin n → ℝ := fun v =>
    (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) + ε * φ * dW G c Ptop A v
  let tw : Fin n → ℝ := fun v => if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0
  let fi : Fin m → ℝ := fun e => f (x4e_oEdge n m e)
  let gfun : Fin m → ℝ := fun e =>
    if G.tail e ∈ V ∧ G.head e ∈ V then fi e else 0
  let bg : Fin n → ℝ := fun v => G.inflow gfun v
  have hαpos : 0 < α := by have := h.hε0; dsimp [α]; linarith
  have hαnonneg : 0 ≤ α := le_of_lt hαpos
  have hα2 : α ≤ 2 := by have := h.hε1; dsimp [α]; linarith
  have hεnonneg : 0 ≤ ε := le_of_lt h.hε0
  have hεle1 : ε ≤ 1 := by linarith [h.hε1]
  have hφpos : 0 < φ := h.hφ
  have hφnonneg : 0 ≤ φ := le_of_lt h.hφ
  rcases h.fair with ⟨hsS, htS, hcap, hcons, hfair⟩
  have hVsubA : V ⊆ A := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have hBsub : B ⊆ A := by
    intro x hx
    simp only [B, trimB, Finset.mem_filter] at hx
    exact hx.1
  have hdWnonneg : ∀ v, 0 ≤ dW G c Ptop A v := fun v =>
    x4e_dW_nonneg G c h.hc Ptop A v
  have hzero : ∀ e, ¬ (G.tail e ∈ A ∧ G.head e ∈ A) → fi e = 0 := by
    intro e hnot
    have hx := hcap (x4e_oEdge n m e)
    rw [x4e_auxCap_oEdge] at hx
    have hz : (if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) = 0 := by
      rw [if_neg hnot]
    rw [hz] at hx
    have hle : |fi e| ≤ 0 := by simpa [fi] using hx
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hsupp : ∀ e, gfun e ≠ 0 → G.tail e ∈ V ∧ G.head e ∈ V := by
    intro e hne
    by_contra hnot
    exact hne (by simp [gfun, hnot])
  have hbg_zero : ∀ v, v ∉ V → bg v = 0 := by
    intro v hv
    exact x4e2_inflow_support G gfun V hsupp hv
  have hbounds : ∀ v, v ∈ V →
      bg v ≤ γ * dW G c Ptop A v - sw v / α + tw v ∧
      sw v / α - γ * dW G c Ptop A v - tw v ≤ - bg v := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
    have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
    have hnotS : Fin.castAdd 3 v ∉ S := by
      intro hS
      apply hvB
      simp only [B, trimB, Finset.mem_filter]
      exact ⟨hvA, hS⟩
    let pb : ℝ :=
      ∑ e, if ((G.tail e = v ∧ G.head e ∈ B) ∨ (G.head e = v ∧ G.tail e ∈ B))
        then ((if G.head e = v then fi e else 0) - (if G.tail e = v then fi e else 0))
        else 0
    have hsplit := x4e2_inflow_split_B G A B fi hv hBsub hzero
    have hsplit' : G.inflow fi v = pb + bg v := by
      simpa [pb, bg, gfun, fi, V] using hsplit
    have hne_s : Fin.castAdd 3 v ≠ Fin.natAdd n 1 := x4e_castAdd_ne_natAdd v 1
    have hne_t : Fin.castAdd 3 v ≠ Fin.natAdd n 2 := x4e_castAdd_ne_natAdd v 2
    have hcons0 := hcons (Fin.castAdd 3 v) hne_s hne_t
    have haux := x4e_auxGraph_inflow_cast G f v
    rw [haux] at hcons0
    have hcons_v : G.inflow fi v + f (x4e_xEdge n m v) +
        f (x4e_sEdge n m v) + f (x4e_tEdge n m v) = 0 := by
      simpa [fi] using hcons0
    have hbg_eq : bg v = - f (x4e_xEdge n m v) - f (x4e_sEdge n m v) -
        f (x4e_tEdge n m v) - pb := by
      linarith
    have hfx_abs : |f (x4e_xEdge n m v)| ≤ γ * dW G c Ptop A v := by
      have hx := hcap (x4e_xEdge n m v)
      rw [x4e_auxCap_xEdge] at hx
      simpa [γ, dW, hvA] using hx
    have hft_abs : |f (x4e_tEdge n m v)| ≤ tw v := by
      have ht := hcap (x4e_tEdge n m v)
      rw [x4e_auxCap_tEdge] at ht
      simpa [tw, hvA] using ht
    have hfs_low : sw v / α ≤ f (x4e_sEdge n m v) := by
      have htmp := (hfair (x4e_sEdge n m v)).1
        (by simpa [x4e_tail_sEdge] using hsS)
        (by simpa [x4e_head_sEdge] using hnotS)
      rw [x4e_auxCap_sEdge] at htmp
      simpa [sw, α, hvA] using htmp
    have hpb_ge : capTo G (indCap G c A) B v / α ≤ pb := by
      have htmp := x4e2_pb_ge h (by simpa [V, B] using hv)
      simpa [pb, B, fi, α] using htmp
    have hcapTo_nonneg : 0 ≤ capTo G (indCap G c A) B v := by
      unfold capTo
      apply Finset.sum_nonneg
      intro e _
      unfold indCap
      split_ifs
      · exact le_of_lt (h.hc e)
      · exact le_rfl
    have hcapTo_div_nonneg : 0 ≤ capTo G (indCap G c A) B v / α :=
      div_nonneg hcapTo_nonneg hαnonneg
    have hfx_upper : - f (x4e_xEdge n m v) ≤ γ * dW G c Ptop A v :=
      le_trans (neg_le_abs _) hfx_abs
    have hfx_lower : - γ * dW G c Ptop A v ≤ f (x4e_xEdge n m v) := by
      linarith [neg_abs_le (f (x4e_xEdge n m v)), hfx_abs]
    have hft_upper : - f (x4e_tEdge n m v) ≤ tw v :=
      le_trans (neg_le_abs _) hft_abs
    have hft_lower : - tw v ≤ f (x4e_tEdge n m v) := by
      linarith [neg_abs_le (f (x4e_tEdge n m v)), hft_abs]
    constructor
    · have h1 : - f (x4e_sEdge n m v) ≤ - (sw v / α) := by linarith
      have h2 : - pb ≤ - (capTo G (indCap G c A) B v / α) := by linarith
      linarith [hbg_eq, hfx_upper, h1, hft_upper, h2, hcapTo_div_nonneg]
    · linarith [hbg_eq, hfx_lower, hfs_low, hft_lower, hpb_ge, hcapTo_div_nonneg]
  have hsw_ge_gamma : ∀ v ∈ V, γ * dW G c Ptop A v ≤ sw v / α := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
    have hd := hdWnonneg v
    have hep : 0 ≤ ε * φ * dW G c Ptop A v :=
      mul_nonneg (mul_nonneg hεnonneg hφnonneg) hd
    have hsw_ge : ε * φ * dW G c Ptop A v ≤ sw v := by
      dsimp [sw]
      have h1 : 0 ≤ (if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) := by
        split_ifs
        · exact mul_nonneg hφnonneg hd
        · exact le_rfl
      linarith
    apply (le_div_iff₀ hαpos).mpr
    have hmul : (α / 2) * (ε * φ * dW G c Ptop A v) ≤ 1 * (ε * φ * dW G c Ptop A v) := by
      apply mul_le_mul_of_nonneg_right (by linarith) hep
    have hγeq : γ * dW G c Ptop A v = (ε * φ * dW G c Ptop A v) / 2 := by
      dsimp [γ]; ring
    rw [hγeq]
    nlinarith [hmul, hsw_ge]
  have hsource_lower : ∀ v, v ∈ V → v ∈ Ap \ Ar → φ * dW G c Ptop A v / 2 ≤ - bg v := by
    intro v hv hvApAr
    have hnotAr : v ∉ Ar := (Finset.mem_sdiff.mp hvApAr).2
    have htw0 : tw v = 0 := by simp [tw, hnotAr]
    have hswval : sw v = α * (φ * dW G c Ptop A v) := by
      dsimp [sw, α]
      rw [if_pos hvApAr]
      ring
    have hswdiv : sw v / α = φ * dW G c Ptop A v := by
      rw [hswval]
      field_simp [ne_of_gt hαpos]
    have hlow := (hbounds v hv).2
    rw [htw0, sub_zero, hswdiv] at hlow
    have hd := hdWnonneg v
    have hφd : 0 ≤ φ * dW G c Ptop A v := mul_nonneg hφnonneg hd
    have hmul : ε * (φ * dW G c Ptop A v) ≤ 1 * (φ * dW G c Ptop A v) :=
      mul_le_mul_of_nonneg_right hεle1 hφd
    have hγeq : γ * dW G c Ptop A v = (ε * (φ * dW G c Ptop A v)) / 2 := by
      dsimp [γ]; ring
    rw [hγeq] at hlow
    linarith [hmul, hlow]
  have hsink_upper_ar : ∀ v, v ∈ V → v ∈ Ar → bg v ≤ 12 * φ * dW G c Ptop A v := by
    intro v hv hvAr
    have hup := (hbounds v hv).1
    have htwval : tw v = 12 * φ * dW G c Ptop A v := by simp [tw, hvAr]
    have hnotApAr : v ∉ Ap \ Ar := by
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2 hvAr
    have hswval : sw v = ε * φ * dW G c Ptop A v := by
      dsimp [sw]
      rw [if_neg hnotApAr]
      ring
    rw [htwval, hswval] at hup
    have hswge := hsw_ge_gamma v hv
    rw [hswval] at hswge
    linarith
  have hsink_nonpos : ∀ v, v ∈ V → v ∉ Ar → bg v ≤ 0 := by
    intro v hv hvAr
    have hup := (hbounds v hv).1
    have htw0 : tw v = 0 := by simp [tw, hvAr]
    rw [htw0, add_zero] at hup
    have hswge := hsw_ge_gamma v hv
    linarith
  let a : ℝ := 1 / (12 * φ)
  let s0 : Fin n → ℝ := fun v => max (- (a * bg v)) 0
  let t0 : Fin n → ℝ := fun v => max (a * bg v) 0
  let hflow : Fin m → ℝ := fun e => a * gfun e
  let src : Fin n → ℝ := fun v =>
    if v ∈ (Ap \ Ar) \ B then dW G c Ptop A v / 24 else 0
  have ha_pos : 0 < a := by
    dsimp [a]
    positivity
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hs0_nonneg : ∀ v, 0 ≤ s0 v := fun v => le_max_right _ _
  have ht0_nonneg : ∀ v, 0 ≤ t0 v := fun v => le_max_right _ _
  have hmax_eq : ∀ v, t0 v - s0 v = a * bg v := by
    intro v
    simpa [t0, s0] using x4e2_max_sub (a * bg v)
  have hRout : Routable G (indCap G c V) (fun v => t0 v - s0 v) a := by
    refine ⟨hflow, ?_, ?_⟩
    · intro v
      rw [x4e2_inflow_mul]
      exact (hmax_eq v).symm
    · intro e
      by_cases hmem : G.tail e ∈ V ∧ G.head e ∈ V
      · have hcap_o : |fi e| ≤ c e := by
          have hx := hcap (x4e_oEdge n m e)
          rw [x4e_auxCap_oEdge] at hx
          have hboth : G.tail e ∈ A ∧ G.head e ∈ A :=
            ⟨hVsubA hmem.1, hVsubA hmem.2⟩
          simpa [fi, if_pos hboth] using hx
        have hflow_e : hflow e = a * fi e := by
          simp [hflow, gfun, fi, hmem]
        have hind : indCap G c V e = c e := by
          simp [indCap, hmem]
        rw [hflow_e, abs_mul, abs_of_pos ha_pos, hind]
        exact mul_le_mul_of_nonneg_left hcap_o ha_nonneg
      · have hg0 : gfun e = 0 := by simp [gfun, hmem]
        have hind0 : indCap G c V e = 0 := by simp [indCap, hmem]
        simp [hflow, hg0, hind0]
  have hsrc_nonneg : ∀ v, 0 ≤ src v := by
    intro v
    dsimp [src]
    split_ifs
    · exact div_nonneg (hdWnonneg v) (by norm_num)
    · exact le_rfl
  have hsrc_le : ∀ v, src v ≤ s0 v := by
    intro v
    by_cases hmem : v ∈ (Ap \ Ar) \ B
    · have hvV : v ∈ V := by
        have hvApAr : v ∈ Ap \ Ar := (Finset.mem_sdiff.mp hmem).1
        have hvnotB : v ∉ B := (Finset.mem_sdiff.mp hmem).2
        have hvA : v ∈ A := h.hApA (Finset.mem_sdiff.mp hvApAr).1
        exact Finset.mem_sdiff.mpr ⟨hvA, hvnotB⟩
      have hvApAr : v ∈ Ap \ Ar := (Finset.mem_sdiff.mp hmem).1
      have hsource := hsource_lower v hvV hvApAr
      have hφd : 0 ≤ φ * dW G c Ptop A v := mul_nonneg hφnonneg (hdWnonneg v)
      have ha_mul : a * (φ * dW G c Ptop A v / 2) = dW G c Ptop A v / 24 := by
        dsimp [a]
        field_simp [ne_of_gt hφpos]
        ring
      have hneg : dW G c Ptop A v / 24 ≤ - (a * bg v) := by
        calc
          dW G c Ptop A v / 24 = a * (φ * dW G c Ptop A v / 2) := ha_mul.symm
          _ ≤ a * (- bg v) := mul_le_mul_of_nonneg_left hsource ha_nonneg
          _ = - (a * bg v) := by ring
      dsimp [src, s0]
      rw [if_pos hmem]
      exact le_trans hneg (le_max_left _ _)
    · dsimp [src, s0]
      rw [if_neg hmem]
      exact le_max_right _ _
  obtain ⟨snk, hsnk_t, hsnk_rout⟩ :=
    BlockFlow.Approx.X4hAux.x4h_subflow G (indCap G c V)
      (κ := a) ha_nonneg hs0_nonneg ht0_nonneg hRout
      (fun v => ⟨hsrc_nonneg v, hsrc_le v⟩)
  refine ⟨snk, ?_, ?_⟩
  · intro v
    refine ⟨(hsnk_t v).1, ?_⟩
    by_cases hvArB : v ∈ Ar \ B
    · have hvAr : v ∈ Ar := (Finset.mem_sdiff.mp hvArB).1
      have hvnotB : v ∉ B := (Finset.mem_sdiff.mp hvArB).2
      have hvA : v ∈ A := h.hApA (h.hArAp hvAr)
      have hvV : v ∈ V := Finset.mem_sdiff.mpr ⟨hvA, hvnotB⟩
      have hbg := hsink_upper_ar v hvV hvAr
      have hb_le : a * bg v ≤ dW G c Ptop A v := by
        have hm := mul_le_mul_of_nonneg_left hbg ha_nonneg
        have ha12 : a * (12 * φ * dW G c Ptop A v) = dW G c Ptop A v := by
          dsimp [a]
          field_simp [ne_of_gt hφpos]
        calc
          a * bg v ≤ a * (12 * φ * dW G c Ptop A v) := hm
          _ = dW G c Ptop A v := ha12
      have ht0_le : t0 v ≤ dW G c Ptop A v := by
        dsimp [t0]
        exact max_le hb_le (hdWnonneg v)
      have hv_mem : v ∈ Ar \ trimB A S := by simpa [B] using hvArB
      rw [if_pos hv_mem]
      exact le_trans (hsnk_t v).2 ht0_le
    · have hv_mem : v ∉ Ar \ trimB A S := by simpa [B] using hvArB
      rw [if_neg hv_mem]
      have hbg_nonpos : bg v ≤ 0 := by
        by_cases hvV : v ∈ V
        · by_cases hvAr : v ∈ Ar
          · exfalso
            apply hvArB
            exact Finset.mem_sdiff.mpr ⟨hvAr, (Finset.mem_sdiff.mp hvV).2⟩
          · exact hsink_nonpos v hvV hvAr
        · rw [hbg_zero v hvV]
      have hb_nonpos : a * bg v ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha_nonneg hbg_nonpos
      have ht0_le : t0 v ≤ 0 := by
        dsimp [t0]
        exact max_le hb_nonpos le_rfl
      have hsnk_nonneg := (hsnk_t v).1
      have hzero : snk v = 0 :=
        le_antisymm (le_trans (hsnk_t v).2 ht0_le) hsnk_nonneg
      rw [hzero]
  · simpa [src, B, V, a] using hsnk_rout

end BlockFlow.Approx
