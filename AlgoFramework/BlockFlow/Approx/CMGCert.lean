import BlockFlow.Approx.CMGRound
import BlockFlow.Approx.CMGCert.Subflow

/-!
# Cut-matching: the round certificate for the new boundary (decision D19) — task X4h

Replaces LRW's trimming (D19, PLAN.md). In a cut-matching round (`RoundSetting`), every edge of
`G[A]` leaving `S_t = S ∩ A` carries at least `c/α` out of `S`, and no flow enters `S`. Keeping
only the paths of a decomposition that start with such an edge into a chosen set `Z` outside
`S_t`, scaled by `α ≤ 2` and pruned, gives a flow in `G[A ∖ S_t]` in which every `v ∈ Z` is the
source of exactly `c_{G[A]}(v, S_t)`, absorbed at sinks `≤ (24 + ε)φ d` (t-edges carry ≤ 12φ d,
x-edges ≤ εφ d / 2, scaled by `1 + ε`).

Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)


private def x4h_oEdge {n m : ℕ} (e : Fin m) : Fin (m + (n + (n + n))) :=
  Fin.castAdd (n + (n + n)) e

private def x4h_xEdge {n m : ℕ} (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.castAdd (n + n) v)

private def x4h_sEdge {n m : ℕ} (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v))

private def x4h_tEdge {n m : ℕ} (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v))

private lemma x4h_tail_oEdge {n m : ℕ} (G : Digraph n m) (e : Fin m) :
    (auxGraph G).tail (x4h_oEdge (n:=n) (m:=m) e) = Fin.castAdd 3 (G.tail e) := by
  simp [auxGraph, x4h_oEdge]

private lemma x4h_head_oEdge {n m : ℕ} (G : Digraph n m) (e : Fin m) :
    (auxGraph G).head (x4h_oEdge (n:=n) (m:=m) e) = Fin.castAdd 3 (G.head e) := by
  simp [auxGraph, x4h_oEdge]

private lemma x4h_tail_xEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4h_xEdge (n:=n) (m:=m) v) = Fin.natAdd n 0 := by
  simp [auxGraph, x4h_xEdge]

private lemma x4h_head_xEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4h_xEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp [auxGraph, x4h_xEdge]

private lemma x4h_tail_sEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4h_sEdge (n:=n) (m:=m) v) = Fin.natAdd n 1 := by
  simp [auxGraph, x4h_sEdge]

private lemma x4h_head_sEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4h_sEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp [auxGraph, x4h_sEdge]

private lemma x4h_tail_tEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4h_tEdge (n:=n) (m:=m) v) = Fin.natAdd n 2 := by
  simp only [auxGraph, x4h_tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x4h_head_tEdge {n m : ℕ} (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4h_tEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp only [auxGraph, x4h_tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x4h_castAdd_ne_natAdd {n : ℕ} (v : Fin n) (k : Fin 3) :
    Fin.castAdd 3 v ≠ Fin.natAdd n k := by
  intro h
  have hv : (Fin.castAdd 3 v).val = (Fin.natAdd n k).val := congrArg Fin.val h
  simp at hv
  omega

private lemma x4h_auxCap_oEdge {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    auxCap G c Ptop A γ sw tw (x4h_oEdge (n:=n) (m:=m) e) =
      (if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) := by
  simp [auxCap, x4h_oEdge]

private lemma x4h_auxCap_xEdge {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4h_xEdge (n:=n) (m:=m) v) =
      (if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v else 0) := by
  classical
  simp only [auxCap, x4h_xEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x4h_auxCap_sEdge {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4h_sEdge (n:=n) (m:=m) v) =
      (if v ∈ A then sw v else 0) := by
  simp only [auxCap, x4h_sEdge, Fin.addCases_left, Fin.addCases_right]

private lemma x4h_auxCap_tEdge {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4h_tEdge (n:=n) (m:=m) v) =
      (if v ∈ A then tw v else 0) := by
  simp only [auxCap, x4h_tEdge, Fin.addCases_right]

private lemma x4h_inflow_aux_eq {n m : ℕ} (G : Digraph n m)
    (f : Fin (m + (n + (n + n))) → ℝ) (v : Fin n) :
    (auxGraph G).inflow f (Fin.castAdd 3 v) =
      G.inflow (fun e => f (x4h_oEdge (n:=n) (m:=m) e)) v +
        f (x4h_xEdge (n:=n) (m:=m) v) + f (x4h_sEdge (n:=n) (m:=m) v) +
        f (x4h_tEdge (n:=n) (m:=m) v) := by
  unfold Digraph.inflow
  simp only [Fin.sum_univ_add]
  simp only [auxGraph, x4h_oEdge, x4h_xEdge, x4h_sEdge, x4h_tEdge,
    Fin.addCases_left, Fin.addCases_right, Fin.castAdd_inj]
  have h0 : Fin.natAdd n 0 ≠ Fin.castAdd 3 v := (x4h_castAdd_ne_natAdd v 0).symm
  have h1 : Fin.natAdd n 1 ≠ Fin.castAdd 3 v := (x4h_castAdd_ne_natAdd v 1).symm
  have h2 : Fin.natAdd n 2 ≠ Fin.castAdd 3 v := (x4h_castAdd_ne_natAdd v 2).symm
  simp only [h0, h1, h2, if_false, sub_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

private lemma x4h_fi_zero_outside {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ)
    (f : Fin (m + (n + (n + n))) → ℝ)
    (hcap : ∀ e, |f e| ≤ auxCap G c Ptop A γ sw tw e) {e : Fin m}
    (hnot : ¬ (G.tail e ∈ A ∧ G.head e ∈ A)) :
    f (x4h_oEdge (n:=n) (m:=m) e) = 0 := by
  have h := hcap (x4h_oEdge (n:=n) (m:=m) e)
  have hz : auxCap G c Ptop A γ sw tw (x4h_oEdge (n:=n) (m:=m) e) = 0 := by
    rw [x4h_auxCap_oEdge, if_neg hnot]
  have hle : |f (x4h_oEdge (n:=n) (m:=m) e)| ≤ 0 := by simpa [hz] using h
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

private lemma x4h_inflow_split_B {n m : ℕ} (G : Digraph n m) (A B : Finset (Fin n))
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
    · -- loop at v
      simp [hh, ht, hvB, hv]
    · -- head = v, tail != v
      have hheadAB : G.head e ∈ A \ B := by simpa [hh] using hv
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
    · -- tail = v, head != v
      have htailAB : G.tail e ∈ A \ B := by simpa [ht] using hv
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
    · -- neither endpoint is v
      simp [hh, ht]


private lemma x4h_inflow_const_mul {n m : ℕ} (G : Digraph n m) (a : ℝ)
    (f : Fin m → ℝ) (v : Fin n) :
    G.inflow (fun e => a * f e) v = a * G.inflow f v := by
  unfold Digraph.inflow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

private lemma x4h_pb_ge {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) {v : Fin n}
    (hv : v ∈ A \ trimB A S) :
    capTo G (indCap G c A) (trimB A S) v / (1 + ε) ≤
      ∑ e, if ((G.tail e = v ∧ G.head e ∈ trimB A S) ∨
              (G.head e = v ∧ G.tail e ∈ trimB A S))
            then ((if G.head e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0) -
                  (if G.tail e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0))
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
    have hcapO : auxCap G c Ptop A (ε * φ / 2)
        (fun w => (if w ∈ Ap \ Ar then φ * dW G c Ptop A w else 0) +
          ε * φ * dW G c Ptop A w)
        (fun w => if w ∈ Ar then 12 * φ * dW G c Ptop A w else 0)
        (x4h_oEdge (n:=n) (m:=m) e) = c e := by
      rw [x4h_auxCap_oEdge]
      rw [if_pos hbothA]
    rcases hBinc with ⟨htv, hheadB⟩ | ⟨hhv, htailB⟩
    · -- tail = v, head ∈ B
      have hheadS : Fin.castAdd 3 (G.head e) ∈ S :=
        (Finset.mem_filter.mp hheadB).2
      have hneq : G.head e ≠ v := by
        intro h; exact hvB (h ▸ hheadB)
      have hfairB := (hfair (x4h_oEdge (n:=n) (m:=m) e)).2
        (by simpa [x4h_head_oEdge] using hheadS)
        (by simpa [x4h_tail_oEdge, htv] using hnotS)
      have hlem : c e / α ≤ - f (x4h_oEdge (n:=n) (m:=m) e) := by
        have htmp := hfairB
        rw [x4h_auxCap_oEdge, if_pos hbothA] at htmp
        simpa [α] using htmp
      have hif : ((if G.head e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0) -
          (if G.tail e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0)) =
          - f (x4h_oEdge (n:=n) (m:=m) e) := by
        simp [htv, hneq]
      rw [hif]
      exact hlem
    · -- head = v, tail ∈ B
      have htailS : Fin.castAdd 3 (G.tail e) ∈ S :=
        (Finset.mem_filter.mp htailB).2
      have hneq : G.tail e ≠ v := by
        intro h; exact hvB (h ▸ htailB)
      have hfairF := (hfair (x4h_oEdge (n:=n) (m:=m) e)).1
        (by simpa [x4h_tail_oEdge] using htailS)
        (by simpa [x4h_head_oEdge, hhv] using hnotS)
      have hlem : c e / α ≤ f (x4h_oEdge (n:=n) (m:=m) e) := by
        have htmp := hfairF
        rw [x4h_auxCap_oEdge, if_pos hbothA] at htmp
        simpa [α] using htmp
      have hif : ((if G.head e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0) -
          (if G.tail e = v then f (x4h_oEdge (n:=n) (m:=m) e) else 0)) =
          f (x4h_oEdge (n:=n) (m:=m) e) := by
        simp [hhv, hneq]
      rw [hif]
      exact hlem
  · have hcond : ¬ ((G.tail e = v ∧ G.head e ∈ B ∧ v ∉ B) ∨
        (G.head e = v ∧ G.tail e ∈ B ∧ v ∉ B)) := by
      rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact hBinc (Or.inl ⟨h1, h2⟩)
      · exact hBinc (Or.inr ⟨h1, h2⟩)
    rw [if_neg hcond, if_neg hBinc]

private lemma x4h_bg_le {n m : ℕ} {G : Digraph n m} {c : Fin m → ℝ}
    {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) {v : Fin n}
    (hv : v ∈ A \ trimB A S) :
    G.inflow (fun e => if G.tail e ∈ A \ trimB A S ∧ G.head e ∈ A \ trimB A S
        then (1 + ε) * f (x4h_oEdge (n:=n) (m:=m) e) else 0) v ≤
      (1 + ε) * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
        (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) -
      (if v ∈ A then ((if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) +
        ε * φ * dW G c Ptop A v) else 0) -
      capTo G (indCap G c A) (trimB A S) v := by
  classical
  let B : Finset (Fin n) := trimB A S
  let α : ℝ := 1 + ε
  have hαpos : 0 < α := by have := h.hε0; dsimp [α]; linarith
  have hαnonneg : 0 ≤ α := le_of_lt hαpos
  have hv' : v ∈ A \ B := hv
  have hvA : v ∈ A := (Finset.mem_sdiff.mp hv').1
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hv').2
  have hBsub : B ⊆ A := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  have hnotS : Fin.castAdd 3 v ∉ S := by
    intro hS; exact hvB (Finset.mem_filter.mpr ⟨hvA, hS⟩)
  rcases h.fair with ⟨hsS, htS, hcap, hcons, hfair⟩
  let fi : Fin m → ℝ := fun e => f (x4h_oEdge (n:=n) (m:=m) e)
  let pint : Fin m → ℝ :=
    fun e => if G.tail e ∈ A \ B ∧ G.head e ∈ A \ B then fi e else 0
  let gfun : Fin m → ℝ :=
    fun e => if G.tail e ∈ A \ B ∧ G.head e ∈ A \ B then (1 + ε) * fi e else 0
  have hg_eq : gfun = fun e => α * pint e := by
    funext e
    by_cases hc : G.tail e ∈ A \ B ∧ G.head e ∈ A \ B
    · simp [gfun, pint, hc, α]
    · simp [gfun, pint, hc, α]
  have hg_in : G.inflow gfun v = α * G.inflow pint v := by
    rw [hg_eq, x4h_inflow_const_mul]
  have hzero : ∀ e, ¬ (G.tail e ∈ A ∧ G.head e ∈ A) → fi e = 0 := by
    intro e hnot
    exact x4h_fi_zero_outside G c Ptop A (ε * φ / 2)
      (fun w => (if w ∈ Ap \ Ar then φ * dW G c Ptop A w else 0) +
        ε * φ * dW G c Ptop A w)
      (fun w => if w ∈ Ar then 12 * φ * dW G c Ptop A w else 0)
      f hcap hnot
  let pb : ℝ :=
    ∑ e, if ((G.tail e = v ∧ G.head e ∈ B) ∨ (G.head e = v ∧ G.tail e ∈ B))
      then ((if G.head e = v then fi e else 0) - (if G.tail e = v then fi e else 0))
      else 0
  have hsplit := x4h_inflow_split_B G A B fi hv hBsub hzero
  have hsplit' : G.inflow fi v = pb + G.inflow pint v := by
    simpa [pb, pint, fi] using hsplit
  have hne_s : Fin.castAdd 3 v ≠ Fin.natAdd n 1 := x4h_castAdd_ne_natAdd v 1
  have hne_t : Fin.castAdd 3 v ≠ Fin.natAdd n 2 := x4h_castAdd_ne_natAdd v 2
  have hcons0 := hcons (Fin.castAdd 3 v) hne_s hne_t
  have hH := x4h_inflow_aux_eq G f v
  have hcons_v : G.inflow fi v + f (x4h_xEdge (n:=n) (m:=m) v) +
      f (x4h_sEdge (n:=n) (m:=m) v) + f (x4h_tEdge (n:=n) (m:=m) v) = 0 := by
    rw [hH] at hcons0
    simpa [fi] using hcons0
  have hpint_eq : G.inflow pint v =
      - f (x4h_xEdge (n:=n) (m:=m) v) - f (x4h_sEdge (n:=n) (m:=m) v) -
      f (x4h_tEdge (n:=n) (m:=m) v) - pb := by
    linarith
  have hbg_eq : G.inflow gfun v =
      - α * f (x4h_xEdge (n:=n) (m:=m) v) -
      α * f (x4h_sEdge (n:=n) (m:=m) v) -
      α * f (x4h_tEdge (n:=n) (m:=m) v) - α * pb := by
    rw [hg_in, hpint_eq]
    ring
  -- x-edge bound
  have hfx_abs : |f (x4h_xEdge (n:=n) (m:=m) v)| ≤
      (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) := by
    have hx := hcap (x4h_xEdge (n:=n) (m:=m) v)
    rw [x4h_auxCap_xEdge] at hx
    by_cases hvA' : v ∈ A
    · simpa [hvA', dW] using hx
    · simpa [hvA'] using hx
  have hfx_neg : - α * f (x4h_xEdge (n:=n) (m:=m) v) ≤
      α * (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) := by
    have h1 : - f (x4h_xEdge (n:=n) (m:=m) v) ≤
        |f (x4h_xEdge (n:=n) (m:=m) v)| := neg_le_abs _
    have h2 := le_trans h1 hfx_abs
    have h3 := mul_le_mul_of_nonneg_left h2 hαnonneg
    nlinarith
  -- t-edge bound
  have hft_abs : |f (x4h_tEdge (n:=n) (m:=m) v)| ≤
      (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0) := by
    have ht := hcap (x4h_tEdge (n:=n) (m:=m) v)
    rw [x4h_auxCap_tEdge] at ht
    exact ht
  have hft_neg : - α * f (x4h_tEdge (n:=n) (m:=m) v) ≤
      α * (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0) := by
    have h1 : - f (x4h_tEdge (n:=n) (m:=m) v) ≤
        |f (x4h_tEdge (n:=n) (m:=m) v)| := neg_le_abs _
    have h2 := le_trans h1 hft_abs
    have h3 := mul_le_mul_of_nonneg_left h2 hαnonneg
    nlinarith
  -- s-edge lower bound from fairness
  let cs : ℝ := if v ∈ A then ((if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) +
      ε * φ * dW G c Ptop A v) else 0
  have hfs_lower : cs / α ≤ f (x4h_sEdge (n:=n) (m:=m) v) := by
    have htmp := (hfair (x4h_sEdge (n:=n) (m:=m) v)).1
      (by simpa [x4h_tail_sEdge] using hsS)
      (by simpa [x4h_head_sEdge] using hnotS)
    rw [x4h_auxCap_sEdge] at htmp
    simpa [cs, α] using htmp
  have hcs_le : cs ≤ α * f (x4h_sEdge (n:=n) (m:=m) v) := by
    have htmp := (div_le_iff₀ hαpos).mp hfs_lower
    nlinarith
  have hfs_neg : - α * f (x4h_sEdge (n:=n) (m:=m) v) ≤ - cs := by linarith
  -- pb lower bound
  have hpb_ge : (capTo G (indCap G c A) B v) / α ≤ pb := by
    have htmp := x4h_pb_ge h hv
    simpa [pb, B, fi, α] using htmp
  have hpb_le : capTo G (indCap G c A) B v ≤ α * pb := by
    have htmp := (div_le_iff₀ hαpos).mp hpb_ge
    nlinarith
  have hpb_neg : - α * pb ≤ - capTo G (indCap G c A) B v := by linarith
  have hcapTo_eq : capTo G (indCap G c A) (trimB A S) v =
      capTo G (indCap G c A) B v := rfl
  calc
    G.inflow gfun v = - α * f (x4h_xEdge (n:=n) (m:=m) v) -
        α * f (x4h_sEdge (n:=n) (m:=m) v) -
        α * f (x4h_tEdge (n:=n) (m:=m) v) - α * pb := hbg_eq
    _ ≤ α * (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
        (- cs) +
        α * (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0) -
        capTo G (indCap G c A) B v := by linarith
    _ = (1 + ε) * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
        (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) -
        cs - capTo G (indCap G c A) B v := by
        dsimp only [α]; ring
    _ = (1 + ε) * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
        (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) -
        (if v ∈ A then ((if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) +
          ε * φ * dW G c Ptop A v) else 0) -
        capTo G (indCap G c A) (trimB A S) v := by
        simp [cs, hcapTo_eq]

private lemma x4h_dW_nonneg {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) :
    0 ≤ dW G c Ptop A v := by
  classical
  unfold dW
  split_ifs
  · unfold degIn
    exact Finset.sum_nonneg fun e _ => le_of_lt (hc e)
  · exact le_refl 0

private lemma x4h_capTo_nonneg {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (X : Finset (Fin n)) (v : Fin n) :
    0 ≤ capTo G c X v := by
  classical
  unfold capTo
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

private lemma x4h_capTo_nonneg_w {n m : ℕ} (G : Digraph n m) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (X : Finset (Fin n)) (v : Fin n) :
    0 ≤ capTo G w X v := by
  classical
  unfold capTo
  apply Finset.sum_nonneg
  intro e _
  exact hw e

private lemma x4h_indCap_nonneg {n m : ℕ} (G : Digraph n m) (c : Fin m → ℝ)
    (hc : ∀ e, 0 < c e) (A : Finset (Fin n)) (e : Fin m) :
    0 ≤ indCap G c A e := by
  classical
  unfold indCap
  split_ifs
  · exact le_of_lt (hc e)
  · exact le_refl 0

private lemma x4h_inflow_support {n m : ℕ} (G : Digraph n m) (f : Fin m → ℝ)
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

private lemma x4h_max_decomp (a c : ℝ) (hc : 0 ≤ c) :
    max a c = max a 0 + max (c - max a 0) 0 := by
  rcases le_total a 0 with ha | ha
  · have hmax0 : max a 0 = 0 := max_eq_right ha
    rw [hmax0]
    have hac : a ≤ c := le_trans ha hc
    rw [max_eq_right hac]
    simp [hc]
  · have hmaxa : max a 0 = a := max_eq_left ha
    rw [hmaxa]
    rcases le_total c a with hca | hca
    · rw [max_eq_left hca]
      have hsub : c - a ≤ 0 := by linarith
      rw [max_eq_right hsub, add_zero]
    · rw [max_eq_right hca]
      have hsub : 0 ≤ c - a := by linarith
      rw [max_eq_left hsub]
      ring

private lemma x4h_max_sub (b : ℝ) : max b 0 - max (-b) 0 = b := by
  rcases le_total b 0 with hb | hb
  · have hneg : 0 ≤ -b := by linarith
    rw [max_eq_right hb, max_eq_left hneg]
    ring
  · have hneg : -b ≤ 0 := by linarith
    rw [max_eq_left hb, max_eq_right hneg]
    ring

private lemma x4h_t0_le (b source K : ℝ) (hsource : 0 ≤ source) (hK : 0 ≤ K)
    (hb : b ≤ K) (hbs : b + source ≤ K) :
    max b 0 + max (source - max (-b) 0) 0 ≤ K := by
  by_cases hb0 : 0 ≤ b
  · have hmax0 : max (-b) 0 = 0 := max_eq_right (by linarith)
    rw [max_eq_left hb0, hmax0, sub_zero]
    by_cases hs0 : 0 ≤ source
    · rw [max_eq_left hs0]; linarith
    · have hsneg : source ≤ 0 := le_of_not_ge hs0
      rw [max_eq_right hsneg]; linarith
  · have hbneg : b ≤ 0 := le_of_not_ge hb0
    have hneg : 0 ≤ -b := by linarith
    rw [max_eq_right hbneg, max_eq_left hneg, zero_add]
    by_cases hcmp : source ≤ -b
    · rw [max_eq_right (by linarith)]; exact hK
    · have hcmp' : -b ≤ source := le_of_not_ge hcmp
      rw [max_eq_left (by linarith)]
      linarith

-- Sketch: fairness (`RoundSetting.fair`, `FairPair`): edges of H leaving S carry ≥ c/α outward,
-- hence (conservation + |f| ≤ c) no H-edge carries flow into S. Decompose f restricted to the
-- vertices outside S (with the crossing G-edges into Z as path starts, the s-edges' inflow as
-- other starts) into paths ending at t or x (cycles dropped); keep the paths starting with a
-- G[A]-edge from S_t into v ∈ Z; scale by α = 1 + ε; prune to exactly c_{G[A]}(v, S_t) at each
-- v ∈ Z (`subflow` in FlowFacts). Drop the final t/x edges: the absorbed amount at w is ≤
-- α(12φ d(w) + εφ d(w)/2) ≤ (24 + ε)φ d(w). Capacities: |α f| ≤ 2 c on G[A ∖ S_t].
theorem round_cert {Ptop : Fin n → ℕ} {A Ap Ar : Finset (Fin n)} {ε φ : ℝ}
    {S : Finset (Fin (n + 3))} {f : Fin (m + (n + (n + n))) → ℝ}
    (h : RoundSetting G c Ptop A Ap Ar ε φ S f) (Z : Finset (Fin n))
    (hZ : Z ⊆ A \ trimB A S) :
    ∃ snk : Fin n → ℝ,
      (∀ v, 0 ≤ snk v ∧
        snk v ≤ (if v ∈ A \ trimB A S then (24 + ε) * φ * dW G c Ptop A v else 0)) ∧
      Routable G (indCap G c (A \ trimB A S))
        (fun v => snk v - (if v ∈ Z then capTo G (indCap G c A) (trimB A S) v else 0)) 2 := by
  classical
  let B : Finset (Fin n) := trimB A S
  let V : Finset (Fin n) := A \ B
  let α : ℝ := 1 + ε
  let gfun : Fin m → ℝ :=
    fun e => if G.tail e ∈ V ∧ G.head e ∈ V then α * f (x4h_oEdge (n:=n) (m:=m) e) else 0
  let bg : Fin n → ℝ := fun v => G.inflow gfun v
  let src : Fin n → ℝ := fun v => if v ∈ Z then capTo G (indCap G c A) B v else 0
  let s0 : Fin n → ℝ := fun v => max (- bg v) (src v)
  let t0 : Fin n → ℝ := fun v =>
    max (bg v) 0 + max (src v - max (- bg v) 0) 0
  have hαpos : 0 < α := by have := h.hε0; dsimp [α]; linarith
  have hα2 : α ≤ 2 := by have := h.hε1; dsimp [α]; linarith
  rcases h.fair with ⟨hsS, htS, hcap, hcons, hfair⟩
  have hVsubA : V ⊆ A := by
    intro x hx; exact (Finset.mem_sdiff.mp hx).1
  have hBsubA : B ⊆ A := by
    intro x hx; exact (Finset.mem_filter.mp hx).1
  -- routability of bg
  have hg_rout : Routable G (indCap G c (A \ B)) bg 2 := by
    refine ⟨gfun, fun v => rfl, ?_⟩
    intro e
    by_cases hmem : G.tail e ∈ V ∧ G.head e ∈ V
    · have hbothA : G.tail e ∈ A ∧ G.head e ∈ A :=
        ⟨hVsubA hmem.1, hVsubA hmem.2⟩
      have hleabs : |f (x4h_oEdge (n:=n) (m:=m) e)| ≤ c e := by
        have hx := hcap (x4h_oEdge (n:=n) (m:=m) e)
        rw [x4h_auxCap_oEdge] at hx
        simpa [if_pos hbothA] using hx
      have hind : indCap G c (A \ B) e = c e := by
        simp [indCap, V, hmem]
      have hgval : gfun e = α * f (x4h_oEdge (n:=n) (m:=m) e) := by
        simp [gfun, hmem]
      rw [hgval, abs_mul, abs_of_pos hαpos, hind]
      have hstep : α * |f (x4h_oEdge (n:=n) (m:=m) e)| ≤ α * c e :=
        mul_le_mul_of_nonneg_left hleabs (le_of_lt hαpos)
      have hstep2 : α * c e ≤ 2 * c e := by
        nlinarith [h.hc e]
      exact le_trans hstep hstep2
    · have hg0 : gfun e = 0 := by simp [gfun, hmem]
      have hmem' : ¬ (G.tail e ∈ A \ B ∧ G.head e ∈ A \ B) := by
        simpa [V] using hmem
      have hind0 : indCap G c (A \ B) e = 0 := by
        unfold indCap
        rw [if_neg hmem']
      rw [hg0, hind0, abs_zero]
      norm_num
  have hsrc_nonneg : ∀ v, 0 ≤ src v := by
    intro v
    dsimp [src]
    split_ifs with hvZ
    · apply x4h_capTo_nonneg_w G (indCap G c A)
      intro e
      exact x4h_indCap_nonneg G c h.hc A e
    · exact le_rfl
  have hs0_nonneg : ∀ v, 0 ≤ s0 v := by
    intro v
    exact le_trans (hsrc_nonneg v) (le_max_right _ _)
  have ht0_nonneg : ∀ v, 0 ≤ t0 v := by
    intro v
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hsource_le_s0 : ∀ v, src v ≤ s0 v := by
    intro v
    exact le_max_right _ _
  have hsub_eq : (fun v => t0 v - s0 v) = bg := by
    funext v
    have hdec := x4h_max_decomp (- bg v) (src v) (hsrc_nonneg v)
    have hms := x4h_max_sub (bg v)
    dsimp [t0, s0]
    rw [hdec]
    linarith
  have hRout : Routable G (indCap G c (A \ B)) (fun v => t0 v - s0 v) 2 := by
    rw [hsub_eq]
    exact hg_rout
  obtain ⟨snk, hsnk_t, hsnk_rout⟩ :=
    BlockFlow.Approx.X4hAux.x4h_subflow G (indCap G c (A \ B))
      (κ := 2) (s₀ := s0) (t₀ := t0) (s := src) (by norm_num)
      hs0_nonneg ht0_nonneg hRout (fun v => ⟨hsrc_nonneg v, hsource_le_s0 v⟩)
  have ht0_sink : ∀ v, t0 v ≤
      (if v ∈ A \ trimB A S then (24 + ε) * φ * dW G c Ptop A v else 0) := by
    intro v
    by_cases hvV : v ∈ V
    · have hvA : v ∈ A := hVsubA hvV
      have hle := x4h_bg_le h (show v ∈ A \ trimB A S from hvV)
      let K : ℝ := α * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
        (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0))
      have hdW := x4h_dW_nonneg G c h.hc Ptop A v
      have hKnonneg : 0 ≤ K := by
        have hcx : 0 ≤ (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) := by
          rw [if_pos hvA]
          exact mul_nonneg (by nlinarith [h.hε0, h.hφ]) hdW
        have hct : 0 ≤ (if v ∈ A then
            (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0) := by
          rw [if_pos hvA]
          split_ifs
          · exact mul_nonneg (by nlinarith [h.hφ]) hdW
          · exact le_rfl
        dsimp [K]
        exact mul_nonneg (le_of_lt hαpos) (add_nonneg hcx hct)
      have hcs_nonneg : 0 ≤
          (if v ∈ A then ((if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) +
            ε * φ * dW G c Ptop A v) else 0) := by
        rw [if_pos hvA]
        apply add_nonneg
        · split_ifs
          · exact mul_nonneg (le_of_lt h.hφ) hdW
          · exact le_rfl
        · exact mul_nonneg
            (mul_nonneg (le_of_lt h.hε0) (le_of_lt h.hφ)) hdW
      have hcapTo_nonneg : 0 ≤ capTo G (indCap G c A) B v :=
        x4h_capTo_nonneg_w G (indCap G c A)
          (fun e => x4h_indCap_nonneg G c h.hc A e) B v
      have hle' : bg v ≤
          α * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
            (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) -
          (if v ∈ A then ((if v ∈ Ap \ Ar then φ * dW G c Ptop A v else 0) +
            ε * φ * dW G c Ptop A v) else 0) -
          capTo G (indCap G c A) B v := by
        simpa [bg, gfun, α, B, V] using hle
      have hb_le_K : bg v ≤ K := by
        have : bg v ≤ α * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
            (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) := by
          linarith
        simpa [K] using this
      have hsource_le_capTo : src v ≤ capTo G (indCap G c A) B v := by
        dsimp [src]
        split_ifs with hvZ
        · exact le_rfl
        · exact hcapTo_nonneg
      have hbs_le_K : bg v + src v ≤ K := by
        have hbase : bg v ≤
            α * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
              (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) -
            capTo G (indCap G c A) B v := by
          linarith
        have : bg v + src v ≤
            α * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
              (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) := by
          linarith
        simpa [K] using this
      have ht0K := x4h_t0_le (bg v) (src v) K (hsrc_nonneg v) hKnonneg hb_le_K hbs_le_K
      have hKbound : K ≤ (24 + ε) * φ * dW G c Ptop A v := by
        have hcoef : (1 + ε) * (12 + ε / 2) ≤ 24 + ε := by
          nlinarith [h.hε0, h.hε1]
        have hct_le : (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)
            ≤ 12 * φ * dW G c Ptop A v := by
          simp only [if_pos hvA]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by nlinarith [h.hφ]) hdW
        have hcx_eq : (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) =
            (ε * φ / 2) * dW G c Ptop A v := by simp [hvA]
        have hsum : (if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
            (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0) ≤
            (12 + ε / 2) * (φ * dW G c Ptop A v) := by
          rw [hcx_eq]
          nlinarith [hct_le]
        have hmul := mul_le_mul_of_nonneg_left hsum (by linarith [h.hε0] : 0 ≤ 1 + ε)
        have hKdef : K = (1 + ε) * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
            (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0)) := by
          dsimp [K, α]
        rw [hKdef]
        calc
          (1 + ε) * ((if v ∈ A then (ε * φ / 2) * dW G c Ptop A v else 0) +
              (if v ∈ A then (if v ∈ Ar then 12 * φ * dW G c Ptop A v else 0) else 0))
              ≤ (1 + ε) * ((12 + ε / 2) * (φ * dW G c Ptop A v)) := hmul
          _ = ((1 + ε) * (12 + ε / 2)) * (φ * dW G c Ptop A v) := by ring
          _ ≤ (24 + ε) * (φ * dW G c Ptop A v) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg (le_of_lt h.hφ) hdW)
          _ = (24 + ε) * φ * dW G c Ptop A v := by ring
      have htarget : t0 v ≤ (24 + ε) * φ * dW G c Ptop A v := le_trans ht0K hKbound
      have hv' : v ∈ A \ trimB A S := by simpa [V, B] using hvV
      rw [if_pos hv']
      exact htarget
    · have hsupp : ∀ e, gfun e ≠ 0 → G.tail e ∈ V ∧ G.head e ∈ V := by
        intro e hne
        by_contra hnot
        exact hne (by simp [gfun, hnot])
      have hbg0 : bg v = 0 := x4h_inflow_support G gfun V hsupp hvV
      have hsrc0 : src v = 0 := by
        dsimp [src]
        rw [if_neg]
        intro hvZ
        exact hvV (hZ hvZ)
      have ht00 : t0 v = 0 := by
        dsimp [t0]
        rw [hbg0, hsrc0]
        simp
      have hvNot : v ∉ A \ trimB A S := by
        intro hmem
        exact hvV (by simpa [V, B] using hmem)
      rw [if_neg hvNot]
      exact le_of_eq ht00
  refine ⟨snk, ?_, ?_⟩
  · intro v
    refine ⟨(hsnk_t v).1, ?_⟩
    exact le_trans (hsnk_t v).2 (ht0_sink v)
  · simpa [src, B] using hsnk_rout


end BlockFlow.Approx
