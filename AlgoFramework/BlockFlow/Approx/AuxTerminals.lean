import BlockFlow.Approx.AuxDefs

/-!
# Auxiliary graph (a): routing the terminal demands (task X2a)

Part of LRW Lemma 5.5 (`briefs/sources/LRW25_sec5_6.tex.txt`, §5.1); assembled in
`Approx/AuxGraph.lean`. Frozen (manager-written).
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

private def oEdge (n m : ℕ) (e : Fin m) : Fin (m + (n + (n + n))) :=
  Fin.castAdd (n + (n + n)) e

private def xEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.castAdd (n + n) v)

private def sEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v))

private def tEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v))

private noncomputable def xCap (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (v : Fin n) : ℝ := by
  classical
  exact if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v else 0

private noncomputable def sCap (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ A then sw v else 0

private noncomputable def tCap (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (_sw tw : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ A then tw v else 0

private lemma castAdd_ne_natAdd (v : Fin n) (k : Fin 3) :
    Fin.castAdd 3 v ≠ Fin.natAdd n k := by
  intro h
  have hv : (Fin.castAdd 3 v).val = (Fin.natAdd n k).val := congrArg Fin.val h
  simp at hv
  omega

private lemma natAdd_ne_natAdd {k l : Fin 3} (h : k ≠ l) :
    Fin.natAdd n k ≠ Fin.natAdd n l := by
  intro he
  apply h
  apply Fin.ext
  have hv : (Fin.natAdd n k).val = (Fin.natAdd n l).val := congrArg Fin.val he
  simp at hv
  omega

private lemma auxCap_oEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e) =
      (if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) := by
  simp [auxCap, oEdge]

private lemma auxCap_xEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (xEdge (n:=n) (m:=m) v) =
      xCap G c Ptop A γ v := by
  classical
  simp only [auxCap, xEdge, xCap, Fin.addCases_left, Fin.addCases_right]

private lemma auxCap_sEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (sEdge (n:=n) (m:=m) v) =
      sCap G c Ptop A γ sw v := by
  simp only [auxCap, sEdge, sCap, Fin.addCases_left, Fin.addCases_right]

private lemma auxCap_tEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (tEdge (n:=n) (m:=m) v) =
      tCap G c Ptop A γ sw tw v := by
  simp only [auxCap, tEdge, tCap, Fin.addCases_right]

private lemma auxGraph_tail_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).tail (oEdge (n:=n) (m:=m) e) = Fin.castAdd 3 (G.tail e) := by
  simp [auxGraph, oEdge]

private lemma auxGraph_head_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).head (oEdge (n:=n) (m:=m) e) = Fin.castAdd 3 (G.head e) := by
  simp [auxGraph, oEdge]

private lemma auxGraph_tail_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (xEdge (n:=n) (m:=m) v) = Fin.natAdd n 0 := by
  simp [auxGraph, xEdge]

private lemma auxGraph_head_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (xEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp [auxGraph, xEdge]

private lemma auxGraph_tail_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (sEdge (n:=n) (m:=m) v) = Fin.natAdd n 1 := by
  simp [auxGraph, sEdge]

private lemma auxGraph_head_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (sEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp [auxGraph, sEdge]

private lemma auxGraph_tail_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (tEdge (n:=n) (m:=m) v) = Fin.natAdd n 2 := by
  simp only [auxGraph, tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma auxGraph_head_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (tEdge (n:=n) (m:=m) v) = Fin.castAdd 3 v := by
  simp only [auxGraph, tEdge, Fin.addCases_left, Fin.addCases_right]

private lemma degIn_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    0 ≤ degIn G c F v := by
  unfold degIn
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

private lemma xCap_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ)
    (sw tw : Fin n → ℝ) (v : Fin n) :
    0 ≤ xCap G c Ptop A γ v := by
  classical
  unfold xCap
  split_ifs with h
  · exact mul_nonneg hγ (degIn_nonneg G c hc (fun e => CrossP G Ptop e ∨ CrossS G A e) v)
  · exact le_refl 0

private lemma sCap_nonneg (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) {sw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (v : Fin n) :
    0 ≤ sCap G c Ptop A γ sw v := by
  unfold sCap
  split_ifs
  · exact hsw v
  · exact le_refl 0

private lemma tCap_nonneg (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw : Fin n → ℝ) {tw : Fin n → ℝ} (htw : ∀ v, 0 ≤ tw v)
    (v : Fin n) :
    0 ≤ tCap G c Ptop A γ sw tw v := by
  unfold tCap
  split_ifs
  · exact htw v
  · exact le_refl 0

private lemma termCap_eq (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    termCap G c Ptop A γ sw tw v =
      xCap G c Ptop A γ v + sCap G c Ptop A γ sw v + tCap G c Ptop A γ sw tw v := by
  classical
  unfold termCap xCap sCap tCap
  split_ifs <;> ring

private lemma crosses_oEdge (G : Digraph n m) (k : Fin 3) (e : Fin m) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n k} (oEdge (n:=n) (m:=m) e) := by
  unfold Digraph.Crosses
  simp only [auxGraph, oEdge, Fin.addCases_left, Finset.mem_singleton]
  simp [castAdd_ne_natAdd]

private lemma crosses_xEdge_zero (G : Digraph n m) (v : Fin n) :
    (auxGraph G).Crosses {Fin.natAdd n 0} (xEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, xEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  simp [castAdd_ne_natAdd]

private lemma not_crosses_sEdge_zero (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 0} (sEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, sEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  have h10 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 0 :=
    natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 0)
  simp [castAdd_ne_natAdd, h10]

private lemma not_crosses_tEdge_zero (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 0} (tEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, tEdge, Fin.addCases_right, Finset.mem_singleton]
  have h20 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 0 :=
    natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 0)
  simp [castAdd_ne_natAdd, h20]

private lemma crosses_sEdge_one (G : Digraph n m) (v : Fin n) :
    (auxGraph G).Crosses {Fin.natAdd n 1} (sEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, sEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  simp [castAdd_ne_natAdd]

private lemma not_crosses_xEdge_one (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 1} (xEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, xEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  have h01 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 1 :=
    natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 1)
  simp [castAdd_ne_natAdd, h01]

private lemma not_crosses_tEdge_one (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 1} (tEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, tEdge, Fin.addCases_right, Finset.mem_singleton]
  have h21 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 1 :=
    natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 1)
  simp [castAdd_ne_natAdd, h21]

private lemma crosses_tEdge_two (G : Digraph n m) (v : Fin n) :
    (auxGraph G).Crosses {Fin.natAdd n 2} (tEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, tEdge, Fin.addCases_right, Finset.mem_singleton]
  simp [castAdd_ne_natAdd]

private lemma not_crosses_xEdge_two (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 2} (xEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, xEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  have h02 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 2 :=
    natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 2)
  simp [castAdd_ne_natAdd, h02]

private lemma not_crosses_sEdge_two (G : Digraph n m) (v : Fin n) :
    ¬ (auxGraph G).Crosses {Fin.natAdd n 2} (sEdge (n:=n) (m:=m) v) := by
  unfold Digraph.Crosses
  simp only [auxGraph, sEdge, Fin.addCases_left, Fin.addCases_right, Finset.mem_singleton]
  have h12 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 2 :=
    natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 2)
  simp [castAdd_ne_natAdd, h12]

private lemma sum_edges (g : Fin (m + (n + (n + n))) → ℝ) :
    ∑ e, g e =
      (∑ e : Fin m, g (oEdge (n:=n) (m:=m) e)) +
      (∑ v : Fin n, g (xEdge (n:=n) (m:=m) v)) +
      (∑ v : Fin n, g (sEdge (n:=n) (m:=m) v)) +
      (∑ v : Fin n, g (tEdge (n:=n) (m:=m) v)) := by
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  simp only [oEdge, xEdge, sEdge, tEdge]
  ring

private lemma boundary_term0_eq (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.natAdd n 0} =
      ∑ v, xCap G c Ptop A γ v := by
  classical
  unfold Digraph.boundary
  rw [sum_edges]
  have hO : ∑ e : Fin m, (if (auxGraph G).Crosses {Fin.natAdd n 0}
        (oEdge (n:=n) (m:=m) e)
      then auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (crosses_oEdge G 0 e)]
  have hX : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 0}
        (xEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (xEdge (n:=n) (m:=m) v) else 0) =
      ∑ v, xCap G c Ptop A γ v := by
    apply Finset.sum_congr rfl
    intro v _
    rw [if_pos (crosses_xEdge_zero G v), auxCap_xEdge]
  have hS : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 0}
        (sEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (sEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_sEdge_zero G v)]
  have hT : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 0}
        (tEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (tEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_tEdge_zero G v)]
  rw [hO, hX, hS, hT]
  ring

private lemma boundary_term1_eq (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.natAdd n 1} =
      ∑ v, sCap G c Ptop A γ sw v := by
  classical
  unfold Digraph.boundary
  rw [sum_edges]
  have hO : ∑ e : Fin m, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (oEdge (n:=n) (m:=m) e)
      then auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (crosses_oEdge G 1 e)]
  have hX : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (xEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (xEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_xEdge_one G v)]
  have hS : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (sEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (sEdge (n:=n) (m:=m) v) else 0) =
      ∑ v, sCap G c Ptop A γ sw v := by
    apply Finset.sum_congr rfl
    intro v _
    rw [if_pos (crosses_sEdge_one G v), auxCap_sEdge]
  have hT : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (tEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (tEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_tEdge_one G v)]
  rw [hO, hX, hS, hT]
  ring

private lemma boundary_term2_eq (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.natAdd n 2} =
      ∑ v, tCap G c Ptop A γ sw tw v := by
  classical
  unfold Digraph.boundary
  rw [sum_edges]
  have hO : ∑ e : Fin m, (if (auxGraph G).Crosses {Fin.natAdd n 2}
        (oEdge (n:=n) (m:=m) e)
      then auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    rw [if_neg (crosses_oEdge G 2 e)]
  have hX : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 2}
        (xEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (xEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_xEdge_two G v)]
  have hS : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 2}
        (sEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (sEdge (n:=n) (m:=m) v) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg (not_crosses_sEdge_two G v)]
  have hT : ∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 2}
        (tEdge (n:=n) (m:=m) v)
      then auxCap G c Ptop A γ sw tw (tEdge (n:=n) (m:=m) v) else 0) =
      ∑ v, tCap G c Ptop A γ sw tw v := by
    apply Finset.sum_congr rfl
    intro v _
    rw [if_pos (crosses_tEdge_two G v), auxCap_tEdge]
  rw [hO, hX, hS, hT]
  ring

private lemma factor_abs_le_one {b D : ℝ} (hD0 : 0 ≤ D) (hb : |b| ≤ D) :
    |(if D = 0 then 0 else -b / D)| ≤ 1 := by
  by_cases hD : D = 0
  · simp [hD]
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
    simp only [hD, if_false]
    rw [abs_div, abs_neg, abs_of_pos hDpos]
    calc |b| / D ≤ D / D := by gcongr
      _ = 1 := div_self (ne_of_gt hDpos)

private lemma factor_mul {b D : ℝ} (hD0 : 0 ≤ D) (hb : |b| ≤ D) :
    (if D = 0 then 0 else -b / D) * D = -b := by
  by_cases hD : D = 0
  · have hb0 : |b| ≤ 0 := by simpa [hD] using hb
    have hb_eq : b = 0 := abs_eq_zero.mp (le_antisymm hb0 (abs_nonneg b))
    simp [hD, hb_eq]
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
    simp only [hD, if_false]
    field_simp [ne_of_gt hDpos]

-- Sketch (LRW §5.1, first paragraph of the proof): send `b(x)/deg_H(x) · c_H(x,v)` along each x–v
-- edge (similarly for s, t): congestion 1 since `|b x| ≤ deg_H x`. The leftover `bt` vanishes at
-- x, s, t (lifted: `liftD bt`), outside A (no terminal edges there and `b = 0` there), and
-- `|b v − bt v| ≤ termCap v`.
theorem aux_terminals (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ) (A : Finset (Fin n))
    {γ : ℝ} (hγ : 0 ≤ γ) {sw tw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v)
    (hc : ∀ e, 0 < c e) (b : Fin (n + 3) → ℝ) (hb : ZeroSum b)
    (hx : ∀ k : Fin 3, |b (Fin.natAdd n k)| ≤
      (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.natAdd n k})
    (hout : ∀ v, v ∉ A → b (Fin.castAdd 3 v) = 0) :
    ∃ bt : Fin n → ℝ, (∀ v, v ∉ A → bt v = 0) ∧
      (∀ v, |b (Fin.castAdd 3 v) - bt v| ≤ termCap G c Ptop A γ sw tw v) ∧ ZeroSum bt ∧
      Routable (auxGraph G) (auxCap G c Ptop A γ sw tw) (fun w => b w - liftD bt w) 1 := by
  classical
  let cap := auxCap G c Ptop A γ sw tw
  let D0 : ℝ := (auxGraph G).boundary cap {Fin.natAdd n 0}
  let D1 : ℝ := (auxGraph G).boundary cap {Fin.natAdd n 1}
  let D2 : ℝ := (auxGraph G).boundary cap {Fin.natAdd n 2}
  let a0 : ℝ := if D0 = 0 then 0 else -b (Fin.natAdd n 0) / D0
  let a1 : ℝ := if D1 = 0 then 0 else -b (Fin.natAdd n 1) / D1
  let a2 : ℝ := if D2 = 0 then 0 else -b (Fin.natAdd n 2) / D2
  let bt : Fin n → ℝ := fun v =>
    b (Fin.castAdd 3 v) -
      (a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
        a2 * tCap G c Ptop A γ sw tw v)
  let f : Fin (m + (n + (n + n))) → ℝ :=
    Fin.addCases (fun _ => 0)
      (Fin.addCases (fun v => a0 * xCap G c Ptop A γ v)
        (Fin.addCases (fun v => a1 * sCap G c Ptop A γ sw v)
          (fun v => a2 * tCap G c Ptop A γ sw tw v)))
  have hf_o : ∀ e : Fin m, f (oEdge (n:=n) (m:=m) e) = 0 := by
    intro e
    simp only [f, oEdge, Fin.addCases_left]
  have hf_x : ∀ v : Fin n, f (xEdge (n:=n) (m:=m) v) =
      a0 * xCap G c Ptop A γ v := by
    intro v
    simp only [f, xEdge, Fin.addCases_left, Fin.addCases_right]
  have hf_s : ∀ v : Fin n, f (sEdge (n:=n) (m:=m) v) =
      a1 * sCap G c Ptop A γ sw v := by
    intro v
    simp only [f, sEdge, Fin.addCases_left, Fin.addCases_right]
  have hf_t : ∀ v : Fin n, f (tEdge (n:=n) (m:=m) v) =
      a2 * tCap G c Ptop A γ sw tw v := by
    intro v
    simp only [f, tEdge, Fin.addCases_left, Fin.addCases_right]
  have hD0_eq : D0 = ∑ v, xCap G c Ptop A γ v := by
    dsimp [D0, cap]
    exact boundary_term0_eq G c Ptop A γ sw tw
  have hD1_eq : D1 = ∑ v, sCap G c Ptop A γ sw v := by
    dsimp [D1, cap]
    exact boundary_term1_eq G c Ptop A γ sw tw
  have hD2_eq : D2 = ∑ v, tCap G c Ptop A γ sw tw v := by
    dsimp [D2, cap]
    exact boundary_term2_eq G c Ptop A γ sw tw
  have hx0 : 0 ≤ D0 := by
    rw [hD0_eq]
    exact Finset.sum_nonneg (fun v _ => xCap_nonneg G c hc Ptop A hγ sw tw v)
  have hx1 : 0 ≤ D1 := by
    rw [hD1_eq]
    exact Finset.sum_nonneg (fun v _ => sCap_nonneg G c Ptop A γ hsw v)
  have hx2 : 0 ≤ D2 := by
    rw [hD2_eq]
    exact Finset.sum_nonneg (fun v _ => tCap_nonneg G c Ptop A γ sw htw v)
  have hb0 : |b (Fin.natAdd n 0)| ≤ D0 := by simpa [D0, cap] using hx 0
  have hb1 : |b (Fin.natAdd n 1)| ≤ D1 := by simpa [D1, cap] using hx 1
  have hb2 : |b (Fin.natAdd n 2)| ≤ D2 := by simpa [D2, cap] using hx 2
  have ha0 : |a0| ≤ 1 := factor_abs_le_one hx0 hb0
  have ha1 : |a1| ≤ 1 := factor_abs_le_one hx1 hb1
  have ha2 : |a2| ≤ 1 := factor_abs_le_one hx2 hb2
  have hm0 : a0 * D0 = -b (Fin.natAdd n 0) := factor_mul hx0 hb0
  have hm1 : a1 * D1 = -b (Fin.natAdd n 1) := factor_mul hx1 hb1
  have hm2 : a2 * D2 = -b (Fin.natAdd n 2) := factor_mul hx2 hb2
  refine ⟨bt, ?_, ?_, ?_, ?_⟩
  · intro v hv
    dsimp [bt]
    have hxb : xCap G c Ptop A γ v = 0 := by
      unfold xCap
      rw [if_neg hv]
    have hsb : sCap G c Ptop A γ sw v = 0 := by
      unfold sCap
      rw [if_neg hv]
    have htb : tCap G c Ptop A γ sw tw v = 0 := by
      unfold tCap
      rw [if_neg hv]
    rw [hout v hv, hxb, hsb, htb]
    ring
  · intro v
    dsimp [bt]
    have hxnn := xCap_nonneg G c hc Ptop A hγ sw tw v
    have hsnn := sCap_nonneg G c Ptop A γ hsw v
    have htnn := tCap_nonneg G c Ptop A γ sw htw v
    have hdiff : b (Fin.castAdd 3 v) -
        (b (Fin.castAdd 3 v) - (a0 * xCap G c Ptop A γ v +
          a1 * sCap G c Ptop A γ sw v + a2 * tCap G c Ptop A γ sw tw v)) =
        a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
          a2 * tCap G c Ptop A γ sw tw v := by ring
    rw [hdiff, termCap_eq]
    calc |a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
            a2 * tCap G c Ptop A γ sw tw v|
        ≤ |a0 * xCap G c Ptop A γ v| +
            |a1 * sCap G c Ptop A γ sw v| +
            |a2 * tCap G c Ptop A γ sw tw v| := by
          calc |a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
                  a2 * tCap G c Ptop A γ sw tw v|
              ≤ |a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v| +
                  |a2 * tCap G c Ptop A γ sw tw v| := abs_add_le _ _
            _ ≤ (|a0 * xCap G c Ptop A γ v| +
                  |a1 * sCap G c Ptop A γ sw v|) +
                  |a2 * tCap G c Ptop A γ sw tw v| := by gcongr; exact abs_add_le _ _
            _ = _ := by ring
      _ = |a0| * xCap G c Ptop A γ v + |a1| * sCap G c Ptop A γ sw v +
            |a2| * tCap G c Ptop A γ sw tw v := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hxnn, abs_of_nonneg hsnn,
            abs_of_nonneg htnn]
      _ ≤ 1 * xCap G c Ptop A γ v + 1 * sCap G c Ptop A γ sw v +
            1 * tCap G c Ptop A γ sw tw v := by gcongr
      _ = xCap G c Ptop A γ v + sCap G c Ptop A γ sw v +
            tCap G c Ptop A γ sw tw v := by ring
  · unfold ZeroSum
    have hsum_r : ∑ v, (a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
        a2 * tCap G c Ptop A γ sw tw v) =
        a0 * (∑ v, xCap G c Ptop A γ v) + a1 * (∑ v, sCap G c Ptop A γ sw v) +
          a2 * (∑ v, tCap G c Ptop A γ sw tw v) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_r_neg : ∑ v, (a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
        a2 * tCap G c Ptop A γ sw tw v) =
        -(b (Fin.natAdd n 0) + b (Fin.natAdd n 1) + b (Fin.natAdd n 2)) := by
      rw [hsum_r, ← hD0_eq, ← hD1_eq, ← hD2_eq, hm0, hm1, hm2]
      ring
    have hb_split : (∑ v, b (Fin.castAdd 3 v)) +
        (∑ k : Fin 3, b (Fin.natAdd n k)) = 0 := by
      have := hb
      unfold ZeroSum at this
      rwa [Fin.sum_univ_add] at this
    have hterm3 : (∑ k : Fin 3, b (Fin.natAdd n k)) =
        b (Fin.natAdd n 0) + b (Fin.natAdd n 1) + b (Fin.natAdd n 2) := by
      simp [Fin.sum_univ_three]
    have hsum_bt : ∑ v, bt v =
        (∑ v, b (Fin.castAdd 3 v)) +
          (b (Fin.natAdd n 0) + b (Fin.natAdd n 1) + b (Fin.natAdd n 2)) := by
      dsimp [bt]
      rw [Finset.sum_sub_distrib, hsum_r_neg]
      ring
    rw [hsum_bt]
    rw [← hterm3]
    exact hb_split
  · refine ⟨f, ?_, ?_⟩
    · have neg_sum (a : ℝ) (g : Fin n → ℝ) :
          ∑ u, -(a * g u) = -a * (∑ u, g u) := by
        calc ∑ u, -(a * g u) = -(a * ∑ u, g u) := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          _ = -a * (∑ u, g u) := by ring
      have sum_ite (g : Fin n → ℝ) (v : Fin n) :
          ∑ u, (if u = v then g u else 0) = g v := by
        rw [Finset.sum_ite_eq']
        simp
      intro w
      refine Fin.addCases (motive := fun w =>
        (auxGraph G).inflow f w = b w - liftD bt w) (fun v => ?_) (fun k => ?_) w
      · -- original vertex
        have hinf : (auxGraph G).inflow f (Fin.castAdd 3 v) =
            a0 * xCap G c Ptop A γ v + a1 * sCap G c Ptop A γ sw v +
              a2 * tCap G c Ptop A γ sw tw v := by
          unfold Digraph.inflow
          rw [sum_edges]
          have hO : ∑ e : Fin m, ((if (auxGraph G).head (oEdge (n:=n) (m:=m) e) =
                Fin.castAdd 3 v then f (oEdge (n:=n) (m:=m) e) else 0) -
              (if (auxGraph G).tail (oEdge (n:=n) (m:=m) e) = Fin.castAdd 3 v
                then f (oEdge (n:=n) (m:=m) e) else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro e _
            simp [hf_o]
          have hX : ∑ u : Fin n, ((if (auxGraph G).head (xEdge (n:=n) (m:=m) u) =
                Fin.castAdd 3 v then f (xEdge (n:=n) (m:=m) u) else 0) -
              (if (auxGraph G).tail (xEdge (n:=n) (m:=m) u) = Fin.castAdd 3 v
                then f (xEdge (n:=n) (m:=m) u) else 0)) =
              a0 * xCap G c Ptop A γ v := by
            simp only [auxGraph_head_xEdge, auxGraph_tail_xEdge, Fin.castAdd_inj,
              (castAdd_ne_natAdd v 0).symm, if_false, if_true]
            simp_rw [hf_x]
            simp only [sub_zero]
            exact sum_ite (fun u => a0 * xCap G c Ptop A γ u) v
          have hS : ∑ u : Fin n, ((if (auxGraph G).head (sEdge (n:=n) (m:=m) u) =
                Fin.castAdd 3 v then f (sEdge (n:=n) (m:=m) u) else 0) -
              (if (auxGraph G).tail (sEdge (n:=n) (m:=m) u) = Fin.castAdd 3 v
                then f (sEdge (n:=n) (m:=m) u) else 0)) =
              a1 * sCap G c Ptop A γ sw v := by
            simp only [auxGraph_head_sEdge, auxGraph_tail_sEdge, Fin.castAdd_inj,
              (castAdd_ne_natAdd v 1).symm, if_false, if_true]
            simp_rw [hf_s]
            simp only [sub_zero]
            exact sum_ite (fun u => a1 * sCap G c Ptop A γ sw u) v
          have hT : ∑ u : Fin n, ((if (auxGraph G).head (tEdge (n:=n) (m:=m) u) =
                Fin.castAdd 3 v then f (tEdge (n:=n) (m:=m) u) else 0) -
              (if (auxGraph G).tail (tEdge (n:=n) (m:=m) u) = Fin.castAdd 3 v
                then f (tEdge (n:=n) (m:=m) u) else 0)) =
              a2 * tCap G c Ptop A γ sw tw v := by
            simp only [auxGraph_head_tEdge, auxGraph_tail_tEdge, Fin.castAdd_inj,
              (castAdd_ne_natAdd v 2).symm, if_false, if_true]
            simp_rw [hf_t]
            simp only [sub_zero]
            exact sum_ite (fun u => a2 * tCap G c Ptop A γ sw tw u) v
          rw [hO, hX, hS, hT]
          ring
        rw [hinf]
        dsimp [bt, liftD]
        simp only [Fin.addCases_left]
        ring
      · -- terminal vertex
        fin_cases k
        · have hinf : (auxGraph G).inflow f (Fin.natAdd n 0) = b (Fin.natAdd n 0) := by
            unfold Digraph.inflow
            rw [sum_edges]
            have hO : ∑ e : Fin m, ((if (auxGraph G).head (oEdge (n:=n) (m:=m) e) =
                  Fin.natAdd n 0 then f (oEdge (n:=n) (m:=m) e) else 0) -
                (if (auxGraph G).tail (oEdge (n:=n) (m:=m) e) = Fin.natAdd n 0
                  then f (oEdge (n:=n) (m:=m) e) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro e _
              simp [hf_o]
            have hX : ∑ u : Fin n, ((if (auxGraph G).head (xEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 0 then f (xEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (xEdge (n:=n) (m:=m) u) = Fin.natAdd n 0
                  then f (xEdge (n:=n) (m:=m) u) else 0)) =
                -a0 * (∑ u, xCap G c Ptop A γ u) := by
              have hterm : ∀ u : Fin n,
                  ((if (auxGraph G).head (xEdge (n:=n) (m:=m) u) =
                      Fin.natAdd n 0 then f (xEdge (n:=n) (m:=m) u) else 0) -
                    (if (auxGraph G).tail (xEdge (n:=n) (m:=m) u) = Fin.natAdd n 0
                      then f (xEdge (n:=n) (m:=m) u) else 0)) =
                    -(a0 * xCap G c Ptop A γ u) := by
                intro u
                simp only [auxGraph_head_xEdge, auxGraph_tail_xEdge, castAdd_ne_natAdd,
                  if_false, if_true]
                simp_rw [hf_x]
                ring
              simp_rw [hterm]
              exact neg_sum a0 (fun u => xCap G c Ptop A γ u)
            have hS : ∑ u : Fin n, ((if (auxGraph G).head (sEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 0 then f (sEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (sEdge (n:=n) (m:=m) u) = Fin.natAdd n 0
                  then f (sEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h10 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 0 :=
                natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 0)
              simp [auxGraph_head_sEdge, auxGraph_tail_sEdge, castAdd_ne_natAdd, h10]
            have hT : ∑ u : Fin n, ((if (auxGraph G).head (tEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 0 then f (tEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (tEdge (n:=n) (m:=m) u) = Fin.natAdd n 0
                  then f (tEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h20 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 0 :=
                natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 0)
              simp [auxGraph_head_tEdge, auxGraph_tail_tEdge, castAdd_ne_natAdd, h20]
            rw [hO, hX, hS, hT]
            rw [← hD0_eq]
            have hb0eq : b (Fin.natAdd n 0) = -(a0 * D0) := by rw [hm0]; ring
            rw [hb0eq]
            ring
          change (auxGraph G).inflow f (Fin.natAdd n 0) =
            b (Fin.natAdd n 0) - liftD bt (Fin.natAdd n 0)
          rw [hinf]
          dsimp [liftD]
          simp [Fin.addCases_right]
        · have hinf : (auxGraph G).inflow f (Fin.natAdd n 1) = b (Fin.natAdd n 1) := by
            unfold Digraph.inflow
            rw [sum_edges]
            have hO : ∑ e : Fin m, ((if (auxGraph G).head (oEdge (n:=n) (m:=m) e) =
                  Fin.natAdd n 1 then f (oEdge (n:=n) (m:=m) e) else 0) -
                (if (auxGraph G).tail (oEdge (n:=n) (m:=m) e) = Fin.natAdd n 1
                  then f (oEdge (n:=n) (m:=m) e) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro e _
              simp [hf_o]
            have hX : ∑ u : Fin n, ((if (auxGraph G).head (xEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 1 then f (xEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (xEdge (n:=n) (m:=m) u) = Fin.natAdd n 1
                  then f (xEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h01 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 1 :=
                natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 1)
              simp [auxGraph_head_xEdge, auxGraph_tail_xEdge, castAdd_ne_natAdd, h01]
            have hS : ∑ u : Fin n, ((if (auxGraph G).head (sEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 1 then f (sEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (sEdge (n:=n) (m:=m) u) = Fin.natAdd n 1
                  then f (sEdge (n:=n) (m:=m) u) else 0)) =
                -a1 * (∑ u, sCap G c Ptop A γ sw u) := by
              have hterm : ∀ u : Fin n,
                  ((if (auxGraph G).head (sEdge (n:=n) (m:=m) u) =
                      Fin.natAdd n 1 then f (sEdge (n:=n) (m:=m) u) else 0) -
                    (if (auxGraph G).tail (sEdge (n:=n) (m:=m) u) = Fin.natAdd n 1
                      then f (sEdge (n:=n) (m:=m) u) else 0)) =
                    -(a1 * sCap G c Ptop A γ sw u) := by
                intro u
                simp only [auxGraph_head_sEdge, auxGraph_tail_sEdge, castAdd_ne_natAdd,
                  if_false, if_true]
                simp_rw [hf_s]
                ring
              simp_rw [hterm]
              exact neg_sum a1 (fun u => sCap G c Ptop A γ sw u)
            have hT : ∑ u : Fin n, ((if (auxGraph G).head (tEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 1 then f (tEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (tEdge (n:=n) (m:=m) u) = Fin.natAdd n 1
                  then f (tEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h21 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 1 :=
                natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 1)
              simp [auxGraph_head_tEdge, auxGraph_tail_tEdge, castAdd_ne_natAdd, h21]
            rw [hO, hX, hS, hT]
            rw [← hD1_eq]
            have hb1eq : b (Fin.natAdd n 1) = -(a1 * D1) := by rw [hm1]; ring
            rw [hb1eq]
            ring
          change (auxGraph G).inflow f (Fin.natAdd n 1) =
            b (Fin.natAdd n 1) - liftD bt (Fin.natAdd n 1)
          rw [hinf]
          dsimp [liftD]
          simp [Fin.addCases_right]
        · have hinf : (auxGraph G).inflow f (Fin.natAdd n 2) = b (Fin.natAdd n 2) := by
            unfold Digraph.inflow
            rw [sum_edges]
            have hO : ∑ e : Fin m, ((if (auxGraph G).head (oEdge (n:=n) (m:=m) e) =
                  Fin.natAdd n 2 then f (oEdge (n:=n) (m:=m) e) else 0) -
                (if (auxGraph G).tail (oEdge (n:=n) (m:=m) e) = Fin.natAdd n 2
                  then f (oEdge (n:=n) (m:=m) e) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro e _
              simp [hf_o]
            have hX : ∑ u : Fin n, ((if (auxGraph G).head (xEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 2 then f (xEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (xEdge (n:=n) (m:=m) u) = Fin.natAdd n 2
                  then f (xEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h02 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 2 :=
                natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 2)
              simp [auxGraph_head_xEdge, auxGraph_tail_xEdge, castAdd_ne_natAdd, h02]
            have hS : ∑ u : Fin n, ((if (auxGraph G).head (sEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 2 then f (sEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (sEdge (n:=n) (m:=m) u) = Fin.natAdd n 2
                  then f (sEdge (n:=n) (m:=m) u) else 0)) = 0 := by
              apply Finset.sum_eq_zero
              intro u _
              have h12 : Fin.natAdd n (1 : Fin 3) ≠ Fin.natAdd n 2 :=
                natAdd_ne_natAdd (by decide : (1 : Fin 3) ≠ 2)
              simp [auxGraph_head_sEdge, auxGraph_tail_sEdge, castAdd_ne_natAdd, h12]
            have hT : ∑ u : Fin n, ((if (auxGraph G).head (tEdge (n:=n) (m:=m) u) =
                  Fin.natAdd n 2 then f (tEdge (n:=n) (m:=m) u) else 0) -
                (if (auxGraph G).tail (tEdge (n:=n) (m:=m) u) = Fin.natAdd n 2
                  then f (tEdge (n:=n) (m:=m) u) else 0)) =
                -a2 * (∑ u, tCap G c Ptop A γ sw tw u) := by
              have hterm : ∀ u : Fin n,
                  ((if (auxGraph G).head (tEdge (n:=n) (m:=m) u) =
                      Fin.natAdd n 2 then f (tEdge (n:=n) (m:=m) u) else 0) -
                    (if (auxGraph G).tail (tEdge (n:=n) (m:=m) u) = Fin.natAdd n 2
                      then f (tEdge (n:=n) (m:=m) u) else 0)) =
                    -(a2 * tCap G c Ptop A γ sw tw u) := by
                intro u
                simp only [auxGraph_head_tEdge, auxGraph_tail_tEdge, castAdd_ne_natAdd,
                  if_false, if_true]
                simp_rw [hf_t]
                ring
              simp_rw [hterm]
              exact neg_sum a2 (fun u => tCap G c Ptop A γ sw tw u)
            rw [hO, hX, hS, hT]
            rw [← hD2_eq]
            have hb2eq : b (Fin.natAdd n 2) = -(a2 * D2) := by rw [hm2]; ring
            rw [hb2eq]
            ring
          change (auxGraph G).inflow f (Fin.natAdd n 2) =
            b (Fin.natAdd n 2) - liftD bt (Fin.natAdd n 2)
          rw [hinf]
          dsimp [liftD]
          simp [Fin.addCases_right]
    · -- capacity bound
      intro e
      refine Fin.addCases (motive := fun e => |f e| ≤
        1 * auxCap G c Ptop A γ sw tw e) (fun e0 => ?_) (fun rest => ?_) e
      · change |f (oEdge (n:=n) (m:=m) e0)| ≤
          1 * auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e0)
        rw [hf_o, abs_zero]
        have hnonneg : 0 ≤ auxCap G c Ptop A γ sw tw (oEdge (n:=n) (m:=m) e0) := by
          rw [auxCap_oEdge]
          split_ifs with h
          · exact le_of_lt (hc e0)
          · exact le_refl 0
        simpa using hnonneg
      · refine Fin.addCases (motive := fun e => |f (Fin.natAdd m e)| ≤
          1 * auxCap G c Ptop A γ sw tw (Fin.natAdd m e)) (fun v => ?_) (fun rest => ?_) rest
        · change |f (xEdge (n:=n) (m:=m) v)| ≤
            1 * auxCap G c Ptop A γ sw tw (xEdge (n:=n) (m:=m) v)
          rw [hf_x, auxCap_xEdge, one_mul]
          have hnn := xCap_nonneg G c hc Ptop A hγ sw tw v
          rw [abs_mul, abs_of_nonneg hnn]
          calc |a0| * xCap G c Ptop A γ v ≤ 1 * xCap G c Ptop A γ v := by gcongr
            _ = xCap G c Ptop A γ v := by ring
        · refine Fin.addCases (motive := fun e => |f (Fin.natAdd m (Fin.natAdd n e))| ≤
            1 * auxCap G c Ptop A γ sw tw (Fin.natAdd m (Fin.natAdd n e)))
            (fun v => ?_) (fun v => ?_) rest
          · change |f (sEdge (n:=n) (m:=m) v)| ≤
              1 * auxCap G c Ptop A γ sw tw (sEdge (n:=n) (m:=m) v)
            rw [hf_s, auxCap_sEdge, one_mul]
            have hnn := sCap_nonneg G c Ptop A γ hsw v
            rw [abs_mul, abs_of_nonneg hnn]
            calc |a1| * sCap G c Ptop A γ sw v ≤ 1 * sCap G c Ptop A γ sw v := by gcongr
              _ = sCap G c Ptop A γ sw v := by ring
          · change |f (tEdge (n:=n) (m:=m) v)| ≤
              1 * auxCap G c Ptop A γ sw tw (tEdge (n:=n) (m:=m) v)
            rw [hf_t, auxCap_tEdge, one_mul]
            have hnn := tCap_nonneg G c Ptop A γ sw htw v
            rw [abs_mul, abs_of_nonneg hnn]
            calc |a2| * tCap G c Ptop A γ sw tw v ≤ 1 * tCap G c Ptop A γ sw tw v := by gcongr
              _ = tCap G c Ptop A γ sw tw v := by ring

end BlockFlow.Approx
