import BlockFlow.Approx.Trimming

/-!
# Basic edge-splitting lemmas for one cut-matching round (task X4e)

Helper lemmas for `CMGRound.lean`, all prefixed with `x4e_`.
-/

namespace BlockFlow.Approx

open BlockFlow BlockFlow.Gen.CutCoords Finset

variable {n m : ℕ}

/-- The original edge of `G` as an edge of `auxGraph G`. -/
def x4e_oEdge (n m : ℕ) (e : Fin m) : Fin (m + (n + (n + n))) :=
  Fin.castAdd (n + (n + n)) e

/-- The `v`--`x` edge of `auxGraph G`. -/
def x4e_xEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.castAdd (n + n) v)

/-- The `s`--`v` edge of `auxGraph G`. -/
def x4e_sEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.castAdd n v))

/-- The `t`--`v` edge of `auxGraph G`. -/
def x4e_tEdge (n m : ℕ) (v : Fin n) : Fin (m + (n + (n + n))) :=
  Fin.natAdd m (Fin.natAdd n (Fin.natAdd n v))

theorem x4e_castAdd_ne_natAdd (v : Fin n) (k : Fin 3) :
    Fin.castAdd 3 v ≠ Fin.natAdd n k := by
  intro h
  have hv : (Fin.castAdd 3 v).val = (Fin.natAdd n k).val := congrArg Fin.val h
  simp at hv
  omega

theorem x4e_natAdd_ne_natAdd {k l : Fin 3} (h : k ≠ l) :
    Fin.natAdd n k ≠ Fin.natAdd n l := by
  intro he
  apply h
  apply Fin.ext
  have hv : (Fin.natAdd n k).val = (Fin.natAdd n l).val := congrArg Fin.val he
  simp at hv
  omega

theorem x4e_auxCap_oEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    auxCap G c Ptop A γ sw tw (x4e_oEdge n m e) =
      (if G.tail e ∈ A ∧ G.head e ∈ A then c e else 0) := by
  simp [auxCap, x4e_oEdge]

theorem x4e_auxCap_xEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4e_xEdge n m v) =
      (if v ∈ A then γ * degIn G c (fun e => CrossP G Ptop e ∨ CrossS G A e) v else 0) := by
  simp only [auxCap, x4e_xEdge, Fin.addCases_left, Fin.addCases_right]

theorem x4e_auxCap_sEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4e_sEdge n m v) =
      (if v ∈ A then sw v else 0) := by
  simp only [auxCap, x4e_sEdge, Fin.addCases_left, Fin.addCases_right]

theorem x4e_auxCap_tEdge (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (v : Fin n) :
    auxCap G c Ptop A γ sw tw (x4e_tEdge n m v) =
      (if v ∈ A then tw v else 0) := by
  simp only [auxCap, x4e_tEdge, Fin.addCases_right]

theorem x4e_tail_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).tail (x4e_oEdge n m e) = Fin.castAdd 3 (G.tail e) := by
  simp [auxGraph, x4e_oEdge]

theorem x4e_head_oEdge (G : Digraph n m) (e : Fin m) :
    (auxGraph G).head (x4e_oEdge n m e) = Fin.castAdd 3 (G.head e) := by
  simp [auxGraph, x4e_oEdge]

theorem x4e_tail_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4e_xEdge n m v) = Fin.natAdd n 0 := by
  simp [auxGraph, x4e_xEdge]

theorem x4e_head_xEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4e_xEdge n m v) = Fin.castAdd 3 v := by
  simp [auxGraph, x4e_xEdge]

theorem x4e_tail_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4e_sEdge n m v) = Fin.natAdd n 1 := by
  simp [auxGraph, x4e_sEdge]

theorem x4e_head_sEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4e_sEdge n m v) = Fin.castAdd 3 v := by
  simp [auxGraph, x4e_sEdge]

theorem x4e_tail_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).tail (x4e_tEdge n m v) = Fin.natAdd n 2 := by
  simp only [auxGraph, x4e_tEdge, Fin.addCases_left, Fin.addCases_right]

theorem x4e_head_tEdge (G : Digraph n m) (v : Fin n) :
    (auxGraph G).head (x4e_tEdge n m v) = Fin.castAdd 3 v := by
  simp only [auxGraph, x4e_tEdge, Fin.addCases_left, Fin.addCases_right]

theorem x4e_sum_edges (g : Fin (m + (n + (n + n))) → ℝ) :
    ∑ e, g e =
      (∑ e : Fin m, g (x4e_oEdge n m e)) +
      (∑ v : Fin n, g (x4e_xEdge n m v)) +
      (∑ v : Fin n, g (x4e_sEdge n m v)) +
      (∑ v : Fin n, g (x4e_tEdge n m v)) := by
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  simp only [x4e_oEdge, x4e_xEdge, x4e_sEdge, x4e_tEdge]
  ring

theorem x4e_degIn_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (F : Fin m → Prop) [DecidablePred F] (v : Fin n) :
    0 ≤ degIn G c F v := by
  unfold degIn
  apply Finset.sum_nonneg
  intro e _
  exact le_of_lt (hc e)

theorem x4e_cutDemand_nonneg {d : Fin n → ℝ} (hd : ∀ v, 0 ≤ d v) (S : Finset (Fin n)) :
    0 ≤ cutDemand d S := by
  unfold cutDemand
  exact Finset.sum_nonneg (fun v _ => hd v)

theorem x4e_cutDemand_mono {d : Fin n → ℝ} (hd : ∀ v, 0 ≤ d v) {S T : Finset (Fin n)}
    (hsub : S ⊆ T) : cutDemand d S ≤ cutDemand d T := by
  unfold cutDemand
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hd v)

theorem x4e_cutDemand_sdiff_add {d : Fin n → ℝ} (hd : ∀ v, 0 ≤ d v) {S T : Finset (Fin n)}
    (hsub : S ⊆ T) : cutDemand d (T \ S) + cutDemand d S = cutDemand d T := by
  unfold cutDemand
  exact Finset.sum_sdiff hsub

theorem x4e_cutDemand_subset_inter {d : Fin n → ℝ} (hd : ∀ v, 0 ≤ d v)
    {S T U : Finset (Fin n)} (hsub : S ⊆ U) :
    cutDemand d (S ∩ T) ≤ cutDemand d (U ∩ T) := by
  apply x4e_cutDemand_mono hd
  intro v hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hsub hv.1, hv.2⟩

theorem x4e_dW_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (v : Fin n) :
    0 ≤ dW G c Ptop A v := by
  classical
  unfold dW
  split_ifs with h
  · exact x4e_degIn_nonneg G c hc (fun e => CrossP G Ptop e ∨ CrossS G A e) v
  · exact le_refl 0

theorem x4e_auxCap_o_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (e : Fin m) :
    0 ≤ auxCap G c Ptop A γ sw tw (x4e_oEdge n m e) := by
  rw [x4e_auxCap_oEdge]
  split_ifs
  · exact le_of_lt (hc e)
  · exact le_refl 0

theorem x4e_auxCap_x_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ) (sw tw : Fin n → ℝ)
    (v : Fin n) :
    0 ≤ auxCap G c Ptop A γ sw tw (x4e_xEdge n m v) := by
  rw [x4e_auxCap_xEdge]
  split_ifs with h
  · exact mul_nonneg hγ (x4e_degIn_nonneg G c hc (fun e => CrossP G Ptop e ∨ CrossS G A e) v)
  · exact le_refl 0

theorem x4e_auxCap_s_nonneg (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) {hsw : ∀ v, 0 ≤ sw v} (v : Fin n) :
    0 ≤ auxCap G c Ptop A γ sw tw (x4e_sEdge n m v) := by
  rw [x4e_auxCap_sEdge]
  split_ifs
  · exact hsw v
  · exact le_refl 0

theorem x4e_auxCap_t_nonneg (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) {htw : ∀ v, 0 ≤ tw v} (v : Fin n) :
    0 ≤ auxCap G c Ptop A γ sw tw (x4e_tEdge n m v) := by
  rw [x4e_auxCap_tEdge]
  split_ifs
  · exact htw v
  · exact le_refl 0

theorem x4e_auxCap_nonneg (G : Digraph n m) (c : Fin m → ℝ) (hc : ∀ e, 0 < c e)
    (Ptop : Fin n → ℕ) (A : Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ)
    {sw tw : Fin n → ℝ} (hsw : ∀ v, 0 ≤ sw v) (htw : ∀ v, 0 ≤ tw v) :
    ∀ e, 0 ≤ auxCap G c Ptop A γ sw tw e := by
  classical
  intro e
  refine Fin.addCases (motive := fun e => 0 ≤ auxCap G c Ptop A γ sw tw e) ?_ ?_ e
  · intro e
    change 0 ≤ auxCap G c Ptop A γ sw tw (x4e_oEdge n m e)
    rw [x4e_auxCap_oEdge]
    split_ifs with h
    · exact le_of_lt (hc e)
    · exact le_refl 0
  · intro r
    refine Fin.addCases (motive := fun r => 0 ≤ auxCap G c Ptop A γ sw tw (Fin.natAdd m r)) ?_ ?_ r
    · intro v
      change 0 ≤ auxCap G c Ptop A γ sw tw (x4e_xEdge n m v)
      rw [x4e_auxCap_xEdge]
      split_ifs with h
      · exact mul_nonneg hγ
          (x4e_degIn_nonneg G c hc (fun e => CrossP G Ptop e ∨ CrossS G A e) v)
      · exact le_refl 0
    · intro r2
      refine Fin.addCases (motive := fun r2 =>
        0 ≤ auxCap G c Ptop A γ sw tw (Fin.natAdd m (Fin.natAdd n r2))) ?_ ?_ r2
      · intro v
        change 0 ≤ auxCap G c Ptop A γ sw tw (x4e_sEdge n m v)
        rw [x4e_auxCap_sEdge]
        split_ifs with h
        · exact hsw v
        · exact le_refl 0
      · intro v
        change 0 ≤ auxCap G c Ptop A γ sw tw (x4e_tEdge n m v)
        rw [x4e_auxCap_tEdge]
        split_ifs with h
        · exact htw v
        · exact le_refl 0

theorem x4e_boundary_orig (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (S : Finset (Fin (n + 3))) :
    (∑ e : Fin m, (if (auxGraph G).Crosses S (x4e_oEdge n m e)
        then auxCap G c Ptop A γ sw tw (x4e_oEdge n m e) else 0)) =
      G.boundary (indCap G c A) (trimB A S) := by
  classical
  unfold Digraph.boundary
  apply Finset.sum_congr rfl
  intro e _
  rw [x4e_auxCap_oEdge]
  by_cases hA : G.tail e ∈ A ∧ G.head e ∈ A
  · rw [if_pos hA]
    have hind : indCap G c A e = c e := by simp [indCap, hA]
    rw [hind]
    have hcros : (auxGraph G).Crosses S (x4e_oEdge n m e) ↔
        G.Crosses (trimB A S) e := by
      unfold Digraph.Crosses
      rw [x4e_tail_oEdge, x4e_head_oEdge]
      simp only [trimB, Finset.mem_filter, hA.1, hA.2, true_and]
    by_cases hx : G.Crosses (trimB A S) e
    · rw [if_pos (hcros.mpr hx), if_pos hx]
    · rw [if_neg (fun hh => hx (hcros.mp hh)), if_neg hx]
  · rw [if_neg hA]
    have hind : indCap G c A e = 0 := by
      simp [indCap, hA]
    rw [hind]
    simp

theorem x4e_boundary_s (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (S : Finset (Fin (n + 3)))
    (hs : Fin.natAdd n 1 ∈ S) :
    (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_sEdge n m v)
        then auxCap G c Ptop A γ sw tw (x4e_sEdge n m v) else 0)) =
      ∑ v ∈ A \ trimB A S, sw v := by
  classical
  have hR : (∑ v ∈ A \ trimB A S, sw v) =
      ∑ v : Fin n, if v ∈ A \ trimB A S then sw v else 0 := by
    rw [Finset.sum_ite_mem]
    simp
  rw [hR]
  apply Finset.sum_congr rfl
  intro v _
  rw [x4e_auxCap_sEdge]
  by_cases hA : v ∈ A
  · have hcros : (auxGraph G).Crosses S (x4e_sEdge n m v) ↔ v ∉ trimB A S := by
      unfold Digraph.Crosses
      rw [x4e_tail_sEdge, x4e_head_sEdge]
      simp [hs, trimB, hA]
    by_cases hSt : v ∈ trimB A S
    · have hnotc : ¬ (auxGraph G).Crosses S (x4e_sEdge n m v) := fun hh => hcros.mp hh hSt
      rw [if_neg hnotc]
      have hnotmem : ¬ v ∈ A \ trimB A S := by simp [hSt]
      rw [if_neg hnotmem]
    · have hc : (auxGraph G).Crosses S (x4e_sEdge n m v) := hcros.mpr hSt
      rw [if_pos hc, if_pos hA]
      have hmem : v ∈ A \ trimB A S := by simp [hA, hSt]
      rw [if_pos hmem]
  · by_cases hc : (auxGraph G).Crosses S (x4e_sEdge n m v)
    · rw [if_pos hc, if_neg hA]
      have hnotmem : ¬ v ∈ A \ trimB A S := by simp [hA]
      rw [if_neg hnotmem]
    · rw [if_neg hc]
      have hnotmem : ¬ v ∈ A \ trimB A S := by simp [hA]
      rw [if_neg hnotmem]

theorem x4e_boundary_t (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) (S : Finset (Fin (n + 3)))
    (ht : Fin.natAdd n 2 ∉ S) :
    (∑ v : Fin n, (if (auxGraph G).Crosses S (x4e_tEdge n m v)
        then auxCap G c Ptop A γ sw tw (x4e_tEdge n m v) else 0)) =
      ∑ v ∈ trimB A S, tw v := by
  classical
  have hR : (∑ v ∈ trimB A S, tw v) =
      ∑ v : Fin n, if v ∈ trimB A S then tw v else 0 := by
    rw [Finset.sum_ite_mem]
    simp
  rw [hR]
  apply Finset.sum_congr rfl
  intro v _
  rw [x4e_auxCap_tEdge]
  by_cases hA : v ∈ A
  · have hcros : (auxGraph G).Crosses S (x4e_tEdge n m v) ↔ v ∈ trimB A S := by
      unfold Digraph.Crosses
      rw [x4e_tail_tEdge, x4e_head_tEdge]
      simp [ht, trimB, hA]
    by_cases hSt : v ∈ trimB A S
    · rw [if_pos (hcros.mpr hSt), if_pos hA, if_pos hSt]
    · rw [if_neg (fun hh => hSt (hcros.mp hh)), if_neg hSt]
  · have hnotSt : v ∉ trimB A S := by simp [trimB, hA]
    rw [if_neg hnotSt]
    by_cases hc : (auxGraph G).Crosses S (x4e_tEdge n m v)
    · rw [if_pos hc, if_neg hA]
    · rw [if_neg hc]

theorem x4e_boundary_singleton_s (G : Digraph n m) (c : Fin m → ℝ) (Ptop : Fin n → ℕ)
    (A : Finset (Fin n)) (γ : ℝ) (sw tw : Fin n → ℝ) :
    (auxGraph G).boundary (auxCap G c Ptop A γ sw tw) {Fin.natAdd n 1} =
      ∑ v ∈ A, sw v := by
  classical
  unfold Digraph.boundary
  rw [x4e_sum_edges]
  have hO : (∑ e : Fin m, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (x4e_oEdge n m e)
      then auxCap G c Ptop A γ sw tw (x4e_oEdge n m e) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    have hnc : ¬ (auxGraph G).Crosses {Fin.natAdd n 1} (x4e_oEdge n m e) := by
      simp [Digraph.Crosses, x4e_tail_oEdge, x4e_head_oEdge, x4e_castAdd_ne_natAdd]
    rw [if_neg hnc]
  have hX : (∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (x4e_xEdge n m v)
      then auxCap G c Ptop A γ sw tw (x4e_xEdge n m v) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have h01 : Fin.natAdd n (0 : Fin 3) ≠ Fin.natAdd n 1 :=
      x4e_natAdd_ne_natAdd (by decide : (0 : Fin 3) ≠ 1)
    have hnc : ¬ (auxGraph G).Crosses {Fin.natAdd n 1} (x4e_xEdge n m v) := by
      simp [Digraph.Crosses, x4e_tail_xEdge, x4e_head_xEdge, x4e_castAdd_ne_natAdd, h01]
    rw [if_neg hnc]
  have hT : (∑ v : Fin n, (if (auxGraph G).Crosses {Fin.natAdd n 1}
        (x4e_tEdge n m v)
      then auxCap G c Ptop A γ sw tw (x4e_tEdge n m v) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have h21 : Fin.natAdd n (2 : Fin 3) ≠ Fin.natAdd n 1 :=
      x4e_natAdd_ne_natAdd (by decide : (2 : Fin 3) ≠ 1)
    have hnc : ¬ (auxGraph G).Crosses {Fin.natAdd n 1} (x4e_tEdge n m v) := by
      simp [Digraph.Crosses, x4e_tail_tEdge, x4e_head_tEdge, x4e_castAdd_ne_natAdd, h21]
    rw [if_neg hnc]
  have hS := x4e_boundary_s G c Ptop A γ sw tw {Fin.natAdd n 1} (by simp)
  have hempty : trimB A {Fin.natAdd n 1} = ∅ := by
    ext v
    simp [trimB, x4e_castAdd_ne_natAdd]
  rw [hO, hX, hT, hS, hempty]
  simp

/-- Restriction of an auxiliary flow to original edges with both endpoints in `A \ trimB A S`. -/
def x4e_restrictOrig (G : Digraph n m) (A : Finset (Fin n)) (S : Finset (Fin (n + 3)))
    (f : Fin (m + (n + (n + n))) → ℝ) : Fin m → ℝ := fun e =>
  if G.tail e ∈ A \ trimB A S ∧ G.head e ∈ A \ trimB A S then f (x4e_oEdge n m e) else 0

theorem x4e_auxGraph_inflow_cast (G : Digraph n m)
    (f : Fin (m + (n + (n + n))) → ℝ) (u : Fin n) :
    (auxGraph G).inflow f (Fin.castAdd 3 u) =
      G.inflow (fun e => f (x4e_oEdge n m e)) u +
        f (x4e_xEdge n m u) + f (x4e_sEdge n m u) + f (x4e_tEdge n m u) := by
  classical
  have hO : (∑ e : Fin m, ((if (auxGraph G).head (x4e_oEdge n m e) = Fin.castAdd 3 u
        then f (x4e_oEdge n m e) else 0) -
      (if (auxGraph G).tail (x4e_oEdge n m e) = Fin.castAdd 3 u
        then f (x4e_oEdge n m e) else 0))) =
      G.inflow (fun e => f (x4e_oEdge n m e)) u := by
    unfold Digraph.inflow
    apply Finset.sum_congr rfl
    intro e _
    simp only [x4e_head_oEdge, x4e_tail_oEdge, Fin.castAdd_inj]
  have hX : (∑ v : Fin n, ((if (auxGraph G).head (x4e_xEdge n m v) = Fin.castAdd 3 u
        then f (x4e_xEdge n m v) else 0) -
      (if (auxGraph G).tail (x4e_xEdge n m v) = Fin.castAdd 3 u
        then f (x4e_xEdge n m v) else 0))) = f (x4e_xEdge n m u) := by
    simp only [x4e_head_xEdge, x4e_tail_xEdge]
    have hne : Fin.natAdd n 0 ≠ Fin.castAdd 3 u :=
      (x4e_castAdd_ne_natAdd u 0).symm
    simp only [Fin.castAdd_inj, if_neg hne, sub_zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hS : (∑ v : Fin n, ((if (auxGraph G).head (x4e_sEdge n m v) = Fin.castAdd 3 u
        then f (x4e_sEdge n m v) else 0) -
      (if (auxGraph G).tail (x4e_sEdge n m v) = Fin.castAdd 3 u
        then f (x4e_sEdge n m v) else 0))) = f (x4e_sEdge n m u) := by
    simp only [x4e_head_sEdge, x4e_tail_sEdge]
    have hne : Fin.natAdd n 1 ≠ Fin.castAdd 3 u :=
      (x4e_castAdd_ne_natAdd u 1).symm
    simp only [Fin.castAdd_inj, if_neg hne, sub_zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hT : (∑ v : Fin n, ((if (auxGraph G).head (x4e_tEdge n m v) = Fin.castAdd 3 u
        then f (x4e_tEdge n m v) else 0) -
      (if (auxGraph G).tail (x4e_tEdge n m v) = Fin.castAdd 3 u
        then f (x4e_tEdge n m v) else 0))) = f (x4e_tEdge n m u) := by
    simp only [x4e_head_tEdge, x4e_tail_tEdge]
    have hne : Fin.natAdd n 2 ≠ Fin.castAdd 3 u :=
      (x4e_castAdd_ne_natAdd u 2).symm
    simp only [Fin.castAdd_inj, if_neg hne, sub_zero]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h; exact absurd (Finset.mem_univ u) h
  calc
    (auxGraph G).inflow f (Fin.castAdd 3 u)
        = (∑ e : Fin m, ((if (auxGraph G).head (x4e_oEdge n m e) = Fin.castAdd 3 u
              then f (x4e_oEdge n m e) else 0) -
            (if (auxGraph G).tail (x4e_oEdge n m e) = Fin.castAdd 3 u
              then f (x4e_oEdge n m e) else 0))) +
          (∑ v : Fin n, ((if (auxGraph G).head (x4e_xEdge n m v) = Fin.castAdd 3 u
              then f (x4e_xEdge n m v) else 0) -
            (if (auxGraph G).tail (x4e_xEdge n m v) = Fin.castAdd 3 u
              then f (x4e_xEdge n m v) else 0))) +
          (∑ v : Fin n, ((if (auxGraph G).head (x4e_sEdge n m v) = Fin.castAdd 3 u
              then f (x4e_sEdge n m v) else 0) -
            (if (auxGraph G).tail (x4e_sEdge n m v) = Fin.castAdd 3 u
              then f (x4e_sEdge n m v) else 0))) +
          (∑ v : Fin n, ((if (auxGraph G).head (x4e_tEdge n m v) = Fin.castAdd 3 u
              then f (x4e_tEdge n m v) else 0) -
            (if (auxGraph G).tail (x4e_tEdge n m v) = Fin.castAdd 3 u
              then f (x4e_tEdge n m v) else 0))) := by
          unfold Digraph.inflow
          exact x4e_sum_edges (fun e =>
            (if (auxGraph G).head e = Fin.castAdd 3 u then f e else 0) -
              (if (auxGraph G).tail e = Fin.castAdd 3 u then f e else 0))
    _ = G.inflow (fun e => f (x4e_oEdge n m e)) u +
          f (x4e_xEdge n m u) + f (x4e_sEdge n m u) + f (x4e_tEdge n m u) := by
          rw [hO, hX, hS, hT]

end BlockFlow.Approx
