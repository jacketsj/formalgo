import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codecs for directed vertex expansion and edge conductance

LLM-generated; not checked by a human.

Adapts pure combinatorial inputs
- `VertexInput` (`(n, m, G, w, α, δ)`)
- `EdgeInput` (`(n, m, G, cap, α, δ)`)
into the internal `DirectedCutData` format in `O(n + m)` WordRAM time by setting up the exact
4-array heap layout expected by `NativePreCodec.validateScaleStmt` and
`NativePreCodec.emitScaledTablesStmt`.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialPreCodec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePreCodec

/-! ## 1. Input types, rational helpers, and mappings to `NativeCutInput` -/

abbrev VertexInput :=
  Σ n m, MultiDigraph (Fin n) (Fin m) × (Fin n → ℕ) × ℚ × ℚ

abbrev EdgeInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × ℚ × ℚ

theorem rat_inv_num_den {α : ℚ} (hα : 0 < α) :
    (α⁻¹).num.natAbs = α.den ∧ (α⁻¹).den = α.num.natAbs := by
  have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα
  have hna_pos : 0 < α.num.natAbs := by omega
  let q : ℚ := ⟨(α.den : ℤ), α.num.natAbs, Nat.ne_of_gt hna_pos, α.reduced.symm⟩
  have hq_eq : α⁻¹ = q := by
    have hmul : α * q = 1 := by
      have hα_def : α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
      have hq_def : q = (α.den : ℚ) / (α.num.natAbs : ℚ) := by
        simpa [q] using (Rat.num_div_den q).symm
      have habs : (α.num.natAbs : ℚ) = (α.num : ℚ) := by
        have h1 : (α.num.natAbs : ℤ) = α.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
        rw [← h1]; simp
      rw [hα_def, hq_def, habs]
      have h1 : (α.num : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hnum_pos)
      have h2 : (α.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt α.den_pos)
      field_simp
    exact inv_eq_of_mul_eq_one_right hmul
  rw [hq_eq]
  exact ⟨by simp [q], rfl⟩

theorem rat_half_iff (α : ℚ) :
    (0 < α ∧ α ≤ 1 / 2) ↔
      (if α.num < 0 then 1 else 0) = 0 ∧ 1 ≤ α.num.natAbs ∧ 2 * α.num.natAbs ≤ α.den := by
  have hden : (0 : ℚ) < (α.den : ℚ) := Nat.cast_pos.mpr α.den_pos
  have hα_eq : α = (α.num : ℚ) / (α.den : ℚ) := (Rat.num_div_den α).symm
  constructor
  · rintro ⟨hpos, hle⟩
    have hnum_pos : 0 < α.num := Rat.num_pos.mpr hpos
    have h2le : 2 * α.num ≤ (α.den : ℤ) := by
      have : (2 : ℚ) * (α.num : ℚ) ≤ (α.den : ℚ) := by
        rw [hα_eq, div_le_iff₀ hden] at hle; linarith
      exact_mod_cast this
    have hns : ¬ α.num < 0 := by omega
    have habs : (α.num.natAbs : ℤ) = α.num := by rw [Int.natCast_natAbs, abs_of_pos hnum_pos]
    simp only [hns, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨hsgn, h1, hle⟩
    have hns : ¬ α.num < 0 := by by_contra h; simp [h] at hsgn
    have hnum_pos : 0 < α.num := by omega
    have h2le : (2 : ℚ) * (α.num : ℚ) ≤ (α.den : ℚ) := by exact_mod_cast (show 2 * α.num ≤ (α.den : ℤ) by omega)
    refine ⟨Rat.num_pos.mp hnum_pos, ?_⟩
    rw [hα_eq, div_le_iff₀ hden]
    linarith

def alphaKappa (α : ℚ) : Option ℚ :=
  if 0 < α ∧ α ≤ 1 / 2 then some α⁻¹ else some 0

theorem optRatNum_alphaKappa (α : ℚ) :
    optRatNum (alphaKappa α) = if 0 < α ∧ α ≤ 1 / 2 then α.den else 0 := by
  unfold alphaKappa
  split_ifs with h
  · rw [optRatNum, (rat_inv_num_den h.1).1]
  · simp [optRatNum]

theorem optRatDen_alphaKappa (α : ℚ) :
    optRatDen (alphaKappa α) = if 0 < α ∧ α ≤ 1 / 2 then α.num.natAbs else 1 := by
  unfold alphaKappa
  split_ifs with h
  · rw [optRatDen, (rat_inv_num_den h.1).2]
  · simp [optRatDen]

theorem alphaKappa_nonpos_iff (α : ℚ) :
    (∃ q, alphaKappa α = some q ∧ q ≤ 0) ↔ ¬ (0 < α ∧ α ≤ 1 / 2) := by
  unfold alphaKappa
  split_ifs with h
  · simp only [Option.some.injEq, exists_eq_left']
    have : 0 < α⁻¹ := inv_pos.mpr h.1
    exact ⟨fun hle => absurd hle (not_le_of_gt this), fun hn => absurd h hn⟩
  · simp only [Option.some.injEq, exists_eq_left', le_refl, true_iff]
    exact h

def toNativeVertex (x : VertexInput) : NativeCutInput :=
  let ⟨n, m, G, w, α, δ⟩ := x
  ⟨n, m, G, w, fun v => some (w v), fun _ => none, alphaKappa α, δ⟩

noncomputable def toNativeEdge (x : EdgeInput) : NativeCutInput :=
  let ⟨n, m, G, cap, α, δ⟩ := x
  ⟨n, m, G, fun v => G.inflow cap v + G.outflow cap v,
   fun _ => none, fun e => some (cap e), alphaKappa α, δ⟩

noncomputable def vertexM (x : VertexInput) : ℕ :=
  let ⟨_, _, _, w, α, δ⟩ := x
  max (sSup (Set.range w)) (max α.den δ.den)

noncomputable def edgeM (x : EdgeInput) : ℕ :=
  let ⟨_, _, _, cap, α, δ⟩ := x
  max (sSup (Set.range cap)) (max α.den δ.den)

theorem vertexM_le_nativeU (x : VertexInput) (hval : isValidNativeCut (toNativeVertex x) = true) :
    vertexM x ≤
      nativeU 1 x.2.2.1 x.2.2.2.1 (fun v => some (x.2.2.2.1 v)) (fun _ => none)
        (alphaKappa x.2.2.2.2.1) x.2.2.2.2.2 := by
  classical
  rcases x with ⟨n, m, G, w, α, δ⟩
  have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeVertex] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  have h1 := nativeU_ge_M_cut (toNativeVertex ⟨n, m, G, w, α, δ⟩)
  dsimp only [toNativeVertex, nativeMCut, vertexM] at h1 ⊢
  have hkn : (alphaKappa α).elim 0 (fun q => max q.num.natAbs q.den) = α.den := by
    simp only [alphaKappa, if_pos hα, Option.elim_some]
    rw [(rat_inv_num_den hα.1).1, (rat_inv_num_den hα.1).2]
    have := (rat_half_iff α).mp hα
    omega
  rw [hkn] at h1
  omega

theorem nativeU_vertex_le (x : VertexInput) (hval : isValidNativeCut (toNativeVertex x) = true) :
    nativeU 1 x.2.2.1 x.2.2.2.1 (fun v => some (x.2.2.2.1 v)) (fun _ => none)
        (alphaKappa x.2.2.2.2.1) x.2.2.2.2.2 ≤ 2 * vertexM x + 2 := by
  classical
  rcases x with ⟨n, m, G, w, α, δ⟩
  have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeVertex] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  have h1 := nativeU_le_M_cut (toNativeVertex ⟨n, m, G, w, α, δ⟩)
  dsimp only [toNativeVertex, nativeMCut, vertexM] at h1 ⊢
  have hcv : sSup (Set.range fun v : Fin n => (some (w v)).getD 0) = sSup (Set.range w) := rfl
  have hce : sSup (Set.range fun _ : G.edgeSet => (none : Option ℕ).getD 0) = 0 := by
    by_cases hne : (Set.range (fun _ : G.edgeSet => (none : Option ℕ).getD 0)).Nonempty
    · exact Nat.le_zero.mp (csSup_le hne fun _ ⟨_, h⟩ => h ▸ le_rfl)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; rfl
  have hkn : (alphaKappa α).elim 0 (fun q => max q.num.natAbs q.den) = α.den := by
    simp only [alphaKappa, if_pos hα, Option.elim_some]
    rw [(rat_inv_num_den hα.1).1, (rat_inv_num_den hα.1).2]
    have := (rat_half_iff α).mp hα
    omega
  rw [hcv, hce, hkn] at h1
  omega

theorem edgeM_le_nativeU (x : EdgeInput) (hval : isValidNativeCut (toNativeEdge x) = true) :
    edgeM x ≤
      nativeU 1 x.2.2.1 (fun v => x.2.2.1.inflow x.2.2.2.1 v + x.2.2.1.outflow x.2.2.2.1 v)
        (fun _ => none) (fun e => some (x.2.2.2.1 e))
        (alphaKappa x.2.2.2.2.1) x.2.2.2.2.2 := by
  classical
  rcases x with ⟨n, m, G, cap, α, δ⟩
  have hNV : NativeValidCut G (fun v => G.inflow cap v + G.outflow cap v)
      (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeEdge] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  have h1 := nativeU_ge_M_cut (toNativeEdge ⟨n, m, G, cap, α, δ⟩)
  dsimp only [toNativeEdge, nativeMCut, edgeM] at h1 ⊢
  have hkn : (alphaKappa α).elim 0 (fun q => max q.num.natAbs q.den) = α.den := by
    simp only [alphaKappa, if_pos hα, Option.elim_some]
    rw [(rat_inv_num_den hα.1).1, (rat_inv_num_den hα.1).2]
    have := (rat_half_iff α).mp hα
    omega
  rw [hkn] at h1
  change max (sSup (Set.range cap)) (max α.den δ.den) ≤ _
  have hce : sSup (Set.range fun e : G.edgeSet => (some (cap e)).getD 0) = sSup (Set.range cap) := rfl
  rw [hce] at h1
  omega

theorem degCap_le_two_mul_m_mul {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (B : ℕ) (hB : ∀ e, cap e ≤ B) (v : Fin n) :
    G.inflow cap v + G.outflow cap v ≤ 2 * m * B := by
  classical
  have hcard : Fintype.card G.edgeSet ≤ m := by
    have h1 := Fintype.card_subtype_le (fun e : Fin m => e ∈ G.edgeSet)
    simpa [Fintype.card_fin] using h1
  have hin : G.inflow cap v ≤ m * B := by
    unfold MultiDigraph.inflow
    refine (Finset.sum_le_sum fun e _ => by split_ifs <;> [exact hB e; exact Nat.zero_le B]).trans ?_
    simpa using Nat.mul_le_mul_right B hcard
  have hout : G.outflow cap v ≤ m * B := by
    unfold MultiDigraph.outflow
    refine (Finset.sum_le_sum fun e _ => by split_ifs <;> [exact hB e; exact Nat.zero_le B]).trans ?_
    simpa using Nat.mul_le_mul_right B hcard
  have h2m : 2 * m * B = m * B + m * B := by ring
  omega

theorem nativeU_edge_le (x : EdgeInput) (hval : isValidNativeCut (toNativeEdge x) = true) :
    nativeU 1 x.2.2.1 (fun v => x.2.2.1.inflow x.2.2.2.1 v + x.2.2.1.outflow x.2.2.2.1 v)
        (fun _ => none) (fun e => some (x.2.2.2.1 e))
        (alphaKappa x.2.2.2.2.1) x.2.2.2.2.2 ≤
      2 * (x.1 + x.2.1 + edgeM x + 2) ^ 2 := by
  classical
  rcases x with ⟨n, m, G, cap, α, δ⟩
  have hNV : NativeValidCut G (fun v => G.inflow cap v + G.outflow cap v)
      (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeEdge] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  set M := edgeM ⟨n, m, G, cap, α, δ⟩
  set S := n + m + M + 2
  have hcapM : ∀ e, cap e ≤ M := fun e =>
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self e)).trans (le_max_left _ _)
  have hdegM : ∀ v, G.inflow cap v + G.outflow cap v ≤ 2 * m * M :=
    degCap_le_two_mul_m_mul G cap M hcapM
  have hwF : (List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v).foldr max 0 ≤ 2 * m * M :=
    foldr_max_le_all fun a ha => by rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩; exact hdegM v
  have hcvF : (List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0).foldr max 0 = 0 :=
    Nat.le_zero.mp (foldr_max_le_all fun a ha => by rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩; exact le_rfl)
  have hceF : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (some (cap e)).getD 0).foldr max 0 ≤ M :=
    foldr_max_le_all fun a ha => by rcases List.mem_map.mp ha with ⟨e, _, rfl⟩; exact hcapM e
  have hkn : optRatNum (alphaKappa α) = α.den := by rw [optRatNum_alphaKappa, if_pos hα]
  have hkd : optRatDen (alphaKappa α) = α.num.natAbs := by rw [optRatDen_alphaKappa, if_pos hα]
  have hαle : α.num.natAbs ≤ α.den := by have := (rat_half_iff α).mp hα; omega
  have hαM : α.den ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hδM : δ.den ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2mM : 2 * m * M ≤ 2 * S ^ 2 := by
    have h1 : m * M ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
    calc 2 * m * M = 2 * (m * M) := by ring
      _ ≤ 2 * (S * S) := Nat.mul_le_mul_left 2 h1
      _ = 2 * S ^ 2 := by rw [sq]
  have hM2 : M ≤ 2 * S ^ 2 := by
    have : S ≤ S ^ 2 := by rw [sq]; nlinarith
    omega
  have h2le : 2 ≤ 2 * S ^ 2 := by
    have : 1 ≤ S ^ 2 := Nat.pow_pos (by omega)
    omega
  dsimp only [nativeU]
  rw [hkn, hkd, hcvF]
  omega

/-! ## 2. `Code.encode` characterizations and `inputMetric` bounds -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_vertexInput (x : VertexInput) :
    let ⟨n, m, G, w, α, δ⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: List.ofFn w) ++
      [if α.num < 0 then 1 else 0, α.num.natAbs, α.den] ++
      [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den] := by
  rcases x with ⟨n, m, G, w, α, δ⟩
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) w ++ (Code.encode (Value := ℕ) α ++ Code.encode (Value := ℕ) δ)))) = _
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub := edgeSet_sort_length G
  have hG : Code.encode (Value := ℕ) G =
      ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
      ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
      (G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten) := by
    rw [code_multiDigraph_eq, code_set_fin, code_set_fin, hcardV, hcardE]
    have hep : Code.encode (Value := ℕ)
        (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
        G.edgeSet.toFinite.toFinset.card ::
          ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
      change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
      rw [List.length_map, hcardSub, List.singleton_append, List.flatMap_map, flatMap_eq_flatten_map]
      congr 1; congr 1; apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
    rw [hep]; simp [List.append_assoc]
  rw [hG, code_fun_fin_nat, code_rat, code_rat]; simp [List.append_assoc]

theorem code_edgeInput (x : EdgeInput) :
    let ⟨n, m, G, cap, α, δ⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (eCard :: capList) ++
      [if α.num < 0 then 1 else 0, α.num.natAbs, α.den] ++
      [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den] := by
  rcases x with ⟨n, m, G, cap, α, δ⟩
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) α ++ Code.encode (Value := ℕ) δ)))) = _
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub := edgeSet_sort_length G
  have hG : Code.encode (Value := ℕ) G =
      ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
      ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ::
        G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
      (G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten) := by
    rw [code_multiDigraph_eq, code_set_fin, code_set_fin, hcardV, hcardE]
    have hep : Code.encode (Value := ℕ)
        (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
        G.edgeSet.toFinite.toFinset.card ::
          ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
      change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
      rw [List.length_map, hcardSub, List.singleton_append, List.flatMap_map, flatMap_eq_flatten_map]
      congr 1; congr 1; apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
    rw [hep]; simp [List.append_assoc]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card ::
        (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun k => [k]) = _
    rw [List.length_map, hcardSub, List.flatMap_singleton', List.singleton_append]
  rw [hG, hcap, code_rat, code_rat]; simp [List.append_assoc]

theorem code_vertexInput_length_le (x : VertexInput) :
    (Code.encode (Value := ℕ) x).length ≤ 14 * (x.1 + x.2.1 + 1) := by
  rcases x with ⟨n, m, G, w, α, δ⟩
  have hc := code_vertexInput ⟨n, m, G, w, α, δ⟩
  dsimp only at hc; rw [hc]
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have heSort := edgeSet_sort_length G
  have hepLen : (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten).length =
      2 * G.edgeSet.toFinite.toFinset.card := by
    rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Finset.length_sort, List.length_ofFn, hepLen]
  omega

theorem code_edgeInput_length_le (x : EdgeInput) :
    (Code.encode (Value := ℕ) x).length ≤ 14 * (x.1 + x.2.1 + 1) := by
  rcases x with ⟨n, m, G, cap, α, δ⟩
  have hc := code_edgeInput ⟨n, m, G, cap, α, δ⟩
  dsimp only at hc; rw [hc]
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have heSort := edgeSet_sort_length G
  have hepLen : (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten).length =
      2 * G.edgeSet.toFinite.toFinset.card := by
    rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Finset.length_sort, hepLen, heSort]
  omega

theorem validVertex_inputMetric_le (x : VertexInput)
    (hval : isValidNativeCut (toNativeVertex x) = true) :
    inputMetric x ≤ 20 * (x.1 + x.2.1 + vertexM x + 2) := by
  classical
  rcases x with ⟨n, m, G, w, α, δ⟩
  have hNV : NativeValidCut G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeVertex] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  have hαna : α.num.natAbs ≤ α.den := by have := (rat_half_iff α).mp hα; omega
  obtain ⟨_, _, hδna⟩ := (rat_unit_iff δ).mp hNV.2.2.2.2.2.2.2.2
  set M := vertexM ⟨n, m, G, w, α, δ⟩
  have hlen := code_vertexInput_length_le ⟨n, m, G, w, α, δ⟩
  dsimp only at hlen
  refine inputMetric_le_of_bounds _ (by change _ ≤ 20 * (n + m + M + 2); omega) ?_
  intro v hv
  change v ≤ 20 * (n + m + M + 2)
  have hc := code_vertexInput ⟨n, m, G, w, α, δ⟩
  dsimp only at hc; rw [hc] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, List.mem_ofFn] at hv
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hwM : ∀ u, w u ≤ M := fun u =>
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self u)).trans (le_max_left _ _)
  have hαM : α.den ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hδM : δ.den ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases hv with (((((((rfl | rfl) | (rfl | ⟨u, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨u, rfl⟩)) | hαv) | hδv)
  · omega
  · omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := u.isLt; omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := e.isLt; omega
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := (G.endpoints e).1.isLt; omega
    · have := (G.endpoints e).2.isLt; omega
  · omega
  · have := hwM u; omega
  · rcases hαv with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega
  · rcases hδv with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega

theorem validEdge_inputMetric_le (x : EdgeInput)
    (hval : isValidNativeCut (toNativeEdge x) = true) :
    inputMetric x ≤ 20 * (x.1 + x.2.1 + edgeM x + 2) := by
  classical
  rcases x with ⟨n, m, G, cap, α, δ⟩
  have hNV : NativeValidCut G (fun v => G.inflow cap v + G.outflow cap v)
      (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ := by
    simpa [isValidNativeCut, toNativeEdge] using hval
  have hα : 0 < α ∧ α ≤ 1 / 2 := by
    by_contra h
    have h0 : alphaKappa α = some 0 := by unfold alphaKappa; rw [if_neg h]
    have hge1 := (hNV.2.2.2.2.2.2.2.1 0 h0).1
    norm_num at hge1
  have hαna : α.num.natAbs ≤ α.den := by have := (rat_half_iff α).mp hα; omega
  obtain ⟨_, _, hδna⟩ := (rat_unit_iff δ).mp hNV.2.2.2.2.2.2.2.2
  set M := edgeM ⟨n, m, G, cap, α, δ⟩
  have hlen := code_edgeInput_length_le ⟨n, m, G, cap, α, δ⟩
  dsimp only at hlen
  refine inputMetric_le_of_bounds _ (by change _ ≤ 20 * (n + m + M + 2); omega) ?_
  intro v hv
  change v ≤ 20 * (n + m + M + 2)
  have hc := code_edgeInput ⟨n, m, G, cap, α, δ⟩
  dsimp only at hc; rw [hc] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten] at hv
  have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have heC : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hcapM : ∀ e, cap e ≤ M := fun e =>
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self e)).trans (le_max_left _ _)
  have hαM : α.den ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hδM : δ.den ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases hv with (((((((rfl | rfl) | (rfl | ⟨u, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
      (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨e, _, rfl⟩)) | hαv) | hδv)
  · omega
  · omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := u.isLt; omega
  · simp only [List.length_map, Finset.length_sort]; omega
  · have := e.isLt; omega
  · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have := (G.endpoints e).1.isLt; omega
    · have := (G.endpoints e).2.isLt; omega
  · omega
  · have := hcapM e; omega
  · rcases hαv with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega
  · rcases hδv with rfl | rfl | rfl
    · split_ifs <;> omega
    · omega
    · omega

/-! ## 3. Shared variable indices matching `NativePreCodec` (`0..39`) -/

private abbrev nN       : Var := 0
private abbrev nM       : Var := 1
private abbrev nVCnt    : Var := 2
private abbrev nECnt    : Var := 3
private abbrev nECard1  : Var := 4
private abbrev nECard2  : Var := 5
private abbrev nNPi     : Var := 6
private abbrev nNCV     : Var := 7
private abbrev nEpA     : Var := 8
private abbrev nPiA     : Var := 9
private abbrev nCVA     : Var := 10
private abbrev nCEA     : Var := 11
private abbrev nKN      : Var := 12
private abbrev nKD      : Var := 13
private abbrev nZeroOpt : Var := 14
private abbrev nDSign   : Var := 15
private abbrev nDNum    : Var := 16
private abbrev nDDen    : Var := 17
private abbrev nESign   : Var := 18
private abbrev nENum    : Var := 19
private abbrev nEDen    : Var := 20
private abbrev nU       : Var := 21
private abbrev nEps     : Var := 22
private abbrev nValid   : Var := 23
private abbrev nPiTot   : Var := 24
private abbrev nIdx     : Var := 25
private abbrev nPos     : Var := 26
private abbrev nTmp     : Var := 27
private abbrev nVal     : Var := 28
private abbrev nHead    : Var := 29
private abbrev nTail    : Var := 30
private abbrev nR       : Var := 31
private abbrev nLog     : Var := 32
private abbrev nPow     : Var := 33
private abbrev nBits    : Var := 34

private theorem clog2_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

/-- Read `α : ℚ`, set `(nKN, nKD)` to `(α.den, α.num.natAbs)` when `0 < α ≤ 1/2`,
otherwise `(0, 1)` and set `nZeroOpt := 1`. -/
private def readAlphaKappaStmt : Stmt :=
  .seq (.readIn nTmp)
    (.seq (.readIn nKD)
      (.seq (.readIn nKN)
        (.ifThenElse (.bin .and (.bin .eq (.var nTmp) (.lit 0))
            (.bin .and (.bin .le (.lit 1) (.var nKD))
              (.bin .le (.bin .add (.var nKD) (.var nKD)) (.var nKN))))
          .skip
          (.seq (.setVar nKN (.lit 0))
            (.seq (.setVar nKD (.lit 1))
              (.setVar nZeroOpt (.lit 1)))))))

private theorem readAlphaKappaStmt_wf : readAlphaKappaStmt.wfCalls [] := by
  simp [readAlphaKappaStmt, Stmt.wfCalls]

private theorem readAlphaKappaStmt_maxVar : readAlphaKappaStmt.maxVar ≤ 40 := by decide

private theorem readAlphaKappaStmt_exec {W : ℕ} (α : ℚ) (ev : Env) (hp : List (Array ℕ))
    (rest out : List ℕ) (h1W : 1 < W)
    (hnumW : α.num.natAbs + α.num.natAbs < W) (hdenW : α.den < W)
    (hzf01 : ev nZeroOpt = 0 ∨ ev nZeroOpt = 1) :
    let aEnc := [if α.num < 0 then 1 else 0, α.num.natAbs, α.den]
    ∃ ev' k,
      Exec [] W readAlphaKappaStmt ⟨ev, hp, aEnc ++ rest, out⟩ ⟨ev', hp, rest, out⟩ k ∧
      k ≤ 10 ∧
      ev' nKN = optRatNum (alphaKappa α) ∧
      ev' nKD = optRatDen (alphaKappa α) ∧
      ev' nZeroOpt = (if ev nZeroOpt = 1 ∨ ¬ (0 < α ∧ α ≤ 1 / 2) then 1 else 0) ∧
      (∀ z, z ≠ nTmp → z ≠ nKN → z ≠ nKD → z ≠ nZeroOpt → ev' z = ev z) := by
  dsimp only
  let aSgn := if α.num < 0 then 1 else 0
  have hSgnW : aSgn < W := by dsimp only [aSgn]; split_ifs <;> omega
  have hNumW : α.num.natAbs < W := by omega
  let e1 := ev.set nTmp aSgn
  let e2 := e1.set nKD α.num.natAbs
  let e3 := e2.set nKN α.den
  have r1 : Exec [] W (.readIn nTmp) ⟨ev, hp, aSgn :: α.num.natAbs :: α.den :: rest, out⟩
      ⟨e1, hp, α.num.natAbs :: α.den :: rest, out⟩ 1 := .readIn _ rfl hSgnW
  have r2 : Exec [] W (.readIn nKD) ⟨e1, hp, α.num.natAbs :: α.den :: rest, out⟩
      ⟨e2, hp, α.den :: rest, out⟩ 1 := .readIn _ rfl hNumW
  have r3 : Exec [] W (.readIn nKN) ⟨e2, hp, α.den :: rest, out⟩
      ⟨e3, hp, rest, out⟩ 1 := .readIn _ rfl hdenW
  have hb : ∀ (p q : Prop) [Decidable p] [Decidable q],
      evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
    intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
  have hcond_eval : evalExpr W e3 (.bin .and (.bin .eq (.var nTmp) (.lit 0))
      (.bin .and (.bin .le (.lit 1) (.var nKD))
        (.bin .le (.bin .add (.var nKD) (.var nKD)) (.var nKN)))) =
      some (if aSgn = 0 ∧ 1 ≤ α.num.natAbs ∧ α.num.natAbs + α.num.natAbs ≤ α.den then 1 else 0) := by
    have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    have hleB : ∀ a b : ℕ, evalBinOp W .le a b = some (if a ≤ b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    simp only [evalExpr, e3, e2, e1, hSgnW, hNumW, hdenW, hnumW, h1W, show 0 < W by omega,
      Env.set_self, Env.set_ne _ _ (by decide : nTmp ≠ nKN), Env.set_ne _ _ (by decide : nTmp ≠ nKD),
      Env.set_ne _ _ (by decide : nKD ≠ nKN), ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      heqB, hleB, hb]
    simp only [evalBinOp, hnumW, h1W, ↓reduceIte, Option.bind_some]
    by_cases h1 : aSgn = 0 <;> by_cases h2 : 1 ≤ α.num.natAbs <;>
      by_cases h3 : α.num.natAbs + α.num.natAbs ≤ α.den <;> simp [h1, h2, h3]
  have hiff : (aSgn = 0 ∧ 1 ≤ α.num.natAbs ∧ α.num.natAbs + α.num.natAbs ≤ α.den) ↔ (0 < α ∧ α ≤ 1 / 2) := by
    rw [rat_half_iff α]; dsimp only [aSgn]; omega
  by_cases hα : 0 < α ∧ α ≤ 1 / 2
  · have hc1 := hcond_eval.trans (by rw [if_pos (hiff.mpr hα)])
    refine ⟨e3, _, .seq r1 (.seq r2 (.seq r3 (.ifTrue (v := 1) hc1 (by decide) (.skip _)))),
      by omega, by rw [optRatNum_alphaKappa, if_pos hα]; simp [e3],
      by rw [optRatDen_alphaKappa, if_pos hα]; simp [e3, e2], ?_,
      fun z h1 h2 h3 _ => by simp [e3, e2, e1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩
    have hnot : ¬ (¬ (0 < α ∧ α ≤ 1 / 2)) := not_not.mpr hα
    simp only [e3, e2, e1, Env.set_ne _ _ (by decide : nZeroOpt ≠ nKN),
      Env.set_ne _ _ (by decide : nZeroOpt ≠ nKD), Env.set_ne _ _ (by decide : nZeroOpt ≠ nTmp)]
    rcases hzf01 with h | h
    · rw [h, if_neg (fun ho => ho.elim (by decide) hnot)]
    · rw [h, if_pos (Or.inl rfl)]
  · have hc0 := hcond_eval.trans (by rw [if_neg (mt hiff.mp hα)])
    let e4 := e3.set nKN 0
    let e5 := e4.set nKD 1
    let e6 := e5.set nZeroOpt 1
    have s4 : Exec [] W (.setVar nKN (.lit 0)) ⟨e3, hp, rest, out⟩ ⟨e4, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have s5 : Exec [] W (.setVar nKD (.lit 1)) ⟨e4, hp, rest, out⟩ ⟨e5, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, h1W])
    have s6 : Exec [] W (.setVar nZeroOpt (.lit 1)) ⟨e5, hp, rest, out⟩ ⟨e6, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, h1W])
    refine ⟨e6, _, .seq r1 (.seq r2 (.seq r3 (.ifFalse hc0 (.seq s4 (.seq s5 s6))))),
      by omega, by rw [optRatNum_alphaKappa, if_neg hα]; simp [e6, e5, e4],
      by rw [optRatDen_alphaKappa, if_neg hα]; simp [e6, e5],
      by rw [if_pos (Or.inr hα)]; simp [e6], fun z h1 h2 h3 h4 => by
        simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3, Env.set_ne _ _ h4]⟩

/-- Copy array `nPiA` (length `nNPi`) into freshly allocated `nCVA`, setting `nZeroOpt := 1` if any
entry is `0`. -/
private def copyPiToCVStmt : Stmt :=
  .seq (.alloc nCVA (.var nNPi) (.lit 0))
    (.seq (.setVar nIdx (.lit 0))
      (.whileLoop (.bin .less (.var nIdx) (.var nNPi))
        (.seq (.load nVal (.var nPiA) (.var nIdx))
          (.seq (.store (.var nCVA) (.var nIdx) (.var nVal))
            (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
              (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))

private theorem copyPiToCVStmt_wf : copyPiToCVStmt.wfCalls [] := by
  simp [copyPiToCVStmt, Stmt.wfCalls]

private theorem copyPiToCVStmt_maxVar : copyPiToCVStmt.maxVar ≤ 40 := by decide

private theorem copyPiToCVStmt_exec {W : ℕ} (epArr : Array ℕ) (piList : List ℕ)
    (ev : Env) (rest out : List ℕ) (h2W : 2 < W) (hlenW : piList.length + 1 < W)
    (hvals : ∀ a ∈ piList, a < W)
    (hNPi : ev nNPi = piList.length) (hPiA : ev nPiA = 1) (hZF : ev nZeroOpt = 0) :
    ∃ ev' k,
      Exec [] W copyPiToCVStmt ⟨ev, [epArr, piList.toArray], rest, out⟩
        ⟨ev', [epArr, piList.toArray, piList.toArray], rest, out⟩ k ∧
      k ≤ 8 * piList.length + 4 ∧
      ev' nCVA = 2 ∧
      ev' nZeroOpt = (if 0 ∈ piList then 1 else 0) ∧
      (∀ z, z ≠ nCVA → z ≠ nIdx → z ≠ nVal → z ≠ nZeroOpt → ev' z = ev z) := by
  have h1W : 1 < W := by omega
  let e1 := ev.set nCVA 2
  let e2 := e1.set nIdx 0
  have sAlloc : Exec [] W (.alloc nCVA (.var nNPi) (.lit 0))
      ⟨ev, [epArr, piList.toArray], rest, out⟩
      ⟨e1, [epArr, piList.toArray, Array.replicate piList.length 0], rest, out⟩ (piList.length + 1) := by
    have h := Exec.alloc (procs := []) (W := W) (dst := nCVA) (lenE := .var nNPi) (initE := .lit 0)
      (len := piList.length) (init := 0) ⟨ev, [epArr, piList.toArray], rest, out⟩
      (by simp [evalExpr, hNPi, show piList.length < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
    simpa [e1] using h
  have sIdx : Exec [] W (.setVar nIdx (.lit 0))
      ⟨e1, [epArr, piList.toArray, Array.replicate piList.length 0], rest, out⟩
      ⟨e2, [epArr, piList.toArray, Array.replicate piList.length 0], rest, out⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (i : ℕ) (evc : Env) (arr : Array ℕ) (zf : ℕ)
      (hi : i ≤ piList.length) (hsz : arr.size = piList.length),
      (∀ j (hj : j < i), arr[j]'(by omega) = piList[j]'(by omega)) →
      (zf = 0 ∨ zf = 1) →
      evc nNPi = piList.length → evc nPiA = 1 → evc nCVA = 2 →
      evc nIdx = i → evc nZeroOpt = zf →
      ∃ ev' k,
        Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nNPi))
          (.seq (.load nVal (.var nPiA) (.var nIdx))
            (.seq (.store (.var nCVA) (.var nIdx) (.var nVal))
              (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
                (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))
          ⟨evc, [epArr, piList.toArray, arr], rest, out⟩
          ⟨ev', [epArr, piList.toArray, piList.toArray], rest, out⟩ k ∧
        k ≤ 6 * (piList.length - i) + 1 ∧
        ev' nZeroOpt = (if zf = 1 ∨ 0 ∈ piList.drop i then 1 else 0) ∧
        (∀ z, z ≠ nIdx → z ≠ nVal → z ≠ nZeroOpt → ev' z = evc z) := by
    intro i
    induction hrem : piList.length - i generalizing i with
    | zero =>
      intro evc arr zf hi hsz hagree hzf01 hlenE _ _ hie hzfe
      have hi' : i = piList.length := by omega
      have harr : arr = piList.toArray := by
        apply Array.ext (by simp [hsz])
        intro j hj1 hj2; simpa using hagree j (by omega)
      have hdrop : piList.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [harr]
      refine ⟨evc, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hlenE, hi', show piList.length < W by omega, h1W]),
        by omega, ?_, fun _ _ _ _ => rfl⟩
      rw [hdrop]; simp only [List.not_mem_nil, or_false]
      rcases hzf01 with rfl | rfl <;> simp [hzfe]
    | succ d ih =>
      intro evc arr zf hi hsz hagree hzf01 hlenE hPie hCVe hie hzfe
      have hi_lt : i < piList.length := by omega
      let a := piList[i]'hi_lt
      have haW : a < W := hvals a (List.getElem_mem hi_lt)
      have hc : evalExpr W evc (.bin .less (.var nIdx) (.var nNPi)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hlenE, show i < W by omega, show piList.length < W by omega, h1W, hi_lt]
      let b1 := evc.set nVal a
      let arr' := arr.set i a (by omega)
      let zf' := if a = 0 then 1 else zf
      let b2 := b1.set nZeroOpt zf'
      let b3 := b2.set nIdx (i + 1)
      have t1 : Exec [] W (.load nVal (.var nPiA) (.var nIdx))
          ⟨evc, [epArr, piList.toArray, arr], rest, out⟩
          ⟨b1, [epArr, piList.toArray, arr], rest, out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nPiA) (idxE := .var nIdx)
          (b := 1) (idx := i) (a := piList.toArray) ⟨evc, [epArr, piList.toArray, arr], rest, out⟩
          (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
          (by simp) (by simp [hi_lt]) (by simpa [a] using haW)
        simpa [b1, a] using h
      have t2 : Exec [] W (.store (.var nCVA) (.var nIdx) (.var nVal))
          ⟨b1, [epArr, piList.toArray, arr], rest, out⟩
          ⟨b1, [epArr, piList.toArray, arr'], rest, out⟩ 1 := by
        have h := Exec.store (procs := []) (W := W) (blkE := .var nCVA) (idxE := .var nIdx) (valE := .var nVal)
          (b := 2) (idx := i) (v := a) (a := arr) ⟨b1, [epArr, piList.toArray, arr], rest, out⟩
          (by simp [evalExpr, b1, hCVe, h2W]) (by simp [evalExpr, b1, hie, show i < W by omega])
          (by simp [evalExpr, b1, haW]) (by simp) (by omega)
        simpa [arr'] using h
      have t3 : Exec [] W (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
          ⟨b1, [epArr, piList.toArray, arr'], rest, out⟩
          ⟨b2, [epArr, piList.toArray, arr'], rest, out⟩ 2 := by
        by_cases ha0 : a = 0
        · have hs : Exec [] W (.setVar nZeroOpt (.lit 1))
              ⟨b1, [epArr, piList.toArray, arr'], rest, out⟩
              ⟨b2, [epArr, piList.toArray, arr'], rest, out⟩ 1 := by
            have h := Exec.setVar (procs := []) (W := W) (x := nZeroOpt) (e := .lit 1) (v := 1)
              ⟨b1, [epArr, piList.toArray, arr'], rest, out⟩ (by simp [evalExpr, h1W])
            simpa [b2, zf', ha0] using h
          exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b1, ha0, show 0 < W by omega, h1W]) (by decide) hs
        · have hb2_eq : b2 = b1 := by
            funext z; by_cases hz : z = nZeroOpt
            · subst hz; simp [b2, b1, zf', ha0, hzfe]
            · simp [b2, Env.set_ne _ _ hz]
          rw [hb2_eq]
          exact .ifFalse (by simp [evalExpr, evalBinOp, b1, ha0, haW, show 0 < W by omega, h1W]) (.skip _)
      have t4 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
          ⟨b2, [epArr, piList.toArray, arr'], rest, out⟩
          ⟨b3, [epArr, piList.toArray, arr'], rest, out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hzf', hp'⟩ := ih (i + 1) (by omega) b3 arr' zf' (by omega)
        (by simp [arr', hsz])
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [arr', a]
          · simp only [arr']; rw [Array.getElem_set]; simp [hji, Ne.symm hji, hagree j (by omega)])
        (by dsimp only [zf']; split_ifs <;> [exact Or.inr rfl; exact hzf01])
        (by simp [b3, b2, b1, hlenE]) (by simp [b3, b2, b1, hPie]) (by simp [b3, b2, b1, hCVe])
        (by simp [b3]) (by simp [b3, b2])
      have hdrop : piList.drop i = a :: piList.drop (i + 1) := by
        conv_lhs => rw [List.drop_eq_getElem_cons hi_lt]
      refine ⟨ev', _, .whileTrue (v := 1) hc (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec,
        by omega, ?_, fun z h1 h2 h3 => by
          rw [hp' z h1 h2 h3]; simp [b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]⟩
      rw [hzf', hdrop]; simp only [List.mem_cons]
      by_cases ha0 : a = 0
      · simp [zf', ha0]
      · simp [zf', ha0, Ne.symm ha0]
  obtain ⟨ev', kL, sL, hkL, hzf', hpL⟩ := hloop 0 e2 (Array.replicate piList.length 0) 0
    (Nat.zero_le _) (by simp) (fun _ hj => absurd hj (Nat.not_lt_zero _)) (Or.inl rfl)
    (by simp [e2, e1, hNPi]) (by simp [e2, e1, hPiA]) (by simp [e2, e1])
    (by simp [e2]) (by simp [e2, e1, hZF])
  simp only [Nat.sub_zero, List.drop_zero, zero_ne_one, false_or] at hkL hzf'
  refine ⟨ev', _, .seq sAlloc (.seq sIdx sL), by omega,
    (hpL nCVA (by decide) (by decide) (by decide)).trans (by simp [e2, e1]), hzf',
    fun z h1 h2 h3 h4 => by rw [hpL z h2 h3 h4]; simp [e2, e1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]⟩

/-! ## 4. `preVertexProg` -/

def parseVertexStmt : Stmt :=
  .seq (.setVar nZeroOpt (.lit 0))
    (.seq (.readIn nN)
      (.seq (.readIn nM)
        (.seq (.readIn nVCnt)
          (.seq (skipN nVCnt nIdx nTmp)
            (.seq (.readIn nECnt)
              (.seq (skipN nECnt nIdx nTmp)
                (.seq (.readIn nECard1)
                  (.seq (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
                    (.seq (readArray nEpA nPos nIdx nTmp)
                      (.seq (.readIn nNPi)
                        (.seq (readArray nPiA nNPi nIdx nTmp)
                          (.seq copyPiToCVStmt
                            (.seq (.alloc nCEA (.var nECard1) (.lit 0))
                              (.seq readAlphaKappaStmt
                                (.seq (.readIn nDSign)
                                  (.seq (.readIn nDNum)
                                    (.readIn nDDen)))))))))))))))))

theorem parseVertexStmt_wf : parseVertexStmt.wfCalls [] := by
  simp [parseVertexStmt, skipN_wf, readArray_wf, copyPiToCVStmt_wf, readAlphaKappaStmt_wf, Stmt.wfCalls]

private theorem parseVertexStmt_maxVar : parseVertexStmt.maxVar ≤ 40 := by decide

set_option maxHeartbeats 1200000 in
open Classical in
theorem parseVertexStmt_exec {W : ℕ} (x : VertexInput)
    (hW : 2 * (Code.encode (Value := ℕ) x).length + 20 < W)
    (hvals : ∀ a ∈ Code.encode (Value := ℕ) x, 2 * a + 4 < W) :
    let ⟨n, m, G, w, α, δ⟩ := x
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn w
    let cVList := List.ofFn fun v : Fin n => (some (w v)).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun _ => (none : Option ℕ).getD 0
    let zf : ℕ := if (∃ v, some (w v) = some 0) ∨ (∃ _ : G.edgeSet, (none : Option ℕ) = some 0) ∨
        (∃ q, alphaKappa α = some q ∧ q ≤ 0) then 1 else 0
    ∃ env' steps,
      Exec [] W parseVertexStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨env', [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray], [], []⟩ steps ∧
      steps ≤ 16 * (Code.encode (Value := ℕ) x).length + 40 ∧
      env' nN = n ∧ env' nM = m ∧
      env' nVCnt = G.vertexSet.toFinite.toFinset.card ∧
      env' nECnt = G.edgeSet.toFinite.toFinset.card ∧
      env' nEpA = 0 ∧ env' nPiA = 1 ∧ env' nCVA = 2 ∧ env' nCEA = 3 ∧
      env' nKN = optRatNum (alphaKappa α) ∧ env' nKD = optRatDen (alphaKappa α) ∧
      env' nZeroOpt = zf ∧
      env' nDSign = (if δ.num < 0 then 1 else 0) ∧ env' nDNum = δ.num.natAbs ∧ env' nDDen = δ.den := by
  rcases x with ⟨n, m, G, w, α, δ⟩
  dsimp only
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let aEnc := [if α.num < 0 then 1 else 0, α.num.natAbs, α.den]
  let dEnc := [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den]
  have hcode : Code.encode (Value := ℕ) (⟨n, m, G, w, α, δ⟩ : VertexInput) =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ aEnc ++ dEnc := code_vertexInput ⟨n, m, G, w, α, δ⟩
  have hmem : ∀ a ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ aEnc ++ dEnc, 2 * a + 4 < W := fun a ha => hvals a (hcode ▸ ha)
  have hlen_full : (Code.encode (Value := ℕ) (⟨n, m, G, w, α, δ⟩ : VertexInput)).length =
      2 + (vList.length + 1) + (eList.length + 1) + (epFlat.length + 1) +
      (piList.length + 1) + aEnc.length + dEnc.length := by
    rw [hcode]; simp only [List.length_append, List.length_cons, List.length_nil]
  have heSort := edgeSet_sort_length G
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  have hvLen : vList.length = G.vertexSet.toFinite.toFinset.card := by simp [vList]
  have heLen : eList.length = eCard := by simp [eList, eCard]
  have hpiLen : piList.length = n := by simp [piList]
  let tA := aEnc ++ dEnc
  let tPi := (n :: piList) ++ tA
  let tEp := (eCard :: epFlat) ++ tPi
  let tE := (eList.length :: eList) ++ tEp
  let tV := (vList.length :: vList) ++ tE
  have hin0 : Code.encode (Value := ℕ) (⟨n, m, G, w, α, δ⟩ : VertexInput) = n :: m :: tV := by
    rw [hcode]; simp [tV, tE, tEp, tPi, tA, List.append_assoc]
  let e0 := Env.empty.set nZeroOpt 0
  let e1 := e0.set nN n
  let e2 := e1.set nM m
  let e3 := e2.set nVCnt vList.length
  have s0 : Exec [] W (.setVar nZeroOpt (.lit 0)) ⟨Env.empty, [], n :: m :: tV, []⟩ ⟨e0, [], n :: m :: tV, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s1 : Exec [] W (.readIn nN) ⟨e0, [], n :: m :: tV, []⟩ ⟨e1, [], m :: tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  have s2 : Exec [] W (.readIn nM) ⟨e1, [], m :: tV, []⟩ ⟨e2, [], tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem m (by simp); omega)
  have s3 : Exec [] W (.readIn nVCnt) ⟨e2, [], tV, []⟩ ⟨e3, [], vList ++ tE, []⟩ 1 :=
    .readIn _ rfl (by have := hmem vList.length (by simp); omega)
  obtain ⟨e4, k4, s4, hk4, hp4⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nVCnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := vList) (rest := tE) (st := ⟨e3, [], vList ++ tE, []⟩) h1W (by simp [e3]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e5 := e4.set nECnt eList.length
  have s5 : Exec [] W (.readIn nECnt) ⟨e4, [], tE, []⟩ ⟨e5, [], eList ++ tEp, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eList.length (by simp); omega)
  obtain ⟨e6, k6, s6, hk6, hp6⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nECnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := eList) (rest := tEp) (st := ⟨e5, [], eList ++ tEp, []⟩) h1W (by simp [e5]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e7 := e6.set nECard1 eCard
  let e8 := e7.set nPos (eCard + eCard)
  have s7 : Exec [] W (.readIn nECard1) ⟨e6, [], tEp, []⟩ ⟨e7, [], epFlat ++ tPi, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eCard (by simp); omega)
  have s8 : Exec [] W (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
      ⟨e7, [], epFlat ++ tPi, []⟩ ⟨e8, [], epFlat ++ tPi, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨e9, k9, s9, hk9, hEp9, hp9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nEpA) (lenV := nPos) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := tPi) (st := ⟨e8, [], epFlat ++ tPi, []⟩) h1W
    (by simp [e8, hepLen]; omega) (by omega) (by change 0 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e10 := e9.set nNPi n
  have s10 : Exec [] W (.readIn nNPi) ⟨e9, [epFlat.toArray], tPi, []⟩ ⟨e10, [epFlat.toArray], piList ++ tA, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  obtain ⟨e11, k11, s11, hk11, hPi11, hp11⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nPiA) (lenV := nNPi) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := piList) (rest := tA) (st := ⟨e10, [epFlat.toArray], piList ++ tA, []⟩) h1W
    (by simp [e10, hpiLen]) (by omega) (by change 1 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  have he11_zf : e11 nZeroOpt = 0 := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nZeroOpt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : nZeroOpt ≠ nPos), Env.set_ne _ _ (by decide : nZeroOpt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : nZeroOpt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2, e1, e0]
  have he11_NPi : e11 nNPi = piList.length := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp [e10, hpiLen]
  obtain ⟨e12, k12, s12, hk12, hCV12, hzf12, hp12⟩ := copyPiToCVStmt_exec epFlat.toArray piList
    e11 tA [] h2W (by omega) (fun a ha => by have := hmem a (by simp [ha]); omega)
    he11_NPi hPi11 he11_zf
  have he12_EC1 : e12 nECard1 = eCard := by
    rw [hp12 _ (by decide) (by decide) (by decide) (by decide)]
    rw [hp11 _ (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : nECard1 ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp [e8, e7]
  let e13 := e12.set nCEA 3
  have hcE_arr : Array.replicate eCard 0 =
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun _ => (none : Option ℕ).getD 0).toArray := by
    apply Array.ext (by simp [heSort, eCard])
    intro i hi1 _; simp
  have s13 : Exec [] W (.alloc nCEA (.var nECard1) (.lit 0))
      ⟨e12, [epFlat.toArray, piList.toArray, piList.toArray], tA, []⟩
      ⟨e13, [epFlat.toArray, piList.toArray, piList.toArray,
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun _ => (none : Option ℕ).getD 0).toArray], tA, []⟩
      (eCard + 1) := by
    rw [← hcE_arr]
    have h := Exec.alloc (procs := []) (W := W) (dst := nCEA) (lenE := .var nECard1) (initE := .lit 0)
      (len := eCard) (init := 0) ⟨e12, [epFlat.toArray, piList.toArray, piList.toArray], tA, []⟩
      (by simp [evalExpr, he12_EC1, show eCard < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
    simpa [e13] using h
  let hp := [epFlat.toArray, piList.toArray, piList.toArray,
    ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun _ => (none : Option ℕ).getD 0).toArray]
  obtain ⟨e14, k14, s14, hk14, h14_KN, h14_KD, h14_ZF, hp14⟩ := readAlphaKappaStmt_exec (W := W) α e13 hp dEnc [] h1W
    (by have := hmem α.num.natAbs (by simp [aEnc]); omega)
    (by have := hmem α.den (by simp [aEnc]); omega)
    (by simp only [e13, Env.set_ne _ _ (by decide : nZeroOpt ≠ nCEA), hzf12]; split_ifs <;> simp)
  let dSgn := if δ.num < 0 then 1 else 0
  have hdSgnW : dSgn < W := by dsimp only [dSgn]; split_ifs <;> omega
  have hdNumW : δ.num.natAbs < W := by have := hmem δ.num.natAbs (by simp [dEnc]); omega
  have hdDenW : δ.den < W := by have := hmem δ.den (by simp [dEnc]); omega
  let e15 := e14.set nDSign dSgn
  let e16 := e15.set nDNum δ.num.natAbs
  let e17 := e16.set nDDen δ.den
  have s15 : Exec [] W (.readIn nDSign) ⟨e14, hp, dEnc, []⟩ ⟨e15, hp, [δ.num.natAbs, δ.den], []⟩ 1 :=
    .readIn _ rfl hdSgnW
  have s16 : Exec [] W (.readIn nDNum) ⟨e15, hp, [δ.num.natAbs, δ.den], []⟩ ⟨e16, hp, [δ.den], []⟩ 1 :=
    .readIn _ rfl hdNumW
  have s17 : Exec [] W (.readIn nDDen) ⟨e16, hp, [δ.den], []⟩ ⟨e17, hp, [], []⟩ 1 :=
    .readIn _ rfl hdDenW
  have hpres : ∀ z, z ≠ nTmp → z ≠ nKN → z ≠ nKD → z ≠ nZeroOpt →
      z ≠ nDSign → z ≠ nDNum → z ≠ nDDen → z ≠ nCEA → z ≠ nCVA → z ≠ nIdx → z ≠ nVal →
      e17 z = e11 z := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    simp only [e17, e16, e15, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]
    rw [hp14 z h1 h2 h3 h4]
    simp only [e13, Env.set_ne _ _ h8]
    exact hp12 z h9 h10 h11 h4
  have h11_N : e11 nN = n := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp only [e10, Env.set_ne _ _ (by decide : nN ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nN ≠ nPos), Env.set_ne _ _ (by decide : nN ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nN ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2, e1]
  have h11_M : e11 nM = m := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp only [e10, Env.set_ne _ _ (by decide : nM ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nM ≠ nPos), Env.set_ne _ _ (by decide : nM ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nM ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2]
  have h11_VC : e11 nVCnt = G.vertexSet.toFinite.toFinset.card := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp only [e10, Env.set_ne _ _ (by decide : nVCnt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nVCnt ≠ nPos), Env.set_ne _ _ (by decide : nVCnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nVCnt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, hvLen]
  have h11_EC : e11 nECnt = eCard := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp only [e10, Env.set_ne _ _ (by decide : nECnt ≠ nNPi)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nECnt ≠ nPos), Env.set_ne _ _ (by decide : nECnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp [e5, heLen]
  have h11_Ep : e11 nEpA = 0 := by
    rw [hp11 _ (by decide) (by decide) (by decide)]; simp only [e10, Env.set_ne _ _ (by decide : nEpA ≠ nNPi)]; exact hEp9
  have hzf_eq : e17 nZeroOpt =
      if (∃ v, some (w v) = some 0) ∨ (∃ _ : G.edgeSet, (none : Option ℕ) = some 0) ∨
        (∃ q, alphaKappa α = some q ∧ q ≤ 0) then 1 else 0 := by
    simp only [e17, e16, e15, Env.set_ne _ _ (by decide : nZeroOpt ≠ nDDen),
      Env.set_ne _ _ (by decide : nZeroOpt ≠ nDNum), Env.set_ne _ _ (by decide : nZeroOpt ≠ nDSign),
      h14_ZF, e13, Env.set_ne _ _ (by decide : nZeroOpt ≠ nCEA), hzf12, alphaKappa_nonpos_iff]
    have h0mem : (0 ∈ piList) ↔ (∃ v, some (w v) = some 0) := by
      simp [piList, List.mem_ofFn, eq_comm]
    by_cases h1 : 0 ∈ piList <;> by_cases h2 : 0 < α ∧ α ≤ 1 / 2 <;> simp [h0mem, h1, h2]
  rw [hin0]
  refine ⟨e17, _, .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7
    (.seq s8 (.seq s9 (.seq s10 (.seq s11 (.seq s12 (.seq s13 (.seq s14 (.seq s15 (.seq s16 s17)))))))))))))))),
    by rw [← hin0]; omega,
    (hpres nN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_N,
    (hpres nM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_M,
    (hpres nVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_VC,
    (hpres nECnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_EC,
    (hpres nEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11_Ep,
    (hpres nPiA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPi11,
    by simp only [e17, e16, e15, Env.set_ne _ _ (by decide : nCVA ≠ nDDen), Env.set_ne _ _ (by decide : nCVA ≠ nDNum),
         Env.set_ne _ _ (by decide : nCVA ≠ nDSign)]; rw [hp14 _ (by decide) (by decide) (by decide) (by decide)]; simp [e13, hCV12],
    by simp only [e17, e16, e15, Env.set_ne _ _ (by decide : nCEA ≠ nDDen), Env.set_ne _ _ (by decide : nCEA ≠ nDNum),
         Env.set_ne _ _ (by decide : nCEA ≠ nDSign)]; rw [hp14 _ (by decide) (by decide) (by decide) (by decide)]; simp [e13],
    by simp [e17, e16, e15, h14_KN], by simp [e17, e16, e15, h14_KD], hzf_eq,
    by simp [e17, e16, e15, dSgn], by simp [e17, e16], by simp [e17]⟩

private def cutTailStmt (bits : Budget) : Stmt :=
  .seq (.setVar nESign (.lit 0))
    (.seq (.setVar nENum (.lit 1))
      (.seq (.setVar nEDen (.lit 1))
        (.seq validateScaleStmt
          (.ifThenElse (.var nValid)
            (.seq
              (if bits.factor = 0 then .setVar nBits (.lit 0)
               else .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
                 (.seq (PreCodec.computeClog2 nR nLog nPow)
                   (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                     (.seq (powConst nLog nPow bits.degree)
                       (.setVar nBits (.bin .mul (.lit bits.factor)
                         (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))))))
              (.seq (.writeOut (.var nBits))
                (.seq (writeLitList [2, 1])
                  (.seq (.writeOut (.var nN))
                    (.seq (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
                      (.seq (writeLitList [3, 1, 6])
                        (.seq (.writeOut (.var nN))
                          (.seq (.writeOut (.var nM))
                            (.seq (.writeOut (.var nU))
                              (.seq (.writeOut (.lit 1))
                                (.seq (.writeOut (.var nKN))
                                  (.seq (.writeOut (.var nKD))
                                    emitScaledTablesStmt))))))))))))
            (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)))))))

private theorem cutTailStmt_wf (bits : Budget) : (cutTailStmt bits).wfCalls [] := by
  unfold cutTailStmt
  split_ifs <;>
    simp [validateScaleStmt_wf, emitScaledTablesStmt_wf, PreCodec.computeClog2_wf, powConst_wf, writeLitList_wf, Stmt.wfCalls]

private theorem validateScaleStmt_maxVar' : validateScaleStmt.maxVar ≤ 40 := by decide
private theorem emitScaledTablesStmt_maxVar' : emitScaledTablesStmt.maxVar ≤ 40 := by decide
private theorem computeClog2_maxVar' : (PreCodec.computeClog2 nR nLog nPow).maxVar ≤ 40 := by decide
private theorem powConst_nLog_maxVar' (d : ℕ) : (powConst nLog nPow d).maxVar ≤ 40 := by
  induction d with
  | zero => decide
  | succ d ih =>
    change max (powConst nLog nPow d).maxVar (max (nPow + 1) (max (nPow + 1) (nLog + 1))) ≤ 40
    exact max_le ih (by decide)
private theorem writeLitList_maxVar' (l : List ℕ) : (writeLitList l).maxVar ≤ 40 := by
  induction l with
  | nil => decide
  | cons _ _ ih => exact max_le (by simp [Stmt.maxVar, Expr.maxVar]) ih

private theorem cutTailStmt_maxVar (bits : Budget) : (cutTailStmt bits).maxVar ≤ 40 := by
  have h2 := validateScaleStmt_maxVar'
  have h3 := emitScaledTablesStmt_maxVar'
  have h4 := computeClog2_maxVar'
  have h5 := powConst_nLog_maxVar' bits.degree
  have h6 := writeLitList_maxVar' [2, 1]
  have h7 := writeLitList_maxVar' [3, 1, 6]
  have h8 := writeLitList_maxVar' ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))
  dsimp only [cutTailStmt]
  split_ifs <;>
  · simp only [Stmt.maxVar, Expr.maxVar]
    repeat (first | refine max_le ?_ ?_ | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | decide)

set_option maxHeartbeats 1800000 in
open Classical in
/-- Generic execution theorem for `cutTailStmt bits` starting right after parsing into `(evP, hp)`
for any `NativeCutInput` whose numeric values are bounded by `B` and whose `Nat.clog 2 R` is bounded
by `logBound`. -/
private theorem cutTailStmt_exec (bits : Budget) {W B logBound : ℕ}
    (x : NativeCutInput) (evP : Env)
    (hB_pow : ∀ p, p ≤ 6 → (B + 4) ^ p + 200 ≤ W)
    (hW_bits : bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree + 40 ≤ W)
    (hnB : x.1 ≤ B) (hmB : x.2.1 ≤ B)
    (hdnB : x.2.2.2.2.2.2.2.num.natAbs ≤ B) (hddB : x.2.2.2.2.2.2.2.den ≤ B)
    (hwB : (List.ofFn x.2.2.2.1).foldr max 0 ≤ B)
    (hcvB : (List.ofFn fun v => (x.2.2.2.2.1 v).getD 0).foldr max 0 ≤ B)
    (hceB : ((Set.finite_univ.toFinset : Finset x.2.2.1.edgeSet).sort.map fun e => (x.2.2.2.2.2.1 e).getD 0).foldr max 0 ≤ B)
    (hκB : optRatMax x.2.2.2.2.2.2.1 ≤ B + 1)
    (hlogB : isValidNativeCut x = true →
      Nat.clog 2 (2 * (2 + x.1 + x.2.1 + nativeU 1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)) ≤ logBound)
    (hPN : evP nN = x.1) (hPM : evP nM = x.2.1)
    (hPVC : evP nVCnt = x.2.2.1.vertexSet.toFinite.toFinset.card)
    (hPEC : evP nECnt = x.2.2.1.edgeSet.toFinite.toFinset.card)
    (hPEp : evP nEpA = 0) (hPPi : evP nPiA = 1) (hPCV : evP nCVA = 2) (hPCE : evP nCEA = 3)
    (hPKN : evP nKN = optRatNum x.2.2.2.2.2.2.1) (hPKD : evP nKD = optRatDen x.2.2.2.2.2.2.1)
    (hPZF : evP nZeroOpt =
      if (∃ v, x.2.2.2.2.1 v = some 0) ∨ (∃ e, x.2.2.2.2.2.1 e = some 0) ∨
        (∃ q, x.2.2.2.2.2.2.1 = some q ∧ q ≤ 0) then 1 else 0)
    (hPDS : evP nDSign = if x.2.2.2.2.2.2.2.num < 0 then 1 else 0)
    (hPDN : evP nDNum = x.2.2.2.2.2.2.2.num.natAbs)
    (hPDD : evP nDDen = x.2.2.2.2.2.2.2.den) :
    let ⟨n, m, G, w, cV, cE, κ, δ⟩ := x
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn w
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
    ∃ st steps,
      Exec [] W (cutTailStmt bits) ⟨evP, hp, [], []⟩ st steps ∧
      steps ≤ (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 50 * (n + m + 2) else 30) +
        3 * (if nativeCutBitsOf bits x = 0 then 0 else logBound) + 4 * bits.degree + 50 ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
  rcases x with ⟨n, m, G, w, cV, cE, κ, δ⟩
  dsimp only at hnB hmB hdnB hddB hwB hcvB hceB hκB hlogB hPN hPM hPVC hPEC hPKN hPKD hPZF hPDS hPDN hPDD ⊢
  set x : NativeCutInput := ⟨n, m, G, w, cV, cE, κ, δ⟩
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn w
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  have h1W : 1 < W := by have := hB_pow 1 (by decide); rw [pow_one] at this; omega
  have h2W : 2 < W := by have := hB_pow 1 (by decide); rw [pow_one] at this; omega
  have h3W : 3 < W := by have := hB_pow 1 (by decide); rw [pow_one] at this; omega
  have hB2 : (B + 4) ^ 2 + 100 < W := by have := hB_pow 2 (by decide); omega
  have hB4 : (B + 4) ^ 4 + 100 < W := by have := hB_pow 4 (by decide); omega
  have hW_lin : 16 * B + 116 < W := by
    have h4 := hB_pow 4 (by decide)
    have : (B + 4) ^ 4 = B ^ 4 + 16 * B ^ 3 + 96 * B ^ 2 + 256 * B + 256 := by ring
    omega
  let ev1 := evP.set nESign 0
  let ev2 := ev1.set nENum 1
  let ev3 := ev2.set nEDen 1
  have sE1 : Exec [] W (.setVar nESign (.lit 0)) ⟨evP, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have sE2 : Exec [] W (.setVar nENum (.lit 1)) ⟨ev1, hp, [], []⟩ ⟨ev2, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  have sE3 : Exec [] W (.setVar nEDen (.lit 1)) ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  have hW_val : (max (max (max n m) (max (max δ.num.natAbs δ.den) (max (1 : ℚ).num.natAbs (1 : ℚ).den)))
      (max ((List.ofFn w).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optRatMax κ)))) + 4) ^ 4 + 100 < W := by
    have h1q : (1 : ℚ).num.natAbs = 1 := by decide
    have h1d : (1 : ℚ).den = 1 := by decide
    have h1 : max (max (max n m) (max (max δ.num.natAbs δ.den) (max (1 : ℚ).num.natAbs (1 : ℚ).den)))
        (max ((List.ofFn w).foldr max 0)
          (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
            (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
              (optRatMax κ)))) ≤ B + 1 := by rw [h1q, h1d]; omega
    have h2 : (B + 1 + 4) ^ 4 ≤ (B + 4) ^ 6 := by
      have hle : B + 1 + 4 ≤ 2 * (B + 4) := by omega
      have h4 : 2 ^ 4 ≤ (B + 4) ^ 2 := by
        have : 4 ≤ B + 4 := by omega
        calc 2 ^ 4 = 4 * 4 := by decide
          _ ≤ (B + 4) * (B + 4) := Nat.mul_le_mul this this
          _ = (B + 4) ^ 2 := (sq _).symm
      calc (B + 1 + 4) ^ 4 ≤ (2 * (B + 4)) ^ 4 := Nat.pow_le_pow_left hle 4
        _ = 2 ^ 4 * (B + 4) ^ 4 := Nat.mul_pow _ _ _
        _ ≤ (B + 4) ^ 2 * (B + 4) ^ 4 := Nat.mul_le_mul_right _ h4
        _ = (B + 4) ^ 6 := by rw [← Nat.pow_add]
    have := hB_pow 6 (by decide)
    have hmono := Nat.pow_le_pow_left (Nat.add_le_add_right h1 4) 4
    omega
  obtain ⟨evV, kV, sV, hkV, hVV, hVU, hpV⟩ := validateScaleStmt_exec (W := W) G w cV cE κ δ (1 : ℚ) ev3 [] []
    hW_val (by simp [ev3, ev2, ev1, hPN]) (by simp [ev3, ev2, ev1, hPM])
    (by simp [ev3, ev2, ev1, hPVC]) (by simp [ev3, ev2, ev1, hPEC])
    (by simp [ev3, ev2, ev1, hPEp]) (by simp [ev3, ev2, ev1, hPPi])
    (by simp [ev3, ev2, ev1, hPCV]) (by simp [ev3, ev2, ev1, hPCE])
    (by simp [ev3, ev2, ev1, hPKN]) (by simp [ev3, ev2, ev1, hPKD])
    (by simp [ev3, ev2, ev1, hPZF]) (by simp [ev3, ev2, ev1, hPDS])
    (by simp [ev3, ev2, ev1, hPDN]) (by simp [ev3, ev2, ev1, hPDD])
    (by simp [ev3, ev2, ev1]) (by simp [ev3, ev2]) (by simp [ev3])
  have hVN : evV nN = n := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPN])
  have hVM : evV nM = m := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPM])
  have hVKN : evV nKN = optRatNum κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKN])
  have hVKD : evV nKD = optRatDen κ := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPKD])
  have hVDD : evV nDDen = δ.den := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPDD])
  have hVEp : evV nEpA = 0 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPEp])
  have hVPi : evV nPiA = 1 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPPi])
  have hVCV : evV nCVA = 2 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCV])
  have hVCE : evV nCEA = 3 := (hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [ev3, ev2, ev1, hPCE])
  have h1ok : (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 := ⟨by norm_num, le_rfl⟩
  by_cases hval : isValidNativeCut x = true
  · have hNV : NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
    have hV1 : evV nValid = 1 := by rw [hVV, if_pos ⟨hNV, h1ok⟩]
    set U := nativeU 1 G w cV cE κ δ
    have hVU' : evV nU = U := by
      have h := hVU hV1; simpa [U, show (1 : ℚ).den = 1 by decide] using h
    have hU_B : U ≤ 2 * B + 2 := by
      have hkn : optRatNum κ ≤ B + 1 := by cases κ <;> simp [optRatNum, optRatMax] at hκB ⊢ <;> omega
      have hkd : optRatDen κ ≤ B + 1 := by cases κ <;> simp [optRatDen, optRatMax] at hκB ⊢ <;> omega
      dsimp only [U, nativeU]; omega
    have hU_W : U < W := by omega
    have hEuniv : G.edgeSet = Set.univ := hNV.2.1
    have hdata_eq : (nativeCutInputOf x).1 =
        mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1 := by
      unfold nativeCutInputOf; rw [dif_pos hval]
    have hbits_eq : nativeCutBitsOf bits x =
        bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by
      unfold nativeCutBitsOf; rw [if_pos hval]
      unfold Budget.eval BlockConvexFlow.Word.logScale
      change bits.factor * ((nativeCutInputOf x).1.n + (nativeCutInputOf x).1.m + 1) *
        (Nat.clog 2 (nativeCutInputOf x).1.R + 1) ^ bits.degree = _
      rw [hdata_eq]; rfl
    have hcl_logB : Nat.clog 2 (2 * (2 + n + m + U)) ≤ logBound := hlogB hval
    have hcl_B : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 8 * B + 15 := by
      have h1 := clog2_le_self (2 * (2 + n + m + U)); omega
    have hBitsStep : ∃ evB kB,
        Exec [] W (if bits.factor = 0 then .setVar nBits (.lit 0)
          else .seq (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
            (.seq (PreCodec.computeClog2 nR nLog nPow)
              (.seq (.setVar nLog (.bin .add (.var nLog) (.lit 1)))
                (.seq (powConst nLog nPow bits.degree)
                  (.setVar nBits (.bin .mul (.lit bits.factor)
                    (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))))))
          ⟨evV, hp, [], []⟩ ⟨evB, hp, [], []⟩ kB ∧
        kB ≤ 3 * (if nativeCutBitsOf bits x = 0 then 0 else logBound) + 4 * bits.degree + 15 ∧
        evB nBits = nativeCutBitsOf bits x ∧
        (∀ z, z ≠ nBits → z ≠ nR → z ≠ nLog → z ≠ nPow → evB z = evV z) := by
      by_cases hf0 : bits.factor = 0
      · rw [if_pos hf0]
        refine ⟨evV.set nBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), by omega,
          by simp [hbits_eq, hf0], fun z h1 _ _ _ => Env.set_ne _ _ h1⟩
      · rw [if_neg hf0]
        have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
        have hbits_pos : 0 < nativeCutBitsOf bits x := by
          rw [hbits_eq]; exact Nat.mul_pos (Nat.mul_pos hf1 (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
        have hbits_ne0 : nativeCutBitsOf bits x ≠ 0 := Nat.ne_of_gt hbits_pos
        let R := 2 * (2 + n + m + U)
        have hRW : 2 * R + 2 < W := by
          have h1 : R ≤ 8 * B + 8 := by dsimp only [R]; omega
          omega
        let ev1' := evV.set nR R
        have sr : Exec [] W (.setVar nR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var nN) (.bin .add (.var nM) (.var nU))))))
            ⟨evV, hp, [], []⟩ ⟨ev1', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hVN, hVM, hVU', h2W, show n < W by omega, show m < W by omega,
            hU_W, show m + U < W by omega, show n + (m + U) < W by omega, show 2 + (n + (m + U)) < W by omega,
            show 2 * (2 + (n + (m + U))) < W by omega, show 2 * (2 + (n + (m + U))) = R by dsimp [R]; omega,
            show R < W by omega])
        obtain ⟨ev2', kC, sC, hkC, hLog2, hpC⟩ := PreCodec.computeClog2_exec (W := W) (x := R) (xV := nR) (resV := nLog) (powV := nPow)
          (st := ⟨ev1', hp, [], []⟩) (by decide) (by decide) (by decide) (by dsimp [R]; omega) hRW (by simp [ev1'])
        let L := Nat.clog 2 R + 1
        have hL_le : L ≤ 8 * B + 16 := by dsimp only [L, R]; omega
        have hL_W : L < W := by omega
        let ev3' := ev2'.set nLog L
        have sL : Exec [] W (.setVar nLog (.bin .add (.var nLog) (.lit 1))) ⟨ev2', hp, [], []⟩ ⟨ev3', hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hLog2, show Nat.clog 2 R < W by omega, h1W, hL_W, L])
        have hPow_W : L ^ bits.degree + 1 < W := by
          have h1 : L ^ bits.degree ≤ (8 * B + 16) ^ bits.degree := Nat.pow_le_pow_left hL_le _
          have h2 : L ^ bits.degree ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree := by
            calc L ^ bits.degree = 1 * 1 * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) h1
          omega
        have sPow := powConst_exec (W := W) (b := L) (baseV := nLog) (resV := nPow) (st := ⟨ev3', hp, [], []⟩)
          (by decide) bits.degree (by omega) hPow_W (by simp [ev3'])
        let ev4' := ev3'.set nPow (L ^ bits.degree)
        have h4N : ev4' nN = n := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nN ≠ nPow), Env.set_ne _ _ (by decide : nN ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', hVN]
        have h4M : ev4' nM = m := by
          simp only [ev4', ev3', Env.set_ne _ _ (by decide : nM ≠ nPow), Env.set_ne _ _ (by decide : nM ≠ nLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1', hVM]
        have h4Pow : ev4' nPow = L ^ bits.degree := by simp [ev4']
        have hProd_W : (n + m + 1) * L ^ bits.degree < W := by
          have h1 : (n + m + 1) * L ^ bits.degree ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree := by
            calc (n + m + 1) * L ^ bits.degree = 1 * (n + m + 1) * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) (Nat.pow_le_pow_left hL_le _)
          omega
        have hBits_W : bits.factor * ((n + m + 1) * L ^ bits.degree) < W := by
          have h1 : bits.factor * ((n + m + 1) * L ^ bits.degree) ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree := by
            calc bits.factor * ((n + m + 1) * L ^ bits.degree) = bits.factor * (n + m + 1) * L ^ bits.degree := by ring
              _ ≤ bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hL_le _)
          omega
        have hf_W : bits.factor < W := by
          have h1 : 1 ≤ (4 * B + 4) * (8 * B + 16) ^ bits.degree := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          have h2 := Nat.mul_le_mul_left bits.factor h1
          have h3 : bits.factor * ((4 * B + 4) * (8 * B + 16) ^ bits.degree) =
              bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree := by ring
          omega
        let ev5' := ev4'.set nBits (bits.factor * ((n + m + 1) * L ^ bits.degree))
        have sB : Exec [] W (.setVar nBits (.bin .mul (.lit bits.factor)
            (.bin .mul (.bin .add (.bin .add (.var nN) (.var nM)) (.lit 1)) (.var nPow))))
            ⟨ev4', hp, [], []⟩ ⟨ev5', hp, [], []⟩ 1 :=
          .setVar _ (by simp only [evalExpr, evalBinOp, h4N, h4M, h4Pow, hf_W, show n < W by omega,
            show m < W by omega, show n + m < W by omega, h1W, show n + m + 1 < W by omega,
            show L ^ bits.degree < W by omega, hProd_W, hBits_W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some])
        refine ⟨ev5', _, .seq sr (.seq sC (.seq sL (.seq sPow sB))), ?_, ?_, fun z h1 h2 h3 h4 => ?_⟩
        · rw [if_neg hbits_ne0]; dsimp only [R] at hkC; omega
        · simp [ev5', hbits_eq, L, R, Nat.mul_assoc]
        · simp only [ev5', ev4', ev3', Env.set_ne _ _ h1, Env.set_ne _ _ h4, Env.set_ne _ _ h3]
          rw [hpC z h3 h4]; simp [ev1', Env.set_ne _ _ h2]
    obtain ⟨evB, kB, sB, hkB, hBB, hpB⟩ := hBitsStep
    have hBN : evB nN = n := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVN
    have hBM : evB nM = m := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVM
    have hBU : evB nU = U := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVU'
    have hBKN : evB nKN = optRatNum κ := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVKN
    have hBKD : evB nKD = optRatDen κ := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVKD
    have hBDD : evB nDDen = δ.den := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVDD
    have hBEp : evB nEpA = 0 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVEp
    have hBPi : evB nPiA = 1 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVPi
    have hBCV : evB nCVA = 2 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVCV
    have hBCE : evB nCEA = 3 := (hpB _ (by decide) (by decide) (by decide) (by decide)).trans hVCE
    have hB_W : nativeCutBitsOf bits x < W := by
      rw [hbits_eq]
      have h1 : bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree ≤
          bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
      omega
    have hkN_W : optRatNum κ < W := by cases κ <;> simp [optRatNum, optRatMax] at hκB ⊢ <;> omega
    have hkD_W : optRatDen κ < W := by cases κ <;> simp [optRatDen, optRatMax] at hκB ⊢ <;> omega
    let secLen := 11 + (4 * m + 3 * n)
    have hsecLen_W : secLen < W := by omega
    let outHdr := [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ, optRatDen κ]
    have w0 : Exec [] W (.writeOut (.var nBits)) ⟨evB, hp, [], []⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBB, hB_W])
    have w1 : Exec [] W (writeLitList [2, 1]) ⟨evB, hp, [], [nativeCutBitsOf bits x]⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1]⟩ 3 :=
      writeLitList_exec [2, 1] _ (by intro a ha; simp at ha; omega)
    have w2 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w2b : Exec [] W (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var nM)) (.bin .mul (.lit 3) (.var nN)))))
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n]⟩ ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hBN, hBM, show 11 < W by omega, show 4 < W by omega,
        h3W, show n < W by omega, show m < W by omega, show 4 * m < W by omega, show 3 * n < W by omega,
        show 4 * m + 3 * n < W by omega, hsecLen_W, secLen])
    have w3 : Exec [] W (writeLitList [3, 1, 6]) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩ 4 :=
      writeLitList_exec [3, 1, 6] _ (by intro a ha; simp at ha; omega)
    have w4 : Exec [] W (.writeOut (.var nN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w5 : Exec [] W (.writeOut (.var nM)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBM, show m < W by omega])
    have w6 : Exec [] W (.writeOut (.var nU)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, hU_W])
    have w7 : Exec [] W (.writeOut (.lit 1)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, h1W])
    have w8 : Exec [] W (.writeOut (.var nKN)) ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1]⟩
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKN, hkN_W])
    have w9 : Exec [] W (.writeOut (.var nKD))
        ⟨evB, hp, [], [nativeCutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, 1, optRatNum κ]⟩
        ⟨evB, hp, [], outHdr⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKD, hkD_W, outHdr])
    have hcv_B : ∀ v, (cV v).getD 0 ≤ B := fun v => (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hcvB
    have hce_B : ∀ e, (cE e).getD 0 ≤ B := fun e =>
      (foldr_max_ge_mem (List.mem_map.mpr ⟨e, (Finset.mem_sort _).mpr (by simp), rfl⟩)).trans hceB
    have hw_B : ∀ v, w v ≤ B := fun v => (foldr_max_ge_mem (List.mem_ofFn.mpr ⟨v, rfl⟩)).trans hwB
    obtain ⟨evEnd, kT, sT, hkT⟩ := emitScaledTablesStmt_exec (W := W) G hEuniv w cV cE evB outHdr
      (by omega) (by omega)
      (fun v => by have := hw_B v; omega) (fun v => by have := hcv_B v; omega) (fun e => by have := hce_B e; omega)
      (fun v => by
        have h1 : (cV v).getD 0 * δ.den ≤ (B + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by have := hcv_B v; omega) (by omega)
        omega)
      (fun e => by
        have h1 : (cE e).getD 0 * δ.den ≤ (B + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by have := hce_B e; omega) (by omega)
        omega)
      hBN hBM hBDD hBEp hBPi hBCV hBCE
    have hcv_sc : ∀ v, (scaledCV δ.den cV v).getD 0 = (cV v).getD 0 * δ.den := fun v => by unfold scaledCV; cases cV v <;> simp
    have hce_sc : ∀ e, (scaledCE δ.den cE e).getD 0 = (cE e).getD 0 * δ.den := fun e => by unfold scaledCE; cases cE e <;> simp
    have hout_eq : outHdr ++ [m] ++
        (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩;
          [3, p.1.val, p.2.val, (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 * δ.den]).flatten ++
        [n] ++ (List.ofFn fun v : Fin n => [2, w v, (cV v).getD 0 * δ.den]).flatten =
        Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
      change _ = [nativeCutBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeCutMetaOf x) ++
        Code.encode (Value := ℕ) (nativeCutInnerInOf x))
      have hm_eq : nativeCutMetaOf x = [1, n] := by unfold nativeCutMetaOf; rw [if_pos hval]
      have hin_eq : nativeCutInnerInOf x = Code.encode (Value := ℕ)
          (mkCutData G hEuniv w (scaledCV δ.den cV) (scaledCE δ.den cE) (kappaToNatPair κ) U 1).sections := by
        unfold nativeCutInnerInOf; rw [hdata_eq]
      rw [hm_eq, hin_eq, code_list_nat, code_list_nat, code_cutSections_length, code_cutSections]
      have hsec_eq : secLen = 11 + 4 * m + 3 * n := by dsimp only [secLen]; omega
      simp only [outHdr, hsec_eq, mkCutData, hcv_sc, hce_sc,
        List.length_cons, List.length_nil, Fin.cast_eq_self,
        List.append_assoc, List.cons_append, List.nil_append]
      cases κ <;> rfl
    rw [hout_eq] at sT
    rw [if_pos ⟨hNV.1, hNV.2.1⟩] at hkV ⊢
    refine ⟨_, _, .seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifTrue (v := 1)
      (by simp [evalExpr, hV1, h1W]) (by decide)
      (.seq sB (.seq w0 (.seq w1 (.seq w2 (.seq w2b (.seq w3 (.seq w4 (.seq w5
        (.seq w6 (.seq w7 (.seq w8 (.seq w9 sT)))))))))))))))), by omega, rfl, rfl⟩
  · have hNNV : ¬ NativeValidCut G w cV cE κ δ := by simpa [isValidNativeCut, x] using hval
    have hV0 : evV nValid = 0 := by rw [hVV, if_neg (fun h => hNNV h.1)]
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)
    have hemp_eq : empLit = [0, 2, 0, 0, 17, 3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
      dsimp only [empLit]; rw [code_list_nat, code_emptyCutSections]; rfl
    have hemp_lt : ∀ a ∈ empLit, a < W := fun a ha => by rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 22 := by rw [hemp_eq]; rfl
    have sInv := writeLitList_exec empLit ⟨evV, hp, [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ) (nativeCutBitsOf bits x, (nativeCutMetaOf x, nativeCutInnerInOf x)) := by
      change empLit = [nativeCutBitsOf bits x] ++ (Code.encode (Value := ℕ) (nativeCutMetaOf x) ++
        Code.encode (Value := ℕ) (nativeCutInnerInOf x))
      have hb0 : nativeCutBitsOf bits x = 0 := by unfold nativeCutBitsOf; rw [if_neg hval]
      have hm0 : nativeCutMetaOf x = [0, 0] := by unfold nativeCutMetaOf; rw [if_neg hval]
      have hi0 : nativeCutInnerInOf x = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg hval]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    refine ⟨_, _, .seq sE1 (.seq sE2 (.seq sE3 (.seq sV (.ifFalse
      (by simp [evalExpr, hV0, show 0 < W by omega]) sInv)))), ?_, rfl, rfl⟩
    rw [hemp_len]
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE] at hkV ⊢; omega
    · rw [if_neg hVE] at hkV ⊢; omega

def preVertexProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 40
  main := .seq parseVertexStmt (cutTailStmt bits)

theorem preVertexProg_wf (bits : Budget) : (preVertexProg bits).wf := by
  refine ⟨?_, ⟨parseVertexStmt_wf, cutTailStmt_wf bits⟩, by simp [preVertexProg]⟩
  change max parseVertexStmt.maxVar (cutTailStmt bits).maxVar ≤ 40
  exact max_le parseVertexStmt_maxVar (cutTailStmt_maxVar bits)

noncomputable def WPreVertex (bits : Budget) (x : VertexInput) : ℕ :=
  let M := inputMetric x
  max (bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40) ((M + 4) ^ 6 + 200)

theorem WPreVertex_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : VertexInput, WPreVertex bits x ≤ C * (inputMetric x + 2) ^ d := by
  let d := max (bits.degree + 1) 6
  refine ⟨bits.factor * 4 * 8 ^ bits.degree + 2 ^ 6 + 300, d, fun x => ?_⟩
  set M := inputMetric x
  have h1 : 4 * M + 4 ≤ 4 * (M + 2) := by omega
  have h2 : 8 * M + 16 ≤ 8 * (M + 2) := by omega
  have hpow : (8 * M + 16) ^ bits.degree ≤ 8 ^ bits.degree * (M + 2) ^ bits.degree := by
    calc (8 * M + 16) ^ bits.degree ≤ (8 * (M + 2)) ^ bits.degree := Nat.pow_le_pow_left h2 _
      _ = 8 ^ bits.degree * (M + 2) ^ bits.degree := Nat.mul_pow _ _ _
  have hterm1 : bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree ≤
      (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d := by
    have hdp : (M + 2) ^ (bits.degree + 1) ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    calc bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree
        ≤ bits.factor * (4 * (M + 2)) * (8 ^ bits.degree * (M + 2) ^ bits.degree) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hpow
      _ = (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ (bits.degree + 1) := by rw [pow_succ]; ring
      _ ≤ (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hterm2 : (M + 4) ^ 6 ≤ 2 ^ 6 * (M + 2) ^ d := by
    have hdp : (M + 2) ^ 6 ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc (M + 4) ^ 6 ≤ (2 * (M + 2)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      _ = 2 ^ 6 * (M + 2) ^ 6 := Nat.mul_pow _ _ _
      _ ≤ 2 ^ 6 * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hdist : (bits.factor * 4 * 8 ^ bits.degree + 2 ^ 6 + 300) * (M + 2) ^ d =
      (bits.factor * 4 * 8 ^ bits.degree) * (M + 2) ^ d + 2 ^ 6 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max (bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40) ((M + 4) ^ 6 + 200) ≤ _
  omega

theorem preVertexProg_exec (bits : Budget) (x : VertexInput) :
    ∃ st steps,
      Exec (preVertexProg bits).procs (WPreVertex bits x) (preVertexProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (100 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ)
        (nativeCutBitsOf bits (toNativeVertex x),
          (nativeCutMetaOf (toNativeVertex x), nativeCutInnerInOf (toNativeVertex x))) := by
  classical
  rcases x with ⟨n, m, G, w, α, δ⟩
  set x : VertexInput := ⟨n, m, G, w, α, δ⟩
  set W := WPreVertex bits x
  set M := inputMetric x
  have hM_pow : ∀ p, p ≤ 6 → (M + 4) ^ p + 200 ≤ W := fun p hp =>
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hp) 200) (le_max_right _ _)
  have hW_bits : bits.factor * (4 * M + 4) * (8 * M + 16) ^ bits.degree + 40 ≤ W := le_max_left _ _
  have hlen_M : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hmem_M : ∀ a ∈ Code.encode (Value := ℕ) x, a ≤ M := fun a ha => le_inputMetric x ha
  have hW_lin : 16 * M + 116 < W := by
    have h4 := hM_pow 4 (by decide)
    have : (M + 4) ^ 4 = M ^ 4 + 16 * M ^ 3 + 96 * M ^ 2 + 256 * M + 256 := by ring
    omega
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF, hPDS, hPDN, hPDD⟩ :=
    parseVertexStmt_exec (W := W) x (by omega) (fun a ha => by have := hmem_M a ha; omega)
  have hc := code_vertexInput x
  have hnM : n ≤ M := hmem_M n (by dsimp only [x] at hc; rw [hc]; simp)
  have hmM : m ≤ M := hmem_M m (by dsimp only [x] at hc; rw [hc]; simp)
  have hdnM : δ.num.natAbs ≤ M := hmem_M δ.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp)
  have hddM : δ.den ≤ M := hmem_M δ.den (by dsimp only [x] at hc; rw [hc]; simp)
  have hαnM : α.num.natAbs ≤ M := hmem_M α.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp)
  have hαdM : α.den ≤ M := hmem_M α.den (by dsimp only [x] at hc; rw [hc]; simp)
  have hwB : (List.ofFn w).foldr max 0 ≤ M := foldr_max_le_all fun a ha => by
    rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩
    exact hmem_M (w v) (by dsimp only [x] at hc; rw [hc]; simp)
  have hceB : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun _ => (none : Option ℕ).getD 0).foldr max 0 ≤ M :=
    foldr_max_le_all fun a ha => by rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; exact Nat.zero_le M
  have hκB : optRatMax (alphaKappa α) ≤ M + 1 := by
    unfold alphaKappa
    split_ifs with h
    · rw [optRatMax, (rat_inv_num_den h.1).1, (rat_inv_num_den h.1).2]; omega
    · simp [optRatMax]
  have hlogB : isValidNativeCut (toNativeVertex x) = true →
      Nat.clog 2 (2 * (2 + n + m + nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ)) ≤
        TDMachine.logInputSize x + 5 := by
    intro _
    set U := nativeU 1 G w (fun v => some (w v)) (fun _ => none) (alphaKappa α) δ
    have hU_M : U ≤ 2 * M + 2 := by
      have hkn : optRatNum (alphaKappa α) ≤ M := by rw [optRatNum_alphaKappa]; split_ifs <;> omega
      have hkd : optRatDen (alphaKappa α) ≤ M + 1 := by rw [optRatDen_alphaKappa]; split_ifs <;> omega
      have hcvB' : (List.ofFn fun v : Fin n => (some (w v)).getD 0).foldr max 0 ≤ M := hwB
      dsimp only [U, nativeU]; omega
    change Nat.clog 2 (2 * (2 + n + m + U)) ≤ Nat.log 2 M + 1 + 5
    have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
    have hle : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 6) := by
      have h1 : 2 * (2 + n + m + U) ≤ 16 * (M + 1) := by omega
      have h2 : 16 * (M + 1) ≤ 16 * 2 ^ (Nat.log 2 M + 1) := Nat.mul_le_mul_left 16 hM_lt
      have h3 : 16 * 2 ^ (Nat.log 2 M + 1) = 2 ^ (Nat.log 2 M + 5) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
      have h4 : 2 ^ (Nat.log 2 M + 5) ≤ 2 ^ (Nat.log 2 M + 6) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  obtain ⟨st, kT, sT, hkT, hinT, houtT⟩ := cutTailStmt_exec bits (W := W) (B := M)
    (logBound := TDMachine.logInputSize x + 5) (toNativeVertex x) evP
    hM_pow hW_bits hnM hmM hdnM hddM hwB hwB hceB hκB hlogB
    hPN hPM hPVC hPEC hPEp hPPi hPCV hPCE hPKN hPKD hPZF hPDS hPDN hPDD
  refine ⟨st, kP + kT, .seq sP sT, ?_, hinT, houtT⟩
  have hlen_ge : 8 ≤ (Code.encode (Value := ℕ) x).length := by
    dsimp only [x] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hbd1 : 4 * bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
      (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by
    have h1 : 1 ≤ ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
    have h2 := Nat.mul_le_mul_left (12 * bits.degree) h1; omega
  have hdist : (100 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) =
      100 * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) +
      12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeVertex x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
  by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
  · rw [if_pos hVE] at hkT
    have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      dsimp only [x] at hc; rw [hc]
      have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
      have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
      simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
    split_ifs at hkT hdist hbd1 ⊢ <;> omega
  · rw [if_neg hVE] at hkT
    split_ifs at hkT hdist hbd1 ⊢ <;> omega

/-! ## 5. `preEdgeProg`: degree-accumulation loop and `O(n + m)` pre-codec -/

/-- Parse `EdgeInput` (`(n, m, G, cap, α, δ)`) consuming the entire input stream.
Heap layout after parsing: `[epFlat.toArray, capList.toArray]` (`nEpA = 0`, `nCEA = 1`). -/
private def parseEdgeBaseStmt : Stmt :=
  .seq (.setVar nZeroOpt (.lit 0))
    (.seq (.readIn nN)
      (.seq (.readIn nM)
        (.seq (.readIn nVCnt)
          (.seq (skipN nVCnt nIdx nTmp)
            (.seq (.readIn nECnt)
              (.seq (skipN nECnt nIdx nTmp)
                (.seq (.readIn nECard1)
                  (.seq (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
                    (.seq (readArray nEpA nPos nIdx nTmp)
                      (.seq (.readIn nECard2)
                        (.seq (readArray nCEA nECard2 nIdx nTmp)
                          (.seq readAlphaKappaStmt
                            (.seq (.readIn nDSign)
                              (.seq (.readIn nDNum)
                                (.readIn nDDen)))))))))))))))

private theorem parseEdgeBaseStmt_wf : parseEdgeBaseStmt.wfCalls [] := by
  simp [parseEdgeBaseStmt, skipN_wf, readArray_wf, readAlphaKappaStmt_wf, Stmt.wfCalls]

private theorem parseEdgeBaseStmt_maxVar : parseEdgeBaseStmt.maxVar ≤ 40 := by decide

/-- When `G` is full (`vCnt = n ∧ eCnt = m`), allocate `nPiA` (slot 1), `nCVA` (slot 2),
copy `capList` from slot 1 to slot 3? Wait: better — allocate `nPiA` (slot 1) and `nCVA` (slot 2)
BEFORE reading `capList` when `vCnt = n ∧ eCnt = m`, OR read `capList` into slot 1, then in the
full branch copy it to slot 3! No: allocating `nPiA` and `nCVA` directly after `readArray nEpA`
when `nVCnt = nN ∧ nECnt = nM` (else length 0) keeps heap slots `[epFlat, piArr, cVArr, capArr]`
with ZERO extra copy!! -/
def parseEdgeStmt : Stmt :=
  .seq (.setVar nZeroOpt (.lit 0))
    (.seq (.readIn nN)
      (.seq (.readIn nM)
        (.seq (.readIn nVCnt)
          (.seq (skipN nVCnt nIdx nTmp)
            (.seq (.readIn nECnt)
              (.seq (skipN nECnt nIdx nTmp)
                (.seq (.readIn nECard1)
                  (.seq (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
                    (.seq (readArray nEpA nPos nIdx nTmp)
                      (.seq (.ifThenElse (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM)))
                          (.setVar nNPi (.var nN)) (.setVar nNPi (.lit 0)))
                        (.seq (.alloc nPiA (.var nNPi) (.lit 0))
                          (.seq (.alloc nCVA (.var nNPi) (.lit 0))
                            (.seq (.readIn nECard2)
                              (.seq (readArray nCEA nECard2 nIdx nTmp)
                                (.seq (.ifThenElse (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM)))
                                    (.seq (.setVar nIdx (.lit 0))
                                      (.whileLoop (.bin .less (.var nIdx) (.var nM))
                                        (.seq (.load nVal (.var nCEA) (.var nIdx))
                                          (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
                                            (.seq (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
                                              (.seq (.load nTail (.var nEpA) (.var nPos))
                                                (.seq (.load nTmp (.var nPiA) (.var nTail))
                                                  (.seq (.store (.var nPiA) (.var nTail) (.bin .add (.var nTmp) (.var nVal)))
                                                    (.seq (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
                                                      (.seq (.load nHead (.var nEpA) (.var nPos))
                                                        (.seq (.load nTmp (.var nPiA) (.var nHead))
                                                          (.seq (.store (.var nPiA) (.var nHead) (.bin .add (.var nTmp) (.var nVal)))
                                                            (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))))))))
                                    .skip)
                                  (.seq readAlphaKappaStmt
                                    (.seq (.readIn nDSign)
                                      (.seq (.readIn nDNum)
                                        (.readIn nDDen)))))))))))))))))))

theorem parseEdgeStmt_wf : parseEdgeStmt.wfCalls [] := by
  simp [parseEdgeStmt, skipN_wf, readArray_wf, readAlphaKappaStmt_wf, Stmt.wfCalls]

private theorem parseEdgeStmt_maxVar : parseEdgeStmt.maxVar ≤ 40 := by decide

private theorem partialDeg_step {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (k : ℕ) (hk : k < m) :
    let eFin : Fin m → G.edgeSet := fun e => ⟨e, hE ▸ Set.mem_univ e⟩
    let partialDeg : ℕ → Fin n → ℕ := fun r v =>
      ∑ e : Fin m, if e.val < r then
        (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
        (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
      else 0
    let ek := eFin ⟨k, hk⟩
    let t := (G.endpoints ek).1
    let h := (G.endpoints ek).2
    ∀ v : Fin n,
      partialDeg (k + 1) v =
        partialDeg k v + (if t = v then cap ek else 0) + (if h = v then cap ek else 0) := by
  intro eFin partialDeg ek t h v
  dsimp only [partialDeg]
  have hsplit : ∀ e : Fin m,
      (if e.val < k + 1 then
        (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
        (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
      else 0) =
      (if e.val < k then
        (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
        (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
      else 0) +
      (if e = ⟨k, hk⟩ then
        (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
        (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
      else 0) := by
    intro e
    by_cases hek : e = ⟨k, hk⟩
    · subst hek; simp
    · have hne : e.val ≠ k := fun hval => hek (Fin.ext hval)
      have hiff : e.val < k + 1 ↔ e.val < k := by omega
      simp [hek, hiff]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  dsimp only [t, h, ek]
  omega

private theorem partialDeg_full {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (v : Fin n) :
    let eFin : Fin m → G.edgeSet := fun e => ⟨e, hE ▸ Set.mem_univ e⟩
    (∑ e : Fin m, if e.val < m then
      (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
      (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
    else 0) = G.inflow cap v + G.outflow cap v := by
  classical
  intro eFin
  have hlt : ∀ e : Fin m, e.val < m := fun e => e.isLt
  simp only [hlt, ↓reduceIte, Finset.sum_add_distrib]
  let eqv : Fin m ≃ G.edgeSet :=
    ⟨eFin, fun e => e.1, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  have hout : (∑ e : Fin m, if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) = G.outflow cap v := by
    unfold MultiDigraph.outflow
    refine Fintype.sum_equiv eqv _ _ fun e => by simp [eqv, MultiDigraph.tail]
  have hin : (∑ e : Fin m, if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0) = G.inflow cap v := by
    unfold MultiDigraph.inflow
    refine Fintype.sum_equiv eqv _ _ fun e => by simp [eqv, MultiDigraph.head]
  rw [hout, hin, add_comm]

private theorem partialDeg_le_total {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (k : ℕ) (v : Fin n) :
    let eFin : Fin m → G.edgeSet := fun e => ⟨e, hE ▸ Set.mem_univ e⟩
    (∑ e : Fin m, if e.val < k then
      (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
      (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
    else 0) ≤ G.inflow cap v + G.outflow cap v := by
  classical
  intro eFin
  rw [← partialDeg_full G hE cap v]
  refine Finset.sum_le_sum fun e _ => ?_
  have hlt : e.val < m := e.isLt
  simp only [hlt, ↓reduceIte]
  dsimp only [eFin]
  split_ifs <;> omega

private theorem flat_pairs_get (l : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (hi : i < l.length),
      ((l.map fun p => [p.1, p.2]).flatten)[2 * i]'(by rw [flat_pairs_length]; omega) = (l[i]'hi).1 ∧
      ((l.map fun p => [p.1, p.2]).flatten)[2 * i + 1]'(by rw [flat_pairs_length]; omega) = (l[i]'hi).2 := by
  induction l with
  | nil => intro i hi; cases hi
  | cons p t ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ k =>
      have hk : k < t.length := by simp at hi; omega
      have hrec := ih k hk
      simpa [Nat.mul_succ, Nat.add_assoc] using hrec

set_option maxHeartbeats 2400000 in
open Classical in
theorem parseEdgeStmt_exec {W : ℕ} (x : EdgeInput)
    (hW : 2 * (Code.encode (Value := ℕ) x).length + 20 < W)
    (hvals : ∀ a ∈ Code.encode (Value := ℕ) x, 2 * a + 4 < W)
    (hdegW : ∀ v, x.2.2.1.inflow x.2.2.2.1 v + x.2.2.1.outflow x.2.2.2.1 v + 4 < W) :
    let ⟨n, m, G, cap, α, δ⟩ := x
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let piList := if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
      List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v else []
    let cVList := if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
      List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0 else []
    let zf : ℕ := if (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ ∃ e, cap e = 0) ∨
        ¬ (0 < α ∧ α ≤ 1 / 2) then 1 else 0
    ∃ env' steps,
      Exec [] W parseEdgeStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨env', [epFlat.toArray, piList.toArray, cVList.toArray, capList.toArray], [], []⟩ steps ∧
      steps ≤ 24 * (Code.encode (Value := ℕ) x).length + 60 ∧
      env' nN = n ∧ env' nM = m ∧
      env' nVCnt = G.vertexSet.toFinite.toFinset.card ∧
      env' nECnt = G.edgeSet.toFinite.toFinset.card ∧
      env' nEpA = 0 ∧ env' nPiA = 1 ∧ env' nCVA = 2 ∧ env' nCEA = 3 ∧
      env' nKN = optRatNum (alphaKappa α) ∧ env' nKD = optRatDen (alphaKappa α) ∧
      env' nZeroOpt = zf ∧
      env' nDSign = (if δ.num < 0 then 1 else 0) ∧ env' nDNum = δ.num.natAbs ∧ env' nDDen = δ.den := by
  rcases x with ⟨n, m, G, cap, α, δ⟩
  dsimp only at hdegW ⊢
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let aEnc := [if α.num < 0 then 1 else 0, α.num.natAbs, α.den]
  let dEnc := [if δ.num < 0 then 1 else 0, δ.num.natAbs, δ.den]
  have hcode : Code.encode (Value := ℕ) (⟨n, m, G, cap, α, δ⟩ : EdgeInput) =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (eCard :: capList) ++ aEnc ++ dEnc := code_edgeInput ⟨n, m, G, cap, α, δ⟩
  have hmem : ∀ a ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (eCard :: capList) ++ aEnc ++ dEnc, 2 * a + 4 < W := fun a ha => hvals a (hcode ▸ ha)
  have hlen_full : (Code.encode (Value := ℕ) (⟨n, m, G, cap, α, δ⟩ : EdgeInput)).length =
      2 + (vList.length + 1) + (eList.length + 1) + (epFlat.length + 1) +
      (capList.length + 1) + aEnc.length + dEnc.length := by
    rw [hcode]; simp only [List.length_append, List.length_cons, List.length_nil]
  have heSort := edgeSet_sort_length G
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have h2 : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) = fun _ => 2 := by
      funext _; rfl
    rw [h2, List.map_const', List.sum_replicate, smul_eq_mul, heSort]; ring
  have hvLen : vList.length = G.vertexSet.toFinite.toFinset.card := by simp [vList]
  have heLen : eList.length = eCard := by simp [eList, eCard]
  have hcapLen : capList.length = eCard := by dsimp only [capList]; rw [List.length_map, heSort]
  let tA := aEnc ++ dEnc
  let tCap := (eCard :: capList) ++ tA
  let tEp := (eCard :: epFlat) ++ tCap
  let tE := (eList.length :: eList) ++ tEp
  let tV := (vList.length :: vList) ++ tE
  have hin0 : Code.encode (Value := ℕ) (⟨n, m, G, cap, α, δ⟩ : EdgeInput) = n :: m :: tV := by
    rw [hcode]; simp [tV, tE, tEp, tCap, tA, List.append_assoc]
  let e0 := Env.empty.set nZeroOpt 0
  let e1 := e0.set nN n
  let e2 := e1.set nM m
  let e3 := e2.set nVCnt vList.length
  have s0 : Exec [] W (.setVar nZeroOpt (.lit 0)) ⟨Env.empty, [], n :: m :: tV, []⟩ ⟨e0, [], n :: m :: tV, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s1 : Exec [] W (.readIn nN) ⟨e0, [], n :: m :: tV, []⟩ ⟨e1, [], m :: tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem n (by simp); omega)
  have s2 : Exec [] W (.readIn nM) ⟨e1, [], m :: tV, []⟩ ⟨e2, [], tV, []⟩ 1 :=
    .readIn _ rfl (by have := hmem m (by simp); omega)
  have s3 : Exec [] W (.readIn nVCnt) ⟨e2, [], tV, []⟩ ⟨e3, [], vList ++ tE, []⟩ 1 :=
    .readIn _ rfl (by have := hmem vList.length (by simp); omega)
  obtain ⟨e4, k4, s4, hk4, hp4⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nVCnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := vList) (rest := tE) (st := ⟨e3, [], vList ++ tE, []⟩) h1W (by simp [e3]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e5 := e4.set nECnt eList.length
  have s5 : Exec [] W (.readIn nECnt) ⟨e4, [], tE, []⟩ ⟨e5, [], eList ++ tEp, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eList.length (by simp); omega)
  obtain ⟨e6, k6, s6, hk6, hp6⟩ := skipN_exec (procs := []) (W := W)
    (cntV := nECnt) (idxV := nIdx) (tmpV := nTmp) (by decide) (by decide) (by decide)
    (xs := eList) (rest := tEp) (st := ⟨e5, [], eList ++ tEp, []⟩) h1W (by simp [e5]) (by omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  let e7 := e6.set nECard1 eCard
  let e8 := e7.set nPos (eCard + eCard)
  have s7 : Exec [] W (.readIn nECard1) ⟨e6, [], tEp, []⟩ ⟨e7, [], epFlat ++ tCap, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eCard (by simp); omega)
  have s8 : Exec [] W (.setVar nPos (.bin .add (.var nECard1) (.var nECard1)))
      ⟨e7, [], epFlat ++ tCap, []⟩ ⟨e8, [], epFlat ++ tCap, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨e9, k9, s9, hk9, hEp9, hp9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nEpA) (lenV := nPos) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := tCap) (st := ⟨e8, [], epFlat ++ tCap, []⟩) h1W
    (by simp [e8, hepLen]; omega) (by omega) (by change 0 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  have h9_N : e9 nN = n := by
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nN ≠ nPos), Env.set_ne _ _ (by decide : nN ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nN ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2, e1]
  have h9_M : e9 nM = m := by
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nM ≠ nPos), Env.set_ne _ _ (by decide : nM ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nM ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2]
  have h9_VC : e9 nVCnt = G.vertexSet.toFinite.toFinset.card := by
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nVCnt ≠ nPos), Env.set_ne _ _ (by decide : nVCnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nVCnt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, hvLen]
  have h9_EC : e9 nECnt = eCard := by
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nECnt ≠ nPos), Env.set_ne _ _ (by decide : nECnt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp [e5, heLen]
  have h9_ZF : e9 nZeroOpt = 0 := by
    rw [hp9 _ (by decide) (by decide) (by decide)]; simp only [e8, e7, Env.set_ne _ _ (by decide : nZeroOpt ≠ nPos), Env.set_ne _ _ (by decide : nZeroOpt ≠ nECard1)]
    rw [hp6 _ (by decide) (by decide)]; simp only [e5, Env.set_ne _ _ (by decide : nZeroOpt ≠ nECnt)]
    rw [hp4 _ (by decide) (by decide)]; simp [e3, e2, e1, e0]
  have hfull_iff : (G.vertexSet.toFinite.toFinset.card = n ∧ eCard = m) ↔
      (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ) := by
    rw [set_eq_univ_iff_card_eq, set_eq_univ_iff_card_eq]
  have hnW : n < W := by have := hmem n (by simp); omega
  have hmW : m < W := by have := hmem m (by simp); omega
  let allocLen := if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then n else 0
  have hallocLen_le : allocLen ≤ vList.length := by
    dsimp only [allocLen]
    split_ifs with hVE
    · rw [hvLen, (set_eq_univ_iff_card_eq _).mp hVE.1]
    · exact Nat.zero_le _
  let e10 := e9.set nNPi allocLen
  have hfull_eval : evalExpr W e9 (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM))) =
      some (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 1 else 0) := by
    have hb : ∀ (p q : Prop) [Decidable p] [Decidable q],
        evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
      intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
    have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    simp only [evalExpr, h9_VC, h9_N, h9_EC, h9_M, hnW, hmW,
      show G.vertexSet.toFinite.toFinset.card < W by omega, show eCard < W by omega,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, heqB, hb]
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE, if_pos (hfull_iff.mpr hVE)]
    · rw [if_neg hVE, if_neg (mt hfull_iff.mp hVE)]
  have s10 : Exec [] W (.ifThenElse (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM)))
      (.setVar nNPi (.var nN)) (.setVar nNPi (.lit 0)))
      ⟨e9, [epFlat.toArray], tCap, []⟩ ⟨e10, [epFlat.toArray], tCap, []⟩ 2 := by
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE] at hfull_eval
      have hs : Exec [] W (.setVar nNPi (.var nN)) ⟨e9, [epFlat.toArray], tCap, []⟩
          ⟨e10, [epFlat.toArray], tCap, []⟩ 1 := by
        have h := Exec.setVar (procs := []) (W := W) (x := nNPi) (e := .var nN) (v := n)
          ⟨e9, [epFlat.toArray], tCap, []⟩ (by simp [evalExpr, h9_N, hnW])
        simpa [e10, allocLen, hVE] using h
      exact .ifTrue (v := 1) hfull_eval (by decide) hs
    · rw [if_neg hVE] at hfull_eval
      have hs : Exec [] W (.setVar nNPi (.lit 0)) ⟨e9, [epFlat.toArray], tCap, []⟩
          ⟨e10, [epFlat.toArray], tCap, []⟩ 1 := by
        have h := Exec.setVar (procs := []) (W := W) (x := nNPi) (e := .lit 0) (v := 0)
          ⟨e9, [epFlat.toArray], tCap, []⟩ (by simp [evalExpr, show 0 < W by omega])
        simpa [e10, allocLen, hVE] using h
      exact .ifFalse hfull_eval hs
  let e11 := e10.set nPiA 1
  let e12 := e11.set nCVA 2
  have s11 : Exec [] W (.alloc nPiA (.var nNPi) (.lit 0))
      ⟨e10, [epFlat.toArray], tCap, []⟩
      ⟨e11, [epFlat.toArray, Array.replicate allocLen 0], tCap, []⟩ (allocLen + 1) := by
    have h := Exec.alloc (procs := []) (W := W) (dst := nPiA) (lenE := .var nNPi) (initE := .lit 0)
      (len := allocLen) (init := 0) ⟨e10, [epFlat.toArray], tCap, []⟩
      (by simp [evalExpr, e10, show allocLen < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
    simpa [e11] using h
  have s12 : Exec [] W (.alloc nCVA (.var nNPi) (.lit 0))
      ⟨e11, [epFlat.toArray, Array.replicate allocLen 0], tCap, []⟩
      ⟨e12, [epFlat.toArray, Array.replicate allocLen 0, Array.replicate allocLen 0], tCap, []⟩ (allocLen + 1) := by
    have h := Exec.alloc (procs := []) (W := W) (dst := nCVA) (lenE := .var nNPi) (initE := .lit 0)
      (len := allocLen) (init := 0) ⟨e11, [epFlat.toArray, Array.replicate allocLen 0], tCap, []⟩
      (by simp [evalExpr, e11, e10, show allocLen < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
    simpa [e12] using h
  let e13 := e12.set nECard2 eCard
  have s13 : Exec [] W (.readIn nECard2)
      ⟨e12, [epFlat.toArray, Array.replicate allocLen 0, Array.replicate allocLen 0], tCap, []⟩
      ⟨e13, [epFlat.toArray, Array.replicate allocLen 0, Array.replicate allocLen 0], capList ++ tA, []⟩ 1 :=
    .readIn _ rfl (by have := hmem eCard (by simp); omega)
  obtain ⟨e14, k14, s14, hk14, hCE14, hp14⟩ := readArray_exec (procs := []) (W := W)
    (arrV := nCEA) (lenV := nECard2) (idxV := nIdx) (tmpV := nTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := capList) (rest := tA)
    (st := ⟨e13, [epFlat.toArray, Array.replicate allocLen 0, Array.replicate allocLen 0], capList ++ tA, []⟩)
    h1W (by simp [e13, hcapLen]) (by omega) (by change 3 < W; omega) rfl
    (fun a ha => by have := hmem a (by simp [ha]); omega)
  have h14_pres : ∀ z, z ≠ nCEA → z ≠ nIdx → z ≠ nTmp → z ≠ nECard2 → z ≠ nCVA → z ≠ nPiA → z ≠ nNPi →
      e14 z = e9 z := fun z h1 h2 h3 h4 h5 h6 h7 => by
    rw [hp14 z h1 h2 h3]; simp [e13, e12, e11, e10, Env.set_ne _ _ h4, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]
  have h14_VC : e14 nVCnt = G.vertexSet.toFinite.toFinset.card := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_VC
  have h14_EC : e14 nECnt = eCard := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_EC
  have h14_N : e14 nN = n := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_N
  have h14_M : e14 nM = m := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_M
  have h14_Ep : e14 nEpA = 0 := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEp9
  have h14_ZF : e14 nZeroOpt = 0 := (h14_pres _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9_ZF
  have h14_Pi : e14 nPiA = 1 := by rw [hp14 _ (by decide) (by decide) (by decide)]; simp [e13, e12, e11]
  have h14_CV : e14 nCVA = 2 := by rw [hp14 _ (by decide) (by decide) (by decide)]; simp [e13, e12]
  have h14_full_eval : evalExpr W e14 (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM))) =
      some (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 1 else 0) := by
    have hb : ∀ (p q : Prop) [Decidable p] [Decidable q],
        evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
      intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
    have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    simp only [evalExpr, h14_VC, h14_N, h14_EC, h14_M, hnW, hmW,
      show G.vertexSet.toFinite.toFinset.card < W by omega, show eCard < W by omega,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, heqB, hb]
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE, if_pos (hfull_iff.mpr hVE)]
    · rw [if_neg hVE, if_neg (mt hfull_iff.mp hVE)]
  let piFinal := if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
    List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v else []
  let cVFinal := if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
    List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0 else []
  have hcVArr_eq : Array.replicate allocLen 0 = cVFinal.toArray := by
    dsimp only [allocLen, cVFinal]
    split_ifs with hVE
    · apply Array.ext (by simp)
      intro i hi1 _; simp
    · rfl
  -- Degree-accumulation branch
  have hDegStep : ∃ e15 k15,
      Exec [] W (.ifThenElse (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM)))
        (.seq (.setVar nIdx (.lit 0))
          (.whileLoop (.bin .less (.var nIdx) (.var nM))
            (.seq (.load nVal (.var nCEA) (.var nIdx))
              (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
                (.seq (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
                  (.seq (.load nTail (.var nEpA) (.var nPos))
                    (.seq (.load nTmp (.var nPiA) (.var nTail))
                      (.seq (.store (.var nPiA) (.var nTail) (.bin .add (.var nTmp) (.var nVal)))
                        (.seq (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
                          (.seq (.load nHead (.var nEpA) (.var nPos))
                            (.seq (.load nTmp (.var nPiA) (.var nHead))
                              (.seq (.store (.var nPiA) (.var nHead) (.bin .add (.var nTmp) (.var nVal)))
                                (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))))))))))))))
        .skip)
        ⟨e14, [epFlat.toArray, Array.replicate allocLen 0, Array.replicate allocLen 0, capList.toArray], tA, []⟩
        ⟨e15, [epFlat.toArray, piFinal.toArray, cVFinal.toArray, capList.toArray], tA, []⟩ k15 ∧
      k15 ≤ 15 * eCard + 6 ∧
      e15 nZeroOpt = (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ ∃ e, cap e = 0 then 1 else 0) ∧
      (∀ z, z ≠ nIdx → z ≠ nVal → z ≠ nZeroOpt → z ≠ nPos → z ≠ nTail → z ≠ nHead → z ≠ nTmp → e15 z = e14 z) := by
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE] at h14_full_eval
      have hEu : G.edgeSet = Set.univ := hVE.2
      have hm_eq_eCard : m = eCard := ((set_eq_univ_iff_card_eq _).mp hEu).symm
      have halloc_n : allocLen = n := by simp [allocLen, hVE]
      have hpiF_eq : piFinal = List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v := by simp [piFinal, hVE]
      have hcV_eq : Array.replicate n 0 = cVFinal.toArray := by rw [← hcVArr_eq, halloc_n]
      rw [halloc_n, hpiF_eq]
      have hsortE := sort_edgeSet_univ G hEu
      have hcap_ofFn : capList = List.ofFn fun e : Fin m => cap ⟨e, hEu ▸ Set.mem_univ e⟩ := by
        dsimp only [capList]; rw [hsortE, List.map_ofFn]; rfl
      have hep_get : ∀ i (hi : i < m),
          epFlat[2 * i]'(by rw [hepLen, ← hm_eq_eCard]; omega) =
            (G.endpoints ⟨⟨i, hi⟩, hEu ▸ Set.mem_univ _⟩).1.val ∧
          epFlat[2 * i + 1]'(by rw [hepLen, ← hm_eq_eCard]; omega) =
            (G.endpoints ⟨⟨i, hi⟩, hEu ▸ Set.mem_univ _⟩).2.val := by
        intro i hi
        let pairs := List.ofFn fun e : Fin m =>
          ((G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩).1.val, (G.endpoints ⟨e, hEu ▸ Set.mem_univ e⟩).2.val)
        have hep_eq : epFlat = (pairs.map fun p => [p.1, p.2]).flatten := by
          dsimp only [epFlat, pairs]; rw [hsortE, List.map_ofFn, List.map_ofFn]; rfl
        have hlen_p : pairs.length = m := by simp [pairs]
        have hget := flat_pairs_get pairs i (by omega)
        constructor
        · have h1 := hget.1
          have h1' : (pairs[i]'(by omega)).1 = (G.endpoints ⟨⟨i, hi⟩, hEu ▸ Set.mem_univ _⟩).1.val := by simp [pairs]
          rw [← h1']; simpa only [hep_eq] using h1
        · have h2 := hget.2
          have h2' : (pairs[i]'(by omega)).2 = (G.endpoints ⟨⟨i, hi⟩, hEu ▸ Set.mem_univ _⟩).2.val := by simp [pairs]
          rw [← h2']; simpa only [hep_eq] using h2
      let eFin : Fin m → G.edgeSet := fun e => ⟨e, hEu ▸ Set.mem_univ e⟩
      let partialDeg : ℕ → Fin n → ℕ := fun r v =>
        ∑ e : Fin m, if e.val < r then
          (if (G.endpoints (eFin e)).1 = v then cap (eFin e) else 0) +
          (if (G.endpoints (eFin e)).2 = v then cap (eFin e) else 0)
        else 0
      let e14_0 := e14.set nIdx 0
      have sI0 : Exec [] W (.setVar nIdx (.lit 0))
          ⟨e14, [epFlat.toArray, Array.replicate n 0, cVFinal.toArray, capList.toArray], tA, []⟩
          ⟨e14_0, [epFlat.toArray, Array.replicate n 0, cVFinal.toArray, capList.toArray], tA, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hloop : ∀ (i : ℕ) (evc : Env) (arr : Array ℕ) (zf : ℕ)
          (hi : i ≤ m) (hsz : arr.size = n),
          (∀ (v : Fin n), arr[v.val]'(by omega) = partialDeg i v) →
          (zf = 0 ∨ zf = 1) →
          evc nM = m → evc nEpA = 0 → evc nPiA = 1 → evc nCEA = 3 →
          evc nIdx = i → evc nZeroOpt = zf →
          ∃ ev' k,
            Exec [] W (.whileLoop (.bin .less (.var nIdx) (.var nM))
              (.seq (.load nVal (.var nCEA) (.var nIdx))
                (.seq (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
                  (.seq (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
                    (.seq (.load nTail (.var nEpA) (.var nPos))
                      (.seq (.load nTmp (.var nPiA) (.var nTail))
                        (.seq (.store (.var nPiA) (.var nTail) (.bin .add (.var nTmp) (.var nVal)))
                          (.seq (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
                            (.seq (.load nHead (.var nEpA) (.var nPos))
                              (.seq (.load nTmp (.var nPiA) (.var nHead))
                                (.seq (.store (.var nPiA) (.var nHead) (.bin .add (.var nTmp) (.var nVal)))
                                  (.setVar nIdx (.bin .add (.var nIdx) (.lit 1))))))))))))))
              ⟨evc, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨ev', [epFlat.toArray, (List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v).toArray,
                cVFinal.toArray, capList.toArray], tA, []⟩ k ∧
            k ≤ 14 * (m - i) + 1 ∧
            ev' nZeroOpt = (if zf = 1 ∨ ∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0 then 1 else 0) ∧
            (∀ z, z ≠ nIdx → z ≠ nVal → z ≠ nZeroOpt → z ≠ nPos → z ≠ nTail → z ≠ nHead → z ≠ nTmp → ev' z = evc z) := by
        intro i
        induction hrem : m - i generalizing i with
        | zero =>
          intro evc arr zf hi hsz hagree hzf01 hMe _ _ _ hie hzfe
          have hi' : i = m := by omega
          have harr : arr = (List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v).toArray := by
            apply Array.ext (by simp [hsz])
            intro j hj1 _
            have hj : j < n := by omega
            have h1 := hagree ⟨j, hj⟩
            simp only [hi'] at h1
            rw [h1]; dsimp only [partialDeg]; rw [partialDeg_full G hEu cap ⟨j, hj⟩]; simp [hj]
          rw [harr]
          refine ⟨evc, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', hmW, h1W]),
            by omega, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
          have hno : ¬ ∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0 := by rintro ⟨e, he, _⟩; omega
          simp only [hno, or_false]
          rcases hzf01 with rfl | rfl <;> simp [hzfe]
        | succ d ih =>
          intro evc arr zf hi hsz hagree hzf01 hMe hEpe hPie hCEe hie hzfe
          have hi_lt : i < m := by omega
          let ei := eFin ⟨i, hi_lt⟩
          let ci := cap ei
          let ti := (G.endpoints ei).1
          let hiV := (G.endpoints ei).2
          have hci_W : ci < W := by
            have h1 : ci ∈ capList := by rw [hcap_ofFn]; exact List.mem_ofFn.mpr ⟨⟨i, hi_lt⟩, rfl⟩
            have := hmem ci (by simp [h1]); omega
          have hhc : evalExpr W evc (.bin .less (.var nIdx) (.var nM)) = some 1 := by
            simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, hmW, h1W, hi_lt]
          let b1 := evc.set nVal ci
          let zf' := if ci = 0 then 1 else zf
          let b2 := b1.set nZeroOpt zf'
          let b3 := b2.set nPos (i + i)
          let b4 := b3.set nTail ti.val
          let oldT := partialDeg i ti
          let b5 := b4.set nTmp oldT
          let arr1 := arr.set ti.val (oldT + ci) (by omega)
          let b6 := b5.set nPos (i + i + 1)
          let b7 := b6.set nHead hiV.val
          let oldH := if hiV = ti then oldT + ci else partialDeg i hiV
          let b8 := b7.set nTmp oldH
          let arr2 := arr1.set hiV.val (oldH + ci) (by simp [arr1, hsz])
          let b9 := b8.set nIdx (i + 1)
          have hOldT_le : oldT + ci < W := by
            have hstep := partialDeg_step G hEu cap i hi_lt ti
            have hle := partialDeg_le_total G hEu cap (i + 1) ti
            have hW_ti := hdegW ti
            dsimp only [oldT, ci, ti, ei, partialDeg, eFin] at hstep hle hW_ti ⊢
            rw [if_pos rfl] at hstep
            omega
          have hOldH_le : oldH + ci < W := by
            have hstep := partialDeg_step G hEu cap i hi_lt hiV
            have hle := partialDeg_le_total G hEu cap (i + 1) hiV
            have hW_hi := hdegW hiV
            dsimp only [oldH, oldT, ci, ti, hiV, ei, partialDeg, eFin] at hstep hle hW_hi ⊢
            by_cases hht : (G.endpoints ⟨⟨i, hi_lt⟩, hEu ▸ Set.mem_univ _⟩).2 =
                (G.endpoints ⟨⟨i, hi_lt⟩, hEu ▸ Set.mem_univ _⟩).1
            · rw [if_pos hht, ← hht]; rw [if_pos hht.symm, if_pos rfl] at hstep; omega
            · rw [if_neg hht]; rw [if_neg (Ne.symm hht), if_pos rfl] at hstep; omega
          have t1 : Exec [] W (.load nVal (.var nCEA) (.var nIdx))
              ⟨evc, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b1, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have hg : capList.toArray[i]'(by simp [hcap_ofFn, hi_lt]) = ci := by
              change capList[i]'(by rw [hcap_ofFn]; simp [hi_lt]) = ci
              simp [hcap_ofFn, ci, ei, eFin]
            have h := Exec.load (procs := []) (W := W) (dst := nVal) (blkE := .var nCEA) (idxE := .var nIdx)
              (b := 3) (idx := i) (a := capList.toArray)
              ⟨evc, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, hCEe, h3W]) (by simp [evalExpr, hie, show i < W by omega])
              (by simp) (by simp [hcap_ofFn, hi_lt]) (by rw [hg]; exact hci_W)
            simpa [b1, hg] using h
          have t2 : Exec [] W (.ifThenElse (.bin .eq (.var nVal) (.lit 0)) (.setVar nZeroOpt (.lit 1)) .skip)
              ⟨b1, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b2, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 2 := by
            by_cases hci0 : ci = 0
            · have hs : Exec [] W (.setVar nZeroOpt (.lit 1))
                  ⟨b1, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
                  ⟨b2, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
                have h := Exec.setVar (procs := []) (W := W) (x := nZeroOpt) (e := .lit 1) (v := 1)
                  ⟨b1, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ (by simp [evalExpr, h1W])
                simpa [b2, zf', hci0] using h
              exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b1, hci0, show 0 < W by omega, h1W]) (by decide) hs
            · have hb2_eq : b2 = b1 := by
                funext z; by_cases hz : z = nZeroOpt
                · subst hz; simp [b2, b1, zf', hci0, hzfe]
                · simp [b2, Env.set_ne _ _ hz]
              rw [hb2_eq]
              exact .ifFalse (by simp [evalExpr, evalBinOp, b1, hci0, hci_W, show 0 < W by omega, h1W]) (.skip _)
          have t3 : Exec [] W (.setVar nPos (.bin .add (.var nIdx) (.var nIdx)))
              ⟨b2, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b3, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 1 :=
            .setVar _ (by
              have h2mW : 2 * m + 4 < W := hmem m (by simp)
              simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, show i + i < W by omega])
          have t4 : Exec [] W (.load nTail (.var nEpA) (.var nPos))
              ⟨b3, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b4, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have hg : epFlat.toArray[i + i]'(by simp [hepLen, ← hm_eq_eCard]; omega) = ti.val := by
              change epFlat[i + i]'(by rw [hepLen, ← hm_eq_eCard]; omega) = ti.val
              have hget := (hep_get i hi_lt).1
              have hcongr : ∀ a b (ha : a < epFlat.length) (hb : b < epFlat.length), a = b → epFlat[a]'ha = epFlat[b]'hb :=
                fun _ _ _ _ h => by subst h; rfl
              exact (hcongr _ _ _ _ (by omega)).trans hget
            have h := Exec.load (procs := []) (W := W) (dst := nTail) (blkE := .var nEpA) (idxE := .var nPos)
              (b := 0) (idx := i + i) (a := epFlat.toArray)
              ⟨b3, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b3, b2, b1, hEpe, show 0 < W by omega])
              (by simp [evalExpr, b3, show i + i < W by have := hmem m (by simp); omega])
              (by simp) (by simp [hepLen, ← hm_eq_eCard]; omega) (by rw [hg]; exact lt_trans ti.isLt hnW)
            simpa [b4, hg] using h
          have t5 : Exec [] W (.load nTmp (.var nPiA) (.var nTail))
              ⟨b4, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b5, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have hg : arr[ti.val]'(by omega) = oldT := hagree ti
            have h := Exec.load (procs := []) (W := W) (dst := nTmp) (blkE := .var nPiA) (idxE := .var nTail)
              (b := 1) (idx := ti.val) (a := arr)
              ⟨b4, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b4, b3, b2, b1, hPie, h1W])
              (by simp [evalExpr, b4, lt_trans ti.isLt hnW])
              (by simp) (by omega) (by rw [hg]; omega)
            simpa [b5, hg] using h
          have t6 : Exec [] W (.store (.var nPiA) (.var nTail) (.bin .add (.var nTmp) (.var nVal)))
              ⟨b5, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b5, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have h := Exec.store (procs := []) (W := W) (blkE := .var nPiA) (idxE := .var nTail)
              (valE := .bin .add (.var nTmp) (.var nVal)) (b := 1) (idx := ti.val) (v := oldT + ci) (a := arr)
              ⟨b5, [epFlat.toArray, arr, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b5, b4, b3, b2, b1, hPie, h1W])
              (by simp [evalExpr, b5, b4, lt_trans ti.isLt hnW])
              (by simp [evalExpr, evalBinOp, b5, b4, b3, b2, b1, show oldT < W by omega, hci_W, hOldT_le])
              (by simp) (by omega)
            simpa [arr1] using h
          have t7 : Exec [] W (.setVar nPos (.bin .add (.var nPos) (.lit 1)))
              ⟨b5, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b6, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, b5, b4, b3, h1W, show i + i < W by omega, show i + i + 1 < W by omega])
          have t8 : Exec [] W (.load nHead (.var nEpA) (.var nPos))
              ⟨b6, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b7, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have hg : epFlat.toArray[i + i + 1]'(by simp [hepLen, ← hm_eq_eCard]; omega) = hiV.val := by
              change epFlat[i + i + 1]'(by rw [hepLen, ← hm_eq_eCard]; omega) = hiV.val
              have hget := (hep_get i hi_lt).2
              have hcongr : ∀ a b (ha : a < epFlat.length) (hb : b < epFlat.length), a = b → epFlat[a]'ha = epFlat[b]'hb :=
                fun _ _ _ _ h => by subst h; rfl
              exact (hcongr _ _ _ _ (by omega)).trans hget
            have h := Exec.load (procs := []) (W := W) (dst := nHead) (blkE := .var nEpA) (idxE := .var nPos)
              (b := 0) (idx := i + i + 1) (a := epFlat.toArray)
              ⟨b6, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b6, b5, b4, b3, b2, b1, hEpe, show 0 < W by omega])
              (by simp [evalExpr, b6, show i + i + 1 < W by omega])
              (by simp) (by simp [hepLen, ← hm_eq_eCard]; omega) (by rw [hg]; exact lt_trans hiV.isLt hnW)
            simpa [b7, hg] using h
          have hArr1_hi : arr1[hiV.val]'(by simp [arr1, hsz]) = oldH := by
            dsimp only [arr1, oldH]
            by_cases hht : hiV = ti
            · rw [if_pos hht]; simp [hht]
            · rw [if_neg hht, Array.getElem_set]
              have hne : ti.val ≠ hiV.val := fun h => hht (Fin.ext h.symm)
              simp [hne, hagree hiV]
          have t9 : Exec [] W (.load nTmp (.var nPiA) (.var nHead))
              ⟨b7, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b8, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := nTmp) (blkE := .var nPiA) (idxE := .var nHead)
              (b := 1) (idx := hiV.val) (a := arr1)
              ⟨b7, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b7, b6, b5, b4, b3, b2, b1, hPie, h1W])
              (by simp [evalExpr, b7, lt_trans hiV.isLt hnW])
              (by simp) (by simp [arr1, hsz]) (by rw [hArr1_hi]; omega)
            simpa [b8, hArr1_hi] using h
          have t10 : Exec [] W (.store (.var nPiA) (.var nHead) (.bin .add (.var nTmp) (.var nVal)))
              ⟨b8, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b8, [epFlat.toArray, arr2, cVFinal.toArray, capList.toArray], tA, []⟩ 1 := by
            have h := Exec.store (procs := []) (W := W) (blkE := .var nPiA) (idxE := .var nHead)
              (valE := .bin .add (.var nTmp) (.var nVal)) (b := 1) (idx := hiV.val) (v := oldH + ci) (a := arr1)
              ⟨b8, [epFlat.toArray, arr1, cVFinal.toArray, capList.toArray], tA, []⟩
              (by simp [evalExpr, b8, b7, b6, b5, b4, b3, b2, b1, hPie, h1W])
              (by simp [evalExpr, b8, b7, lt_trans hiV.isLt hnW])
              (by simp [evalExpr, evalBinOp, b8, b7, b6, b5, b4, b3, b2, b1, show oldH < W by omega, hci_W, hOldH_le])
              (by simp) (by simp [arr1, hsz])
            simpa [arr2] using h
          have t11 : Exec [] W (.setVar nIdx (.bin .add (.var nIdx) (.lit 1)))
              ⟨b8, [epFlat.toArray, arr2, cVFinal.toArray, capList.toArray], tA, []⟩
              ⟨b9, [epFlat.toArray, arr2, cVFinal.toArray, capList.toArray], tA, []⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, b8, b7, b6, b5, b4, b3, b2, b1, hie,
              show i < W by omega, h1W, show i + 1 < W by omega])
          have hagree2 : ∀ v : Fin n, arr2[v.val]'(by simp [arr2, arr1, hsz]) = partialDeg (i + 1) v := by
            intro v
            have hstep := partialDeg_step G hEu cap i hi_lt v
            dsimp only at hstep
            dsimp only [partialDeg, eFin]
            rw [hstep]
            dsimp only [arr2, arr1, oldH, oldT, partialDeg, eFin]
            by_cases hvh : v = hiV
            · subst hvh
              simp only [Array.getElem_set_self, ↓reduceIte]
              by_cases hht : hiV = ti
              · rw [if_pos hht, ← hht]
                dsimp only [ti, hiV, ci, ei, eFin] at hht ⊢
                rw [if_pos hht.symm, if_pos rfl]
              · rw [if_neg hht]
                dsimp only [ti, hiV, ci, ei, eFin] at hht ⊢
                rw [if_neg (Ne.symm hht), if_pos rfl, Nat.add_zero]
            · rw [Array.getElem_set]
              have hneH : hiV.val ≠ v.val := fun h => hvh (Fin.ext h.symm)
              rw [if_neg hneH, if_neg (Ne.symm hvh), Nat.add_zero]
              by_cases hvt : v = ti
              · subst hvt; simp [ti, ci, ei, eFin]
              · rw [Array.getElem_set]
                have hneT : ti.val ≠ v.val := fun h => hvt (Fin.ext h.symm)
                rw [if_neg hneT, if_neg (Ne.symm hvt), Nat.add_zero]
                exact hagree v
          obtain ⟨ev', k', hrec, hk', hzf', hp'⟩ := ih (i + 1) (by omega) b9 arr2 zf' (by omega)
            (by simp [arr2, arr1, hsz]) hagree2
            (by dsimp only [zf']; split_ifs <;> [exact Or.inr rfl; exact hzf01])
            (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hMe])
            (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hEpe])
            (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hPie])
            (by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hCEe])
            (by simp [b9]) (by simp [b9, b8, b7, b6, b5, b4, b3, b2])
          refine ⟨ev', _, .whileTrue (v := 1) hhc (by decide)
            (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 (.seq t8 (.seq t9 (.seq t10 t11)))))))))) hrec,
            by omega, ?_, fun z h1 h2 h3 h4 h5 h6 h7 => by
              rw [hp' z h1 h2 h3 h4 h5 h6 h7]
              simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, Env.set_ne _ _ h3,
                Env.set_ne _ _ h4, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]⟩
          rw [hzf']
          have hex_iff : (∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0) ↔
              (ci = 0 ∨ ∃ e : Fin m, i + 1 ≤ e.val ∧ cap (eFin e) = 0) := by
            constructor
            · rintro ⟨e, he, h0⟩
              by_cases hei : e.val = i
              · left; have : e = ⟨i, hi_lt⟩ := Fin.ext hei; dsimp only [ci, ei]; rw [← this]; exact h0
              · right; exact ⟨e, by omega, h0⟩
            · rintro (h0 | ⟨e, he, h0⟩)
              · exact ⟨⟨i, hi_lt⟩, le_rfl, h0⟩
              · exact ⟨e, by omega, h0⟩
          by_cases hci0 : ci = 0
          · have hL : zf' = 1 ∨ ∃ e : Fin m, i + 1 ≤ e.val ∧ cap (eFin e) = 0 := Or.inl (by simp [zf', hci0])
            have hR : zf = 1 ∨ ∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0 := Or.inr (hex_iff.mpr (Or.inl hci0))
            rw [if_pos hL, if_pos hR]
          · have hzf'_eq : zf' = zf := by simp [zf', hci0]
            rw [hzf'_eq]
            by_cases hL : zf = 1 ∨ ∃ e : Fin m, i + 1 ≤ e.val ∧ cap (eFin e) = 0
            · have hR : zf = 1 ∨ ∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0 :=
                hL.elim Or.inl (fun h => Or.inr (hex_iff.mpr (Or.inr h)))
              rw [if_pos hL, if_pos hR]
            · have hR : ¬ (zf = 1 ∨ ∃ e : Fin m, i ≤ e.val ∧ cap (eFin e) = 0) := fun hr => hL <|
                hr.elim Or.inl fun hex => Or.inr ((hex_iff.mp hex).elim (fun h0 => absurd h0 hci0) id)
              rw [if_neg hL, if_neg hR]
      obtain ⟨e15, kL, sL, hkL, hzf15, hpL⟩ := hloop 0 e14_0 (Array.replicate n 0) 0 (Nat.zero_le _)
        (by simp) (fun v => by simp [partialDeg]) (Or.inl rfl)
        (by simp [e14_0, h14_M]) (by simp [e14_0, h14_Ep]) (by simp [e14_0, h14_Pi])
        (by simp [e14_0, hCE14]) (by simp [e14_0]) (by simp [e14_0, h14_ZF])
      simp only [Nat.sub_zero, Nat.zero_le, true_and, zero_ne_one, false_or] at hkL hzf15
      have hex_eq : (∃ e : Fin m, cap (eFin e) = 0) ↔ (∃ e : G.edgeSet, cap e = 0) :=
        ⟨fun ⟨e, h⟩ => ⟨eFin e, h⟩, fun ⟨e, h⟩ => ⟨e.1, h⟩⟩
      refine ⟨e15, 1 + kL + 1, ?_, by omega, ?_,
        fun z h1 h2 h3 h4 h5 h6 h7 => by rw [hpL z h1 h2 h3 h4 h5 h6 h7]; simp [e14_0, Env.set_ne _ _ h1]⟩
      · have hExec := Exec.ifTrue (f := .skip) (v := 1) h14_full_eval (by decide) (.seq sI0 sL)
        simpa only [← hcV_eq] using hExec
      · rw [hzf15]
        by_cases hex : ∃ e : G.edgeSet, cap e = 0
        · rw [if_pos (hex_eq.mpr hex), if_pos ⟨hVE.1, hVE.2, hex⟩]
        · rw [if_neg (mt hex_eq.mp hex), if_neg (fun h => hex h.2.2)]
    · rw [if_neg hVE] at h14_full_eval
      have halloc0 : allocLen = 0 := by simp [allocLen, hVE]
      have hpi0 : piFinal = [] := by simp [piFinal, hVE]
      have hcV0 : cVFinal = [] := by simp [cVFinal, hVE]
      have hrep0 : Array.replicate 0 0 = ([] : List ℕ).toArray := rfl
      rw [halloc0, hpi0, hcV0, hrep0]
      refine ⟨e14, 2, .ifFalse h14_full_eval (.skip _), by omega, ?_, fun _ _ _ _ _ _ _ _ => rfl⟩
      rw [h14_ZF, if_neg (fun h => hVE ⟨h.1, h.2.1⟩)]
  obtain ⟨e15, k15, s15, hk15, h15_ZF, hp15⟩ := hDegStep
  let hp := [epFlat.toArray, piFinal.toArray, cVFinal.toArray, capList.toArray]
  obtain ⟨e16, k16, s16, hk16, h16_KN, h16_KD, h16_ZF, hp16⟩ := readAlphaKappaStmt_exec (W := W) α e15 hp dEnc [] h1W
    (by have := hmem α.num.natAbs (by simp [aEnc]); omega)
    (by have := hmem α.den (by simp [aEnc]); omega)
    (by rw [h15_ZF]; split_ifs <;> simp)
  let dSgn := if δ.num < 0 then 1 else 0
  have hdSgnW : dSgn < W := by dsimp only [dSgn]; split_ifs <;> omega
  have hdNumW : δ.num.natAbs < W := by have := hmem δ.num.natAbs (by simp [dEnc]); omega
  have hdDenW : δ.den < W := by have := hmem δ.den (by simp [dEnc]); omega
  let e17 := e16.set nDSign dSgn
  let e18 := e17.set nDNum δ.num.natAbs
  let e19 := e18.set nDDen δ.den
  have s17 : Exec [] W (.readIn nDSign) ⟨e16, hp, dEnc, []⟩ ⟨e17, hp, [δ.num.natAbs, δ.den], []⟩ 1 :=
    .readIn _ rfl hdSgnW
  have s18 : Exec [] W (.readIn nDNum) ⟨e17, hp, [δ.num.natAbs, δ.den], []⟩ ⟨e18, hp, [δ.den], []⟩ 1 :=
    .readIn _ rfl hdNumW
  have s19 : Exec [] W (.readIn nDDen) ⟨e18, hp, [δ.den], []⟩ ⟨e19, hp, [], []⟩ 1 :=
    .readIn _ rfl hdDenW
  have hpres : ∀ z, z ≠ nTmp → z ≠ nKN → z ≠ nKD → z ≠ nZeroOpt →
      z ≠ nDSign → z ≠ nDNum → z ≠ nDDen → z ≠ nIdx → z ≠ nVal → z ≠ nPos → z ≠ nTail → z ≠ nHead →
      e19 z = e14 z := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    simp only [e19, e18, e17, Env.set_ne _ _ h5, Env.set_ne _ _ h6, Env.set_ne _ _ h7]
    rw [hp16 z h1 h2 h3 h4]
    exact hp15 z h8 h9 h4 h10 h11 h12 h1
  have hzf_final : e19 nZeroOpt =
      if (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ ∃ e, cap e = 0) ∨ ¬ (0 < α ∧ α ≤ 1 / 2) then 1 else 0 := by
    simp only [e19, e18, e17, Env.set_ne _ _ (by decide : nZeroOpt ≠ nDDen),
      Env.set_ne _ _ (by decide : nZeroOpt ≠ nDNum), Env.set_ne _ _ (by decide : nZeroOpt ≠ nDSign),
      h16_ZF, h15_ZF]
    by_cases h1 : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ ∃ e, cap e = 0 <;>
      by_cases h2 : 0 < α ∧ α ≤ 1 / 2 <;> simp [h1, h2]
  rw [hin0]
  refine ⟨e19, _, .seq s0 (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7
    (.seq s8 (.seq s9 (.seq s10 (.seq s11 (.seq s12 (.seq s13 (.seq s14 (.seq s15 (.seq s16
      (.seq s17 (.seq s18 s19)))))))))))))))))),
    by rw [← hin0]; omega,
    (hpres nN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_N,
    (hpres nM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_M,
    (hpres nVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_VC,
    (hpres nECnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_EC,
    (hpres nEpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_Ep,
    (hpres nPiA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_Pi,
    (hpres nCVA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14_CV,
    (hpres nCEA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCE14,
    by simp [e19, e18, e17, h16_KN], by simp [e19, e18, e17, h16_KD], hzf_final,
    by simp [e19, e18, e17, dSgn], by simp [e19, e18], by simp [e19]⟩

def preEdgeProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 40
  main :=
    .seq parseEdgeStmt
      (.ifThenElse (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM)))
        (cutTailStmt bits)
        (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))))

theorem preEdgeProg_wf (bits : Budget) : (preEdgeProg bits).wf := by
  refine ⟨?_, ?_, by simp [preEdgeProg]⟩
  · change max parseEdgeStmt.maxVar
      (max (max (max (nVCnt + 1) (nN + 1)) (max (nECnt + 1) (nM + 1)))
        (max (cutTailStmt bits).maxVar
          (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))).maxVar)) ≤ 40
    exact max_le parseEdgeStmt_maxVar
      (max_le (by decide) (max_le (cutTailStmt_maxVar bits) (writeLitList_maxVar' _)))
  · exact ⟨parseEdgeStmt_wf, cutTailStmt_wf bits, writeLitList_wf [] _⟩

noncomputable def WPreEdge (bits : Budget) (x : EdgeInput) : ℕ :=
  let M := inputMetric x
  let B := 2 * M * M + M + 2
  max (bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree + 40) ((B + 4) ^ 6 + 200)

theorem WPreEdge_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : EdgeInput, WPreEdge bits x ≤ C * (inputMetric x + 2) ^ d := by
  let d := max (2 * bits.degree + 2) 12
  refine ⟨bits.factor * 16 * 32 ^ bits.degree + 8 ^ 6 + 300, d, fun x => ?_⟩
  set M := inputMetric x
  set B := 2 * M * M + M + 2
  have hB_le : B ≤ 3 * (M + 2) ^ 2 := by
    dsimp only [B]; rw [sq]; nlinarith
  have hB4 : 4 * B + 4 ≤ 16 * (M + 2) ^ 2 := by
    have : 1 ≤ (M + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hB8 : 8 * B + 16 ≤ 32 * (M + 2) ^ 2 := by
    have : 4 ≤ (M + 2) ^ 2 := by rw [sq]; nlinarith
    omega
  have hBadd : B + 4 ≤ 8 * (M + 2) ^ 2 := by
    have : 4 ≤ (M + 2) ^ 2 := by rw [sq]; nlinarith
    omega
  have hpow : (8 * B + 16) ^ bits.degree ≤ 32 ^ bits.degree * (M + 2) ^ (2 * bits.degree) := by
    calc (8 * B + 16) ^ bits.degree ≤ (32 * (M + 2) ^ 2) ^ bits.degree := Nat.pow_le_pow_left hB8 _
      _ = 32 ^ bits.degree * ((M + 2) ^ 2) ^ bits.degree := Nat.mul_pow _ _ _
      _ = 32 ^ bits.degree * (M + 2) ^ (2 * bits.degree) := by rw [← pow_mul]
  have hterm1 : bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree ≤
      (bits.factor * 16 * 32 ^ bits.degree) * (M + 2) ^ d := by
    have hdp : (M + 2) ^ (2 * bits.degree + 2) ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    calc bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree
        ≤ bits.factor * (16 * (M + 2) ^ 2) * (32 ^ bits.degree * (M + 2) ^ (2 * bits.degree)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hB4) hpow
      _ = (bits.factor * 16 * 32 ^ bits.degree) * ((M + 2) ^ (2 * bits.degree) * (M + 2) ^ 2) := by ring
      _ = (bits.factor * 16 * 32 ^ bits.degree) * (M + 2) ^ (2 * bits.degree + 2) := by rw [← pow_add]
      _ ≤ (bits.factor * 16 * 32 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hterm2 : (B + 4) ^ 6 ≤ 8 ^ 6 * (M + 2) ^ d := by
    have hdp : (M + 2) ^ 12 ≤ (M + 2) ^ d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc (B + 4) ^ 6 ≤ (8 * (M + 2) ^ 2) ^ 6 := Nat.pow_le_pow_left hBadd 6
      _ = 8 ^ 6 * ((M + 2) ^ 2) ^ 6 := Nat.mul_pow _ _ _
      _ = 8 ^ 6 * (M + 2) ^ 12 := by rw [← pow_mul]
      _ ≤ 8 ^ 6 * (M + 2) ^ d := Nat.mul_le_mul_left _ hdp
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hdist : (bits.factor * 16 * 32 ^ bits.degree + 8 ^ 6 + 300) * (M + 2) ^ d =
      (bits.factor * 16 * 32 ^ bits.degree) * (M + 2) ^ d + 8 ^ 6 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max (bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree + 40) ((B + 4) ^ 6 + 200) ≤ _
  omega

set_option maxHeartbeats 800000 in
theorem preEdgeProg_exec (bits : Budget) (x : EdgeInput) :
    ∃ st steps,
      Exec (preEdgeProg bits).procs (WPreEdge bits x) (preEdgeProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (110 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ)
        (nativeCutBitsOf bits (toNativeEdge x),
          (nativeCutMetaOf (toNativeEdge x), nativeCutInnerInOf (toNativeEdge x))) := by
  classical
  rcases x with ⟨n, m, G, cap, α, δ⟩
  set x : EdgeInput := ⟨n, m, G, cap, α, δ⟩
  set M := inputMetric x
  set B := 2 * M * M + M + 2
  set W := WPreEdge bits x
  have hB_pow : ∀ p, p ≤ 6 → (B + 4) ^ p + 200 ≤ W := fun p hp =>
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hp) 200) (le_max_right _ _)
  have hW_bits : bits.factor * (4 * B + 4) * (8 * B + 16) ^ bits.degree + 40 ≤ W := le_max_left _ _
  have hlen_M : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hmem_M : ∀ a ∈ Code.encode (Value := ℕ) x, a ≤ M := fun a ha => le_inputMetric x ha
  have hMB : M ≤ B := by dsimp only [B]; omega
  have hW_lin : 16 * B + 116 < W := by
    have h4 := hB_pow 4 (by decide)
    have : (B + 4) ^ 4 = B ^ 4 + 16 * B ^ 3 + 96 * B ^ 2 + 256 * B + 256 := by ring
    omega
  have hc := code_edgeInput x
  have hnM : n ≤ M := hmem_M n (by dsimp only [x] at hc; rw [hc]; simp)
  have hmM : m ≤ M := hmem_M m (by dsimp only [x] at hc; rw [hc]; simp)
  have hcapM : ∀ e, cap e ≤ M := fun e => by
    apply hmem_M (cap e)
    dsimp only [x] at hc; rw [hc]
    simp only [List.mem_append, List.mem_cons, List.mem_map]
    left; left; right; right
    exact ⟨e, (Finset.mem_sort _).mpr (by simp), rfl⟩
  have hdegB : ∀ v, G.inflow cap v + G.outflow cap v ≤ B := fun v => by
    have h1 := degCap_le_two_mul_m_mul G cap M hcapM v
    have h2 : 2 * m * M ≤ 2 * M * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 hmM)
    dsimp only [B]; omega
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF, hPDS, hPDN, hPDD⟩ :=
    parseEdgeStmt_exec (W := W) x (by omega) (fun a ha => by have := hmem_M a ha; omega)
      (fun v => by have := hdegB v; dsimp only [x]; omega)
  have h1W : 1 < W := by omega
  have hfull_iff : (G.vertexSet.toFinite.toFinset.card = n ∧ G.edgeSet.toFinite.toFinset.card = m) ↔
      (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ) := by
    rw [set_eq_univ_iff_card_eq, set_eq_univ_iff_card_eq]
  have hfull_eval : evalExpr W evP (.bin .and (.bin .eq (.var nVCnt) (.var nN)) (.bin .eq (.var nECnt) (.var nM))) =
      some (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 1 else 0) := by
    have hb : ∀ (p q : Prop) [Decidable p] [Decidable q],
        evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
      intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
    have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
      simp [evalBinOp, h1W, show 0 < W by omega]
    have hvC_le : G.vertexSet.toFinite.toFinset.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have heC_le : G.edgeSet.toFinite.toFinset.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    simp only [evalExpr, hPVC, hPN, hPEC, hPM, show n < W by omega, show m < W by omega,
      show G.vertexSet.toFinite.toFinset.card < W by omega, show G.edgeSet.toFinite.toFinset.card < W by omega,
      ↓reduceIte, Option.bind_eq_bind, Option.bind_some, heqB, hb]
    by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
    · rw [if_pos hVE, if_pos (hfull_iff.mpr hVE)]
    · rw [if_neg hVE, if_neg (mt hfull_iff.mp hVE)]
  have hlen_ge : 8 ≤ (Code.encode (Value := ℕ) x).length := by
    dsimp only [x] at hc; rw [hc]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
  · rw [if_pos hVE] at hfull_eval
    have hdnB : δ.num.natAbs ≤ B := (hmem_M δ.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp)).trans hMB
    have hddB : δ.den ≤ B := (hmem_M δ.den (by dsimp only [x] at hc; rw [hc]; simp)).trans hMB
    have hαnM : α.num.natAbs ≤ M := hmem_M α.num.natAbs (by dsimp only [x] at hc; rw [hc]; simp)
    have hαdM : α.den ≤ M := hmem_M α.den (by dsimp only [x] at hc; rw [hc]; simp)
    have hwB : (List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v).foldr max 0 ≤ B :=
      foldr_max_le_all fun a ha => by rcases List.mem_ofFn.mp ha with ⟨v, rfl⟩; exact hdegB v
    have hcvB : (List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0).foldr max 0 ≤ B :=
      foldr_max_le_all fun a ha => by rcases List.mem_ofFn.mp ha with ⟨_, rfl⟩; exact Nat.zero_le B
    have hceB : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (some (cap e)).getD 0).foldr max 0 ≤ B :=
      foldr_max_le_all fun a ha => by rcases List.mem_map.mp ha with ⟨e, _, rfl⟩; exact (hcapM e).trans hMB
    have hκB : optRatMax (alphaKappa α) ≤ B + 1 := by
      unfold alphaKappa; split_ifs with h
      · rw [optRatMax, (rat_inv_num_den h.1).1, (rat_inv_num_den h.1).2]; omega
      · simp [optRatMax]
    have hlogB : isValidNativeCut (toNativeEdge x) = true →
        Nat.clog 2 (2 * (2 + n + m + nativeU 1 G (fun v => G.inflow cap v + G.outflow cap v)
          (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ)) ≤
          2 * TDMachine.logInputSize x + 10 := by
      intro _
      set U := nativeU 1 G (fun v => G.inflow cap v + G.outflow cap v) (fun _ => none) (fun e => some (cap e)) (alphaKappa α) δ
      have hU_B : U ≤ B + 2 := by
        have hkn : optRatNum (alphaKappa α) ≤ B := by rw [optRatNum_alphaKappa]; split_ifs <;> omega
        have hkd : optRatDen (alphaKappa α) ≤ B := by rw [optRatDen_alphaKappa]; split_ifs <;> omega
        dsimp only [U, nativeU]; omega
      change Nat.clog 2 (2 * (2 + n + m + U)) ≤ 2 * (Nat.log 2 M + 1) + 10
      have hM_lt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have h1 : 2 * (2 + n + m + U) ≤ 16 * (M + 1) ^ 2 := by
        have hsq : (M + 1) ^ 2 = M * M + 2 * M + 1 := by ring
        have h2M : 2 * M * M = 2 * (M * M) := by ring
        dsimp only [B] at hU_B; omega
      have h2 : (M + 1) ^ 2 ≤ (2 ^ (Nat.log 2 M + 1)) ^ 2 := Nat.pow_le_pow_left hM_lt 2
      have h3 : 16 * (2 ^ (Nat.log 2 M + 1)) ^ 2 = 2 ^ (2 * (Nat.log 2 M + 1) + 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add]; congr 1; ring
      have h4 : 2 ^ (2 * (Nat.log 2 M + 1) + 4) ≤ 2 ^ (2 * (Nat.log 2 M + 1) + 10) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have hPZF' : evP nZeroOpt =
        if (∃ _ : Fin n, (none : Option ℕ) = some 0) ∨ (∃ e : G.edgeSet, some (cap e) = some 0) ∨
          (∃ q, alphaKappa α = some q ∧ q ≤ 0) then 1 else 0 := by
      rw [hPZF]
      by_cases h1 : ∃ e : G.edgeSet, cap e = 0 <;> by_cases h2 : 0 < α ∧ α ≤ 1 / 2
      · rw [if_pos (Or.inl ⟨hVE.1, hVE.2, h1⟩), if_pos (Or.inr (Or.inl (by rcases h1 with ⟨e, he⟩; exact ⟨e, congrArg some he⟩)))]
      · rw [if_pos (Or.inr h2), if_pos (Or.inr (Or.inr ((alphaKappa_nonpos_iff α).mpr h2)))]
      · rw [if_neg (fun h => h.elim (fun h' => h1 h'.2.2) (fun h' => h' h2)), if_neg (by
          rintro (⟨_, h⟩ | ⟨e, he⟩ | hq)
          · cases h
          · exact h1 ⟨e, Option.some.inj he⟩
          · exact ((alphaKappa_nonpos_iff α).mp hq) h2)]
      · rw [if_pos (Or.inr h2), if_pos (Or.inr (Or.inr ((alphaKappa_nonpos_iff α).mpr h2)))]
    have hhp_eq : [(((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten).toArray,
        (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
          List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v else []).toArray,
        (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
          List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0 else []).toArray,
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).toArray] =
        [(((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten).toArray,
        (List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v).toArray,
        (List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0).toArray,
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (some (cap e)).getD 0).toArray] := by
      simp only [hVE, and_self, ↓reduceIte]; rfl
    rw [hhp_eq] at sP
    obtain ⟨st, kT, sT, hkT, hinT, houtT⟩ := cutTailStmt_exec bits (W := W) (B := B)
      (logBound := 2 * TDMachine.logInputSize x + 10) (toNativeEdge x) evP
      hB_pow hW_bits (hnM.trans hMB) (hmM.trans hMB) hdnB hddB hwB hcvB hceB hκB hlogB
      hPN hPM hPVC hPEC hPEp hPPi hPCV hPCE hPKN hPKD hPZF' hPDS hPDN hPDD
    rw [if_pos hVE] at hkT
    have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      dsimp only [x] at hc; rw [hc]
      have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
      have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
      simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
    have hbd1 : 4 * bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      have h1 : 1 ≤ ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
      have h2 := Nat.mul_le_mul_left (12 * bits.degree) h1; omega
    have hdist : (110 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) =
        110 * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) +
        12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    refine ⟨st, _, .seq sP (.ifTrue (v := 1) hfull_eval (by decide) sT), ?_, hinT, houtT⟩
    split_ifs at hkT hdist hbd1 ⊢ <;> omega
  · rw [if_neg hVE] at hfull_eval
    have hvalF : isValidNativeCut (toNativeEdge x) = false := by
      unfold isValidNativeCut toNativeEdge
      dsimp only
      exact decide_eq_false fun hNV => hVE ⟨hNV.1, hNV.2.1⟩
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)
    have hemp_eq : empLit = [0, 2, 0, 0, 17, 3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
      dsimp only [empLit]; rw [code_list_nat, code_emptyCutSections]; rfl
    have hemp_lt : ∀ a ∈ empLit, a < W := fun a ha => by rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 22 := by rw [hemp_eq]; rfl
    have sInv := writeLitList_exec empLit
      ⟨evP, [(((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten).toArray,
        (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
          List.ofFn fun v : Fin n => G.inflow cap v + G.outflow cap v else []).toArray,
        (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then
          List.ofFn fun _ : Fin n => (none : Option ℕ).getD 0 else []).toArray,
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).toArray], [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ)
        (nativeCutBitsOf bits (toNativeEdge x),
          (nativeCutMetaOf (toNativeEdge x), nativeCutInnerInOf (toNativeEdge x))) := by
      change empLit = [nativeCutBitsOf bits (toNativeEdge x)] ++
        (Code.encode (Value := ℕ) (nativeCutMetaOf (toNativeEdge x)) ++
          Code.encode (Value := ℕ) (nativeCutInnerInOf (toNativeEdge x)))
      have hb0 : nativeCutBitsOf bits (toNativeEdge x) = 0 := by unfold nativeCutBitsOf; rw [hvalF]; rfl
      have hm0 : nativeCutMetaOf (toNativeEdge x) = [0, 0] := by unfold nativeCutMetaOf; rw [hvalF]; rfl
      have hi0 : nativeCutInnerInOf (toNativeEdge x) = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold nativeCutInnerInOf nativeCutInputOf; rw [dif_neg (by rw [hvalF]; decide)]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    refine ⟨_, _, .seq sP (.ifFalse hfull_eval sInv), ?_, rfl, rfl⟩
    have hdist : 110 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (110 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if nativeCutBitsOf bits (toNativeEdge x) = 0 then 0 else TDMachine.logInputSize x) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [hemp_len]; omega

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.CombinatorialPreCodec
