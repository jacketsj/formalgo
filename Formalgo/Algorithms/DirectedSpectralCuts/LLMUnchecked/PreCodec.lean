import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codecs for `DirectedSpectralCuts`

LLM-generated; not checked by a human.

Provides exact `Code.encode (Value := ℕ)` characterizations and linear-time `AlgoIR` pre-codecs
`preCutProg` (for all 7 directed cut theorems) and `preOptProg` (for `directedSpectralOptimize`).
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec

/-! ## 1. Semantic validity, data construction, and `Code.encode` characterizations -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Exact integer validity predicate matching `DirectedSpectralCuts.ValidCut`. -/
def ValidCutProp {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) : Prop :=
  G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
  2 ≤ n ∧ 1 ≤ U ∧ 1 ≤ delta ∧ delta ≤ U ∧
  (∀ v, 1 ≤ piW v ∧ piW v ≤ U ^ 2) ∧
  (∀ v k, cV v = some k → 1 ≤ k ∧ k ≤ U ^ 2) ∧
  (∀ e k, cE e = some k → 1 ≤ k ∧ k ≤ U ^ 2) ∧
  (∀ e, (cE e).isSome ∨ (cV (G.endpoints e).2).isSome) ∧
  (∀ num den, κ = some (num, den) →
    1 ≤ den ∧ den ≤ U ∧ den ≤ num ∧ num ≤ U ^ 2 ∧
    ∀ v : Fin n, (piW v : ℝ) / (∑ u : Fin n, (piW u : ℝ)) ≤ 1 / (1 + (den : ℝ) / num))

theorem kappa_feasible_iff_nat {n num den : ℕ} {piW : Fin n → ℕ}
    (hden : 1 ≤ den) (hnum : 1 ≤ num) (htot : 0 < ∑ u : Fin n, piW u) (v : Fin n) :
    (piW v : ℝ) / (∑ u : Fin n, (piW u : ℝ)) ≤ 1 / (1 + (den : ℝ) / num) ↔
      piW v * (num + den) ≤ (∑ u : Fin n, piW u) * num := by
  have hnumR : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hndR : (0 : ℝ) < (num : ℝ) + (den : ℝ) := by linarith
  have htotR : (0 : ℝ) < ∑ u : Fin n, (piW u : ℝ) := by
    have : (∑ u : Fin n, (piW u : ℝ)) = ((∑ u : Fin n, piW u : ℕ) : ℝ) := by push_cast; rfl
    rw [this]; exact_mod_cast htot
  have hrhs : (1 : ℝ) / (1 + (den : ℝ) / num) = (num : ℝ) / ((num : ℝ) + (den : ℝ)) := by
    field_simp [ne_of_gt hnumR, ne_of_gt hndR]
  rw [hrhs, div_le_div_iff₀ htotR hndR]
  have hcast : ((piW v * (num + den) : ℕ) : ℝ) ≤ (((∑ u : Fin n, piW u) * num : ℕ) : ℝ) ↔
      piW v * (num + den) ≤ (∑ u : Fin n, piW u) * num := Nat.cast_le
  rw [← hcast]
  push_cast
  constructor <;> intro h <;> linarith

theorem kappa_feasible_internal_iff {n num den : ℕ} {piW : Fin n → ℕ}
    (hden : 1 ≤ den) (hnum : 1 ≤ num) (htot : 0 < ∑ u : Fin n, piW u) (v : Fin n) :
    (piW v : ℝ) / ((∑ u : Fin n, piW u : ℕ) : ℝ) ≤ ((num : ℝ) / den) / (1 + (num : ℝ) / den) ↔
      piW v * (num + den) ≤ (∑ u : Fin n, piW u) * num := by
  have hnumR : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hndR : (0 : ℝ) < (num : ℝ) + (den : ℝ) := by linarith
  have htotR : (0 : ℝ) < ((∑ u : Fin n, piW u : ℕ) : ℝ) := by exact_mod_cast htot
  have hrhs : ((num : ℝ) / den) / (1 + (num : ℝ) / den) = (num : ℝ) / ((num : ℝ) + (den : ℝ)) := by
    field_simp [ne_of_gt hdenR, ne_of_gt hndR]; ring
  rw [hrhs, div_le_div_iff₀ htotR hndR]
  have hcast : ((piW v * (num + den) : ℕ) : ℝ) ≤ (((∑ u : Fin n, piW u) * num : ℕ) : ℝ) ↔
      piW v * (num + den) ≤ (∑ u : Fin n, piW u) * num := Nat.cast_le
  rw [← hcast]
  push_cast
  constructor <;> intro h <;> linarith

/-- Decidable validity test for `PubCutInput`. -/
noncomputable def isValidCut (x : PubCutInput) : Bool :=
  open Classical in
  let ⟨_, _, G, piW, cV, cE, κ, U, delta⟩ := x
  decide (ValidCutProp G piW cV cE κ U delta)

/-- Decidable validity test for `PubOptInput`. -/
noncomputable def isValidOpt (x : PubOptInput) : Bool :=
  open Classical in
  let ⟨_, _, G, piW, cV, cE, κ, U, eps, delta⟩ := x
  decide (ValidCutProp G piW cV cE κ U delta ∧ 1 ≤ eps ∧ eps ≤ U)

/-- Construct `DirectedCutData` from a valid `PubCutInput` (assuming `G.edgeSet = Set.univ`). -/
def mkCutData {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (hE : G.edgeSet = Set.univ)
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ) : DirectedCutData where
  n := n
  m := m
  U := U
  delta := delta
  kappaNum := match κ with | none => 0 | some (num, _) => num
  kappaDen := match κ with | none => 1 | some (_, den) => den
  tail := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
  head := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
  piNum := piW
  cVNum := fun v => (cV v).getD 0
  cENum := fun e => (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0

theorem mkCutData_valid {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (U delta : ℕ)
    (h : ValidCutProp G piW cV cE κ U delta) :
    (mkCutData G h.2.1 piW cV cE κ U delta).Valid := by
  obtain ⟨_, hE, hn2, hU1, hd1, hdU, hpi, hcV, hcE, harc, hkap⟩ := h
  have htot_pos : 0 < ∑ u : Fin n, piW u := by
    have h0 : 0 < n := by omega
    have hle : piW ⟨0, h0⟩ ≤ ∑ u : Fin n, piW u :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have := (hpi ⟨0, h0⟩).1; omega
  refine ⟨hn2, hU1, hd1, hdU, ?_, ?_, ?_, ?_, fun v => (hpi v).1, fun v => (hpi v).2, ?_, ?_, ?_, ?_⟩
  · cases κ with
    | none => exact le_rfl
    | some p => exact (hkap p.1 p.2 rfl).1
  · cases κ with
    | none => exact hU1
    | some p => exact (hkap p.1 p.2 rfl).2.1
  · cases κ with
    | none => exact Nat.zero_le _
    | some p => exact (hkap p.1 p.2 rfl).2.2.2.1
  · cases κ with
    | none => intro h0; exact absurd rfl h0
    | some p => intro _; exact (hkap p.1 p.2 rfl).2.2.1
  · intro v; cases hcv : cV v with
    | none => simp [mkCutData, hcv]
    | some k => simp [mkCutData, hcv]; exact (hcV v k hcv).2
  · intro e; cases hce : cE ⟨e, hE ▸ Set.mem_univ e⟩ with
    | none => simp [mkCutData, hce]
    | some k => simp [mkCutData, hce]; exact (hcE _ k hce).2
  · intro e
    rcases harc ⟨e, hE ▸ Set.mem_univ e⟩ with h1 | h2
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1
      right; simp only [mkCutData, hk, Option.getD_some]; exact Nat.ne_of_gt (hcE _ k hk).1
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2
      left; simp only [mkCutData, hk, Option.getD_some]; exact Nat.ne_of_gt (hcV _ k hk).1
  · cases κ with
    | none => intro h0; exact absurd rfl h0
    | some p =>
      intro _ v
      obtain ⟨hd1', _, hdn', _, hfeas⟩ := hkap p.1 p.2 rfl
      have hnat := (kappa_feasible_iff_nat hd1' (by omega) htot_pos v).mp (hfeas v)
      exact (kappa_feasible_internal_iff hd1' (by omega) htot_pos v).mpr hnat

noncomputable def cutInputOf (x : PubCutInput) : DirectedCutInput :=
  open Classical in
  if h : isValidCut x = true then
    have hv : ValidCutProp x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 := by
      simpa [isValidCut] using h
    ⟨mkCutData x.2.2.1 hv.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2, mkCutData_valid _ _ _ _ _ _ _ hv⟩
  else ⟨DirectedCutData.emptyData, DirectedCutData.emptyData_valid⟩

noncomputable def optInputOf (x : PubOptInput) : SpectralSolveInput :=
  open Classical in
  if h : isValidOpt x = true then
    have hv : ValidCutProp x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2 ∧
        1 ≤ x.2.2.2.2.2.2.2.2.1 ∧ x.2.2.2.2.2.2.2.2.1 ≤ x.2.2.2.2.2.2.2.1 := by
      simpa [isValidOpt] using h
    let d := mkCutData x.2.2.1 hv.1.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2
    ⟨d.toSpectralData x.2.2.2.2.2.2.2.2.1,
      (mkCutData_valid _ _ _ _ _ _ _ hv.1).toSpectralData_valid hv.2.1 hv.2.2⟩
  else ⟨DirectedSpectralData.emptyData, DirectedSpectralData.emptyData_valid⟩

noncomputable def cutMetaOf (x : PubCutInput) : List ℕ :=
  if isValidCut x then [1, x.1] else [0, 0]

noncomputable def optMetaOf (x : PubOptInput) : List ℕ :=
  if isValidOpt x then [1, x.1] else [0, 0]

noncomputable def cutInnerInOf (x : PubCutInput) : List ℕ :=
  Code.encode (Value := ℕ) (cutInputOf x).1.sections

noncomputable def optInnerInOf (x : PubOptInput) : List ℕ :=
  Code.encode (Value := ℕ) (optInputOf x).1.sections

noncomputable def cutBitsOf (bits : Budget) (x : PubCutInput) : ℕ :=
  if isValidCut x then bits.eval (cutInputOf x) else 0

noncomputable def optBitsOf (bits : Budget) (x : PubOptInput) : ℕ :=
  if isValidOpt x then bits.eval (optInputOf x) else 0

/-- Exact `Code.encode (Value := ℕ)` of the shared prefix `(n, m, G, piW, cV, cE, κ)`. -/
private theorem code_shared_prefix {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) :
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let cVFlat := (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten
    let cEFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      match cE e with | none => [0] | some k => [1, k]).flatten
    let kFlat := match κ with | none => [0] | some (num, den) => [1, num, den]
    Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
      Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ =
      (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: List.ofFn piW) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kFlat := by
  classical
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe G.edgeSet.toFinite.toFinset
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    omega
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
  have hpi : Code.encode (Value := ℕ) piW = n :: List.ofFn piW := code_fun_fin_nat piW
  have hcV : Code.encode (Value := ℕ) cV =
      n :: (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten := by
    rw [code_fun_fin, flatMap_eq_flatten_map, List.map_ofFn]
    congr 1; congr 1; apply List.ext_getElem (by simp)
    intro v hv _; simp only [List.getElem_ofFn, Function.comp_def]; exact code_option_nat _
  have hcE : Code.encode (Value := ℕ) cE =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          match cE e with | none => [0] | some k => [1, k]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append, List.flatMap_map, flatMap_eq_flatten_map]
    congr 1; congr 1; apply List.map_congr_left; intro e _; exact code_option_nat _
  have hK : Code.encode (Value := ℕ) κ = match κ with | none => [0] | some (num, den) => [1, num, den] :=
    code_option_pair_nat κ
  rw [hG, hpi, hcV, hcE, hK]

theorem code_pubCutInput (x : PubCutInput) :
    let ⟨n, m, G, piW, cV, cE, κ, U, delta⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let cVFlat := (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten
    let cEFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      match cE e with | none => [0] | some k => [1, k]).flatten
    let kFlat := match κ with | none => [0] | some (num, den) => [1, num, den]
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: List.ofFn piW) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kFlat ++ [U, delta] := by
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  dsimp only
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) piW ++ (Code.encode (Value := ℕ) cV ++
      (Code.encode (Value := ℕ) cE ++ (Code.encode (Value := ℕ) κ ++ ([U] ++ [delta]))))))) = _
  have hp := code_shared_prefix G piW cV cE κ
  simp only [← List.append_assoc] at hp ⊢
  rw [show [n] ++ [m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ =
        [n, m] ++ (Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
          Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ) by
        simp [List.append_assoc]]
  rw [hp]; simp [List.append_assoc]

theorem code_pubOptInput (x : PubOptInput) :
    let ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let cVFlat := (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten
    let cEFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      match cE e with | none => [0] | some k => [1, k]).flatten
    let kFlat := match κ with | none => [0] | some (num, den) => [1, num, den]
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: List.ofFn piW) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kFlat ++ [U, eps, delta] := by
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  dsimp only
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) piW ++ (Code.encode (Value := ℕ) cV ++
      (Code.encode (Value := ℕ) cE ++ (Code.encode (Value := ℕ) κ ++ ([U] ++ ([eps] ++ [delta])))))))) = _
  have hp := code_shared_prefix G piW cV cE κ
  simp only [← List.append_assoc] at hp ⊢
  rw [show [n] ++ [m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ =
        [n, m] ++ (Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
          Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ) by
        simp [List.append_assoc]]
  rw [hp]; simp [List.append_assoc]

/-- When `G.edgeSet = Set.univ`, the sorted `G.edgeSet` list is in exact `Fin m` order. -/
theorem sort_edgeSet_univ {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) :
    (Set.finite_univ.toFinset : Finset G.edgeSet).sort =
      List.ofFn fun e : Fin m => (⟨e, hE ▸ Set.mem_univ e⟩ : G.edgeSet) := by
  rw [code_edgeSet_sort_full hE]
  apply List.ext_getElem (by simp)
  intro i hi _; simp

theorem set_eq_univ_iff_card_eq {n : ℕ} (S : Set (Fin n)) :
    S = Set.univ ↔ S.toFinite.toFinset.card = n := by
  classical
  constructor
  · intro h; subst h
    have : (Set.univ : Set (Fin n)).toFinite.toFinset = Finset.univ := by ext; simp
    rw [this, Finset.card_univ, Fintype.card_fin]
  · intro hcard
    have hfin : S.toFinite.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)
    ext x
    have hx : x ∈ S.toFinite.toFinset := hfin ▸ Finset.mem_univ x
    simpa using hx

/-! ## 2. Reusable `AlgoIR` subroutines: `readOptArray`, `computeClog2`, `powVar` -/

/-- Read `lenV` `Option ℕ` values from `inStream` into a fresh heap array `arrV` of length `lenV`,
storing `0` for `none` and `k` for `some k`, and setting `zflagV := 1` if any `some 0` is read. -/
def readOptArray (arrV lenV idxV tagV valV zflagV : Var) : Stmt :=
  .seq (.alloc arrV (.var lenV) (.lit 0))
    (.seq (.setVar idxV (.lit 0))
      (.whileLoop (.bin .less (.var idxV) (.var lenV))
        (.seq (.readIn tagV)
          (.seq (.ifThenElse (.bin .eq (.var tagV) (.lit 0))
              .skip
              (.seq (.readIn valV)
                (.seq (.store (.var arrV) (.var idxV) (.var valV))
                  (.ifThenElse (.bin .eq (.var valV) (.lit 0))
                    (.setVar zflagV (.lit 1)) .skip))))
            (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))))

theorem readOptArray_wf (procs : List Proc) (arrV lenV idxV tagV valV zflagV : Var) :
    (readOptArray arrV lenV idxV tagV valV zflagV).wfCalls procs := by
  simp [readOptArray, Stmt.wfCalls]

theorem optFlat_length (opts : List (Option ℕ)) :
    (opts.map fun o => match o with | none => [0] | some k => [1, k]).flatten.length ≤ 2 * opts.length := by
  induction opts with
  | nil => simp
  | cons o t ih => cases o <;> simp at ih ⊢ <;> omega

theorem readOptArray_exec {W : ℕ} {arrV lenV idxV tagV valV zflagV : Var}
    (h1 : arrV ≠ lenV) (h2 : arrV ≠ idxV) (h3 : arrV ≠ tagV) (h4 : arrV ≠ valV) (h5 : arrV ≠ zflagV)
    (h6 : lenV ≠ idxV) (h7 : lenV ≠ tagV) (h8 : lenV ≠ valV) (h9 : lenV ≠ zflagV)
    (h10 : idxV ≠ tagV) (h11 : idxV ≠ valV) (h12 : idxV ≠ zflagV)
    (h13 : tagV ≠ valV) (h14 : tagV ≠ zflagV) (h15 : valV ≠ zflagV)
    {opts : List (Option ℕ)} {rest : List ℕ} {st : State} {zf0 : ℕ}
    (hW : 1 < W) (hlen : st.env lenV = opts.length) (hz0 : st.env zflagV = zf0)
    (hz01 : zf0 = 0 ∨ zf0 = 1)
    (hheapW : st.heap.length < W) (hlenW : opts.length + 1 < W)
    (hin : st.inStream = (opts.map fun o => match o with | none => [0] | some k => [1, k]).flatten ++ rest)
    (hvals : ∀ o ∈ opts, ∀ k, o = some k → k < W) :
    let vals : List ℕ := opts.map fun o => o.getD 0
    let zf1 : ℕ := if zf0 = 1 ∨ some 0 ∈ opts then 1 else 0
    ∃ env' steps,
      Exec [] W (readOptArray arrV lenV idxV tagV valV zflagV) st
        ⟨env', st.heap ++ [vals.toArray], rest, st.outStream⟩ steps ∧
      steps ≤ 10 * opts.length + 4 ∧
      env' arrV = st.heap.length ∧
      env' zflagV = zf1 ∧
      (∀ z, z ≠ arrV → z ≠ idxV → z ≠ tagV → z ≠ valV → z ≠ zflagV → env' z = st.env z) := by
  intro vals zf1
  let b := st.heap.length
  let env1 := st.env.set arrV b
  let env2 := env1.set idxV 0
  have sAlloc : Exec [] W (.alloc arrV (.var lenV) (.lit 0)) st
      ⟨env1, st.heap ++ [Array.replicate opts.length 0], st.inStream, st.outStream⟩ (opts.length + 1) :=
    .alloc _ (by simp [evalExpr, hlen, show opts.length < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) hheapW
  have sInit : Exec [] W (.setVar idxV (.lit 0))
      ⟨env1, st.heap ++ [Array.replicate opts.length 0], st.inStream, st.outStream⟩
      ⟨env2, st.heap ++ [Array.replicate opts.length 0], st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (i : ℕ) (arr : Array ℕ) (ev : Env) (zf : ℕ)
      (hi : i ≤ opts.length) (hsz : arr.size = opts.length),
      (∀ j (hj : j < i), arr[j]'(by omega) = (opts[j]'(by omega)).getD 0) →
      (∀ j (hj : i ≤ j) (hj' : j < opts.length), arr[j]'(by omega) = 0) →
      ev arrV = b → ev lenV = opts.length → ev idxV = i → ev zflagV = zf → (zf = 0 ∨ zf = 1) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (.readIn tagV)
            (.seq (.ifThenElse (.bin .eq (.var tagV) (.lit 0))
                .skip
                (.seq (.readIn valV)
                  (.seq (.store (.var arrV) (.var idxV) (.var valV))
                    (.ifThenElse (.bin .eq (.var valV) (.lit 0))
                      (.setVar zflagV (.lit 1)) .skip))))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨ev, st.heap ++ [arr], ((opts.drop i).map fun o => match o with | none => [0] | some k => [1, k]).flatten ++ rest, st.outStream⟩
          ⟨ev', st.heap ++ [vals.toArray], rest, st.outStream⟩ steps ∧
        steps ≤ 9 * (opts.length - i) + 1 ∧
        ev' zflagV = (if zf = 1 ∨ some 0 ∈ opts.drop i then 1 else 0) ∧
        (∀ z, z ≠ idxV → z ≠ tagV → z ≠ valV → z ≠ zflagV → ev' z = ev z) := by
    intro i
    induction hrem : opts.length - i generalizing i with
    | zero =>
      intro arr ev zf hi hsz hprev _ _ hle hie hze hzf01
      have hi' : i = opts.length := by omega
      have hdrop : opts.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      have harr_eq : arr = vals.toArray := by
        apply Array.ext
        · simp [vals, hsz]
        · intro j hj1 hj2
          have h1' := hprev j (by omega)
          rw [h1']; simp [vals]
      rw [hdrop, List.map_nil, List.flatten_nil, List.nil_append, harr_eq]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hle, hi', show opts.length < W by omega, hW]),
        by simp, ?_, fun _ _ _ _ _ => rfl⟩
      rw [hze]; rcases hzf01 with rfl | rfl <;> simp
    | succ d ih =>
      intro arr ev zf hi hsz hprev hrem0 hae hle hie hze hzf01
      have hi_lt : i < opts.length := by omega
      have hdrop : opts.drop i = opts[i] :: opts.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
      have hcond : evalExpr W ev (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hle, show i < W by omega, show opts.length < W by omega, hW, hi_lt]
      let tailIn := ((opts.drop (i + 1)).map fun o => match o with | none => [0] | some k => [1, k]).flatten ++ rest
      cases ho : opts[i] with
      | none =>
        have hin' : ((opts.drop i).map fun o => match o with | none => [0] | some k => [1, k]).flatten ++ rest =
            0 :: tailIn := by rw [hdrop, ho]; simp [tailIn]
        let ev1 := ev.set tagV 0; let ev2 := ev1.set idxV (i + 1)
        have r1 : Exec [] W (.readIn tagV) ⟨ev, st.heap ++ [arr], 0 :: tailIn, st.outStream⟩
            ⟨ev1, st.heap ++ [arr], tailIn, st.outStream⟩ 1 := .readIn _ rfl (by omega)
        have hc_t : evalExpr W ev1 (.bin .eq (.var tagV) (.lit 0)) = some 1 := by
          simp [evalExpr, evalBinOp, ev1, show 0 < W by omega, hW]
        have hif : Exec [] W (.ifThenElse (.bin .eq (.var tagV) (.lit 0)) .skip
            (.seq (.readIn valV) (.seq (.store (.var arrV) (.var idxV) (.var valV))
              (.ifThenElse (.bin .eq (.var valV) (.lit 0)) (.setVar zflagV (.lit 1)) .skip))))
            ⟨ev1, st.heap ++ [arr], tailIn, st.outStream⟩ ⟨ev1, st.heap ++ [arr], tailIn, st.outStream⟩ 2 :=
          .ifTrue hc_t (by decide) (.skip _)
        have sInc : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨ev1, st.heap ++ [arr], tailIn, st.outStream⟩ ⟨ev2, st.heap ++ [arr], tailIn, st.outStream⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h10, hie,
            show i < W by omega, hW, show i + 1 < W by omega])
        obtain ⟨ev', k', hrec, hk', hzf', hpres'⟩ := ih (i + 1) (by omega) arr ev2 zf (by omega) hsz
          (fun j hj => by
            by_cases hji : j < i
            · exact hprev j hji
            · have hjeq : j = i := by omega
              subst hjeq; simp [hrem0 _ le_rfl hi_lt, ho])
          (fun j hj hj' => hrem0 j (by omega) hj')
          (by simp [ev2, ev1, Env.set_ne _ _ h2, Env.set_ne _ _ h3, hae])
          (by simp [ev2, ev1, Env.set_ne _ _ h6, Env.set_ne _ _ h7, hle])
          (by simp [ev2])
          (by simp [ev2, ev1, Env.set_ne _ _ h12.symm, Env.set_ne _ _ h14.symm, hze]) hzf01
        rw [hin']
        refine ⟨ev', _, .whileTrue hcond (by decide) (.seq r1 (.seq hif sInc)) hrec, by omega, ?_, ?_⟩
        · rw [hzf', hdrop, ho]; simp
        · intro z hz1 hz2 hz3 hz4; rw [hpres' z hz1 hz2 hz3 hz4]
          simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      | some k =>
        have hkW : k < W := hvals (some k) (ho ▸ List.getElem_mem hi_lt) k rfl
        have hin' : ((opts.drop i).map fun o => match o with | none => [0] | some k => [1, k]).flatten ++ rest =
            1 :: k :: tailIn := by rw [hdrop, ho]; simp [tailIn]
        let ev1 := ev.set tagV 1; let ev2 := ev1.set valV k
        let arr' := arr.set i k (by omega)
        have hgetB : (st.heap ++ [arr])[b]? = some arr := by simp [b]
        have hsetH : (st.heap ++ [arr]).set b arr' = st.heap ++ [arr'] := by
          apply List.ext_getElem (by simp)
          intro idx h1' h2'
          by_cases hbi : idx = b
          · subst hbi; simp [b]
          · simp only [List.getElem_set_ne (Ne.symm hbi)]
            have hlt : idx < st.heap.length := by simp [b] at h1' hbi; omega
            rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
        have r1 : Exec [] W (.readIn tagV) ⟨ev, st.heap ++ [arr], 1 :: k :: tailIn, st.outStream⟩
            ⟨ev1, st.heap ++ [arr], k :: tailIn, st.outStream⟩ 1 := .readIn _ rfl hW
        have r2 : Exec [] W (.readIn valV) ⟨ev1, st.heap ++ [arr], k :: tailIn, st.outStream⟩
            ⟨ev2, st.heap ++ [arr], tailIn, st.outStream⟩ 1 := .readIn _ rfl hkW
        have sSt : Exec [] W (.store (.var arrV) (.var idxV) (.var valV))
            ⟨ev2, st.heap ++ [arr], tailIn, st.outStream⟩
            ⟨ev2, st.heap ++ [arr'], tailIn, st.outStream⟩ 1 := by
          have h := Exec.store (procs := []) (W := W) (blkE := .var arrV) (idxE := .var idxV) (valE := .var valV)
            (b := b) (idx := i) (v := k) (a := arr) ⟨ev2, st.heap ++ [arr], tailIn, st.outStream⟩
            (by simp [evalExpr, ev2, ev1, Env.set_ne _ _ h4, Env.set_ne _ _ h3, hae, b, hheapW])
            (by simp [evalExpr, ev2, ev1, Env.set_ne _ _ h11, Env.set_ne _ _ h10, hie, show i < W by omega])
            (by simp [evalExpr, ev2, hkW]) hgetB (by omega)
          simpa [arr', hsetH] using h
        let zf' := if k = 0 then 1 else zf
        have hzf'_01 : zf' = 0 ∨ zf' = 1 := by by_cases hk0 : k = 0 <;> simp [zf', hk0, hzf01]
        have hstepZ : ∃ ev3 kz, Exec [] W (.ifThenElse (.bin .eq (.var valV) (.lit 0))
            (.setVar zflagV (.lit 1)) .skip)
            ⟨ev2, st.heap ++ [arr'], tailIn, st.outStream⟩
            ⟨ev3, st.heap ++ [arr'], tailIn, st.outStream⟩ kz ∧
            kz = 2 ∧ ev3 zflagV = zf' ∧ (∀ z, z ≠ zflagV → ev3 z = ev2 z) := by
          by_cases hk0 : k = 0
          · have hc_z : evalExpr W ev2 (.bin .eq (.var valV) (.lit 0)) = some 1 := by
              simp [evalExpr, evalBinOp, ev2, hk0, show 0 < W by omega, hW]
            refine ⟨ev2.set zflagV 1, 2, .ifTrue hc_z
              (by decide) (.setVar _ (by simp [evalExpr, hW])), rfl, by simp [zf', hk0],
              fun z hz => Env.set_ne _ _ hz⟩
          · have hc_nz : evalExpr W ev2 (.bin .eq (.var valV) (.lit 0)) = some 0 := by
              simp [evalExpr, evalBinOp, ev2, hk0, hkW, show 0 < W by omega, hW]
            refine ⟨ev2, 2, .ifFalse hc_nz
              (.skip _), rfl, by simp [zf', hk0, ev2, ev1, Env.set_ne _ _ h15.symm, Env.set_ne _ _ h14.symm, hze],
              fun _ _ => rfl⟩
        obtain ⟨ev3, kz, sZ, hkz, hev3Z, hev3P⟩ := hstepZ
        let ev4 := ev3.set idxV (i + 1)
        have sInc : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨ev3, st.heap ++ [arr'], tailIn, st.outStream⟩
            ⟨ev4, st.heap ++ [arr'], tailIn, st.outStream⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hev3P idxV h12, ev2, ev1, Env.set_ne _ _ h11,
            Env.set_ne _ _ h10, hie, show i < W by omega, hW, show i + 1 < W by omega])
        have hc_tag : evalExpr W ev1 (.bin .eq (.var tagV) (.lit 0)) = some 0 := by
          simp [evalExpr, evalBinOp, ev1, hW, show 0 < W by omega]
        have hifFalse : Exec [] W (.ifThenElse (.bin .eq (.var tagV) (.lit 0)) .skip
            (.seq (.readIn valV) (.seq (.store (.var arrV) (.var idxV) (.var valV))
              (.ifThenElse (.bin .eq (.var valV) (.lit 0)) (.setVar zflagV (.lit 1)) .skip))))
            ⟨ev1, st.heap ++ [arr], k :: tailIn, st.outStream⟩
            ⟨ev3, st.heap ++ [arr'], tailIn, st.outStream⟩ (1 + (1 + kz) + 1) :=
          .ifFalse hc_tag (.seq r2 (.seq sSt sZ))
        obtain ⟨ev', k', hrec, hk', hzfRec, hpres'⟩ := ih (i + 1) (by omega) arr' ev4 zf' (by omega)
          (by simp [arr', hsz])
          (fun j hj => by
            by_cases hji : j < i
            · have hget : arr'[j]'(by simp [arr', hsz]; omega) = arr[j]'(by omega) :=
                Array.getElem_set_ne (by omega) (by omega) (by omega)
              rw [hget]; exact hprev j hji
            · have hjeq : j = i := by omega
              simp [arr', hjeq, ho])
          (fun j hj hj' => by
            have hget : arr'[j]'(by simp [arr', hsz]; omega) = arr[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) (by omega)
            rw [hget]; exact hrem0 j (by omega) hj')
          (by dsimp only [ev4]; rw [Env.set_ne _ _ h2, hev3P arrV h5]; simp [ev2, ev1, Env.set_ne _ _ h4, Env.set_ne _ _ h3, hae])
          (by dsimp only [ev4]; rw [Env.set_ne _ _ h6, hev3P lenV h9]; simp [ev2, ev1, Env.set_ne _ _ h8, Env.set_ne _ _ h7, hle])
          (by simp [ev4])
          (by dsimp only [ev4]; rw [Env.set_ne _ _ h12.symm]; exact hev3Z) hzf'_01
        rw [hin']
        refine ⟨ev', _, .whileTrue hcond (by decide) (.seq r1 (.seq hifFalse sInc)) hrec, by omega, ?_, ?_⟩
        · rw [hzfRec, hdrop, ho]; dsimp only [zf']
          by_cases hk0 : k = 0 <;> rcases hzf01 with rfl | rfl <;> simp [hk0, eq_comm]
        · intro z hz1 hz2 hz3 hz4; rw [hpres' z hz1 hz2 hz3 hz4]; dsimp only [ev4]
          rw [Env.set_ne _ _ hz1, hev3P z hz4]
          simp [ev2, ev1, Env.set_ne _ _ hz3, Env.set_ne _ _ hz2]
  obtain ⟨env', kL, hL, hkL, hzfEnd, hpresEnd⟩ := hloop 0 (Array.replicate opts.length 0) env2 zf0
    (Nat.zero_le _) (by simp) (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ hj' => by simp)
    (by simp [env2, env1, Env.set_ne _ _ h2])
    (by simp [env2, env1, Env.set_ne _ _ h6, Env.set_ne _ _ h1.symm, hlen])
    (by simp [env2])
    (by simp [env2, env1, Env.set_ne _ _ h12.symm, Env.set_ne _ _ h5.symm, hz0]) hz01
  simp only [List.drop_zero, Nat.sub_zero] at hL hkL hzfEnd
  rw [← hin] at hL
  refine ⟨env', _, .seq sAlloc (.seq sInit hL), by omega, ?_, hzfEnd, ?_⟩
  · rw [hpresEnd arrV h2 h3 h4 h5]; simp [env2, env1, Env.set_ne _ _ h2, b]
  · intro z hz1 hz2 hz3 hz4 hz5; rw [hpresEnd z hz2 hz3 hz4 hz5]
    simp [env2, env1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Compute `Nat.clog 2 x` into `resV` using `powV` (for `1 ≤ x`). -/
def computeClog2 (xV resV powV : Var) : Stmt :=
  .seq (.setVar resV (.lit 0))
    (.seq (.setVar powV (.lit 1))
      (.whileLoop (.bin .less (.var powV) (.var xV))
        (.seq (.setVar powV (.bin .add (.var powV) (.var powV)))
          (.setVar resV (.bin .add (.var resV) (.lit 1))))))

theorem computeClog2_wf (procs : List Proc) (xV resV powV : Var) :
    (computeClog2 xV resV powV).wfCalls procs := by
  simp [computeClog2, Stmt.wfCalls]

private theorem two_pow_clog2_le {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  cases h : Nat.clog 2 x with
  | zero => omega
  | succ k =>
    have hlt : 2 ^ k < x := by
      by_contra hge; push Not at hge
      have := Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr hge
      omega
    rw [Nat.pow_succ]; omega

theorem computeClog2_exec {W x : ℕ} {xV resV powV : Var} {st : State}
    (h1 : xV ≠ resV) (h2 : xV ≠ powV) (h3 : resV ≠ powV)
    (hx : 1 ≤ x) (hW : 2 * x + 2 < W) (hxE : st.env xV = x) :
    ∃ env' steps,
      Exec [] W (computeClog2 xV resV powV) st ⟨env', st.heap, st.inStream, st.outStream⟩ steps ∧
      steps = 3 * Nat.clog 2 x + 3 ∧
      env' resV = Nat.clog 2 x ∧
      (∀ z, z ≠ resV → z ≠ powV → env' z = st.env z) := by
  have h1W : 1 < W := by omega
  let e1 := st.env.set resV 0; let e2 := e1.set powV 1
  have s1 : Exec [] W (.setVar resV (.lit 0)) st ⟨e1, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s2 : Exec [] W (.setVar powV (.lit 1)) ⟨e1, st.heap, st.inStream, st.outStream⟩
      ⟨e2, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  let c := Nat.clog 2 x
  have h2c : 2 ^ c ≤ 2 * x := two_pow_clog2_le hx
  have hc_lt : c < 2 * x := lt_of_lt_of_le (Nat.lt_two_pow_self) h2c
  have hloop : ∀ (k : ℕ) (ev : Env),
      k ≤ c → ev xV = x → ev resV = k → ev powV = 2 ^ k →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var powV) (.var xV))
          (.seq (.setVar powV (.bin .add (.var powV) (.var powV)))
            (.setVar resV (.bin .add (.var resV) (.lit 1)))))
          ⟨ev, st.heap, st.inStream, st.outStream⟩ ⟨ev', st.heap, st.inStream, st.outStream⟩ steps ∧
        steps = 3 * (c - k) + 1 ∧ ev' resV = c ∧
        (∀ z, z ≠ resV → z ≠ powV → ev' z = ev z) := by
    intro k
    induction hrem : c - k generalizing k with
    | zero =>
      intro ev hk hxe hre hpe; have hk' : k = c := by omega
      have hge : x ≤ 2 ^ k := by rw [hk']; exact Nat.le_pow_clog (by decide) x
      have hpW : 2 ^ k < W := by rw [hk']; omega
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hpe, hxe, hpW, show x < W by omega, h1W, Nat.not_lt.mpr hge]),
        by simp, by rw [hre, hk'], fun _ _ _ => rfl⟩
    | succ d ih =>
      intro ev hk hxe hre hpe
      have hlt : 2 ^ k < x := by
        by_contra hge; push Not at hge
        have : c ≤ k := (Nat.clog_le_iff_le_pow (by decide)).mpr hge
        omega
      have hcond : evalExpr W ev (.bin .less (.var powV) (.var xV)) = some 1 := by
        simp [evalExpr, evalBinOp, hpe, hxe, show 2 ^ k < W by omega, show x < W by omega, h1W, hlt]
      let ev1 := ev.set powV (2 ^ (k + 1)); let ev2 := ev1.set resV (k + 1)
      have t1 : Exec [] W (.setVar powV (.bin .add (.var powV) (.var powV)))
          ⟨ev, st.heap, st.inStream, st.outStream⟩ ⟨ev1, st.heap, st.inStream, st.outStream⟩ 1 := by
        have hpow_eq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, hpe, hpow_eq, show 2 ^ k < W by omega, show 2 ^ (k + 1) < W by omega]
      have t2 : Exec [] W (.setVar resV (.bin .add (.var resV) (.lit 1)))
          ⟨ev1, st.heap, st.inStream, st.outStream⟩ ⟨ev2, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h3, hre,
          show k < W by omega, h1W, show k + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hres', hpres'⟩ := ih (k + 1) (by omega) ev2 (by omega)
        (by simp [ev2, ev1, Env.set_ne _ _ h1, Env.set_ne _ _ h2, hxe])
        (by simp [ev2]) (by simp [ev2, ev1, Env.set_ne _ _ h3.symm])
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 t2) hrec, by omega, hres', fun z hz1 hz2 => ?_⟩
      rw [hpres' z hz1 hz2]; simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  obtain ⟨env', kL, hL, hkL, hres, hpres⟩ := hloop 0 e2 (Nat.zero_le _)
    (by simp [e2, e1, Env.set_ne _ _ h2, Env.set_ne _ _ h1, hxE])
    (by simp [e2, e1, Env.set_ne _ _ h3]) (by simp [e2])
  simp only [Nat.sub_zero] at hkL
  refine ⟨env', _, .seq s1 (.seq s2 hL), by omega, hres, fun z hz1 hz2 => ?_⟩
  rw [hpres z hz1 hz2]; simp [e2, e1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Compute `base ^ exp` into `resV` (`exp` is a compile-time constant `ℕ`). -/
def powConst (baseV resV : Var) : ℕ → Stmt
  | 0 => .setVar resV (.lit 1)
  | d + 1 => .seq (powConst baseV resV d) (.setVar resV (.bin .mul (.var resV) (.var baseV)))

theorem powConst_wf (procs : List Proc) (baseV resV : Var) (d : ℕ) :
    (powConst baseV resV d).wfCalls procs := by
  induction d with
  | zero => simp [powConst, Stmt.wfCalls]
  | succ d ih => simp [powConst, Stmt.wfCalls, ih]

theorem powConst_exec {W b : ℕ} {baseV resV : Var} {st : State}
    (hne : baseV ≠ resV) (d : ℕ) (hb1 : 1 ≤ b) (hW : b ^ d + 1 < W) (hbE : st.env baseV = b) :
    Exec [] W (powConst baseV resV d) st
      ⟨st.env.set resV (b ^ d), st.heap, st.inStream, st.outStream⟩ (d + 1) := by
  induction d with
  | zero =>
    exact .setVar _ (by simp [evalExpr, show 1 < W by omega])
  | succ d ih =>
    have hbd_le : b ^ d ≤ b ^ (d + 1) := Nat.pow_le_pow_right hb1 (Nat.le_succ d)
    have hb_le : b ≤ b ^ (d + 1) := by
      simpa using Nat.pow_le_pow_right hb1 (show 1 ≤ d + 1 by omega)
    have hprev := ih (by omega)
    have hmul : Exec [] W (.setVar resV (.bin .mul (.var resV) (.var baseV)))
        ⟨st.env.set resV (b ^ d), st.heap, st.inStream, st.outStream⟩
        ⟨(st.env.set resV (b ^ d)).set resV (b ^ (d + 1)), st.heap, st.inStream, st.outStream⟩ 1 := by
      refine .setVar _ ?_
      have hmulW : b ^ d * b < W := by rw [← Nat.pow_succ]; exact Nat.lt_of_succ_lt hW
      simp [evalExpr, evalBinOp, Env.set_ne _ _ hne, hbE, Nat.pow_succ,
        show b ^ d < W by omega, show b < W by omega, hmulW]
    have hset : (st.env.set resV (b ^ d)).set resV (b ^ (d + 1)) = st.env.set resV (b ^ (d + 1)) := by
      funext z; by_cases hz : z = resV <;> simp [hz]
    rw [hset] at hmul
    exact .seq hprev hmul

/-! ## 3. Shared prefix parser + validator (`parsePrefixStmt` + `validateCutStmt`) -/

private abbrev vN       : Var := 0
private abbrev vM       : Var := 1
private abbrev vVCnt    : Var := 2
private abbrev vECnt    : Var := 3
private abbrev vECard1  : Var := 4
private abbrev vECard2  : Var := 5
private abbrev vNPi     : Var := 6
private abbrev vNCV     : Var := 7
private abbrev vEpA     : Var := 8
private abbrev vPiA     : Var := 9
private abbrev vCVA     : Var := 10
private abbrev vCEA     : Var := 11
private abbrev vKN      : Var := 12
private abbrev vKD      : Var := 13
private abbrev vZeroOpt : Var := 14
private abbrev vU       : Var := 15
private abbrev vEps     : Var := 16
private abbrev vDel     : Var := 17
private abbrev vU2      : Var := 18
private abbrev vValid   : Var := 19
private abbrev vPiTot   : Var := 20
private abbrev vIdx     : Var := 21
private abbrev vPos     : Var := 22
private abbrev vTmp     : Var := 23
private abbrev vVal     : Var := 24
private abbrev vHead    : Var := 25
private abbrev vTail    : Var := 26
private abbrev vR       : Var := 27
private abbrev vLog     : Var := 28
private abbrev vPow     : Var := 29
private abbrev vBits    : Var := 30
private abbrev vSize    : Var := 31
private abbrev vQ       : Var := 32

/-- Parse `(n, m, G, piW, cV, cE, κ)` into locals and 4 heap arrays (`0..3`). -/
private def parsePrefixStmt : Stmt :=
  .seq (.setVar vZeroOpt (.lit 0))
    (.seq (.readIn vN)
      (.seq (.readIn vM)
        (.seq (.readIn vVCnt)
          (.seq (skipN vVCnt vIdx vTmp)
            (.seq (.readIn vECnt)
              (.seq (skipN vECnt vIdx vTmp)
                (.seq (.readIn vECard1)
                  (.seq (.setVar vPos (.bin .add (.var vECard1) (.var vECard1)))
                    (.seq (readArray vEpA vPos vIdx vTmp)
                      (.seq (.readIn vNPi)
                        (.seq (readArray vPiA vNPi vIdx vTmp)
                          (.seq (.readIn vNCV)
                            (.seq (readOptArray vCVA vNCV vIdx vTmp vVal vZeroOpt)
                              (.seq (.readIn vECard2)
                                (.seq (readOptArray vCEA vECard2 vIdx vTmp vVal vZeroOpt)
                                  (.seq (.readIn vTmp)
                                    (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
                                      (.seq (.setVar vKN (.lit 0)) (.setVar vKD (.lit 1)))
                                      (.seq (.readIn vKN)
                                        (.seq (.readIn vKD)
                                          (.ifThenElse (.bin .eq (.var vKN) (.lit 0))
                                            (.setVar vZeroOpt (.lit 1)) .skip))))))))))))))))))))

private theorem parsePrefixStmt_wf : parsePrefixStmt.wfCalls [] := by
  simp [parsePrefixStmt, skipN_wf, readArray_wf, readOptArray_wf, Stmt.wfCalls]

private def optPairNum : Option (ℕ × ℕ) → ℕ
  | none => 0
  | some (a, _) => a

private def optPairDen : Option (ℕ × ℕ) → ℕ
  | none => 1
  | some (_, b) => b

private def optPairMax : Option (ℕ × ℕ) → ℕ
  | none => 1
  | some (a, b) => max a b

private theorem optPairMax_le {κ : Option (ℕ × ℕ)} {M : ℕ}
    (h1 : 1 ≤ M) (h2 : ∀ a b, κ = some (a, b) → a ≤ M ∧ b ≤ M) : optPairMax κ ≤ M := by
  cases κ with
  | none => exact h1
  | some p => exact max_le (h2 p.1 p.2 rfl).1 (h2 p.1 p.2 rfl).2

private theorem optPair_le_max (κ : Option (ℕ × ℕ)) :
    optPairNum κ ≤ optPairMax κ ∧ optPairDen κ ≤ optPairMax κ := by
  cases κ with
  | none => exact ⟨Nat.zero_le 1, le_rfl⟩
  | some p => exact ⟨le_max_left _ _, le_max_right _ _⟩

private theorem optPairNum_eq (κ : Option (ℕ × ℕ)) :
    optPairNum κ = match κ with | none => 0 | some (a, _) => a := by cases κ <;> rfl

private theorem optPairDen_eq (κ : Option (ℕ × ℕ)) :
    optPairDen κ = match κ with | none => 1 | some (_, b) => b := by cases κ <;> rfl

set_option maxHeartbeats 800000 in
-- Multi-stage prefix parser execution proof.
open Classical in
private theorem parsePrefixStmt_exec {W n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (rest : List ℕ)
    (hW : 2 * (([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++
        Code.encode (Value := ℕ) κ).length) + 20 < W)
    (hvals : ∀ w ∈ ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++
        Code.encode (Value := ℕ) κ), w + 4 < W) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn piW
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let zf : ℕ := if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)) then 1 else 0
    let kN : ℕ := optPairNum κ
    let kD : ℕ := optPairDen κ
    ∃ env' steps,
      Exec [] W parsePrefixStmt
        ⟨Env.empty, [],
          [n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
            Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++
            Code.encode (Value := ℕ) κ ++ rest, []⟩
        ⟨env', [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray], rest, []⟩ steps ∧
      steps ≤ 12 * ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++
        Code.encode (Value := ℕ) κ).length + 40 ∧
      env' vN = n ∧ env' vM = m ∧
      env' vVCnt = G.vertexSet.toFinite.toFinset.card ∧
      env' vECnt = G.edgeSet.toFinite.toFinset.card ∧
      env' vEpA = 0 ∧ env' vPiA = 1 ∧ env' vCVA = 2 ∧ env' vCEA = 3 ∧
      env' vKN = kN ∧ env' vKD = kD ∧ env' vZeroOpt = zf := by
  classical
  intro epFlat piList cVList cEList zf kN kD
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let cVOpts := List.ofFn cV
  let cEOpts := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cE
  let cVFlat := (cVOpts.map fun o => match o with | none => [0] | some k => [1, k]).flatten
  let cEFlat := (cEOpts.map fun o => match o with | none => [0] | some k => [1, k]).flatten
  let kFlat := match κ with | none => [0] | some (num, den) => [1, num, den]
  let pref := [n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
    Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ
  have hpref : pref =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kFlat := by
    have hsp := code_shared_prefix G piW cV cE κ
    have hcvf : cVFlat = (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten := by
      simp [cVFlat, cVOpts, List.map_ofFn, Function.comp_def]
    have hcef : cEFlat = ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        match cE e with | none => [0] | some k => [1, k]).flatten := by
      simp [cEFlat, cEOpts, List.map_map, Function.comp_def]
    rw [hcvf, hcef]
    dsimp only [pref]
    rw [show [n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
          Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ =
          [n, m] ++ (Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
            Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ) by
          simp [List.append_assoc]]
    rw [hsp]; simp [vList, eList, eCard, epFlat, piList, kFlat, List.append_assoc]
  have h1W : 1 < W := by omega
  have hmem : ∀ w, w ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++
      (n :: piList) ++ (n :: cVFlat) ++ (eCard :: cEFlat) ++ kFlat → w + 4 < W :=
    fun w hw => hvals w (by change w ∈ pref; rw [hpref]; exact hw)
  have hplen : pref.length = 8 + vList.length + eList.length + epFlat.length + piList.length +
      cVFlat.length + cEFlat.length + kFlat.length := by
    rw [hpref]; simp; omega
  have hW_pref : 2 * pref.length + 20 < W := hW
  have hvLen : vList.length = G.vertexSet.toFinite.toFinset.card := by simp [vList, Finset.length_sort]
  have heLen : eList.length = G.edgeSet.toFinite.toFinset.card := by simp [eList, Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe G.edgeSet.toFinite.toFinset
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    dsimp only [eCard]; omega
  have hepLen : epFlat.length = 2 * eCard := by
    have haux : ∀ l : List G.edgeSet, (l.map fun e => let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    dsimp only [epFlat]; rw [haux, hcardSub]
  have hcVLen : cVOpts.length = n := by simp [cVOpts]
  have hcELen : cEOpts.length = eCard := by dsimp only [cEOpts]; rw [List.length_map, hcardSub]
  have hpiLen : piList.length = n := by simp [piList]
  have hcVFlat_ge : n ≤ cVFlat.length := by
    have haux : ∀ l : List (Option ℕ), l.length ≤ (l.map fun o => match o with | none => [0] | some k => [1, k]).flatten.length := by
      intro l; induction l with | nil => simp | cons o _ ih => cases o <;> simp at ih ⊢ <;> omega
    exact hcVLen ▸ haux cVOpts
  have hcEFlat_ge : eCard ≤ cEFlat.length := by
    have haux : ∀ l : List (Option ℕ), l.length ≤ (l.map fun o => match o with | none => [0] | some k => [1, k]).flatten.length := by
      intro l; induction l with | nil => simp | cons o _ ih => cases o <;> simp at ih ⊢ <;> omega
    exact hcELen ▸ haux cEOpts
  have hnW := hmem n (by simp); have hmW := hmem m (by simp)
  have hvcW := hmem vList.length (by simp); have hecW := hmem eList.length (by simp)
  have hecardW := hmem eCard (by simp)
  -- Execute step-by-step
  let s_after_cE := kFlat ++ rest
  let s_after_cV := eCard :: cEFlat ++ s_after_cE
  let s_after_pi := n :: cVFlat ++ s_after_cV
  let s_after_ep := n :: piList ++ s_after_pi
  let s_after_e := eCard :: epFlat ++ s_after_ep
  let s_after_v := eList.length :: eList ++ s_after_e
  let s_after_m := vList.length :: vList ++ s_after_v
  have hIn0 : pref ++ rest = n :: m :: s_after_m := by
    rw [hpref]; simp [s_after_m, s_after_v, s_after_e, s_after_ep, s_after_pi, s_after_cV, s_after_cE, List.append_assoc]
  let e0 := Env.empty.set vZeroOpt 0
  let e1 := e0.set vN n; let e2 := e1.set vM m; let e3 := e2.set vVCnt vList.length
  have st0 : Exec [] W (.setVar vZeroOpt (.lit 0)) ⟨Env.empty, [], pref ++ rest, []⟩ ⟨e0, [], pref ++ rest, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have st1 : Exec [] W (.readIn vN) ⟨e0, [], pref ++ rest, []⟩ ⟨e1, [], m :: s_after_m, []⟩ 1 :=
    .readIn _ hIn0 (by omega)
  have st2 : Exec [] W (.readIn vM) ⟨e1, [], m :: s_after_m, []⟩ ⟨e2, [], s_after_m, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have st3 : Exec [] W (.readIn vVCnt) ⟨e2, [], s_after_m, []⟩ ⟨e3, [], vList ++ s_after_v, []⟩ 1 :=
    .readIn _ rfl (by omega)
  obtain ⟨e4, k4, st4, hk4, hp4⟩ := skipN_exec (procs := []) (W := W) (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := vList) (rest := s_after_v) (st := ⟨e3, [], vList ++ s_after_v, []⟩)
    h1W (by simp [e3]) (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
  let e5 := e4.set vECnt eList.length
  have st5 : Exec [] W (.readIn vECnt) ⟨e4, [], s_after_v, []⟩ ⟨e5, [], eList ++ s_after_e, []⟩ 1 :=
    .readIn _ rfl (by omega)
  obtain ⟨e6, k6, st6, hk6, hp6⟩ := skipN_exec (procs := []) (W := W) (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := eList) (rest := s_after_e) (st := ⟨e5, [], eList ++ s_after_e, []⟩)
    h1W (by simp [e5]) (by omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
  let e7 := e6.set vECard1 eCard; let e8 := e7.set vPos (eCard + eCard)
  have st7 : Exec [] W (.readIn vECard1) ⟨e6, [], s_after_e, []⟩ ⟨e7, [], epFlat ++ s_after_ep, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have st8 : Exec [] W (.setVar vPos (.bin .add (.var vECard1) (.var vECard1)))
      ⟨e7, [], epFlat ++ s_after_ep, []⟩ ⟨e8, [], epFlat ++ s_after_ep, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨e9, k9, st9, hk9, hEp9, hp9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vEpA) (lenV := vPos) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := s_after_ep) (st := ⟨e8, [], epFlat ++ s_after_ep, []⟩)
    h1W (by dsimp only; simp only [e8, Env.set_self]; rw [hepLen]; omega) (by omega) (by change 0 < W; omega) rfl
    (fun w hw => by have := hmem w (by simp [hw]); omega)
  let e10 := e9.set vNPi n
  have st10 : Exec [] W (.readIn vNPi) ⟨e9, [epFlat.toArray], s_after_ep, []⟩
      ⟨e10, [epFlat.toArray], piList ++ s_after_pi, []⟩ 1 := .readIn _ rfl (by omega)
  obtain ⟨e11, k11, st11, hk11, hPi11, hp11⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vPiA) (lenV := vNPi) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := piList) (rest := s_after_pi) (st := ⟨e10, [epFlat.toArray], piList ++ s_after_pi, []⟩)
    h1W (by dsimp only; simp only [e10, Env.set_self, hpiLen]) (by omega) (by change 1 < W; omega) rfl
    (fun w hw => by have := hmem w (by simp [hw]); omega)
  let e12 := e11.set vNCV n
  have st12 : Exec [] W (.readIn vNCV) ⟨e11, [epFlat.toArray, piList.toArray], s_after_pi, []⟩
      ⟨e12, [epFlat.toArray, piList.toArray], cVFlat ++ s_after_cV, []⟩ 1 := .readIn _ rfl (by omega)
  have h12_z : e12 vZeroOpt = 0 := by
    simp only [e12, Env.set_ne _ _ (by decide : vZeroOpt ≠ vNCV)]
    rw [hp11 vZeroOpt (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : vZeroOpt ≠ vNPi)]
    rw [hp9 vZeroOpt (by decide) (by decide) (by decide)]; dsimp only
    simp only [e8, e7, Env.set_ne _ _ (by decide : vZeroOpt ≠ vPos), Env.set_ne _ _ (by decide : vZeroOpt ≠ vECard1)]
    rw [hp6 vZeroOpt (by decide) (by decide)]; dsimp only
    simp only [e5, Env.set_ne _ _ (by decide : vZeroOpt ≠ vECnt)]
    rw [hp4 vZeroOpt (by decide) (by decide)]; simp [e3, e2, e1, e0]
  have hcVVals : ∀ o ∈ cVOpts, ∀ k, o = some k → k < W := by
    intro o ho k rfl
    have hmemk : k ∈ cVFlat := by
      dsimp only [cVFlat]; rw [List.mem_flatten]
      exact ⟨[1, k], List.mem_map.mpr ⟨some k, ho, rfl⟩, by simp⟩
    have := hmem k (by simp [hmemk]); omega
  obtain ⟨e13, k13, st13, hk13, hCV13, hz13, hp13⟩ := readOptArray_exec (W := W)
    (arrV := vCVA) (lenV := vNCV) (idxV := vIdx) (tagV := vTmp) (valV := vVal) (zflagV := vZeroOpt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (opts := cVOpts) (rest := s_after_cV)
    (st := ⟨e12, [epFlat.toArray, piList.toArray], cVFlat ++ s_after_cV, []⟩) (zf0 := 0)
    h1W (by simp [e12, hcVLen]) h12_z (Or.inl rfl) (by change 2 < W; omega) (by omega) rfl hcVVals
  have hcVList_eq : (cVOpts.map fun o => o.getD 0) = cVList := by
    simp [cVOpts, cVList, List.map_ofFn, Function.comp_def]
  rw [hcVList_eq] at st13
  let zf1 := if (0 : ℕ) = 1 ∨ some 0 ∈ cVOpts then 1 else 0
  have hzf1_01 : zf1 = 0 ∨ zf1 = 1 := by dsimp only [zf1]; split_ifs <;> simp
  let e14 := e13.set vECard2 eCard
  have st14 : Exec [] W (.readIn vECard2) ⟨e13, [epFlat.toArray, piList.toArray, cVList.toArray], s_after_cV, []⟩
      ⟨e14, [epFlat.toArray, piList.toArray, cVList.toArray], cEFlat ++ s_after_cE, []⟩ 1 := .readIn _ rfl (by omega)
  have hcEVals : ∀ o ∈ cEOpts, ∀ k, o = some k → k < W := by
    intro o ho k rfl
    have hmemk : k ∈ cEFlat := by
      dsimp only [cEFlat]; rw [List.mem_flatten]
      exact ⟨[1, k], List.mem_map.mpr ⟨some k, ho, rfl⟩, by simp⟩
    have := hmem k (by simp [hmemk]); omega
  obtain ⟨e15, k15, st15, hk15, hCE15, hz15, hp15⟩ := readOptArray_exec (W := W)
    (arrV := vCEA) (lenV := vECard2) (idxV := vIdx) (tagV := vTmp) (valV := vVal) (zflagV := vZeroOpt)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (opts := cEOpts) (rest := s_after_cE)
    (st := ⟨e14, [epFlat.toArray, piList.toArray, cVList.toArray], cEFlat ++ s_after_cE, []⟩) (zf0 := zf1)
    h1W (by simp [e14, hcELen]) (by simp [e14, hz13, zf1]) hzf1_01 (by change 3 < W; omega) (by omega) rfl hcEVals
  have hcEList_eq : (cEOpts.map fun o => o.getD 0) = cEList := by
    simp [cEOpts, cEList, List.map_map, Function.comp_def]
  rw [hcEList_eq] at st15
  let hp4All := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  have hstepK : ∃ env' kk,
      Exec [] W (.seq (.readIn vTmp) (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
          (.seq (.setVar vKN (.lit 0)) (.setVar vKD (.lit 1)))
          (.seq (.readIn vKN) (.seq (.readIn vKD)
            (.ifThenElse (.bin .eq (.var vKN) (.lit 0)) (.setVar vZeroOpt (.lit 1)) .skip)))))
        ⟨e15, hp4All, kFlat ++ rest, []⟩ ⟨env', hp4All, rest, []⟩ kk ∧
      kk ≤ 7 ∧ env' vKN = kN ∧ env' vKD = kD ∧ env' vZeroOpt = zf ∧
      (∀ z, z ≠ vTmp → z ≠ vKN → z ≠ vKD → z ≠ vZeroOpt → env' z = e15 z) := by
    have hmemCV : some 0 ∈ cVOpts ↔ ∃ v, cV v = some 0 := by simp [cVOpts, List.mem_ofFn]
    have hmemCE : some 0 ∈ cEOpts ↔ ∃ e, cE e = some 0 := by
      simp [cEOpts, List.mem_map, Finset.mem_sort]
    cases hκ : κ with
    | none =>
      let ea := e15.set vTmp 0; let eb := ea.set vKN 0; let ec := eb.set vKD 1
      have r1 : Exec [] W (.readIn vTmp) ⟨e15, hp4All, 0 :: rest, []⟩ ⟨ea, hp4All, rest, []⟩ 1 :=
        .readIn _ rfl (by omega)
      have hc_t : evalExpr W ea (.bin .eq (.var vTmp) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, ea, show 0 < W by omega, h1W]
      have hif : Exec [] W (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
          (.seq (.setVar vKN (.lit 0)) (.setVar vKD (.lit 1)))
          (.seq (.readIn vKN) (.seq (.readIn vKD)
            (.ifThenElse (.bin .eq (.var vKN) (.lit 0)) (.setVar vZeroOpt (.lit 1)) .skip))))
          ⟨ea, hp4All, rest, []⟩ ⟨ec, hp4All, rest, []⟩ 3 :=
        .ifTrue hc_t (by decide)
          (.seq (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
            (.setVar _ (by simp [evalExpr, h1W])))
      dsimp only [kFlat]; rw [hκ]; simp only [List.cons_append, List.nil_append]
      refine ⟨ec, _, .seq r1 hif, by omega, by simp [ec, eb, kN, optPairNum, hκ], by simp [ec, kD, optPairDen, hκ], ?_, fun z h1 h2 h3 _ => by simp [ec, eb, ea, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]⟩
      simp only [ec, eb, ea, Env.set_ne _ _ (by decide : vZeroOpt ≠ vKD),
        Env.set_ne _ _ (by decide : vZeroOpt ≠ vKN), Env.set_ne _ _ (by decide : vZeroOpt ≠ vTmp),
        hz15, zf1, zf, hκ, hmemCV, hmemCE]
      by_cases h1 : ∃ v, cV v = some 0 <;> by_cases h2 : ∃ e, cE e = some 0 <;> simp [h1, h2]
    | some p =>
      rcases p with ⟨num, den⟩
      have hnumW : num < W := by have := hmem num (by simp [kFlat, hκ]); omega
      have hdenW : den < W := by have := hmem den (by simp [kFlat, hκ]); omega
      let ea := e15.set vTmp 1; let eb := ea.set vKN num; let ec := eb.set vKD den
      have r1 : Exec [] W (.readIn vTmp) ⟨e15, hp4All, 1 :: num :: den :: rest, []⟩ ⟨ea, hp4All, num :: den :: rest, []⟩ 1 :=
        .readIn _ rfl h1W
      have r2 : Exec [] W (.readIn vKN) ⟨ea, hp4All, num :: den :: rest, []⟩ ⟨eb, hp4All, den :: rest, []⟩ 1 :=
        .readIn _ rfl hnumW
      have r3 : Exec [] W (.readIn vKD) ⟨eb, hp4All, den :: rest, []⟩ ⟨ec, hp4All, rest, []⟩ 1 :=
        .readIn _ rfl hdenW
      have hc_f : evalExpr W ea (.bin .eq (.var vTmp) (.lit 0)) = some 0 := by
        simp [evalExpr, evalBinOp, ea, h1W, show 0 < W by omega]
      by_cases hnum0 : num = 0
      · subst hnum0
        let ed := ec.set vZeroOpt 1
        have hc_z : evalExpr W ec (.bin .eq (.var vKN) (.lit 0)) = some 1 := by
          simp [evalExpr, evalBinOp, ec, eb, show 0 < W by omega, h1W]
        have hifZ : Exec [] W (.ifThenElse (.bin .eq (.var vKN) (.lit 0)) (.setVar vZeroOpt (.lit 1)) .skip)
            ⟨ec, hp4All, rest, []⟩ ⟨ed, hp4All, rest, []⟩ 2 :=
          .ifTrue hc_z (by decide)
            (.setVar _ (by simp [evalExpr, h1W]))
        dsimp only [kFlat]; rw [hκ]; simp only [List.cons_append, List.nil_append]
        refine ⟨ed, _, .seq r1 (.ifFalse hc_f
          (.seq r2 (.seq r3 hifZ))), by omega,
          by simp [ed, ec, eb, kN, optPairNum, hκ], by simp [ed, ec, kD, optPairDen, hκ],
          by simp [ed, zf, hκ], fun z h1 h2 h3 h4 => by simp [ed, ec, eb, ea, Env.set_ne _ _ h4, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]⟩
      · have hc_nz : evalExpr W ec (.bin .eq (.var vKN) (.lit 0)) = some 0 := by
          simp [evalExpr, evalBinOp, ec, eb, hnum0, hnumW, show 0 < W by omega, h1W]
        have hifZ : Exec [] W (.ifThenElse (.bin .eq (.var vKN) (.lit 0)) (.setVar vZeroOpt (.lit 1)) .skip)
            ⟨ec, hp4All, rest, []⟩ ⟨ec, hp4All, rest, []⟩ 2 :=
          .ifFalse hc_nz (.skip _)
        dsimp only [kFlat]; rw [hκ]; simp only [List.cons_append, List.nil_append]
        refine ⟨ec, _, .seq r1 (.ifFalse hc_f
          (.seq r2 (.seq r3 hifZ))), by omega,
          by simp [ec, eb, kN, optPairNum, hκ], by simp [ec, kD, optPairDen, hκ], ?_,
          fun z h1 h2 h3 _ => by simp [ec, eb, ea, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]⟩
        simp only [ec, eb, ea, Env.set_ne _ _ (by decide : vZeroOpt ≠ vKD),
          Env.set_ne _ _ (by decide : vZeroOpt ≠ vKN), Env.set_ne _ _ (by decide : vZeroOpt ≠ vTmp),
          hz15, zf1, zf, hκ, hnum0, hmemCV, hmemCE]
        by_cases h1 : ∃ v, cV v = some 0 <;> by_cases h2 : ∃ e, cE e = some 0 <;> simp [h1, h2, hnum0]
  obtain ⟨env', kk, stK, hkk, hKN', hKD', hZF', hpK⟩ := hstepK
  -- Variable preservation through the entire prefix
  have hpres_all : ∀ z, z ≠ vTmp → z ≠ vKN → z ≠ vKD → z ≠ vZeroOpt → z ≠ vCEA → z ≠ vIdx →
      z ≠ vVal → z ≠ vECard2 → z ≠ vCVA → z ≠ vNCV → z ≠ vPiA → z ≠ vNPi → z ≠ vEpA →
      z ≠ vPos → z ≠ vECard1 → z ≠ vECnt → env' z = e3 z := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    rw [hpK z h1 h2 h3 h4, hp15 z h5 h6 h1 h7 h4]; dsimp only [e14]
    rw [Env.set_ne _ _ h8, hp13 z h9 h6 h1 h7 h4]; dsimp only [e12]
    rw [Env.set_ne _ _ h10, hp11 z h11 h6 h1]; dsimp only [e10]
    rw [Env.set_ne _ _ h12, hp9 z h13 h6 h1]; dsimp only [e8, e7]
    rw [Env.set_ne _ _ h14, Env.set_ne _ _ h15, hp6 z h6 h1]; dsimp only [e5]
    rw [Env.set_ne _ _ h16, hp4 z h6 h1]
  have hE15_Ep : e15 vEpA = 0 := by
    rw [hp15 vEpA (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e14]
    rw [Env.set_ne _ _ (by decide : vEpA ≠ vECard2), hp13 vEpA (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e12]
    rw [Env.set_ne _ _ (by decide : vEpA ≠ vNCV), hp11 vEpA (by decide) (by decide) (by decide)]; dsimp only [e10]
    rw [Env.set_ne _ _ (by decide : vEpA ≠ vNPi)]; exact hEp9
  have hE15_Pi : e15 vPiA = 1 := by
    rw [hp15 vPiA (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e14]
    rw [Env.set_ne _ _ (by decide : vPiA ≠ vECard2), hp13 vPiA (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e12]
    rw [Env.set_ne _ _ (by decide : vPiA ≠ vNCV)]; exact hPi11
  have hE15_CV : e15 vCVA = 2 := by
    rw [hp15 vCVA (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e14]
    rw [Env.set_ne _ _ (by decide : vCVA ≠ vECard2)]; exact hCV13
  have hE15_EC : e15 vECnt = eList.length := by
    rw [hp15 vECnt (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e14]
    rw [Env.set_ne _ _ (by decide : vECnt ≠ vECard2), hp13 vECnt (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [e12]
    rw [Env.set_ne _ _ (by decide : vECnt ≠ vNCV), hp11 vECnt (by decide) (by decide) (by decide)]; dsimp only [e10]
    rw [Env.set_ne _ _ (by decide : vECnt ≠ vNPi), hp9 vECnt (by decide) (by decide) (by decide)]; dsimp only [e8, e7]
    rw [Env.set_ne _ _ (by decide : vECnt ≠ vPos), Env.set_ne _ _ (by decide : vECnt ≠ vECard1),
      hp6 vECnt (by decide) (by decide)]; simp [e5]
  refine ⟨env', _,
    .seq st0 (.seq st1 (.seq st2 (.seq st3 (.seq st4 (.seq st5 (.seq st6 (.seq st7 (.seq st8
      (.seq st9 (.seq st10 (.seq st11 (.seq st12 (.seq st13 (.seq st14 (.seq st15 stK))))))))))))))),
    by change _ ≤ 12 * pref.length + 40; omega,
    by rw [hpres_all vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [e3, e2, e1],
    by rw [hpres_all vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [e3, e2],
    by rw [hpres_all vVCnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [e3, hvLen],
    by rw [hpK vECnt (by decide) (by decide) (by decide) (by decide), hE15_EC, heLen],
    by rw [hpK vEpA (by decide) (by decide) (by decide) (by decide), hE15_Ep],
    by rw [hpK vPiA (by decide) (by decide) (by decide) (by decide), hE15_Pi],
    by rw [hpK vCVA (by decide) (by decide) (by decide) (by decide), hE15_CV],
    by rw [hpK vCEA (by decide) (by decide) (by decide) (by decide), hCE15]; rfl,
    hKN', hKD', hZF'⟩

/-- Validate all `ValidCutProp` conditions in `O(n + m)` exact integer arithmetic. -/
private def validateCutStmt : Stmt :=
  .seq (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .eq (.var vZeroOpt) (.lit 0))
            (.bin .and (.bin .le (.lit 2) (.var vN))
              (.bin .and (.bin .le (.lit 1) (.var vU))
                (.bin .and (.bin .le (.lit 1) (.var vDel))
                  (.bin .le (.var vDel) (.var vU)))))))))
    (.ifThenElse (.var vValid)
      (.seq (.setVar vU2 (.bin .mul (.var vU) (.var vU)))
        (.seq (.setVar vPiTot (.lit 0))
          (.seq (.setVar vIdx (.lit 0))
            (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN)))
              (.seq (.load vVal (.var vPiA) (.var vIdx))
                (.seq (.load vTmp (.var vCVA) (.var vIdx))
                  (.seq (.ifThenElse
                      (.bin .and (.bin .le (.lit 1) (.var vVal))
                        (.bin .and (.bin .le (.var vVal) (.var vU2))
                          (.bin .le (.var vTmp) (.var vU2))))
                      (.setVar vPiTot (.bin .add (.var vPiTot) (.var vVal)))
                      (.setVar vValid (.lit 0)))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))
              (.seq (.setVar vIdx (.lit 0))
                (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM)))
                  (.seq (.load vVal (.var vCEA) (.var vIdx))
                    (.seq (.setVar vPos (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
                      (.seq (.load vHead (.var vEpA) (.var vPos))
                        (.seq (.load vTmp (.var vCVA) (.var vHead))
                          (.seq (.ifThenElse
                              (.bin .and (.bin .le (.var vVal) (.var vU2))
                                (.bin .or (.bin .less (.lit 0) (.var vVal)) (.bin .less (.lit 0) (.var vTmp))))
                              .skip (.setVar vValid (.lit 0)))
                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
                  (.ifThenElse (.bin .and (.var vValid) (.bin .less (.lit 0) (.var vKN)))
                    (.seq (.ifThenElse
                        (.bin .and (.bin .le (.lit 1) (.var vKD))
                          (.bin .and (.bin .le (.var vKD) (.var vU))
                            (.bin .and (.bin .le (.var vKD) (.var vKN))
                              (.bin .le (.var vKN) (.var vU2)))))
                        .skip (.setVar vValid (.lit 0)))
                      (.seq (.setVar vIdx (.lit 0))
                        (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN)))
                          (.seq (.load vVal (.var vPiA) (.var vIdx))
                            (.seq (.ifThenElse
                                (.bin .le (.bin .mul (.var vVal) (.bin .add (.var vKN) (.var vKD)))
                                  (.bin .mul (.var vPiTot) (.var vKN)))
                                .skip (.setVar vValid (.lit 0)))
                              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
                    .skip)))))))
      .skip)

private theorem validateCutStmt_wf (procs : List Proc) : validateCutStmt.wfCalls procs := by
  simp [validateCutStmt, Stmt.wfCalls]

set_option maxHeartbeats 800000 in
-- Three sequential linear validation loops over vertices, edges, and kappa feasibility.
open Classical in
private theorem validateCutStmt_exec {W n m U delta : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (piW : Fin n → ℕ) (cV : Fin n → Option ℕ) (cE : G.edgeSet → Option ℕ)
    (κ : Option (ℕ × ℕ)) (ev0 : Env) (rest out : List ℕ)
    (hW : (max (max (max n m) (max U delta))
      (max ((List.ofFn piW).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optPairMax κ)))) + 4) ^ 6 + 100 < W)
    (hN : ev0 vN = n) (hM : ev0 vM = m)
    (hVC : ev0 vVCnt = G.vertexSet.toFinite.toFinset.card)
    (hEC : ev0 vECnt = G.edgeSet.toFinite.toFinset.card)
    (hEp : ev0 vEpA = 0) (hPi : ev0 vPiA = 1) (hCV : ev0 vCVA = 2) (hCE : ev0 vCEA = 3)
    (hKN : ev0 vKN = optPairNum κ)
    (hKD : ev0 vKD = optPairDen κ)
    (hZF : ev0 vZeroOpt = if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)) then 1 else 0)
    (hU : ev0 vU = U) (hDel : ev0 vDel = delta) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn piW
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
    ∃ env' steps,
      Exec [] W validateCutStmt ⟨ev0, hp, rest, out⟩ ⟨env', hp, rest, out⟩ steps ∧
      steps ≤ (if G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ then 20 * (n + m + 2) else 3) ∧
      env' vValid = (if ValidCutProp G piW cV cE κ U delta then 1 else 0) ∧
      (∀ z, z ≠ vValid → z ≠ vU2 → z ≠ vPiTot → z ≠ vIdx → z ≠ vPos → z ≠ vTmp → z ≠ vVal → z ≠ vHead → env' z = ev0 z) := by
  classical
  intro epFlat piList cVList cEList hp
  set B := max (max (max n m) (max U delta))
    (max ((List.ofFn piW).foldr max 0)
      (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
        (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
          (optPairMax κ))))
  have hB1 : 1 ≤ B + 4 := by omega
  have hB_pow : ∀ k, k ≤ 6 → (B + 4) ^ k ≤ (B + 4) ^ 6 := fun k hk => Nat.pow_le_pow_right hB1 hk
  have hB_lt : B + 4 < W := lt_of_le_of_lt (by simpa using hB_pow 1 (by decide)) (by omega)
  have h2B_W : 2 * B + 4 < W := by
    have hsq : (B + 4) ^ 2 = B * B + 8 * B + 16 := by ring
    have := hB_pow 2 (by decide); omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have hn_le : n ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm_le : m ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hU_le : U ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hd_le : delta ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hvc_le : G.vertexSet.toFinite.toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hec_le : G.edgeSet.toFinite.toFinset.card ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hfold_le : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l; induction l with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro x hx; simp only [List.foldr_cons]; rcases List.mem_cons.mp hx with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih x ht) (le_max_right _ _)
  have hpi_le : ∀ v : Fin n, piW v ≤ B := fun v =>
    le_trans (hfold_le _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩)) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hcV_le : ∀ v : Fin n, (cV v).getD 0 ≤ B := fun v =>
    le_trans (hfold_le _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hcE_le : ∀ e : G.edgeSet, (cE e).getD 0 ≤ B := fun e =>
    le_trans (hfold_le _ _ (List.mem_map.mpr ⟨e, Finset.mem_sort _ |>.mpr (by simp), rfl⟩))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  let kN := optPairNum κ
  let kD := optPairDen κ
  have hκ_B : optPairMax κ ≤ B :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hkN_le : kN ≤ B := le_trans (optPair_le_max κ).1 hκ_B
  have hkD_le : kD ≤ B := le_trans (optPair_le_max κ).2 hκ_B
  have hU2_W : U * U < W := by
    have : U * U ≤ (B + 4) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have := hB_pow 2 (by decide); omega
  -- Evaluate initial header check
  let pHdr : Prop := G.vertexSet.toFinite.toFinset.card = n ∧ G.edgeSet.toFinite.toFinset.card = m ∧
    (¬ ((∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)))) ∧
    2 ≤ n ∧ 1 ≤ U ∧ 1 ≤ delta ∧ delta ≤ U
  let bHdr : ℕ := if pHdr then 1 else 0
  let ev1 := ev0.set vValid bHdr
  have sHdr : Exec [] W (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .eq (.var vZeroOpt) (.lit 0))
            (.bin .and (.bin .le (.lit 2) (.var vN))
              (.bin .and (.bin .le (.lit 1) (.var vU))
                (.bin .and (.bin .le (.lit 1) (.var vDel))
                  (.bin .le (.var vDel) (.var vU)))))))))
      ⟨ev0, hp, rest, out⟩ ⟨ev1, hp, rest, out⟩ 1 := by
    refine .setVar _ ?_
    have hAnd : ∀ {a b : Prop} [Decidable a] [Decidable b],
        evalBinOp W .and (if a then 1 else 0) (if b then 1 else 0) = some (if a ∧ b then 1 else 0) := by
      intro a b _ _; by_cases ha : a <;> by_cases hb : b <;> simp [evalBinOp, ha, hb, show 0 < W by omega, h1W]
    have hEq : ∀ {a b : ℕ}, a < W → b < W → evalBinOp W .eq a b = some (if a = b then 1 else 0) := by
      intro a b ha hb; by_cases h : a = b <;> simp [evalBinOp, ha, hb, h, show 0 < W by omega, h1W]
    have hLe : ∀ {a b : ℕ}, a < W → b < W → evalBinOp W .le a b = some (if a ≤ b then 1 else 0) := by
      intro a b ha hb; by_cases h : a ≤ b <;> simp [evalBinOp, ha, hb, h, show 0 < W by omega, h1W]
    have hzf0 : (if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)) then 1 else 0) < W := by
      split_ifs <;> omega
    have hzf_eq : ((if (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)) then 1 else 0) = 0) ↔
        ¬ ((∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d))) := by
      by_cases h : (∃ v, cV v = some 0) ∨ (∃ e, cE e = some 0) ∨ (∃ d, κ = some (0, d)) <;>
        simp only [h, ↓reduceIte, Nat.one_ne_zero, not_true_eq_false, not_false_eq_true]
    simp only [evalExpr, hVC, hN, hEC, hM, hZF, hU, hDel,
      show G.vertexSet.toFinite.toFinset.card < W by omega, show n < W by omega,
      show G.edgeSet.toFinite.toFinset.card < W by omega, show m < W by omega,
      show U < W by omega, show delta < W by omega, show 0 < W by omega, h1W, h2W, hzf0,
      ↓reduceIte, Bind.bind, Option.bind, hEq, hLe, hAnd]
    congr 1; simp only [bHdr, pHdr, hzf_eq]
  by_cases hH : pHdr
  · rcases hH with ⟨hVeq, hEeq, hNoZ, hn2, hU1, hd1, hdU⟩
    have hVuniv : G.vertexSet = Set.univ := (set_eq_univ_iff_card_eq _).mpr hVeq
    have hEuniv : G.edgeSet = Set.univ := (set_eq_univ_iff_card_eq _).mpr hEeq
    have hsortE := sort_edgeSet_univ G hEuniv
    have hcEList_eq : cEList = List.ofFn fun e : Fin m => (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 := by
      dsimp only [cEList]; rw [hsortE, List.map_ofFn]; rfl
    have hepFlat_eq : epFlat = (List.ofFn fun e : Fin m =>
        let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩; [p.1.val, p.2.val]).flatten := by
      dsimp only [epFlat]; rw [hsortE, List.map_ofFn]; rfl
    have hepLen : epFlat.length = 2 * m := by
      rw [hepFlat_eq]
      have haux : ∀ f : Fin m → ℕ × ℕ, (List.ofFn fun e => [(f e).1, (f e).2]).flatten.length = 2 * m := by
        intro f; rw [List.length_flatten, List.map_ofFn]
        have : (List.length ∘ fun e : Fin m => [(f e).1, (f e).2]) = fun _ => 2 := funext fun _ => rfl
        rw [this, List.ofFn_const, List.sum_replicate, smul_eq_mul]; omega
      exact haux fun e => let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩; (p.1.val, p.2.val)
    have hep_head : ∀ (e : Fin m), epFlat[2 * e.val + 1]'(by omega) = (G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩).2.val := by
      intro e; simp only [hepFlat_eq]
      let l : List (ℕ × ℕ) := List.ofFn fun i : Fin m =>
        let p := G.endpoints ⟨i, hEuniv ▸ Set.mem_univ i⟩; (p.1.val, p.2.val)
      have hfl : (List.ofFn fun i : Fin m => let p := G.endpoints ⟨i, hEuniv ▸ Set.mem_univ i⟩; [p.1.val, p.2.val]).flatten =
          (l.map fun p => [p.1, p.2]).flatten := by simp [l, List.map_ofFn, Function.comp_def]
      have hlen_fl : ∀ xs : List (ℕ × ℕ), (xs.map fun p => [p.1, p.2]).flatten.length = 2 * xs.length := by
        intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
      have haux : ∀ (xs : List (ℕ × ℕ)) (i : ℕ) (hi : i < xs.length),
          ((xs.map fun p => [p.1, p.2]).flatten)[2 * i + 1]'(by rw [hlen_fl]; omega) = xs[i].2 := by
        intro xs; induction xs with
        | nil => intro _ hi; simp at hi
        | cons a t ih =>
          intro i hi; cases i with
          | zero => simp
          | succ j => simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using ih j (by simpa using hi)
      have h := haux l e.val (by simp [l])
      simp only [hfl]; simpa [l] using h
    have hV1 : ev1 vValid = 1 := by
      simp only [ev1, Env.set_self, bHdr, pHdr, hVeq, hEeq, hNoZ, hn2, hU1, hd1, hdU, not_false_eq_true, and_self, ↓reduceIte]
    let ev2 := ev1.set vU2 (U * U); let ev3 := ev2.set vPiTot 0; let ev4 := ev3.set vIdx 0
    have sU2 : Exec [] W (.setVar vU2 (.bin .mul (.var vU) (.var vU))) ⟨ev1, hp, rest, out⟩ ⟨ev2, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, ev1, hU, show U < W by omega, hU2_W])
    have sPT : Exec [] W (.setVar vPiTot (.lit 0)) ⟨ev2, hp, rest, out⟩ ⟨ev3, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have sI0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev3, hp, rest, out⟩ ⟨ev4, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    -- Loop 1: check `piW` and `cV`, accumulate `piTot`
    let pVerts : Prop := ∀ v : Fin n, 1 ≤ piW v ∧ piW v ≤ U * U ∧ (cV v).getD 0 ≤ U * U
    have hLoop1 : ∀ (i : ℕ) (ev : Env) (ok : Bool) (acc : ℕ),
        i ≤ n → ev vN = n → ev vU2 = U * U → ev vPiA = 1 → ev vCVA = 2 →
        ev vIdx = i → ev vValid = (if ok then 1 else 0) → ev vPiTot = acc →
        (ok = true → (∀ v : Fin n, v.val < i → 1 ≤ piW v ∧ piW v ≤ U * U ∧ (cV v).getD 0 ≤ U * U) ∧
          acc = ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val < i), piW v) →
        (ok = false → ¬ pVerts) →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN)))
            (.seq (.load vVal (.var vPiA) (.var vIdx))
              (.seq (.load vTmp (.var vCVA) (.var vIdx))
                (.seq (.ifThenElse
                    (.bin .and (.bin .le (.lit 1) (.var vVal))
                      (.bin .and (.bin .le (.var vVal) (.var vU2)) (.bin .le (.var vTmp) (.var vU2))))
                    (.setVar vPiTot (.bin .add (.var vPiTot) (.var vVal))) (.setVar vValid (.lit 0)))
                  (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))
            ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
          steps ≤ 7 * (n - i) + 1 ∧
          ev' vValid = (if ok = true ∧ pVerts then 1 else 0) ∧
          (ok = true ∧ pVerts → ev' vPiTot = ∑ v : Fin n, piW v) ∧
          (∀ z, z ≠ vValid → z ≠ vPiTot → z ≠ vIdx → z ≠ vTmp → z ≠ vVal → ev' z = ev z) := by
      intro i
      induction hrem : n - i generalizing i with
      | zero =>
        intro ev ok acc hi hNe _ _ _ hie hve hpe hokT hokF
        have hi' : i = n := by omega
        refine ⟨ev, 1, .whileFalse (by
          simp only [evalExpr, evalBinOp, hve, hie, hNe, hi', show n < W by omega, h1W, ↓reduceIte, Option.bind_some]
          cases ok <;> simp [show 0 < W by omega, h1W]), by simp, ?_, ?_, fun _ _ _ _ _ _ => rfl⟩
        · cases ok with
          | false => simp [hve]
          | true =>
            have hpv : pVerts := fun v => (hokT rfl).1 v (by omega)
            simp [hve, hpv]
        · rintro ⟨rfl, _⟩
          rw [hpe, (hokT rfl).2]
          congr 1; ext v; simp [hi']
      | succ d ih =>
        intro ev ok acc hi hNe hU2e hPie hCVe hie hve hpe hokT hokF
        cases ok with
        | false =>
          refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hve, hie, hNe, show i < W by omega, show n < W by omega, show 0 < W by omega, h1W]),
            by omega, by simp [hve], by simp, fun _ _ _ _ _ _ => rfl⟩
        | true =>
          have hi_lt : i < n := by omega
          have hcond : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN))) = some 1 := by
            simp [evalExpr, evalBinOp, hve, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
          let v : Fin n := ⟨i, hi_lt⟩
          have hpiW : piW v < W := by have := hpi_le v; omega
          have hcvW : (cV v).getD 0 < W := by have := hcV_le v; omega
          let b1 := ev.set vVal (piW v); let b2 := b1.set vTmp ((cV v).getD 0)
          have t1 : Exec [] W (.load vVal (.var vPiA) (.var vIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vVal) (blkE := .var vPiA) (idxE := .var vIdx)
              (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, rest, out⟩
              (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
              (by simp [hp]) (by simp [piList, hi_lt]) (by simpa [piList, v] using hpiW)
            simpa [b1, piList, v] using h
          have t2 : Exec [] W (.load vTmp (.var vCVA) (.var vIdx)) ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCVA) (idxE := .var vIdx)
              (b := 2) (idx := i) (a := cVList.toArray) ⟨b1, hp, rest, out⟩
              (by simp [evalExpr, b1, hCVe, h2W]) (by simp [evalExpr, b1, hie, show i < W by omega])
              (by simp [hp]) (by simp [cVList, hi_lt]) (by simpa [cVList, v] using hcvW)
            simpa [b2, cVList, v] using h
          by_cases hvi : 1 ≤ piW v ∧ piW v ≤ U * U ∧ (cV v).getD 0 ≤ U * U
          · have hacc_le : acc + piW v < W := by
              rw [(hokT rfl).2]
              have hsum : (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < i), piW u) ≤ n * B := by
                calc _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < i), B := Finset.sum_le_sum fun u _ => hpi_le u
                  _ ≤ ∑ _u : Fin n, B := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                  _ = n * B := by simp
              have hnb : n * B + B ≤ (B + 4) ^ 2 := by
                have h1 : n * B ≤ B * B := Nat.mul_le_mul_right B hn_le
                have h2 : (B + 4) ^ 2 = B * B + 8 * B + 16 := by ring
                omega
              have := hB_pow 2 (by decide); have := hpi_le v; omega
            let b3 := b2.set vPiTot (acc + piW v); let b4 := b3.set vIdx (i + 1)
            have t3 : Exec [] W (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vVal))
                (.bin .and (.bin .le (.var vVal) (.var vU2)) (.bin .le (.var vTmp) (.var vU2))))
                (.setVar vPiTot (.bin .add (.var vPiTot) (.var vVal))) (.setVar vValid (.lit 0)))
                ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 2 :=
              .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b2, b1, hU2e, hvi, h1W, hpiW, hcvW, hU2_W]) (by decide)
                (.setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hpe, show acc < W by omega, hpiW, hacc_le]))
            have t4 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                ⟨b3, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
            have hsum_step : acc + piW v = ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val < i + 1), piW u := by
              rw [(hokT rfl).2]
              have hdisj : Finset.univ.filter (fun u : Fin n => u.val < i + 1) =
                  insert v (Finset.univ.filter (fun u : Fin n => u.val < i)) := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, v, Fin.ext_iff]; omega
              rw [hdisj, Finset.sum_insert (by simp [v]), add_comm]
            obtain ⟨ev', k', hrec, hk', hv', hp', hpres'⟩ := ih (i + 1) (by omega) b4 true (acc + piW v) (by omega)
              (by simp [b4, b3, b2, b1, hNe]) (by simp [b4, b3, b2, b1, hU2e])
              (by simp [b4, b3, b2, b1, hPie]) (by simp [b4, b3, b2, b1, hCVe])
              (by simp [b4]) (by simp [b4, b3, b2, b1, hve]) (by simp [b4, b3])
              (fun _ => ⟨fun u hu => by
                by_cases hui : u.val < i
                · exact (hokT rfl).1 u hui
                · have hueq : u = v := Fin.ext (by dsimp [v]; omega); exact hueq ▸ hvi, hsum_step⟩)
              (by simp)
            refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec, by omega, hv', hp', fun z h1 h2 h3 h4 h5 => ?_⟩
            rw [hpres' z h1 h2 h3 h4 h5]; simp [b4, b3, b2, b1, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h4, Env.set_ne _ _ h5]
          · let b3 := b2.set vValid 0; let b4 := b3.set vIdx (i + 1)
            have t3 : Exec [] W (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vVal))
                (.bin .and (.bin .le (.var vVal) (.var vU2)) (.bin .le (.var vTmp) (.var vU2))))
                (.setVar vPiTot (.bin .add (.var vPiTot) (.var vVal))) (.setVar vValid (.lit 0)))
                ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 2 :=
              .ifFalse (by
                simp only [evalExpr, evalBinOp, b2, b1, hU2e, h1W, hpiW, hcvW, hU2_W, ↓reduceIte, Bind.bind, Option.bind,
                  Env.set_self, Env.set_ne _ _ (by decide : vVal ≠ vTmp), Env.set_ne _ _ (by decide : vU2 ≠ vTmp),
                  Env.set_ne _ _ (by decide : vU2 ≠ vVal)]
                by_cases h1 : 1 ≤ piW v <;> by_cases h2 : piW v ≤ U * U <;> by_cases h3 : (cV v).getD 0 ≤ U * U
                · exact absurd ⟨h1, h2, h3⟩ hvi
                all_goals simp [h1, h2, h3, show 0 < W by omega, h1W])
                (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
            have t4 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                ⟨b3, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
            obtain ⟨ev', k', hrec, hk', hv', _, hpres'⟩ := ih (i + 1) (by omega) b4 false acc (by omega)
              (by simp [b4, b3, b2, b1, hNe]) (by simp [b4, b3, b2, b1, hU2e])
              (by simp [b4, b3, b2, b1, hPie]) (by simp [b4, b3, b2, b1, hCVe])
              (by simp [b4]) (by simp [b4, b3]) (by simp [b4, b3, b2, b1, hpe])
              (by simp) (fun _ hp => hvi (hp v))
            have hnpv : ¬ pVerts := fun hp => hvi (hp v)
            refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec, by omega,
              by simpa [hnpv] using hv', by simp [hnpv], fun z h1 h2 h3 h4 h5 => ?_⟩
            rw [hpres' z h1 h2 h3 h4 h5]; simp [b4, b3, b2, b1, Env.set_ne _ _ h3, Env.set_ne _ _ h1, Env.set_ne _ _ h4, Env.set_ne _ _ h5]
    obtain ⟨ev5, kL1, sL1, hkL1, hv5, hpt5, hp5⟩ := hLoop1 0 ev4 true 0 (Nat.zero_le _)
      (by simp [ev4, ev3, ev2, ev1, hN]) (by simp [ev4, ev3, ev2])
      (by simp [ev4, ev3, ev2, ev1, hPi]) (by simp [ev4, ev3, ev2, ev1, hCV])
      (by simp [ev4]) (by simp [ev4, ev3, ev2, hV1]) (by simp [ev4, ev3])
      (fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩) (by simp)
    simp only [Nat.sub_zero, true_and] at hkL1 hv5 hpt5
    let ev6 := ev5.set vIdx 0
    have sI1 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev5, hp, rest, out⟩ ⟨ev6, hp, rest, out⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    -- Loop 2: check edges `cE` and `arc_finite`
    let pEdges : Prop := ∀ e : Fin m,
      (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 ≤ U * U ∧
      (0 < (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 ∨
        0 < (cV (G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩).2).getD 0)
    have hLoop2 : ∀ (i : ℕ) (ev : Env) (ok : Bool),
        i ≤ m → ev vM = m → ev vU2 = U * U → ev vEpA = 0 → ev vCVA = 2 → ev vCEA = 3 →
        ev vIdx = i → ev vValid = (if ok then 1 else 0) →
        (ok = true → ∀ e : Fin m, e.val < i →
          (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 ≤ U * U ∧
          (0 < (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0 ∨
            0 < (cV (G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩).2).getD 0)) →
        ∃ ev' steps,
          Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM)))
            (.seq (.load vVal (.var vCEA) (.var vIdx))
              (.seq (.setVar vPos (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
                (.seq (.load vHead (.var vEpA) (.var vPos))
                  (.seq (.load vTmp (.var vCVA) (.var vHead))
                    (.seq (.ifThenElse
                        (.bin .and (.bin .le (.var vVal) (.var vU2))
                          (.bin .or (.bin .less (.lit 0) (.var vVal)) (.bin .less (.lit 0) (.var vTmp))))
                        .skip (.setVar vValid (.lit 0)))
                      (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
            ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
          steps ≤ 9 * (m - i) + 1 ∧
          ev' vValid = (if ok = true ∧ pEdges then 1 else 0) ∧
          (∀ z, z ≠ vValid → z ≠ vIdx → z ≠ vPos → z ≠ vTmp → z ≠ vVal → z ≠ vHead → ev' z = ev z) := by
      intro i
      induction hrem : m - i generalizing i with
      | zero =>
        intro ev ok hi hMe _ _ _ _ hie hve hokT
        have hi' : i = m := by omega
        refine ⟨ev, 1, .whileFalse (by
          simp only [evalExpr, evalBinOp, hve, hie, hMe, hi', show m < W by omega, h1W, ↓reduceIte, Option.bind_some]
          cases ok <;> simp [show 0 < W by omega, h1W]), by simp, ?_, fun _ _ _ _ _ _ _ => rfl⟩
        cases ok with
        | false => simp [hve]
        | true => have hpe : pEdges := fun e => hokT rfl e (by omega); simp [hve, hpe]
      | succ d ih =>
        intro ev ok hi hMe hU2e hEpe hCVe hCEe hie hve hokT
        cases ok with
        | false =>
          refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hve, hie, hMe, show i < W by omega, show m < W by omega, show 0 < W by omega, h1W]),
            by omega, by simp [hve], fun _ _ _ _ _ _ _ => rfl⟩
        | true =>
          have hi_lt : i < m := by omega
          have hcond : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM))) = some 1 := by
            simp [evalExpr, evalBinOp, hve, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
          let e : Fin m := ⟨i, hi_lt⟩
          let eSub : G.edgeSet := ⟨e, hEuniv ▸ Set.mem_univ e⟩
          let hd := (G.endpoints eSub).2
          have hceW : (cE eSub).getD 0 < W := by have := hcE_le eSub; omega
          have hhdW : hd.val < W := by have := hd.isLt; omega
          have hcvW : (cV hd).getD 0 < W := by have := hcV_le hd; omega
          let b1 := ev.set vVal ((cE eSub).getD 0)
          let b2 := b1.set vPos (i + i + 1)
          let b3 := b2.set vHead hd.val
          let b4 := b3.set vTmp ((cV hd).getD 0)
          have t1 : Exec [] W (.load vVal (.var vCEA) (.var vIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vVal) (blkE := .var vCEA) (idxE := .var vIdx)
              (b := 3) (idx := i) (a := cEList.toArray) ⟨ev, hp, rest, out⟩
              (by simp [evalExpr, hCEe, show 3 < W by omega]) (by simp [evalExpr, hie, show i < W by omega])
              (by simp [hp]) (by simp [hcEList_eq, hi_lt]) (by simpa [hcEList_eq, eSub, e] using hceW)
            simpa [b1, hcEList_eq, eSub, e] using h
          have t2 : Exec [] W (.setVar vPos (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
              ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, b1, hie, show i < W by omega, show i + i < W by omega,
              h1W, show i + i + 1 < W by omega])
          have t3 : Exec [] W (.load vHead (.var vEpA) (.var vPos)) ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 1 := by
            have hget : epFlat.toArray[i + i + 1]'(by simp [hepLen]; omega) = hd.val := by
              have hidx : i + i + 1 = 2 * e.val + 1 := by dsimp [e]; omega
              change epFlat[i + i + 1]'(by omega) = hd.val
              simp only [hidx]; exact hep_head e
            have h := Exec.load (procs := []) (W := W) (dst := vHead) (blkE := .var vEpA) (idxE := .var vPos)
              (b := 0) (idx := i + i + 1) (a := epFlat.toArray) ⟨b2, hp, rest, out⟩
              (by simp [evalExpr, b2, b1, hEpe, show 0 < W by omega])
              (by simp [evalExpr, b2, show i + i + 1 < W by omega])
              (by simp [hp]) (by simp [hepLen]; omega) (by rw [hget]; exact hhdW)
            simpa [b3, hget] using h
          have t4 : Exec [] W (.load vTmp (.var vCVA) (.var vHead)) ⟨b3, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 1 := by
            have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCVA) (idxE := .var vHead)
              (b := 2) (idx := hd.val) (a := cVList.toArray) ⟨b3, hp, rest, out⟩
              (by simp [evalExpr, b3, b2, b1, hCVe, h2W]) (by simp [evalExpr, b3, hhdW])
              (by simp [hp]) (by simp [cVList, hd.isLt]) (by simpa [cVList] using hcvW)
            simpa [b4, cVList] using h
          by_cases hei : (cE eSub).getD 0 ≤ U * U ∧ (0 < (cE eSub).getD 0 ∨ 0 < (cV hd).getD 0)
          · let b5 := b4.set vIdx (i + 1)
            have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .le (.var vVal) (.var vU2))
                (.bin .or (.bin .less (.lit 0) (.var vVal)) (.bin .less (.lit 0) (.var vTmp))))
                .skip (.setVar vValid (.lit 0)))
                ⟨b4, hp, rest, out⟩ ⟨b4, hp, rest, out⟩ 2 :=
              .ifTrue (v := 1) (by
                simp only [evalExpr, evalBinOp, b4, b3, b2, b1, hU2e, hceW, hcvW, hU2_W, show 0 < W by omega, h1W,
                  hei.1, ↓reduceIte, Bind.bind, Option.bind, Env.set_self, Env.set_ne _ _ (by decide : vVal ≠ vTmp),
                  Env.set_ne _ _ (by decide : vVal ≠ vHead), Env.set_ne _ _ (by decide : vVal ≠ vPos),
                  Env.set_ne _ _ (by decide : vU2 ≠ vTmp), Env.set_ne _ _ (by decide : vU2 ≠ vHead),
                  Env.set_ne _ _ (by decide : vU2 ≠ vPos), Env.set_ne _ _ (by decide : vU2 ≠ vVal)]
                rcases hei.2 with h1 | h2
                · simp [h1, show 0 < W by omega, h1W]
                · simp [h2, show 0 < W by omega, h1W]) (by decide) (.skip _)
            have t6 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                ⟨b4, hp, rest, out⟩ ⟨b5, hp, rest, out⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, b4, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
            obtain ⟨ev', k', hrec, hk', hv', hpres'⟩ := ih (i + 1) (by omega) b5 true (by omega)
              (by simp [b5, b4, b3, b2, b1, hMe]) (by simp [b5, b4, b3, b2, b1, hU2e])
              (by simp [b5, b4, b3, b2, b1, hEpe]) (by simp [b5, b4, b3, b2, b1, hCVe])
              (by simp [b5, b4, b3, b2, b1, hCEe]) (by simp [b5]) (by simp [b5, b4, b3, b2, b1, hve])
              (fun _ e' he' => by
                by_cases hlt : e'.val < i
                · exact hokT rfl e' hlt
                · have heq : e' = e := Fin.ext (by dsimp [e]; omega); exact heq ▸ hei)
            refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
              by omega, hv', fun z h1 h2 h3 h4 h5 h6 => ?_⟩
            rw [hpres' z h1 h2 h3 h4 h5 h6]
            simp [b5, b4, b3, b2, b1, Env.set_ne _ _ h2, Env.set_ne _ _ h4, Env.set_ne _ _ h6, Env.set_ne _ _ h3, Env.set_ne _ _ h5]
          · let b5 := b4.set vValid 0; let b6 := b5.set vIdx (i + 1)
            have t5 : Exec [] W (.ifThenElse (.bin .and (.bin .le (.var vVal) (.var vU2))
                (.bin .or (.bin .less (.lit 0) (.var vVal)) (.bin .less (.lit 0) (.var vTmp))))
                .skip (.setVar vValid (.lit 0)))
                ⟨b4, hp, rest, out⟩ ⟨b5, hp, rest, out⟩ 2 :=
              .ifFalse (by
                simp only [evalExpr, evalBinOp, b4, b3, b2, b1, hU2e, hceW, hcvW, hU2_W, show 0 < W by omega, h1W,
                  ↓reduceIte, Bind.bind, Option.bind, Env.set_self, Env.set_ne _ _ (by decide : vVal ≠ vTmp),
                  Env.set_ne _ _ (by decide : vVal ≠ vHead), Env.set_ne _ _ (by decide : vVal ≠ vPos),
                  Env.set_ne _ _ (by decide : vU2 ≠ vTmp), Env.set_ne _ _ (by decide : vU2 ≠ vHead),
                  Env.set_ne _ _ (by decide : vU2 ≠ vPos), Env.set_ne _ _ (by decide : vU2 ≠ vVal)]
                by_cases h1 : (cE eSub).getD 0 ≤ U * U <;>
                by_cases h2 : 0 < (cE eSub).getD 0 <;> by_cases h3 : 0 < (cV hd).getD 0
                · exact absurd ⟨h1, Or.inl h2⟩ hei
                · exact absurd ⟨h1, Or.inl h2⟩ hei
                · exact absurd ⟨h1, Or.inr h3⟩ hei
                all_goals simp [h1, h2, h3, show 0 < W by omega, h1W])
                (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
            have t6 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                ⟨b5, hp, rest, out⟩ ⟨b6, hp, rest, out⟩ 1 :=
              .setVar _ (by simp [evalExpr, evalBinOp, b5, b4, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
            obtain ⟨ev', k', hrec, hk', hv', hpres'⟩ := ih (i + 1) (by omega) b6 false (by omega)
              (by simp [b6, b5, b4, b3, b2, b1, hMe]) (by simp [b6, b5, b4, b3, b2, b1, hU2e])
              (by simp [b6, b5, b4, b3, b2, b1, hEpe]) (by simp [b6, b5, b4, b3, b2, b1, hCVe])
              (by simp [b6, b5, b4, b3, b2, b1, hCEe]) (by simp [b6]) (by simp [b6, b5]) (by simp)
            have hnpe : ¬ pEdges := fun hp => hei (hp e)
            refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t6))))) hrec,
              by omega, by simpa [hnpe] using hv', fun z h1 h2 h3 h4 h5 h6 => ?_⟩
            rw [hpres' z h1 h2 h3 h4 h5 h6]
            simp [b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h2, Env.set_ne _ _ h1, Env.set_ne _ _ h4, Env.set_ne _ _ h6, Env.set_ne _ _ h3, Env.set_ne _ _ h5]
    obtain ⟨ev7, kL2, sL2, hkL2, hv7, hp7⟩ := hLoop2 0 ev6 (decide pVerts) (Nat.zero_le _)
      (by simp only [ev6, Env.set_ne _ _ (by decide : vM ≠ vIdx)]; rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hM])
      (by simp only [ev6, Env.set_ne _ _ (by decide : vU2 ≠ vIdx)]; rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2])
      (by simp only [ev6, Env.set_ne _ _ (by decide : vEpA ≠ vIdx)]; rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hEp])
      (by simp only [ev6, Env.set_ne _ _ (by decide : vCVA ≠ vIdx)]; rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hCV])
      (by simp only [ev6, Env.set_ne _ _ (by decide : vCEA ≠ vIdx)]; rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hCE])
      (by simp [ev6]) (by simp only [ev6, Env.set_ne _ _ (by decide : vValid ≠ vIdx), hv5]; by_cases hpv : pVerts <;> simp [hpv])
      (fun _ _ h => absurd h (Nat.not_lt_zero _))
    simp only [Nat.sub_zero, decide_eq_true_eq] at hkL2 hv7
    -- Step 3: kappa feasibility check
    have h7_KN : ev7 vKN = kN := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vKN ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hKN, kN]
    have h7_KD : ev7 vKD = kD := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vKD ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hKD, kD]
    have h7_U : ev7 vU = U := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vU ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hU]
    have h7_U2 : ev7 vU2 = U * U := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vU2 ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2]
    have h7_N : ev7 vN = n := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vN ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hN]
    have h7_Pi : ev7 vPiA = 1 := by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vPiA ≠ vIdx)]
      rw [hp5 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [ev4, ev3, ev2, ev1, hPi]
    have h7_PT : pVerts → ev7 vPiTot = ∑ v : Fin n, piW v := fun hpv => by
      rw [hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [ev6, Env.set_ne _ _ (by decide : vPiTot ≠ vIdx)]; exact hpt5 hpv
    let pKap : Prop := 0 < kN → 1 ≤ kD ∧ kD ≤ U ∧ kD ≤ kN ∧ kN ≤ U * U ∧
      ∀ v : Fin n, piW v * (kN + kD) ≤ (∑ u : Fin n, piW u) * kN
    have hFullIff : (pVerts ∧ pEdges ∧ pKap) ↔ ValidCutProp G piW cV cE κ U delta := by
      have htot_pos : pVerts → 0 < ∑ u : Fin n, piW u := fun hpv => by
        have h0 : 0 < n := by omega
        have hle := Finset.single_le_sum (f := piW) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h0⟩)
        have := (hpv ⟨0, h0⟩).1; omega
      constructor
      · rintro ⟨hpv, hpe, hpk⟩
        refine ⟨hVuniv, hEuniv, hn2, hU1, hd1, hdU,
          fun v => ⟨(hpv v).1, by rw [sq]; exact (hpv v).2.1⟩,
          fun v k hcv => ⟨by
              rcases eq_or_ne k 0 with rfl | hne
              · exact absurd (Or.inl ⟨v, hcv⟩) hNoZ
              · omega,
            by rw [sq]; simpa [hcv] using (hpv v).2.2⟩,
          fun e k hce => ⟨by
              rcases eq_or_ne k 0 with rfl | hne
              · exact absurd (Or.inr (Or.inl ⟨e, hce⟩)) hNoZ
              · omega,
            by
              rw [sq]
              let ei : Fin m := e.1
              have h := (hpe ei).1
              have heq : (⟨ei, hEuniv ▸ Set.mem_univ ei⟩ : G.edgeSet) = e := Subtype.ext rfl
              rw [heq, hce] at h; exact h⟩,
          fun e => by
            let ei : Fin m := e.1
            have h := (hpe ei).2
            have heq : (⟨ei, hEuniv ▸ Set.mem_univ ei⟩ : G.edgeSet) = e := Subtype.ext rfl
            rw [heq] at h
            rcases h with h1 | h2
            · left; cases hce : cE e with | none => simp [hce] at h1 | some _ => simp
            · right; cases hcv : cV (G.endpoints e).2 with | none => simp [hcv] at h2 | some _ => simp,
          fun num den hκ => by
            have hnum_pos : 0 < num := by
              rcases eq_or_ne num 0 with rfl | hne
              · exact absurd (Or.inr (Or.inr ⟨den, hκ⟩)) hNoZ
              · omega
            have hkN_eq : kN = num := by simp [kN, optPairNum, hκ]
            have hkD_eq : kD = den := by simp [kD, optPairDen, hκ]
            obtain ⟨hd1', hdU', hdn', hnU2', hfeas⟩ := hpk (by omega)
            rw [hkN_eq] at hdn' hnU2' hfeas
            rw [hkD_eq] at hd1' hdU' hdn' hfeas
            exact ⟨hd1', hdU', hdn', by rw [sq]; exact hnU2',
              fun v => (kappa_feasible_iff_nat hd1' (by omega) (htot_pos hpv) v).mpr (hfeas v)⟩⟩
      · intro hv
        obtain ⟨_, _, _, _, _, _, hpi, hcV, hcE, harc, hkap⟩ := hv
        have hpv : pVerts := fun v => ⟨(hpi v).1, by rw [← sq]; exact (hpi v).2,
          by cases hcv : cV v with | none => simp | some k => simp; rw [← sq]; exact (hcV v k hcv).2⟩
        refine ⟨hpv, fun e => ⟨by
            cases hce : cE ⟨e, hEuniv ▸ Set.mem_univ e⟩ with
            | none => simp | some k => simp; rw [← sq]; exact (hcE _ k hce).2,
            by rcases harc ⟨e, hEuniv ▸ Set.mem_univ e⟩ with h1 | h2
               · left; obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h1; simp [hk]; exact (hcE _ k hk).1
               · right; obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h2; simp [hk]; exact (hcV _ k hk).1⟩,
          fun hkpos => by
            cases hκ : κ with
            | none => simp [kN, optPairNum, hκ] at hkpos
            | some p =>
              obtain ⟨hd1', hdU', hdn', hnU2', hfeas⟩ := hkap p.1 p.2 hκ
              simp only [kN, kD, optPairNum, optPairDen, hκ]
              exact ⟨hd1', hdU', hdn', by rw [← sq]; exact hnU2',
                fun v => (kappa_feasible_iff_nat hd1' (by omega) (htot_pos hpv) v).mp (hfeas v)⟩⟩
    have hstep3 : ∃ env' k3,
        Exec [] W (.ifThenElse (.bin .and (.var vValid) (.bin .less (.lit 0) (.var vKN)))
          (.seq (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vKD))
              (.bin .and (.bin .le (.var vKD) (.var vU))
                (.bin .and (.bin .le (.var vKD) (.var vKN)) (.bin .le (.var vKN) (.var vU2)))))
              .skip (.setVar vValid (.lit 0)))
            (.seq (.setVar vIdx (.lit 0))
              (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN)))
                (.seq (.load vVal (.var vPiA) (.var vIdx))
                  (.seq (.ifThenElse (.bin .le (.bin .mul (.var vVal) (.bin .add (.var vKN) (.var vKD)))
                      (.bin .mul (.var vPiTot) (.var vKN)))
                      .skip (.setVar vValid (.lit 0)))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
          .skip)
          ⟨ev7, hp, rest, out⟩ ⟨env', hp, rest, out⟩ k3 ∧
        k3 ≤ 6 * n + 8 ∧
        env' vValid = (if pVerts ∧ pEdges ∧ pKap then 1 else 0) ∧
        (∀ z, z ≠ vValid → z ≠ vIdx → z ≠ vVal → env' z = ev7 z) := by
      by_cases hrun : (pVerts ∧ pEdges) ∧ 0 < kN
      · rcases hrun with ⟨⟨hpv, hpe⟩, hkpos⟩
        have hcond3 : evalExpr W ev7 (.bin .and (.var vValid) (.bin .less (.lit 0) (.var vKN))) = some 1 := by
          simp [evalExpr, evalBinOp, hv7, hpv, hpe, h7_KN, show 0 < W by omega, show kN < W by omega, h1W, hkpos]
        have hPT7 : ev7 vPiTot = ∑ u : Fin n, piW u := h7_PT hpv
        have hPT_le : (∑ u : Fin n, piW u) ≤ n * B :=
          (Finset.sum_le_sum fun u _ => hpi_le u).trans (by simp)
        have hPT_W : (∑ u : Fin n, piW u) * kN < W := by
          have : (∑ u : Fin n, piW u) * kN ≤ (B + 4) ^ 3 := by
            have h1 : (∑ u : Fin n, piW u) ≤ (B + 4) ^ 2 := by
              have h1a : n * B ≤ B * B := Nat.mul_le_mul_right B hn_le
              have h1b : (B + 4) ^ 2 = B * B + 8 * B + 16 := by ring
              omega
            calc (∑ u : Fin n, piW u) * kN ≤ (B + 4) ^ 2 * (B + 4) := Nat.mul_le_mul h1 (by omega)
              _ = (B + 4) ^ 3 := by ring
          have := hB_pow 3 (by decide); omega
        have hKNKD_W : kN + kD < W := by omega
        have hProd_W : ∀ v : Fin n, piW v * (kN + kD) < W := fun v => by
          have : piW v * (kN + kD) ≤ (B + 4) * (2 * (B + 4)) := Nat.mul_le_mul (by have := hpi_le v; omega) (by omega)
          have h2 : (B + 4) * (2 * (B + 4)) ≤ (B + 4) ^ 3 := by
            have h2a : 2 ≤ B + 4 := by omega
            calc (B + 4) * (2 * (B + 4)) ≤ (B + 4) * ((B + 4) * (B + 4)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2a)
              _ = (B + 4) ^ 3 := by ring
          have := hB_pow 3 (by decide); omega
        let pKB : Prop := 1 ≤ kD ∧ kD ≤ U ∧ kD ≤ kN ∧ kN ≤ U * U
        let ev8 := if pKB then ev7 else ev7.set vValid 0
        have sKB : Exec [] W (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var vKD))
            (.bin .and (.bin .le (.var vKD) (.var vU))
              (.bin .and (.bin .le (.var vKD) (.var vKN)) (.bin .le (.var vKN) (.var vU2)))))
            .skip (.setVar vValid (.lit 0)))
            ⟨ev7, hp, rest, out⟩ ⟨ev8, hp, rest, out⟩ 2 := by
          by_cases hkb : pKB
          · simp only [ev8, hkb, ↓reduceIte]
            exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, h7_KD, h7_U, h7_KN, h7_U2, hkb.1, hkb.2.1, hkb.2.2.1, hkb.2.2.2,
              h1W, show kD < W by omega, show U < W by omega, show kN < W by omega, hU2_W]) (by decide) (.skip _)
          · simp only [ev8, hkb, ↓reduceIte]
            exact .ifFalse (by
              simp only [evalExpr, evalBinOp, h7_KD, h7_U, h7_KN, h7_U2, h1W, show kD < W by omega,
                show U < W by omega, show kN < W by omega, hU2_W, ↓reduceIte, Bind.bind, Option.bind]
              by_cases h1 : 1 ≤ kD <;> by_cases h2 : kD ≤ U <;> by_cases h3 : kD ≤ kN <;> by_cases h4 : kN ≤ U * U
              · exact absurd ⟨h1, h2, h3, h4⟩ hkb
              all_goals simp [h1, h2, h3, h4, show 0 < W by omega, h1W])
              (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
        let ev9 := ev8.set vIdx 0
        have sI2 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev8, hp, rest, out⟩ ⟨ev9, hp, rest, out⟩ 1 :=
          .setVar _ (by simp [evalExpr, show 0 < W by omega])
        let pKF : Prop := ∀ v : Fin n, piW v * (kN + kD) ≤ (∑ u : Fin n, piW u) * kN
        have hLoop3 : ∀ (i : ℕ) (ev : Env) (ok : Bool),
            i ≤ n → ev vN = n → ev vPiA = 1 → ev vKN = kN → ev vKD = kD →
            ev vPiTot = ∑ u : Fin n, piW u → ev vIdx = i → ev vValid = (if ok then 1 else 0) →
            (ok = true → ∀ v : Fin n, v.val < i → piW v * (kN + kD) ≤ (∑ u : Fin n, piW u) * kN) →
            ∃ ev' steps,
              Exec [] W (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN)))
                (.seq (.load vVal (.var vPiA) (.var vIdx))
                  (.seq (.ifThenElse (.bin .le (.bin .mul (.var vVal) (.bin .add (.var vKN) (.var vKD)))
                      (.bin .mul (.var vPiTot) (.var vKN)))
                      .skip (.setVar vValid (.lit 0)))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))
                ⟨ev, hp, rest, out⟩ ⟨ev', hp, rest, out⟩ steps ∧
              steps ≤ 6 * (n - i) + 1 ∧
              ev' vValid = (if ok = true ∧ pKF then 1 else 0) ∧
              (∀ z, z ≠ vValid → z ≠ vIdx → z ≠ vVal → ev' z = ev z) := by
          intro i
          induction hrem : n - i generalizing i with
          | zero =>
            intro ev ok hi hNe _ _ _ _ hie hve hokT; have hi' : i = n := by omega
            refine ⟨ev, 1, .whileFalse (by
              simp only [evalExpr, evalBinOp, hve, hie, hNe, hi', show n < W by omega, h1W, ↓reduceIte, Option.bind_some]
              cases ok <;> simp [show 0 < W by omega, h1W]), by simp, ?_, fun _ _ _ _ => rfl⟩
            cases ok with
            | false => simp [hve]
            | true => have hpkf : pKF := fun v => hokT rfl v (by omega); simp [hve, hpkf]
          | succ d ih =>
            intro ev ok hi hNe hPie hKNe hKDe hPTe hie hve hokT
            cases ok with
            | false =>
              refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hve, hie, hNe, show i < W by omega, show n < W by omega, show 0 < W by omega, h1W]),
                by omega, by simp [hve], fun _ _ _ _ => rfl⟩
            | true =>
              have hi_lt : i < n := by omega
              have hcond : evalExpr W ev (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vN))) = some 1 := by
                simp [evalExpr, evalBinOp, hve, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
              let v : Fin n := ⟨i, hi_lt⟩
              have hpiW : piW v < W := by have := hpi_le v; omega
              let b1 := ev.set vVal (piW v)
              have t1 : Exec [] W (.load vVal (.var vPiA) (.var vIdx)) ⟨ev, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := vVal) (blkE := .var vPiA) (idxE := .var vIdx)
                  (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, rest, out⟩
                  (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
                  (by simp [hp]) (by simp [piList, hi_lt]) (by simpa [piList, v] using hpiW)
                simpa [b1, piList, v] using h
              have hSum_W : (∑ u : Fin n, piW u) < W := by
                have h1 : (∑ u : Fin n, piW u) ≤ n * B :=
                  (Finset.sum_le_sum fun u _ => hpi_le u).trans_eq (by simp)
                have h2 : n * B ≤ (B + 4) ^ 2 := by
                  calc n * B ≤ (B + 4) * (B + 4) := Nat.mul_le_mul (by omega) (by omega)
                    _ = (B + 4) ^ 2 := by ring
                have := hB_pow 2 (by decide); omega
              by_cases hfv : piW v * (kN + kD) ≤ (∑ u : Fin n, piW u) * kN
              · let b2 := b1.set vIdx (i + 1)
                have t2 : Exec [] W (.ifThenElse (.bin .le (.bin .mul (.var vVal) (.bin .add (.var vKN) (.var vKD)))
                    (.bin .mul (.var vPiTot) (.var vKN))) .skip (.setVar vValid (.lit 0)))
                    ⟨b1, hp, rest, out⟩ ⟨b1, hp, rest, out⟩ 2 :=
                  .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, b1, hKNe, hKDe, hPTe, hpiW, show kN < W by omega,
                    show kD < W by omega, hKNKD_W, hProd_W v, hSum_W,
                    hPT_W, hfv, h1W]) (by decide) (.skip _)
                have t3 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                    ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 1 :=
                  .setVar _ (by simp [evalExpr, evalBinOp, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
                obtain ⟨ev', k', hrec, hk', hv', hpres'⟩ := ih (i + 1) (by omega) b2 true (by omega)
                  (by simp [b2, b1, hNe]) (by simp [b2, b1, hPie]) (by simp [b2, b1, hKNe])
                  (by simp [b2, b1, hKDe]) (by simp [b2, b1, hPTe]) (by simp [b2]) (by simp [b2, b1, hve])
                  (fun _ u hu => by by_cases hlt : u.val < i; · exact hokT rfl u hlt
                                    · have hueq : u = v := Fin.ext (by dsimp only [v]; omega); exact hueq ▸ hfv)
                refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega, hv', fun z h1 h2 h3 => ?_⟩
                rw [hpres' z h1 h2 h3]; simp [b2, b1, Env.set_ne _ _ h2, Env.set_ne _ _ h3]
              · let b2 := b1.set vValid 0; let b3 := b2.set vIdx (i + 1)
                have t2 : Exec [] W (.ifThenElse (.bin .le (.bin .mul (.var vVal) (.bin .add (.var vKN) (.var vKD)))
                    (.bin .mul (.var vPiTot) (.var vKN))) .skip (.setVar vValid (.lit 0)))
                    ⟨b1, hp, rest, out⟩ ⟨b2, hp, rest, out⟩ 2 :=
                  .ifFalse (by simp [evalExpr, evalBinOp, b1, hKNe, hKDe, hPTe, hpiW, show kN < W by omega,
                    show kD < W by omega, hKNKD_W, hProd_W v, hSum_W,
                    hPT_W, hfv, show 0 < W by omega, h1W]) (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
                have t3 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
                    ⟨b2, hp, rest, out⟩ ⟨b3, hp, rest, out⟩ 1 :=
                  .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
                obtain ⟨ev', k', hrec, hk', hv', hpres'⟩ := ih (i + 1) (by omega) b3 false (by omega)
                  (by simp [b3, b2, b1, hNe]) (by simp [b3, b2, b1, hPie]) (by simp [b3, b2, b1, hKNe])
                  (by simp [b3, b2, b1, hKDe]) (by simp [b3, b2, b1, hPTe]) (by simp [b3]) (by simp [b3, b2]) (by simp)
                have hnpkf : ¬ pKF := fun h => hfv (h v)
                refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega,
                  by simpa [hnpkf] using hv', fun z h1 h2 h3 => ?_⟩
                rw [hpres' z h1 h2 h3]; simp [b3, b2, b1, Env.set_ne _ _ h2, Env.set_ne _ _ h1, Env.set_ne _ _ h3]
        have h9_val : ev9 vValid = (if decide pKB then 1 else 0) := by
          simp only [ev9, Env.set_ne _ _ (by decide : vValid ≠ vIdx), ev8]
          by_cases hkb : pKB <;> simp [hkb, hv7, hpv, hpe]
        obtain ⟨env', kL3, sL3, hkL3, hvEnd, hpEnd⟩ := hLoop3 0 ev9 (decide pKB) (Nat.zero_le _)
          (by simp only [ev9, Env.set_ne _ _ (by decide : vN ≠ vIdx), ev8]; split_ifs <;> simp [h7_N])
          (by simp only [ev9, Env.set_ne _ _ (by decide : vPiA ≠ vIdx), ev8]; split_ifs <;> simp [h7_Pi])
          (by simp only [ev9, Env.set_ne _ _ (by decide : vKN ≠ vIdx), ev8]; split_ifs <;> simp [h7_KN])
          (by simp only [ev9, Env.set_ne _ _ (by decide : vKD ≠ vIdx), ev8]; split_ifs <;> simp [h7_KD])
          (by simp only [ev9, Env.set_ne _ _ (by decide : vPiTot ≠ vIdx), ev8]; split_ifs <;> simp [hPT7])
          (by simp [ev9]) h9_val (fun _ _ h => absurd h (Nat.not_lt_zero _))
        simp only [Nat.sub_zero, decide_eq_true_eq] at hkL3 hvEnd
        have hiff3 : (pKB ∧ pKF) ↔ (pVerts ∧ pEdges ∧ pKap) := by
          constructor
          · rintro ⟨hkb, hkf⟩; exact ⟨hpv, hpe, fun _ => ⟨hkb.1, hkb.2.1, hkb.2.2.1, hkb.2.2.2, hkf⟩⟩
          · rintro ⟨_, _, hpk⟩; obtain ⟨a1, a2, a3, a4, a5⟩ := hpk hkpos; exact ⟨⟨a1, a2, a3, a4⟩, a5⟩
        refine ⟨env', _, .ifTrue hcond3 (by decide) (.seq sKB (.seq sI2 sL3)), by omega,
          by rw [hvEnd]; exact if_congr hiff3 rfl rfl, fun z h1 h2 h3 => ?_⟩
        rw [hpEnd z h1 h2 h3]; dsimp only [ev9]; rw [Env.set_ne _ _ h2]; dsimp only [ev8]; split_ifs
        · rfl
        · exact Env.set_ne _ _ h1
      · have hcond3 : evalExpr W ev7 (.bin .and (.var vValid) (.bin .less (.lit 0) (.var vKN))) = some 0 := by
          have hk0 : ¬ (pVerts ∧ pEdges) ∨ ¬ 0 < kN := by
            by_cases h1 : pVerts ∧ pEdges
            · exact Or.inr fun h2 => hrun ⟨h1, h2⟩
            · exact Or.inl h1
          have hbind : evalExpr W ev7 (.bin .and (.var vValid) (.bin .less (.lit 0) (.var vKN))) =
              Option.bind (evalExpr W ev7 (.var vValid)) (fun a =>
                Option.bind (evalExpr W ev7 (.bin .less (.lit 0) (.var vKN))) (fun b => evalBinOp W .and a b)) := rfl
          rw [hbind]
          rcases hk0 with h1 | h2
          · have hv0 : ev7 vValid = 0 := by rw [hv7, if_neg h1]
            have hlt_eval : ∃ w, evalExpr W ev7 (.bin .less (.lit 0) (.var vKN)) = some w := by
              by_cases hlt : 0 < kN
              · exact ⟨1, by simp [evalExpr, evalBinOp, h7_KN, show 0 < W by omega, show kN < W by omega, h1W, hlt]⟩
              · exact ⟨0, by simp [evalExpr, evalBinOp, h7_KN, show 0 < W by omega, show kN < W by omega, h1W, hlt]⟩
            rcases hlt_eval with ⟨w, hw⟩
            have hvar0 : evalExpr W ev7 (.var vValid) = some 0 := by
              simp [evalExpr, hv0, show 0 < W by omega]
            rw [hvar0, hw]; simp [evalBinOp, Option.bind, h1W]
          · have hv_lt : ev7 vValid < W := by rw [hv7]; split_ifs <;> omega
            have hvar : evalExpr W ev7 (.var vValid) = some (ev7 vValid) := by simp [evalExpr, hv_lt]
            have hlt0 : evalExpr W ev7 (.bin .less (.lit 0) (.var vKN)) = some 0 := by
              simp [evalExpr, evalBinOp, h7_KN, show 0 < W by omega, show kN < W by omega, h1W, h2]
            rw [hvar, hlt0]; simp [evalBinOp, Option.bind, h1W]
        have hv_eq : (if pVerts ∧ pEdges then 1 else 0) = (if pVerts ∧ pEdges ∧ pKap then 1 else 0) := by
          by_cases h1 : pVerts ∧ pEdges
          · have hk0 : ¬ 0 < kN := fun h2 => hrun ⟨h1, h2⟩
            have hpk : pKap := fun h2 => absurd h2 hk0
            simp [h1, hpk]
          · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
        exact ⟨ev7, 2, .ifFalse hcond3 (.skip _), by omega, by rw [hv7, hv_eq], fun _ _ _ _ => rfl⟩
    obtain ⟨env', k3, s3, hk3, hvEnd, hp3⟩ := hstep3
    refine ⟨env', _, .seq sHdr (.ifTrue (v := 1) (by simp [evalExpr, hV1, h1W]) (by decide)
      (.seq sU2 (.seq sPT (.seq sI0 (.seq sL1 (.seq sI1 (.seq sL2 s3))))))),
      by simp only [hVuniv, hEuniv, and_self, ↓reduceIte]; omega,
      by rw [hvEnd]; exact if_congr hFullIff rfl rfl, fun z h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    rw [hp3 z h1 h4 h7, hp7 z h1 h4 h5 h6 h7 h8]; dsimp only [ev6]; rw [Env.set_ne _ _ h4, hp5 z h1 h3 h4 h6 h7]
    simp [ev4, ev3, ev2, ev1, Env.set_ne _ _ h4, Env.set_ne _ _ h3, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
  · have hV0 : ev1 vValid = 0 := by simp [ev1, bHdr, hH]
    have hNValid : ¬ ValidCutProp G piW cV cE κ U delta := by
      intro hv; apply hH
      refine ⟨(set_eq_univ_iff_card_eq _).mp hv.1, (set_eq_univ_iff_card_eq _).mp hv.2.1, ?_,
        hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1⟩
      rintro (⟨v, hcv⟩ | ⟨e, hce⟩ | ⟨d, hκ⟩)
      · have := (hv.2.2.2.2.2.2.2.1 v 0 hcv).1; omega
      · have := (hv.2.2.2.2.2.2.2.2.1 e 0 hce).1; omega
      · obtain ⟨hd1, _, hdn, _, _⟩ := hv.2.2.2.2.2.2.2.2.2.2 0 d hκ; omega
    refine ⟨ev1, 3, .seq sHdr (.ifFalse (by simp [evalExpr, hV0, show 0 < W by omega]) (.skip _)),
      by split_ifs <;> omega, by simp [hV0, hNValid], fun z h1 _ _ _ _ _ _ _ => Env.set_ne _ _ h1⟩

/-! ## 4. Shared table-emission helper (`emitArcVertTablesStmt`) -/

/-- Emit `[m] ++ arcTable ++ [n] ++ vertTable` matching `code_cutSections` / `code_optSections`. -/
private def emitArcVertTablesStmt : Stmt :=
  .seq (.writeOut (.var vM))
    (.seq (.setVar vIdx (.lit 0))
      (.seq (.whileLoop (.bin .less (.var vIdx) (.var vM))
        (.seq (.writeOut (.lit 3))
          (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
            (.seq (.load vTail (.var vEpA) (.var vPos))
              (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                (.seq (.load vHead (.var vEpA) (.var vPos))
                  (.seq (.load vVal (.var vCEA) (.var vIdx))
                    (.seq (.writeOut (.var vTail))
                      (.seq (.writeOut (.var vHead))
                        (.seq (.writeOut (.var vVal))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))
        (.seq (.writeOut (.var vN))
          (.seq (.setVar vIdx (.lit 0))
            (.whileLoop (.bin .less (.var vIdx) (.var vN))
              (.seq (.writeOut (.lit 2))
                (.seq (.load vVal (.var vPiA) (.var vIdx))
                  (.seq (.load vTmp (.var vCVA) (.var vIdx))
                    (.seq (.writeOut (.var vVal))
                      (.seq (.writeOut (.var vTmp))
                        (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))

private theorem emitArcVertTablesStmt_wf (procs : List Proc) : emitArcVertTablesStmt.wfCalls procs := by
  simp [emitArcVertTablesStmt, Stmt.wfCalls]

private theorem emitArcVertTablesStmt_exec {W n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hE : G.edgeSet = Set.univ) (piW : Fin n → ℕ) (cV : Fin n → Option ℕ)
    (cE : G.edgeSet → Option ℕ) (ev0 : Env) (out0 : List ℕ)
    (hW : 2 * m + n + 10 < W)
    (hpiW : ∀ v, piW v < W) (hcvW : ∀ v, (cV v).getD 0 < W) (hceW : ∀ e, (cE e).getD 0 < W)
    (hN : ev0 vN = n) (hM : ev0 vM = m)
    (hEp : ev0 vEpA = 0) (hPi : ev0 vPiA = 1) (hCV : ev0 vCVA = 2) (hCE : ev0 vCEA = 3) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let piList := List.ofFn piW
    let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
    let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
    let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
    ∃ env' steps,
      Exec [] W emitArcVertTablesStmt ⟨ev0, hp, [], out0⟩
        ⟨env', hp, [], out0 ++ [m] ++
          (List.ofFn fun e : Fin m =>
            let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩;
            [3, p.1.val, p.2.val, (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0]).flatten ++
          [n] ++ (List.ofFn fun v : Fin n => [2, piW v, (cV v).getD 0]).flatten⟩ steps ∧
      steps = 11 * m + 7 * n + 6 := by
  classical
  intro epFlat piList cVList cEList hp
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  have hsortE := sort_edgeSet_univ G hE
  have hcEList_eq : cEList = List.ofFn fun e : Fin m => (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0 := by
    dsimp only [cEList]; rw [hsortE, List.map_ofFn]; rfl
  have hepFlat_eq : epFlat = (List.ofFn fun e : Fin m =>
      let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩; [p.1.val, p.2.val]).flatten := by
    dsimp only [epFlat]; rw [hsortE, List.map_ofFn]; rfl
  have hepLen : epFlat.length = 2 * m := by
    rw [hepFlat_eq, List.length_flatten, List.map_ofFn]
    have : (List.length ∘ fun e : Fin m => let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩; [p.1.val, p.2.val]) = fun _ => 2 :=
      funext fun _ => rfl
    rw [this, List.ofFn_const, List.sum_replicate, smul_eq_mul]; omega
  have hep_get : ∀ (e : Fin m),
      epFlat[2 * e.val]'(by omega) = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val ∧
      epFlat[2 * e.val + 1]'(by omega) = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val := by
    intro e
    let l : List (ℕ × ℕ) := List.ofFn fun i : Fin m =>
      let p := G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩; (p.1.val, p.2.val)
    have hfl : epFlat = (l.map fun p => [p.1, p.2]).flatten := by
      rw [hepFlat_eq]; simp [l, List.map_ofFn, Function.comp_def]
    have hlen_fl : ∀ xs : List (ℕ × ℕ), (xs.map fun p => [p.1, p.2]).flatten.length = 2 * xs.length := by
      intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
    have haux : ∀ (xs : List (ℕ × ℕ)) (i : ℕ) (hi : i < xs.length),
        ((xs.map fun p => [p.1, p.2]).flatten)[2 * i]'(by rw [hlen_fl]; omega) = xs[i].1 ∧
        ((xs.map fun p => [p.1, p.2]).flatten)[2 * i + 1]'(by rw [hlen_fl]; omega) = xs[i].2 := by
      intro xs; induction xs with
      | nil => intro _ hi; simp at hi
      | cons a t ih =>
        intro i hi; cases i with
        | zero => simp
        | succ j =>
          have h := ih j (by simpa using hi)
          exact ⟨by simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h.1,
                 by simpa [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using h.2⟩
    have h := haux l e.val (by simp [l])
    simpa [hfl, l] using h
  have wM : Exec [] W (.writeOut (.var vM)) ⟨ev0, hp, [], out0⟩ ⟨ev0, hp, [], out0 ++ [m]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, show m < W by omega])
  have sI0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev0, hp, [], out0 ++ [m]⟩ ⟨ev0.set vIdx 0, hp, [], out0 ++ [m]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  let arcRows := List.ofFn fun e : Fin m =>
    let p := G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩;
    [3, p.1.val, p.2.val, (cE ⟨e, hE ▸ Set.mem_univ e⟩).getD 0]
  have hArcLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ m → ev vM = m → ev vEpA = 0 → ev vCEA = 3 → ev vIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.writeOut (.lit 3))
            (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
              (.seq (.load vTail (.var vEpA) (.var vPos))
                (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                  (.seq (.load vHead (.var vEpA) (.var vPos))
                    (.seq (.load vVal (.var vCEA) (.var vIdx))
                      (.seq (.writeOut (.var vTail))
                        (.seq (.writeOut (.var vHead))
                          (.seq (.writeOut (.var vVal))
                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (arcRows.drop i).flatten⟩ steps ∧
        steps = 11 * (m - i) + 1 ∧
        (∀ z, z ≠ vIdx → z ≠ vPos → z ≠ vTail → z ≠ vHead → z ≠ vVal → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev out hi hMe _ _ hie; have hi' : i = m := by omega
      have hd : arcRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [arcRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', show m < W by omega, h1W]),
        by simp, fun _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hi hMe hEpe hCEe hie; have hi_lt : i < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
      let e : Fin m := ⟨i, hi_lt⟩
      let eSub : G.edgeSet := ⟨e, hE ▸ Set.mem_univ e⟩
      let tl := (G.endpoints eSub).1.val; let hd := (G.endpoints eSub).2.val
      let ce := (cE eSub).getD 0
      have htlW : tl < W := by have := (G.endpoints eSub).1.isLt; omega
      have hhdW : hd < W := by have := (G.endpoints eSub).2.isLt; omega
      have hce_W : ce < W := hceW eSub
      have hgp := hep_get e
      let b1 := ev.set vPos (i + i); let b2 := b1.set vTail tl
      let b3 := b2.set vPos (i + i + 1); let b4 := b3.set vHead hd
      let b5 := b4.set vVal ce; let b6 := b5.set vIdx (i + 1)
      have t0 : Exec [] W (.writeOut (.lit 3)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [3]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h3W])
      have t1 : Exec [] W (.setVar vPos (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, hp, [], out ++ [3]⟩ ⟨b1, hp, [], out ++ [3]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have t2 : Exec [] W (.load vTail (.var vEpA) (.var vPos)) ⟨b1, hp, [], out ++ [3]⟩ ⟨b2, hp, [], out ++ [3]⟩ 1 := by
        have hget : epFlat.toArray[i + i]'(by simp [hepLen]; omega) = tl := by
          have hidx : i + i = 2 * e.val := by dsimp [e]; omega
          change epFlat[i + i]'(by omega) = tl
          simp only [hidx]; exact hgp.1
        have h := Exec.load (procs := []) (W := W) (dst := vTail) (blkE := .var vEpA) (idxE := .var vPos)
          (b := 0) (idx := i + i) (a := epFlat.toArray) ⟨b1, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b1, hEpe, show 0 < W by omega]) (by simp [evalExpr, b1, show i + i < W by omega])
          (by simp [hp]) (by simp [hepLen]; omega) (by rw [hget]; exact htlW)
        simpa [b2, hget] using h
      have t3 : Exec [] W (.setVar vPos (.bin .add (.var vPos) (.lit 1))) ⟨b2, hp, [], out ++ [3]⟩ ⟨b3, hp, [], out ++ [3]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have t4 : Exec [] W (.load vHead (.var vEpA) (.var vPos)) ⟨b3, hp, [], out ++ [3]⟩ ⟨b4, hp, [], out ++ [3]⟩ 1 := by
        have hget : epFlat.toArray[i + i + 1]'(by simp [hepLen]; omega) = hd := by
          have hidx : i + i + 1 = 2 * e.val + 1 := by dsimp [e]; omega
          change epFlat[i + i + 1]'(by omega) = hd
          simp only [hidx]; exact hgp.2
        have h := Exec.load (procs := []) (W := W) (dst := vHead) (blkE := .var vEpA) (idxE := .var vPos)
          (b := 0) (idx := i + i + 1) (a := epFlat.toArray) ⟨b3, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b3, b2, b1, hEpe, show 0 < W by omega]) (by simp [evalExpr, b3, show i + i + 1 < W by omega])
          (by simp [hp]) (by simp [hepLen]; omega) (by rw [hget]; exact hhdW)
        simpa [b4, hget] using h
      have t5 : Exec [] W (.load vVal (.var vCEA) (.var vIdx)) ⟨b4, hp, [], out ++ [3]⟩ ⟨b5, hp, [], out ++ [3]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vVal) (blkE := .var vCEA) (idxE := .var vIdx)
          (b := 3) (idx := i) (a := cEList.toArray) ⟨b4, hp, [], out ++ [3]⟩
          (by simp [evalExpr, b4, b3, b2, b1, hCEe, h3W]) (by simp [evalExpr, b4, b3, b2, b1, hie, show i < W by omega])
          (by simp [hp]) (by simp [hcEList_eq, hi_lt]) (by simpa [hcEList_eq, ce, eSub, e] using hce_W)
        simpa [b5, hcEList_eq, ce, eSub, e] using h
      have t6 : Exec [] W (.writeOut (.var vTail)) ⟨b5, hp, [], out ++ [3]⟩ ⟨b5, hp, [], out ++ [3, tl]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vTail) (v := tl)
          ⟨b5, hp, [], out ++ [3]⟩ (by simp [evalExpr, b5, b4, b3, b2, htlW])
        rw [List.append_assoc] at h; exact h
      have t7 : Exec [] W (.writeOut (.var vHead)) ⟨b5, hp, [], out ++ [3, tl]⟩ ⟨b5, hp, [], out ++ [3, tl, hd]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vHead) (v := hd)
          ⟨b5, hp, [], out ++ [3, tl]⟩ (by simp [evalExpr, b5, b4, hhdW])
        rw [List.append_assoc] at h; exact h
      have t8 : Exec [] W (.writeOut (.var vVal)) ⟨b5, hp, [], out ++ [3, tl, hd]⟩ ⟨b5, hp, [], out ++ [3, tl, hd, ce]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vVal) (v := ce)
          ⟨b5, hp, [], out ++ [3, tl, hd]⟩ (by simp [evalExpr, b5, hce_W])
        rw [List.append_assoc] at h; exact h
      have t9 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨b5, hp, [], out ++ [3, tl, hd, ce]⟩ ⟨b6, hp, [], out ++ [3, tl, hd, ce]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b5, b4, b3, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres'⟩ := ih (i + 1) (by omega) b6 (out ++ [3, tl, hd, ce]) (by omega)
        (by simp [b6, b5, b4, b3, b2, b1, hMe]) (by simp [b6, b5, b4, b3, b2, b1, hEpe])
        (by simp [b6, b5, b4, b3, b2, b1, hCEe]) (by simp [b6])
      have hout : out ++ [3, tl, hd, ce] ++ (arcRows.drop (i + 1)).flatten = out ++ (arcRows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := arcRows) (i := i) (by simp [arcRows]; omega)
        rw [hdr, List.flatten_cons]; simp [arcRows, tl, hd, ce, eSub, e, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide)
        (.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 (.seq t8 t9))))))))) hrec,
        by omega, fun z h1 h2 h3 h4 h5 => ?_⟩
      rw [hpres' z h1 h2 h3 h4 h5]
      simp [b6, b5, b4, b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h5, Env.set_ne _ _ h4, Env.set_ne _ _ h2, Env.set_ne _ _ h3]
  obtain ⟨ev1, kA, hA, hkA, hpA⟩ := hArcLoop 0 (ev0.set vIdx 0) (out0 ++ [m]) (Nat.zero_le _)
    (by simp [hM]) (by simp [hEp]) (by simp [hCE]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at hA hkA
  have h1_N : ev1 vN = n := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hN]
  have h1_Pi : ev1 vPiA = 1 := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hPi]
  have h1_CV : ev1 vCVA = 2 := by rw [hpA _ (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [hCV]
  let out1 := out0 ++ [m] ++ arcRows.flatten
  have wN : Exec [] W (.writeOut (.var vN)) ⟨ev1, hp, [], out1⟩ ⟨ev1, hp, [], out1 ++ [n]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, h1_N, show n < W by omega])
  have sI1 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev1, hp, [], out1 ++ [n]⟩ ⟨ev1.set vIdx 0, hp, [], out1 ++ [n]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  let vertRows := List.ofFn fun v : Fin n => [2, piW v, (cV v).getD 0]
  have hVertLoop : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ n → ev vN = n → ev vPiA = 1 → ev vCVA = 2 → ev vIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vN))
          (.seq (.writeOut (.lit 2))
            (.seq (.load vVal (.var vPiA) (.var vIdx))
              (.seq (.load vTmp (.var vCVA) (.var vIdx))
                (.seq (.writeOut (.var vVal))
                  (.seq (.writeOut (.var vTmp))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (vertRows.drop i).flatten⟩ steps ∧
        steps = 7 * (n - i) + 1 := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro ev out hi hNe _ _ hie; have hi' : i = n := by omega
      have hd : vertRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [vertRows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]), by simp⟩
    | succ d ih =>
      intro ev out hi hNe hPie hCVe hie; have hi_lt : i < n := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
      let v : Fin n := ⟨i, hi_lt⟩
      let b1 := ev.set vVal (piW v); let b2 := b1.set vTmp ((cV v).getD 0); let b3 := b2.set vIdx (i + 1)
      have t0 : Exec [] W (.writeOut (.lit 2)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h2W])
      have t1 : Exec [] W (.load vVal (.var vPiA) (.var vIdx)) ⟨ev, hp, [], out ++ [2]⟩ ⟨b1, hp, [], out ++ [2]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vVal) (blkE := .var vPiA) (idxE := .var vIdx)
          (b := 1) (idx := i) (a := piList.toArray) ⟨ev, hp, [], out ++ [2]⟩
          (by simp [evalExpr, hPie, h1W]) (by simp [evalExpr, hie, show i < W by omega])
          (by simp [hp]) (by simp [piList, hi_lt]) (by simpa [piList, v] using hpiW v)
        simpa [b1, piList, v] using h
      have t2 : Exec [] W (.load vTmp (.var vCVA) (.var vIdx)) ⟨b1, hp, [], out ++ [2]⟩ ⟨b2, hp, [], out ++ [2]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCVA) (idxE := .var vIdx)
          (b := 2) (idx := i) (a := cVList.toArray) ⟨b1, hp, [], out ++ [2]⟩
          (by simp [evalExpr, b1, hCVe, h2W]) (by simp [evalExpr, b1, hie, show i < W by omega])
          (by simp [hp]) (by simp [cVList, hi_lt]) (by simpa [cVList, v] using hcvW v)
        simpa [b2, cVList, v] using h
      have t3 : Exec [] W (.writeOut (.var vVal)) ⟨b2, hp, [], out ++ [2]⟩ ⟨b2, hp, [], out ++ [2, piW v]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vVal) (v := piW v)
          ⟨b2, hp, [], out ++ [2]⟩ (by simp [evalExpr, b2, b1, hpiW v])
        rw [List.append_assoc] at h; exact h
      have t4 : Exec [] W (.writeOut (.var vTmp)) ⟨b2, hp, [], out ++ [2, piW v]⟩ ⟨b2, hp, [], out ++ [2, piW v, (cV v).getD 0]⟩ 1 := by
        have h := Exec.writeOut (procs := []) (W := W) (valE := .var vTmp) (v := (cV v).getD 0)
          ⟨b2, hp, [], out ++ [2, piW v]⟩ (by simp [evalExpr, b2, hcvW v])
        rw [List.append_assoc] at h; exact h
      have t5 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨b2, hp, [], out ++ [2, piW v, (cV v).getD 0]⟩ ⟨b3, hp, [], out ++ [2, piW v, (cV v).getD 0]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) b3 (out ++ [2, piW v, (cV v).getD 0]) (by omega)
        (by simp [b3, b2, b1, hNe]) (by simp [b3, b2, b1, hPie]) (by simp [b3, b2, b1, hCVe]) (by simp [b3])
      have hout : out ++ [2, piW v, (cV v).getD 0] ++ (vertRows.drop (i + 1)).flatten = out ++ (vertRows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := vertRows) (i := i) (by simp [vertRows]; omega)
        rw [hdr, List.flatten_cons]; simp [vertRows, v, List.append_assoc]
      rw [hout] at hrec
      exact ⟨ev', _, .whileTrue hcond (by decide) (.seq t0 (.seq t1 (.seq t2 (.seq t3 (.seq t4 t5))))) hrec, by omega⟩
  obtain ⟨evEnd, kV, hV, hkV⟩ := hVertLoop 0 (ev1.set vIdx 0) (out1 ++ [n]) (Nat.zero_le _)
    (by simp [h1_N]) (by simp [h1_Pi]) (by simp [h1_CV]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at hV hkV
  refine ⟨evEnd, _, .seq wM (.seq sI0 (.seq hA (.seq wN (.seq sI1 hV)))), by omega⟩

/-- Helper emitting a fixed literal list of words (`< W`). -/
def writeLitList : List ℕ → Stmt
  | [] => .skip
  | a :: t => .seq (.writeOut (.lit a)) (writeLitList t)

theorem writeLitList_wf (procs : List Proc) (l : List ℕ) : (writeLitList l).wfCalls procs := by
  induction l with | nil => trivial | cons _ _ ih => exact ⟨trivial, ih⟩

theorem writeLitList_exec {W : ℕ} (l : List ℕ) (st : State) (hl : ∀ a ∈ l, a < W) :
    Exec [] W (writeLitList l) st { st with outStream := st.outStream ++ l } (l.length + 1) := by
  induction l generalizing st with
  | nil =>
    cases st with
    | mk env hp ins outs =>
      simpa [writeLitList] using Exec.skip (procs := []) (W := W) ⟨env, hp, ins, outs⟩
  | cons a t ih =>
    cases st with
    | mk env hp ins outs =>
      have hw : Exec [] W (.writeOut (.lit a)) ⟨env, hp, ins, outs⟩ ⟨env, hp, ins, outs ++ [a]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hl a List.mem_cons_self])
      have ht := ih ⟨env, hp, ins, outs ++ [a]⟩ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hseq := Exec.seq hw ht
      have hlen : 1 + (t.length + 1) = (a :: t).length + 1 := by simp; omega
      rw [hlen] at hseq
      simpa [writeLitList, List.append_assoc] using hseq

/-! ## 5. `preCutProg` (`PubCutInput → (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x))`) -/

def preCutProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 33
  main :=
    .seq parsePrefixStmt
      (.seq (.readIn vU)
        (.seq (.readIn vDel)
          (.seq validateCutStmt
            (.ifThenElse (.var vValid)
              (.seq (if bits.factor = 0 then .setVar vBits (.lit 0)
                else
                  .seq (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2)
                    (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
                    (.seq (computeClog2 vR vLog vPow)
                      (.seq (.setVar vLog (.bin .add (.var vLog) (.lit 1)))
                        (.seq (powConst vLog vPow bits.degree)
                          (.setVar vBits (.bin .mul (.lit bits.factor)
                            (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vPow))))))))
                (.seq (.writeOut (.var vBits))
                  (.seq (writeLitList [2, 1])
                    (.seq (.writeOut (.var vN))
                      (.seq (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var vM)) (.bin .mul (.lit 3) (.var vN)))))
                        (.seq (writeLitList [3, 1, 6])
                          (.seq (.writeOut (.var vN))
                            (.seq (.writeOut (.var vM))
                              (.seq (.writeOut (.var vU))
                                (.seq (.writeOut (.var vDel))
                                  (.seq (.writeOut (.var vKN))
                                    (.seq (.writeOut (.var vKD))
                                      emitArcVertTablesStmt))))))))))))
              (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)))))))

theorem preCutProg_wf (bits : Budget) : (preCutProg bits).wf := by
  refine ⟨?_, ?_, by simp [preCutProg]⟩
  · have h1 : parsePrefixStmt.maxVar ≤ 33 := by decide
    have h2 : validateCutStmt.maxVar ≤ 33 := by decide
    have h3 : (computeClog2 vR vLog vPow).maxVar ≤ 33 := by decide
    have h4 : emitArcVertTablesStmt.maxVar ≤ 33 := by decide
    have hpow : (powConst vLog vPow bits.degree).maxVar ≤ 33 := by
      induction bits.degree with
      | zero => decide
      | succ d ih =>
        change max (powConst vLog vPow d).maxVar (max (vPow + 1) (max (vPow + 1) (vLog + 1))) ≤ 33
        exact max_le ih (by decide)
    have hwl : ∀ l : List ℕ, (writeLitList l).maxVar ≤ 33 := by
      intro l; induction l with
      | nil => decide
      | cons _ _ ih => exact max_le (by simp [Stmt.maxVar, Expr.maxVar]) ih
    have hwl1 := hwl [2, 1]
    have hwl2 := hwl [3, 1, 6]
    have hwl3 := hwl ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections))
    dsimp only [preCutProg]
    split_ifs <;>
    · simp only [Stmt.maxVar, Expr.maxVar]
      repeat (first | refine max_le ?_ ?_ | exact h1 | exact h2 | exact h3 | exact h4 | exact hpow | exact hwl1 | exact hwl2 | exact hwl3 | decide)
  · dsimp only [preCutProg]
    split_ifs <;> simp [parsePrefixStmt_wf, validateCutStmt_wf, computeClog2_wf, powConst_wf,
      emitArcVertTablesStmt_wf, writeLitList_wf, Stmt.wfCalls]

noncomputable def WPreCut (bits : Budget) (x : PubCutInput) : ℕ :=
  let M := inputMetric x
  max (bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree + 40) ((M + 4) ^ 6 + 200)

theorem WPreCut_poly (bits : Budget) :
    ∃ C d, ∀ x : PubCutInput, WPreCut bits x ≤ C * (inputMetric x + 2) ^ d := by
  refine ⟨bits.factor * 2 * 4 ^ bits.degree + 2 ^ 6 + 300, max (bits.degree + 1) 6, fun x => ?_⟩
  set M := inputMetric x
  have hM2 : 2 ≤ M + 2 := by omega
  set d := max (bits.degree + 1) 6
  have hd1 : bits.degree + 1 ≤ d := le_max_left _ _
  have hd6 : 6 ≤ d := le_max_right _ _
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hterm1 : bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree ≤
      (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d := by
    have h4 : 4 * M + 8 = 4 * (M + 2) := by omega
    have h2 : 2 * M + 4 = 2 * (M + 2) := by omega
    rw [h4, h2, Nat.mul_pow]
    have hpow : (M + 2) * (M + 2) ^ bits.degree ≤ (M + 2) ^ d := by
      rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by omega) hd1
    calc bits.factor * (2 * (M + 2)) * (4 ^ bits.degree * (M + 2) ^ bits.degree)
        = (bits.factor * 2 * 4 ^ bits.degree) * ((M + 2) * (M + 2) ^ bits.degree) := by ring
      _ ≤ (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hpow
  have hterm2 : (M + 4) ^ 6 ≤ 2 ^ 6 * (M + 2) ^ d := by
    have hle : M + 4 ≤ 2 * (M + 2) := by omega
    calc (M + 4) ^ 6 ≤ (2 * (M + 2)) ^ 6 := Nat.pow_le_pow_left hle 6
      _ = 2 ^ 6 * (M + 2) ^ 6 := Nat.mul_pow _ _ _
      _ ≤ 2 ^ 6 * (M + 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd6)
  have hdist : (bits.factor * 2 * 4 ^ bits.degree + 2 ^ 6 + 300) * (M + 2) ^ d =
      (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d + 2 ^ 6 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max (bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree + 40) ((M + 4) ^ 6 + 200) ≤ _
  omega

private theorem foldr_max_le_of_forall {l : List ℕ} {B : ℕ} (h : ∀ w ∈ l, w ≤ B) :
    l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

set_option maxHeartbeats 800000 in
-- Multi-stage pre-codec execution proof for directed cuts.
theorem preCutProg_exec (bits : Budget) (x : PubCutInput) :
    ∃ st steps,
      Exec (preCutProg bits).procs (WPreCut bits x) (preCutProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  set x : PubCutInput := ⟨n, m, G, piW, cV, cE, κ, U, delta⟩
  set W := WPreCut bits x
  set M := inputMetric x
  have hM_len : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hM_val : ∀ w ∈ Code.encode (Value := ℕ) x, w ≤ M := fun w hw => le_inputMetric x hw
  have hW_ge6 : (M + 4) ^ 6 + 200 ≤ W := le_max_right _ _
  have hW_geB : bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree + 40 ≤ W := le_max_left _ _
  have hM_pow : ∀ k, k ≤ 6 → (M + 4) ^ k ≤ (M + 4) ^ 6 := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have hM_lt : M + 4 < W := lt_of_le_of_lt (by simpa using hM_pow 1 (by decide)) (by omega)
  have h4M_W : 4 * M + 10 < W := by
    have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
    have := hM_pow 2 (by decide); omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  let pref := [n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
    Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ
  have hcode_split : Code.encode (Value := ℕ) x = pref ++ [U, delta] := by
    change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++ (Code.encode (Value := ℕ) piW ++
      (Code.encode (Value := ℕ) cV ++ (Code.encode (Value := ℕ) cE ++ (Code.encode (Value := ℕ) κ ++
        ([U] ++ [delta]))))))) = _
    simp [pref, List.append_assoc]
  have hplen_le : pref.length + 2 = (Code.encode (Value := ℕ) x).length := by rw [hcode_split]; simp
  have hW_pref : 2 * pref.length + 20 < W := by
    have : 2 * M + 20 ≤ (M + 4) ^ 2 + 20 := by rw [sq]; nlinarith
    have := hM_pow 2 (by decide); omega
  have hvals_pref : ∀ w ∈ pref, w + 4 < W := fun w hw => by
    have := hM_val w (hcode_split ▸ List.mem_append_left _ hw); omega
  have hU_le : U ≤ M := hM_val U (hcode_split ▸ by simp)
  have hd_le : delta ≤ M := hM_val delta (hcode_split ▸ by simp)
  have hn_le : n ≤ M := hM_val n (hcode_split ▸ by simp [pref])
  have hm_le : m ≤ M := hM_val m (hcode_split ▸ by simp [pref])
  -- Step 1: Parse prefix + `[U, delta]`
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF⟩ :=
    parsePrefixStmt_exec G piW cV cE κ [U, delta] hW_pref hvals_pref
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn piW
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  let evU := evP.set vU U; let evD := evU.set vDel delta
  have sU : Exec [] W (.readIn vU) ⟨evP, hp, [U, delta], []⟩ ⟨evU, hp, [delta], []⟩ 1 :=
    .readIn _ rfl (by omega)
  have sD : Exec [] W (.readIn vDel) ⟨evU, hp, [delta], []⟩ ⟨evD, hp, [], []⟩ 1 :=
    .readIn _ rfl (by omega)
  -- Step 2: Validate
  have hB_le_M : max (max (max n m) (max U delta))
      (max ((List.ofFn piW).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optPairMax κ)))) ≤ M := by
    have hcx := code_pubCutInput x; dsimp only [x] at hcx
    have hpi_b : (List.ofFn piW).foldr max 0 ≤ M := foldr_max_le_of_forall fun w hw =>
      hM_val w (by rw [hcx]; simp [hw])
    have hcV_b : (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 ≤ M := foldr_max_le_of_forall fun w hw => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hw
      cases hcv : cV v with
      | none => simp [hcv]
      | some k =>
        simp only [hcv, Option.getD_some]
        apply hM_val k; rw [hcx]
        have hm1 : k ∈ (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten := by
          rw [List.mem_flatten]; exact ⟨[1, k], List.mem_ofFn.mpr ⟨v, by simp [hcv]⟩, by simp⟩
        simp [hm1]
    have hcE_b : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 ≤ M :=
      foldr_max_le_of_forall fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        cases hce : cE e with
        | none => simp [hce]
        | some k =>
          simp only [hce, Option.getD_some]
          apply hM_val k; rw [hcx]
          have hm1 : k ∈ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
              match cE e with | none => [0] | some k => [1, k]).flatten := by
            rw [List.mem_flatten]; exact ⟨[1, k], List.mem_map.mpr ⟨e, he, by simp [hce]⟩, by simp⟩
          simp only [List.mem_append, List.mem_cons]; tauto
    have hk_b : optPairMax κ ≤ M :=
      optPairMax_le (by have : 1 ≤ (Code.encode (Value := ℕ) x).length := by rw [hcode_split]; simp
                        omega)
        (fun a b hκ => ⟨hM_val a (by rw [hcx]; simp [hκ]), hM_val b (by rw [hcx]; simp [hκ])⟩)
    omega
  have hW_val : (max (max (max n m) (max U delta))
      (max ((List.ofFn piW).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optPairMax κ)))) + 4) ^ 6 + 100 < W := by
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hB_le_M 4) 6; omega
  have hoptNum := optPairNum_eq κ
  have hoptDen := optPairDen_eq κ
  obtain ⟨evV, kV, sV, hkV, hvV, hpV⟩ := validateCutStmt_exec G piW cV cE κ evD [] [] hW_val
    (by simp [evD, evU, hPN]) (by simp [evD, evU, hPM]) (by simp [evD, evU, hPVC])
    (by simp [evD, evU, hPEC]) (by simp [evD, evU, hPEp]) (by simp [evD, evU, hPPi])
    (by simp [evD, evU, hPCV]) (by simp [evD, evU, hPCE]) (by simp [evD, evU, hPKN])
    (by simp [evD, evU, hPKD]) (by simp [evD, evU, hPZF]) (by simp [evD, evU]) (by simp [evD])
  have hPre : Exec [] W (.seq parsePrefixStmt (.seq (.readIn vU) (.seq (.readIn vDel) validateCutStmt)))
      ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨evV, hp, [], []⟩ (kP + (1 + (1 + kV))) := by
    rw [hcode_split]; exact .seq sP (.seq sU (.seq sD sV))
  -- Step 3: Valid vs Invalid branch
  have hV_eq_isVal : ValidCutProp G piW cV cE κ U delta ↔ isValidCut x = true := by
    simp [isValidCut, x]
  by_cases hval : isValidCut x = true
  · have hVP : ValidCutProp G piW cV cE κ U delta := hV_eq_isVal.mpr hval
    have hEuniv : G.edgeSet = Set.univ := hVP.2.1
    have hV1 : evV vValid = 1 := by simp [hvV, hVP]
    have hVN : evV vN = n := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPN]
    have hVM : evV vM = m := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPM]
    have hVU : evV vU = U := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU]
    have hVDel : evV vDel = delta := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD]
    have hVKN : evV vKN = optPairNum κ := by
      rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPKN]
    have hVKD : evV vKD = optPairDen κ := by
      rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPKD]
    have hVEp : evV vEpA = 0 := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPEp]
    have hVPi : evV vPiA = 1 := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPPi]
    have hVCV : evV vCVA = 2 := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPCV]
    have hVCE : evV vCEA = 3 := by rw [hpV _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evU, hPCE]
    have hdata_eq : (cutInputOf x).1 = mkCutData G hEuniv piW cV cE κ U delta := by
      simp only [cutInputOf, x]; rw [dif_pos hval]
    have hbits_eq : cutBitsOf bits x = bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by
      unfold cutBitsOf Budget.eval BlockConvexFlow.Word.logScale
      rw [if_pos hval]
      change bits.factor * ((cutInputOf x).1.n + (cutInputOf x).1.m + 1) *
        (Nat.clog 2 (cutInputOf x).1.R + 1) ^ bits.degree = _
      rw [hdata_eq]; rfl
    have hR_le : 2 * (2 + n + m + U) ≤ 6 * M + 4 := by omega
    have hcl_le : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 4 * M + 7 := by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_two_pow_self (n := 2 * (2 + n + m + U))).le
      have hlog_le : Nat.clog 2 (2 * (2 + n + m + U)) ≤ Nat.log 2 M + 5 := by
        have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
        have hRpow : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 5) := by
          calc 2 * (2 + n + m + U) ≤ 6 * M + 4 := hR_le
            _ ≤ 10 * (M + 1) := by omega
            _ ≤ 16 * 2 ^ (Nat.log 2 M + 1) := by omega
            _ = 2 ^ (Nat.log 2 M + 5) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
      have hlm : Nat.log 2 M ≤ M := Nat.log_le_self 2 M
      omega
    have hcl_logIn : Nat.clog 2 (2 * (2 + n + m + U)) ≤ TDMachine.logInputSize x + 4 := by
      change _ ≤ Nat.log 2 M + 1 + 4
      have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hRpow : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 5) := by
        calc 2 * (2 + n + m + U) ≤ 6 * M + 4 := hR_le
          _ ≤ 16 * 2 ^ (Nat.log 2 M + 1) := by omega
          _ = 2 ^ (Nat.log 2 M + 5) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
    -- Compute `vBits`
    have hBitsStep : ∃ evB kB,
        Exec [] W (if bits.factor = 0 then .setVar vBits (.lit 0)
          else .seq (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
            (.seq (computeClog2 vR vLog vPow)
              (.seq (.setVar vLog (.bin .add (.var vLog) (.lit 1)))
                (.seq (powConst vLog vPow bits.degree)
                  (.setVar vBits (.bin .mul (.lit bits.factor)
                    (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vPow))))))))
          ⟨evV, hp, [], []⟩ ⟨evB, hp, [], []⟩ kB ∧
        kB ≤ 3 * (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + bits.degree + 20 ∧
        evB vBits = cutBitsOf bits x ∧
        (∀ z, z ≠ vBits → z ≠ vR → z ≠ vLog → z ≠ vPow → evB z = evV z) := by
      by_cases hf0 : bits.factor = 0
      · rw [if_pos hf0]
        refine ⟨evV.set vBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), by omega,
          by simp [hbits_eq, hf0], fun z h1 _ _ _ => Env.set_ne _ _ h1⟩
      · rw [if_neg hf0]
        have hbits_pos : 0 < cutBitsOf bits x := by
          rw [hbits_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hf0) (by omega)) (Nat.pow_pos (by omega))
        have hbits_ne0 : cutBitsOf bits x ≠ 0 := Nat.ne_of_gt hbits_pos
        have hRW : 2 * (2 * (2 + n + m + U)) + 2 < W := by
          have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
          have h12 : 12 * M + 10 ≤ (M + 4) ^ 2 + 10 := by
            rcases lt_or_ge M 4 with hlt | hge
            · omega
            · have : 4 * M ≤ M * M := Nat.mul_le_mul_right M hge; omega
          have := hM_pow 2 (by decide); omega
        let R := 2 * (2 + n + m + U)
        let ev1 := evV.set vR R
        have hR_eq : 2 * (2 + (n + (m + U))) = R := by dsimp [R]; omega
        have sr : Exec [] W (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
            ⟨evV, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hVN, hVM, hVU, h2W, show n < W by omega, show m < W by omega,
            show U < W by omega, show m + U < W by omega, show n + (m + U) < W by omega,
            show 2 + (n + (m + U)) < W by omega, show 2 * (2 + (n + (m + U))) < W by omega, hR_eq,
            show R < W by dsimp [R]; omega])
        obtain ⟨ev2, kC, sC, hkC, hLog2, hpC⟩ := computeClog2_exec (W := W) (x := R) (xV := vR) (resV := vLog) (powV := vPow)
          (st := ⟨ev1, hp, [], []⟩) (by decide) (by decide) (by decide) (by omega) hRW (by simp [ev1])
        let L := Nat.clog 2 R + 1
        have hL_le : L ≤ 4 * M + 8 := by dsimp only [L, R]; omega
        have hclR_le : Nat.clog 2 R ≤ TDMachine.logInputSize x + 4 := by dsimp only [R]; exact hcl_logIn
        have hL_W : L < W := by omega
        let ev3 := ev2.set vLog L
        have sL : Exec [] W (.setVar vLog (.bin .add (.var vLog) (.lit 1))) ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hLog2, show Nat.clog 2 R < W by omega, h1W, hL_W, L])
        have hPow_W : L ^ bits.degree + 1 < W := by
          have h1 : L ^ bits.degree ≤ (4 * M + 8) ^ bits.degree := Nat.pow_le_pow_left (by omega) _
          have h2 : L ^ bits.degree ≤ bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree := by
            have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
            calc L ^ bits.degree ≤ 1 * 1 * (4 * M + 8) ^ bits.degree := by simpa using h1
              _ ≤ bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) le_rfl
          omega
        have sPow := powConst_exec (W := W) (b := L) (baseV := vLog) (resV := vPow) (st := ⟨ev3, hp, [], []⟩)
          (by decide) bits.degree (by omega) hPow_W (by simp [ev3])
        let ev4 := ev3.set vPow (L ^ bits.degree)
        have h4N : ev4 vN = n := by
          simp only [ev4, ev3, Env.set_ne _ _ (by decide : vN ≠ vPow), Env.set_ne _ _ (by decide : vN ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVN]
        have h4M : ev4 vM = m := by
          simp only [ev4, ev3, Env.set_ne _ _ (by decide : vM ≠ vPow), Env.set_ne _ _ (by decide : vM ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVM]
        have hnm_le : n + m + 1 ≤ 2 * M + 4 := by omega
        have hProd1_W : (n + m + 1) * L ^ bits.degree < W := by
          have h1 : (n + m + 1) * L ^ bits.degree ≤ bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree := by
            have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
            calc (n + m + 1) * L ^ bits.degree = 1 * (n + m + 1) * L ^ bits.degree := by ring
              _ ≤ bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul hf1 hnm_le) (Nat.pow_le_pow_left (by omega) _)
          omega
        have hBits_W : bits.factor * ((n + m + 1) * L ^ bits.degree) < W := by
          have h1 : bits.factor * ((n + m + 1) * L ^ bits.degree) ≤
              bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm_le) (Nat.pow_le_pow_left (by omega) _)
          omega
        have hf_W : bits.factor < W := by
          have h1 : 1 ≤ (2 * M + 4) * (4 * M + 8) ^ bits.degree := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          have h2 : bits.factor * 1 ≤ bits.factor * ((2 * M + 4) * (4 * M + 8) ^ bits.degree) :=
            Nat.mul_le_mul_left _ h1
          rw [Nat.mul_one, ← Nat.mul_assoc] at h2; omega
        have h4Pow : ev4 vPow = L ^ bits.degree := by simp [ev4]
        let ev5 := ev4.set vBits (bits.factor * ((n + m + 1) * L ^ bits.degree))
        have sB : Exec [] W (.setVar vBits (.bin .mul (.lit bits.factor)
            (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vPow))))
            ⟨ev4, hp, [], []⟩ ⟨ev5, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, h4N, h4M, h4Pow, hf_W, show n < W by omega, show m < W by omega,
            show n + m < W by omega, h1W, show n + m + 1 < W by omega, show L ^ bits.degree < W by omega,
            hProd1_W, hBits_W])
        refine ⟨ev5, _, .seq sr (.seq sC (.seq sL (.seq sPow sB))), ?_, ?_, fun z h1 h2 h3 h4 => ?_⟩
        · rw [if_neg hbits_ne0]; omega
        · simp [ev5, hbits_eq, L, R, Nat.mul_assoc]
        · simp only [ev5, ev4, ev3, Env.set_ne _ _ h1, Env.set_ne _ _ h4, Env.set_ne _ _ h3]
          rw [hpC z h3 h4]; simp [ev1, Env.set_ne _ _ h2]
    obtain ⟨evB, kB, sB, hkB, hBB, hpB⟩ := hBitsStep
    have hBN : evB vN = n := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVN
    have hBM : evB vM = m := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVM
    have hBU : evB vU = U := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVU
    have hBDel : evB vDel = delta := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVDel
    have hBKN : evB vKN = optPairNum κ := by
      rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVKN
    have hBKD : evB vKD = optPairDen κ := by
      rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVKD
    have hBEp : evB vEpA = 0 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVEp
    have hBPi : evB vPiA = 1 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVPi
    have hBCV : evB vCVA = 2 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVCV
    have hBCE : evB vCEA = 3 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide)]; exact hVCE
    have hB_W : cutBitsOf bits x < W := by
      rw [hbits_eq]
      have h1 : bits.factor * (n + m + 1) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree ≤
          bits.factor * (2 * M + 4) * (4 * M + 8) ^ bits.degree :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
      omega
    have hkN_W : optPairNum κ < W := by have := (optPair_le_max κ).1; omega
    have hkD_W : optPairDen κ < W := by have := (optPair_le_max κ).2; omega
    let secLen := 11 + (4 * m + 3 * n)
    have hsecLen_W : secLen < W := by
      have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
      have := hM_pow 2 (by decide); omega
    let outHdr := [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, delta,
      optPairNum κ, optPairDen κ]
    have w0 : Exec [] W (.writeOut (.var vBits)) ⟨evB, hp, [], []⟩ ⟨evB, hp, [], [cutBitsOf bits x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBB, hB_W])
    have w1 : Exec [] W (writeLitList [2, 1]) ⟨evB, hp, [], [cutBitsOf bits x]⟩ ⟨evB, hp, [], [cutBitsOf bits x, 2, 1]⟩ 3 :=
      writeLitList_exec [2, 1] _ (by intro a ha; simp at ha; omega)
    have w2 : Exec [] W (.writeOut (.var vN)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1]⟩ ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w2b : Exec [] W (.writeOut (.bin .add (.lit 11) (.bin .add (.bin .mul (.lit 4) (.var vM)) (.bin .mul (.lit 3) (.var vN)))))
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n]⟩ ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hBN, hBM, show 11 < W by omega, show 4 < W by omega,
        h3W, show n < W by omega, show m < W by omega, show 4 * m < W by omega, show 3 * n < W by omega,
        show 4 * m + 3 * n < W by omega, hsecLen_W, secLen])
    have w3 : Exec [] W (writeLitList [3, 1, 6]) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩ 4 :=
      writeLitList_exec [3, 1, 6] _ (by intro a ha; simp at ha; omega)
    have w4 : Exec [] W (.writeOut (.var vN)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w5 : Exec [] W (.writeOut (.var vM)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBM, show m < W by omega])
    have w6 : Exec [] W (.writeOut (.var vU)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, show U < W by omega])
    have w7 : Exec [] W (.writeOut (.var vDel)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, delta]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBDel, show delta < W by omega])
    have w8 : Exec [] W (.writeOut (.var vKN)) ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, delta]⟩
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, delta, optPairNum κ]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKN, hkN_W])
    have w9 : Exec [] W (.writeOut (.var vKD))
        ⟨evB, hp, [], [cutBitsOf bits x, 2, 1, n, secLen, 3, 1, 6, n, m, U, delta, optPairNum κ]⟩
        ⟨evB, hp, [], outHdr⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKD, hkD_W, outHdr])
    have hpi_W : ∀ v, piW v < W := fun v => by
      have h1 : piW v ≤ (List.ofFn piW).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
      omega
    have hcv_W : ∀ v, (cV v).getD 0 < W := fun v => by
      have h1 : (cV v).getD 0 ≤ (List.ofFn fun u : Fin n => (cV u).getD 0).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
      omega
    have hce_W : ∀ e, (cE e).getD 0 < W := fun e => by
      have h1 : (cE e).getD 0 ≤ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun u => (cE u).getD 0).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_map.mpr ⟨e, Finset.mem_sort _ |>.mpr (by simp), rfl⟩)
      omega
    have hW_tbl : 2 * m + n + 10 < W := by omega
    obtain ⟨evEnd, kT, sT, hkT⟩ := emitArcVertTablesStmt_exec G hEuniv piW cV cE evB outHdr
      hW_tbl hpi_W hcv_W hce_W hBN hBM hBEp hBPi hBCV hBCE
    have hout_eq : outHdr ++ [m] ++
        (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩;
          [3, p.1.val, p.2.val, (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0]).flatten ++
        [n] ++ (List.ofFn fun v : Fin n => [2, piW v, (cV v).getD 0]).flatten =
        Code.encode (Value := ℕ) (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x)) := by
      change _ = [cutBitsOf bits x] ++ (Code.encode (Value := ℕ) (cutMetaOf x) ++
        Code.encode (Value := ℕ) (cutInnerInOf x))
      have hm_eq : cutMetaOf x = [1, n] := by unfold cutMetaOf; rw [if_pos hval]
      have hin_eq : cutInnerInOf x = Code.encode (Value := ℕ) (mkCutData G hEuniv piW cV cE κ U delta).sections := by
        unfold cutInnerInOf; rw [hdata_eq]
      rw [hm_eq, hin_eq, code_list_nat, code_list_nat, code_cutSections_length, code_cutSections]
      simp [outHdr, secLen, mkCutData, hoptNum, hoptDen, List.append_assoc]; omega
    rw [hout_eq] at sT
    have hnm_len : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      have hcx := code_pubCutInput x; dsimp only [x] at hcx; rw [hcx]
      have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVP.1]
      have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVP.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
    let kfull := kP + (1 + (1 + (kV + ((kB + (1 + (3 + (1 + (1 + (4 + (1 + (1 + (1 + (1 + (1 + (1 + kT)))))))))))) + 1))))
    have hfull : Exec (preCutProg bits).procs W (preCutProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨evEnd, hp, [], Code.encode (Value := ℕ) (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x))⟩ kfull := by
      rw [hcode_split]
      exact .seq sP (.seq sU (.seq sD (.seq sV (.ifTrue (v := 1) (by simp [evalExpr, hV1, h1W]) (by decide)
        (.seq sB (.seq w0 (.seq w1 (.seq w2 (.seq w2b (.seq w3 (.seq w4 (.seq w5
          (.seq w6 (.seq w7 (.seq w8 (.seq w9 sT))))))))))))))))
    refine ⟨_, kfull, hfull, ?_, rfl, rfl⟩
    have hbd1 : bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      have h1 : 1 ≤ 12 * ((Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
      have h2 := Nat.mul_le_mul_left bits.degree h1
      have h3 : bits.degree * (12 * ((Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1)) =
          12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
            (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
      omega
    have hdist : (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
        60 * ((Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
        12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    rw [if_pos ⟨hVP.1, hVP.2.1⟩] at hkV
    have hlen_ge10 : 10 ≤ (Code.encode (Value := ℕ) x).length := by
      have hcx := code_pubCutInput x; dsimp only [x] at hcx; rw [hcx]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hpref_eq : ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ).length =
        pref.length := rfl
    rw [hpref_eq] at hkP
    dsimp only [kfull]; omega
  · have hNVP : ¬ ValidCutProp G piW cV cE κ U delta := fun hv => hval (hV_eq_isVal.mp hv)
    have hV0 : evV vValid = 0 := by simp [hvV, hNVP]
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedCutData.emptyData.sections)
    have hemp_lt : ∀ a ∈ empLit, a < W := by
      have hsec : Code.encode (Value := ℕ) DirectedCutData.emptyData.sections =
          [3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
        rw [code_cutSections]; decide
      have hemp_eq : empLit = [0, 2, 0, 0, 17, 3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
        dsimp only [empLit]; rw [code_list_nat, hsec]; rfl
      intro a ha; rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 22 := by
      have hsec : Code.encode (Value := ℕ) DirectedCutData.emptyData.sections =
          [3, 1, 6, 2, 0, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
        rw [code_cutSections]; decide
      dsimp only [empLit]; rw [code_list_nat, hsec]; rfl
    have sInv := writeLitList_exec empLit ⟨evV, hp, [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ) (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x)) := by
      change empLit = [cutBitsOf bits x] ++ (Code.encode (Value := ℕ) (cutMetaOf x) ++
        Code.encode (Value := ℕ) (cutInnerInOf x))
      have hb0 : cutBitsOf bits x = 0 := by unfold cutBitsOf; rw [if_neg hval]
      have hm0 : cutMetaOf x = [0, 0] := by unfold cutMetaOf; rw [if_neg hval]
      have hi0 : cutInnerInOf x = Code.encode (Value := ℕ) DirectedCutData.emptyData.sections := by
        unfold cutInnerInOf cutInputOf; rw [dif_neg hval]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    have hkV_len : kV ≤ 20 * ((Code.encode (Value := ℕ) x).length + 2) := by
      by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
      · rw [if_pos hVE] at hkV
        have hcx := code_pubCutInput x; dsimp only [x] at hcx
        have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
        have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
        have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
          rw [hcx]; simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
        omega
      · rw [if_neg hVE] at hkV; omega
    have hfull_inv : Exec (preCutProg bits).procs W (preCutProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨evV, hp, [], Code.encode (Value := ℕ) (cutBitsOf bits x, (cutMetaOf x, cutInnerInOf x))⟩
        (kP + (1 + (1 + (kV + ((empLit.length + 1) + 1))))) := by
      rw [hcode_split]
      exact .seq sP (.seq sU (.seq sD (.seq sV (.ifFalse (by simp [evalExpr, hV0, show 0 < W by omega]) sInv))))
    refine ⟨_, _, hfull_inv, ?_, rfl, rfl⟩
    have hpref_eq : ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ).length =
        pref.length := rfl
    rw [hpref_eq] at hkP
    have hdist : 60 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if cutBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

/-! ## 6. `preOptProg` (`PubOptInput → (optBitsOf bits x, (optMetaOf x, optInnerInOf x))`) -/

/-- Validate `ValidCutProp ∧ 1 ≤ eps ∧ eps ≤ U`. -/
private def validateOptStmt : Stmt :=
  .seq validateCutStmt
    (.ifThenElse (.bin .and (.var vValid) (.bin .and (.bin .le (.lit 1) (.var vEps)) (.bin .le (.var vEps) (.var vU))))
      .skip (.setVar vValid (.lit 0)))

private theorem validateOptStmt_wf (procs : List Proc) : validateOptStmt.wfCalls procs := by
  simp [validateOptStmt, validateCutStmt_wf, Stmt.wfCalls]

def preOptProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 33
  main :=
    .seq parsePrefixStmt
      (.seq (.readIn vU)
        (.seq (.readIn vEps)
          (.seq (.readIn vDel)
            (.seq validateOptStmt
              (.ifThenElse (.var vValid)
                (.seq (if bits.factor = 0 then .setVar vBits (.lit 0)
                  else
                    .seq (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2)
                      (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
                      (.seq (computeClog2 vR vLog vPow)
                        (.seq (.setVar vLog (.bin .add (.var vLog) (.lit 1)))
                          (.seq (powConst vLog vPow bits.degree)
                            (.seq (.setVar vQ (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1)))
                              (.seq (powConst vQ vSize 7)
                                (.setVar vBits (.bin .mul (.lit bits.factor)
                                  (.bin .mul (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vSize))
                                    (.var vPow))))))))))
                  (.seq (.writeOut (.var vBits))
                    (.seq (writeLitList [2, 1])
                      (.seq (.writeOut (.var vN))
                        (.seq (.writeOut (.bin .add (.lit 12) (.bin .add (.bin .mul (.lit 4) (.var vM)) (.bin .mul (.lit 3) (.var vN)))))
                          (.seq (writeLitList [3, 1, 7])
                            (.seq (.writeOut (.var vN))
                              (.seq (.writeOut (.var vM))
                                (.seq (.writeOut (.var vU))
                                  (.seq (.writeOut (.var vEps))
                                    (.seq (.writeOut (.var vDel))
                                      (.seq (.writeOut (.var vKN))
                                        (.seq (.writeOut (.var vKD))
                                          emitArcVertTablesStmt)))))))))))))
                (writeLitList ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections))))))))

theorem preOptProg_wf (bits : Budget) : (preOptProg bits).wf := by
  refine ⟨?_, ?_, by simp [preOptProg]⟩
  · have h1 : parsePrefixStmt.maxVar ≤ 33 := by decide
    have h2 : validateOptStmt.maxVar ≤ 33 := by decide
    have h3 : (computeClog2 vR vLog vPow).maxVar ≤ 33 := by decide
    have h4 : emitArcVertTablesStmt.maxVar ≤ 33 := by decide
    have hpow1 : (powConst vLog vPow bits.degree).maxVar ≤ 33 := by
      induction bits.degree with
      | zero => decide
      | succ d ih =>
        change max (powConst vLog vPow d).maxVar (max (vPow + 1) (max (vPow + 1) (vLog + 1))) ≤ 33
        exact max_le ih (by decide)
    have hpow2 : (powConst vQ vSize 7).maxVar ≤ 33 := by decide
    have hwl : ∀ l : List ℕ, (writeLitList l).maxVar ≤ 33 := by
      intro l; induction l with
      | nil => decide
      | cons _ _ ih => exact max_le (by simp [Stmt.maxVar, Expr.maxVar]) ih
    have hwl1 := hwl [2, 1]
    have hwl2 := hwl [3, 1, 7]
    have hwl3 := hwl ([0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections))
    dsimp only [preOptProg]
    split_ifs <;>
    · simp only [Stmt.maxVar, Expr.maxVar]
      repeat (first | refine max_le ?_ ?_ | exact h1 | exact h2 | exact h3 | exact h4 | exact hpow1 | exact hpow2 | exact hwl1 | exact hwl2 | exact hwl3 | decide)
  · dsimp only [preOptProg]
    split_ifs <;> simp [parsePrefixStmt_wf, validateOptStmt_wf, computeClog2_wf, powConst_wf,
      emitArcVertTablesStmt_wf, writeLitList_wf, Stmt.wfCalls]

noncomputable def WPreOpt (bits : Budget) (x : PubOptInput) : ℕ :=
  let M := inputMetric x
  max (bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree + 40) ((M + 4) ^ 9 + 200)

theorem WPreOpt_poly (bits : Budget) :
    ∃ C d, ∀ x : PubOptInput, WPreOpt bits x ≤ C * (inputMetric x + 2) ^ d := by
  refine ⟨bits.factor * 2 * 4 ^ bits.degree + 2 ^ 9 + 300, max (bits.degree + 8) 9, fun x => ?_⟩
  set M := inputMetric x
  set d := max (bits.degree + 8) 9
  have hd1 : bits.degree + 8 ≤ d := le_max_left _ _
  have hd9 : 9 ≤ d := le_max_right _ _
  have hp1 : 1 ≤ (M + 2) ^ d := Nat.pow_pos (by omega)
  have hterm1 : bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree ≤
      (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d := by
    have h4 : 4 * M + 8 = 4 * (M + 2) := by omega
    have h2 : 2 * M + 4 = 2 * (M + 2) := by omega
    rw [h4, h2, Nat.mul_pow]
    have hpow : (M + 2) * (M + 2) ^ 7 * (M + 2) ^ bits.degree ≤ (M + 2) ^ d := by
      have : (M + 2) * (M + 2) ^ 7 * (M + 2) ^ bits.degree = (M + 2) ^ (bits.degree + 8) := by
        rw [show (M + 2) * (M + 2) ^ 7 = (M + 2) ^ 8 by ring, ← Nat.pow_add, show 8 + bits.degree = bits.degree + 8 by omega]
      rw [this]; exact Nat.pow_le_pow_right (by omega) hd1
    calc bits.factor * (2 * (M + 2)) * (M + 2) ^ 7 * (4 ^ bits.degree * (M + 2) ^ bits.degree)
        = (bits.factor * 2 * 4 ^ bits.degree) * ((M + 2) * (M + 2) ^ 7 * (M + 2) ^ bits.degree) := by ring
      _ ≤ (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d := Nat.mul_le_mul_left _ hpow
  have hterm2 : (M + 4) ^ 9 ≤ 2 ^ 9 * (M + 2) ^ d := by
    have hle : M + 4 ≤ 2 * (M + 2) := by omega
    calc (M + 4) ^ 9 ≤ (2 * (M + 2)) ^ 9 := Nat.pow_le_pow_left hle 9
      _ = 2 ^ 9 * (M + 2) ^ 9 := Nat.mul_pow _ _ _
      _ ≤ 2 ^ 9 * (M + 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd9)
  have hdist : (bits.factor * 2 * 4 ^ bits.degree + 2 ^ 9 + 300) * (M + 2) ^ d =
      (bits.factor * 2 * 4 ^ bits.degree) * (M + 2) ^ d + 2 ^ 9 * (M + 2) ^ d + 300 * (M + 2) ^ d := by ring
  have h300 : 300 ≤ 300 * (M + 2) ^ d := Nat.le_mul_of_pos_right 300 hp1
  change max (bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree + 40) ((M + 4) ^ 9 + 200) ≤ _
  omega

theorem code_emptyOptSections :
    Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections =
      [3, 1, 7, 2, 0, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
  rw [code_optSections]; decide

set_option maxHeartbeats 4800000 in
-- Multi-stage pre-codec execution proof for directed spectral optimization.
theorem preOptProg_exec (bits : Budget) (x : PubOptInput) :
    ∃ st steps,
      Exec (preOptProg bits).procs (WPreOpt bits x) (preOptProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (optBitsOf bits x, (optMetaOf x, optInnerInOf x)) := by
  classical
  rcases x with ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  set x : PubOptInput := ⟨n, m, G, piW, cV, cE, κ, U, eps, delta⟩
  set W := WPreOpt bits x
  set M := inputMetric x
  have hM_len : (Code.encode (Value := ℕ) x).length ≤ M := length_le_inputMetric x
  have hM_val : ∀ w ∈ Code.encode (Value := ℕ) x, w ≤ M := fun w hw => le_inputMetric x hw
  have hW_ge9 : (M + 4) ^ 9 + 200 ≤ W := le_max_right _ _
  have hW_geB : bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree + 40 ≤ W := le_max_left _ _
  have hM_pow : ∀ k, k ≤ 9 → (M + 4) ^ k ≤ (M + 4) ^ 9 := fun k hk => Nat.pow_le_pow_right (by omega) hk
  have hM_lt : M + 4 < W := lt_of_le_of_lt (by simpa using hM_pow 1 (by decide)) (by omega)
  have h4M_W : 4 * M + 10 < W := by
    have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
    have := hM_pow 2 (by decide); omega
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h3W : 3 < W := by omega
  let pref := [n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
    Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ
  have hcode_split : Code.encode (Value := ℕ) x = pref ++ [U, eps, delta] := by
    change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++ (Code.encode (Value := ℕ) piW ++
      (Code.encode (Value := ℕ) cV ++ (Code.encode (Value := ℕ) cE ++ (Code.encode (Value := ℕ) κ ++
        ([U] ++ ([eps] ++ [delta])))))))) = _
    simp [pref, List.append_assoc]
  have hplen_le : pref.length + 3 = (Code.encode (Value := ℕ) x).length := by rw [hcode_split]; simp
  have hW_pref : 2 * pref.length + 20 < W := by
    have : 2 * M + 20 ≤ (M + 4) ^ 2 + 20 := by rw [sq]; nlinarith
    have := hM_pow 2 (by decide); omega
  have hvals_pref : ∀ w ∈ pref, w + 4 < W := fun w hw => by
    have := hM_val w (hcode_split ▸ List.mem_append_left _ hw); omega
  have hU_le : U ≤ M := hM_val U (hcode_split ▸ by simp)
  have heps_le : eps ≤ M := hM_val eps (hcode_split ▸ by simp)
  have hd_le : delta ≤ M := hM_val delta (hcode_split ▸ by simp)
  have hn_le : n ≤ M := hM_val n (hcode_split ▸ by simp [pref])
  have hm_le : m ≤ M := hM_val m (hcode_split ▸ by simp [pref])
  -- Step 1: Parse prefix + `[U, eps, delta]`
  obtain ⟨evP, kP, sP, hkP, hPN, hPM, hPVC, hPEC, hPEp, hPPi, hPCV, hPCE, hPKN, hPKD, hPZF⟩ :=
    parsePrefixStmt_exec G piW cV cE κ [U, eps, delta] hW_pref hvals_pref
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let piList := List.ofFn piW
  let cVList := List.ofFn fun v : Fin n => (cV v).getD 0
  let cEList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0
  let hp := [epFlat.toArray, piList.toArray, cVList.toArray, cEList.toArray]
  let evU := evP.set vU U; let evE := evU.set vEps eps; let evD := evE.set vDel delta
  have sU : Exec [] W (.readIn vU) ⟨evP, hp, [U, eps, delta], []⟩ ⟨evU, hp, [eps, delta], []⟩ 1 :=
    .readIn _ rfl (by omega)
  have sE : Exec [] W (.readIn vEps) ⟨evU, hp, [eps, delta], []⟩ ⟨evE, hp, [delta], []⟩ 1 :=
    .readIn _ rfl (by omega)
  have sD : Exec [] W (.readIn vDel) ⟨evE, hp, [delta], []⟩ ⟨evD, hp, [], []⟩ 1 :=
    .readIn _ rfl (by omega)
  -- Step 2: Validate (`validateCutStmt` followed by `1 ≤ eps ∧ eps ≤ U`)
  have hB_le_M : max (max (max n m) (max U delta))
      (max ((List.ofFn piW).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optPairMax κ)))) ≤ M := by
    have hcx := code_pubOptInput x; dsimp only [x] at hcx
    have hpi_b : (List.ofFn piW).foldr max 0 ≤ M := foldr_max_le_of_forall fun w hw =>
      hM_val w (by rw [hcx]; simp [hw])
    have hcV_b : (List.ofFn fun v : Fin n => (cV v).getD 0).foldr max 0 ≤ M := foldr_max_le_of_forall fun w hw => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hw
      cases hcv : cV v with
      | none => simp [hcv]
      | some k =>
        simp only [hcv, Option.getD_some]
        apply hM_val k; rw [hcx]
        have hm1 : k ∈ (List.ofFn fun v : Fin n => match cV v with | none => [0] | some k => [1, k]).flatten := by
          rw [List.mem_flatten]; exact ⟨[1, k], List.mem_ofFn.mpr ⟨v, by simp [hcv]⟩, by simp⟩
        simp [hm1]
    have hcE_b : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0 ≤ M :=
      foldr_max_le_of_forall fun w hw => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        cases hce : cE e with
        | none => simp [hce]
        | some k =>
          simp only [hce, Option.getD_some]
          apply hM_val k; rw [hcx]
          have hm1 : k ∈ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
              match cE e with | none => [0] | some k => [1, k]).flatten := by
            rw [List.mem_flatten]; exact ⟨[1, k], List.mem_map.mpr ⟨e, he, by simp [hce]⟩, by simp⟩
          simp only [List.mem_append, List.mem_cons]; tauto
    have hk_b : optPairMax κ ≤ M :=
      optPairMax_le (by have : 1 ≤ (Code.encode (Value := ℕ) x).length := by rw [hcode_split]; simp
                        omega)
        (fun a b hκ => ⟨hM_val a (by rw [hcx]; simp [hκ]), hM_val b (by rw [hcx]; simp [hκ])⟩)
    omega
  have hW_val : (max (max (max n m) (max U delta))
      (max ((List.ofFn piW).foldr max 0)
        (max ((List.ofFn fun v => (cV v).getD 0).foldr max 0)
          (max (((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e => (cE e).getD 0).foldr max 0)
            (optPairMax κ)))) + 4) ^ 6 + 100 < W := by
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hB_le_M 4) 6
    have h2 := hM_pow 6 (by decide); omega
  have hoptNum := optPairNum_eq κ
  have hoptDen := optPairDen_eq κ
  obtain ⟨evV0, kV0, sV0, hkV0, hvV0, hpV0⟩ := validateCutStmt_exec G piW cV cE κ evD [] [] hW_val
    (by simp [evD, evE, evU, hPN]) (by simp [evD, evE, evU, hPM]) (by simp [evD, evE, evU, hPVC])
    (by simp [evD, evE, evU, hPEC]) (by simp [evD, evE, evU, hPEp]) (by simp [evD, evE, evU, hPPi])
    (by simp [evD, evE, evU, hPCV]) (by simp [evD, evE, evU, hPCE]) (by simp [evD, evE, evU, hPKN])
    (by simp [evD, evE, evU, hPKD]) (by simp [evD, evE, evU, hPZF]) (by simp [evD, evE, evU]) (by simp [evD])
  have hV0_U : evV0 vU = U := by rw [hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU]
  have hV0_Eps : evV0 vEps = eps := by rw [hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE]
  have hOptIff : (ValidCutProp G piW cV cE κ U delta ∧ 1 ≤ eps ∧ eps ≤ U) ↔ isValidOpt x = true := by
    simp only [isValidOpt, ValidCutProp, x, decide_eq_true_eq]
  let evV := if isValidOpt x = true then evV0 else evV0.set vValid 0
  have sOptChk : Exec [] W (.ifThenElse (.bin .and (.var vValid) (.bin .and (.bin .le (.lit 1) (.var vEps)) (.bin .le (.var vEps) (.var vU))))
      .skip (.setVar vValid (.lit 0))) ⟨evV0, hp, [], []⟩ ⟨evV, hp, [], []⟩ 2 := by
    by_cases hval : isValidOpt x = true
    · obtain ⟨hVP, he1, heU⟩ := hOptIff.mpr hval
      simp only [evV, hval, ↓reduceIte]
      have hc_opt : evalExpr W evV0 (.bin .and (.var vValid) (.bin .and (.bin .le (.lit 1) (.var vEps)) (.bin .le (.var vEps) (.var vU)))) = some 1 := by
        simp [evalExpr, evalBinOp, hvV0, hVP, hV0_Eps, hV0_U, he1, heU,
          h1W, show eps < W by omega, show U < W by omega]
      exact .ifTrue hc_opt (by decide) (.skip _)
    · simp only [evV, hval, ↓reduceIte]
      refine .ifFalse ?_ (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
      simp only [evalExpr, evalBinOp, hvV0, hV0_Eps, hV0_U, h1W, show eps < W by omega,
        show U < W by omega, ↓reduceIte, Option.bind_some]
      by_cases h1 : ValidCutProp G piW cV cE κ U delta <;>
      by_cases h2 : 1 ≤ eps <;> by_cases h3 : eps ≤ U
      · exact absurd (hOptIff.mp ⟨h1, h2, h3⟩) hval
      all_goals simp [h1, h2, h3, show 0 < W by omega, h1W]
  have hPre : Exec [] W (.seq parsePrefixStmt (.seq (.readIn vU) (.seq (.readIn vEps)
      (.seq (.readIn vDel) validateOptStmt))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨evV, hp, [], []⟩ (kP + (1 + (1 + (1 + (kV0 + 2))))) := by
    rw [hcode_split]; exact .seq sP (.seq sU (.seq sE (.seq sD (.seq sV0 sOptChk))))
  -- Step 3: Valid vs Invalid branch
  by_cases hval : isValidOpt x = true
  · obtain ⟨hVP, he1, heU⟩ := hOptIff.mpr hval
    have hEuniv : G.edgeSet = Set.univ := hVP.2.1
    have hevV_eq : evV = evV0 := if_pos hval
    have hV1 : evV vValid = 1 := by simp [hevV_eq, hvV0, hVP]
    have hVN : evV vN = n := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPN]
    have hVM : evV vM = m := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPM]
    have hVU : evV vU = U := by rw [hevV_eq]; exact hV0_U
    have hVEps : evV vEps = eps := by rw [hevV_eq]; exact hV0_Eps
    have hVDel : evV vDel = delta := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD]
    have hVKN : evV vKN = optPairNum κ := by
      rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPKN]
    have hVKD : evV vKD = optPairDen κ := by
      rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPKD]
    have hVEp : evV vEpA = 0 := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPEp]
    have hVPi : evV vPiA = 1 := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPPi]
    have hVCV : evV vCVA = 2 := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPCV]
    have hVCE : evV vCEA = 3 := by rw [hevV_eq, hpV0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [evD, evE, evU, hPCE]
    have hdata_eq : (optInputOf x).1 = (mkCutData G hEuniv piW cV cE κ U delta).toSpectralData eps := by
      simp only [optInputOf, x]; rw [dif_pos hval]
    have hbits_eq : optBitsOf bits x = bits.factor * ((n + m + 1) * (U / eps + 1) ^ 7) *
        (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by
      unfold optBitsOf Budget.eval BlockConvexFlow.Word.logScale
      rw [if_pos hval]
      change bits.factor * (((optInputOf x).1.n + (optInputOf x).1.m + 1) *
        ((optInputOf x).1.U / (optInputOf x).1.eps + 1) ^ 7) *
        (Nat.clog 2 (optInputOf x).1.R + 1) ^ bits.degree = _
      rw [hdata_eq]; rfl
    have hR_le : 2 * (2 + n + m + U) ≤ 6 * M + 4 := by omega
    have hcl_le : Nat.clog 2 (2 * (2 + n + m + U)) ≤ 4 * M + 7 := by
      have hlog_le : Nat.clog 2 (2 * (2 + n + m + U)) ≤ Nat.log 2 M + 5 := by
        have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
        have hRpow : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 5) := by
          calc 2 * (2 + n + m + U) ≤ 6 * M + 4 := hR_le
            _ ≤ 16 * 2 ^ (Nat.log 2 M + 1) := by omega
            _ = 2 ^ (Nat.log 2 M + 5) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
        exact (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
      have hlm : Nat.log 2 M ≤ M := Nat.log_le_self 2 M
      omega
    have hcl_logIn : Nat.clog 2 (2 * (2 + n + m + U)) ≤ TDMachine.logInputSize x + 4 := by
      change _ ≤ Nat.log 2 M + 1 + 4
      have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
      have hRpow : 2 * (2 + n + m + U) ≤ 2 ^ (Nat.log 2 M + 5) := by
        calc 2 * (2 + n + m + U) ≤ 6 * M + 4 := hR_le
          _ ≤ 16 * 2 ^ (Nat.log 2 M + 1) := by omega
          _ = 2 ^ (Nat.log 2 M + 5) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]; congr 1; omega
      exact (Nat.clog_le_iff_le_pow (by decide)).mpr hRpow
    have hq_le : U / eps + 1 ≤ M + 2 := by have := Nat.div_le_self U eps; omega
    have hq7_le : (U / eps + 1) ^ 7 ≤ (M + 2) ^ 7 := Nat.pow_le_pow_left hq_le 7
    have hq7_W : (U / eps + 1) ^ 7 + 1 < W := by
      have h1 : (M + 2) ^ 7 ≤ (M + 4) ^ 7 := Nat.pow_le_pow_left (by omega) 7
      have h2 := hM_pow 7 (by decide); omega
    have hsz_W : (n + m + 1) * (U / eps + 1) ^ 7 < W := by
      have h1 : (n + m + 1) * (U / eps + 1) ^ 7 ≤ (M + 4) ^ 2 * (M + 4) ^ 7 := by
        have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
        have hnm : n + m + 1 ≤ (M + 4) ^ 2 := by omega
        exact Nat.mul_le_mul hnm (hq7_le.trans (Nat.pow_le_pow_left (by omega) 7))
      have h2 : (M + 4) ^ 2 * (M + 4) ^ 7 = (M + 4) ^ 9 := by ring
      omega
    -- Compute `vBits`
    have hBitsStep : ∃ evB kB,
        Exec [] W (if bits.factor = 0 then .setVar vBits (.lit 0)
          else .seq (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
            (.seq (computeClog2 vR vLog vPow)
              (.seq (.setVar vLog (.bin .add (.var vLog) (.lit 1)))
                (.seq (powConst vLog vPow bits.degree)
                  (.seq (.setVar vQ (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1)))
                    (.seq (powConst vQ vSize 7)
                      (.setVar vBits (.bin .mul (.lit bits.factor)
                        (.bin .mul (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vSize))
                          (.var vPow))))))))))
          ⟨evV, hp, [], []⟩ ⟨evB, hp, [], []⟩ kB ∧
        kB ≤ 3 * (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 4 * bits.degree + 50 ∧
        evB vBits = optBitsOf bits x ∧
        (∀ z, z ≠ vBits → z ≠ vR → z ≠ vLog → z ≠ vPow → z ≠ vQ → z ≠ vSize → evB z = evV z) := by
      by_cases hf0 : bits.factor = 0
      · rw [if_pos hf0]
        refine ⟨evV.set vBits 0, 1, .setVar _ (by simp [evalExpr, show 0 < W by omega]), by omega,
          by simp [hbits_eq, hf0], fun z h1 _ _ _ _ _ => Env.set_ne _ _ h1⟩
      · rw [if_neg hf0]
        have hf1 : 1 ≤ bits.factor := Nat.pos_of_ne_zero hf0
        have hbits_pos : 0 < optBitsOf bits x := by
          rw [hbits_eq]
          exact Nat.mul_pos (Nat.mul_pos hf1 (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))))
            (Nat.pow_pos (Nat.succ_pos _))
        have hbits_ne0 : optBitsOf bits x ≠ 0 := Nat.ne_of_gt hbits_pos
        have hRW : 2 * (2 * (2 + n + m + U)) + 2 < W := by
          have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
          have h12 : 12 * M + 10 ≤ (M + 4) ^ 2 + 10 := by
            rcases lt_or_ge M 4 with hlt | hge
            · omega
            · have : 4 * M ≤ M * M := Nat.mul_le_mul_right M hge; omega
          have := hM_pow 2 (by decide); omega
        let R := 2 * (2 + n + m + U)
        let ev1 := evV.set vR R
        have hR_eq : 2 * (2 + (n + (m + U))) = R := by dsimp [R]; omega
        have sr : Exec [] W (.setVar vR (.bin .mul (.lit 2) (.bin .add (.lit 2) (.bin .add (.var vN) (.bin .add (.var vM) (.var vU))))))
            ⟨evV, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hVN, hVM, hVU, h2W, show n < W by omega, show m < W by omega,
            show U < W by omega, show m + U < W by omega, show n + (m + U) < W by omega,
            show 2 + (n + (m + U)) < W by omega, show 2 * (2 + (n + (m + U))) < W by omega, hR_eq,
            show R < W by dsimp [R]; omega])
        obtain ⟨ev2, kC, sC, hkC, hLog2, hpC⟩ := computeClog2_exec (W := W) (x := R) (xV := vR) (resV := vLog) (powV := vPow)
          (st := ⟨ev1, hp, [], []⟩) (by decide) (by decide) (by decide) (by omega) hRW (by simp [ev1])
        let L := Nat.clog 2 R + 1
        have hL_le : L ≤ 4 * M + 8 := by dsimp only [L, R]; omega
        have hclR_le : Nat.clog 2 R ≤ TDMachine.logInputSize x + 4 := by dsimp only [R]; exact hcl_logIn
        have hL_W : L < W := by omega
        let ev3 := ev2.set vLog L
        have sL : Exec [] W (.setVar vLog (.bin .add (.var vLog) (.lit 1))) ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hLog2, show Nat.clog 2 R < W by omega, h1W, hL_W, L])
        have hPow_W : L ^ bits.degree + 1 < W := by
          have h1 : L ^ bits.degree ≤ (4 * M + 8) ^ bits.degree := Nat.pow_le_pow_left (by omega) _
          have h2 : L ^ bits.degree ≤ bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree := by
            have hp7 : 1 ≤ (M + 2) ^ 7 := Nat.pow_pos (by omega)
            calc L ^ bits.degree = 1 * 1 * 1 * L ^ bits.degree := by ring
              _ ≤ bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) hp7) h1
          omega
        have sPow := powConst_exec (W := W) (b := L) (baseV := vLog) (resV := vPow) (st := ⟨ev3, hp, [], []⟩)
          (by decide) bits.degree (by omega) hPow_W (by simp [ev3])
        let ev4 := ev3.set vPow (L ^ bits.degree)
        have h4U : ev4 vU = U := by
          simp only [ev4, ev3, Env.set_ne _ _ (by decide : vU ≠ vPow), Env.set_ne _ _ (by decide : vU ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVU]
        have h4Eps : ev4 vEps = eps := by
          simp only [ev4, ev3, Env.set_ne _ _ (by decide : vEps ≠ vPow), Env.set_ne _ _ (by decide : vEps ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVEps]
        let Q := U / eps + 1
        have hQ_lt_W : Q < W := by
          have h1 : U / eps ≤ U := Nat.div_le_self U eps
          dsimp only [Q]; omega
        let ev5 := ev4.set vQ Q
        have sQ : Exec [] W (.setVar vQ (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1)))
            ⟨ev4, hp, [], []⟩ ⟨ev5, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, h4U, h4Eps, show U < W by omega, show eps < W by omega,
            show eps ≠ 0 by omega, show U / eps < W by have := Nat.div_le_self U eps; omega, h1W, hQ_lt_W, Q])
        have sPowQ := powConst_exec (W := W) (b := Q) (baseV := vQ) (resV := vSize) (st := ⟨ev5, hp, [], []⟩)
          (by decide) 7 (show 1 ≤ Q from Nat.succ_pos _) hq7_W (by simp [ev5])
        let ev6 := ev5.set vSize (Q ^ 7)
        have h6N : ev6 vN = n := by
          simp only [ev6, ev5, ev4, ev3, Env.set_ne _ _ (by decide : vN ≠ vSize), Env.set_ne _ _ (by decide : vN ≠ vQ),
            Env.set_ne _ _ (by decide : vN ≠ vPow), Env.set_ne _ _ (by decide : vN ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVN]
        have h6M : ev6 vM = m := by
          simp only [ev6, ev5, ev4, ev3, Env.set_ne _ _ (by decide : vM ≠ vSize), Env.set_ne _ _ (by decide : vM ≠ vQ),
            Env.set_ne _ _ (by decide : vM ≠ vPow), Env.set_ne _ _ (by decide : vM ≠ vLog)]
          rw [hpC _ (by decide) (by decide)]; simp [ev1, hVM]
        have h6Pow : ev6 vPow = L ^ bits.degree := by
          simp [ev6, ev5, ev4]
        have hProd_W : (n + m + 1) * Q ^ 7 * L ^ bits.degree < W := by
          have h1 : (n + m + 1) * Q ^ 7 * L ^ bits.degree ≤
              bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree := by
            calc (n + m + 1) * Q ^ 7 * L ^ bits.degree
                = 1 * (n + m + 1) * Q ^ 7 * L ^ bits.degree := by ring
              _ ≤ bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf1 (by omega)) hq7_le)
                  (Nat.pow_le_pow_left (by omega) _)
          omega
        have hBits_W : bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree) < W := by
          have h1 : bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree) ≤
              bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree := by
            calc bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree)
                = bits.factor * (n + m + 1) * Q ^ 7 * L ^ bits.degree := by ring
              _ ≤ bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hq7_le)
                  (Nat.pow_le_pow_left (by omega) _)
          omega
        have hf_W : bits.factor < W := by
          have h1 : 1 ≤ (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree :=
            Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
          have h2 : bits.factor * 1 ≤ bits.factor * ((2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree) :=
            Nat.mul_le_mul_left _ h1
          have h3 : bits.factor * ((2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree) =
              bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree := by ring
          omega
        have h6Size : ev6 vSize = Q ^ 7 := by simp [ev6]
        let ev7 := ev6.set vBits (bits.factor * ((n + m + 1) * Q ^ 7 * L ^ bits.degree))
        have sB : Exec [] W (.setVar vBits (.bin .mul (.lit bits.factor)
            (.bin .mul (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vSize))
              (.var vPow))))
            ⟨ev6, hp, [], []⟩ ⟨ev7, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, h6N, h6M, h6Pow, h6Size, hf_W, show n < W by omega,
            show m < W by omega, show n + m < W by omega, h1W, show n + m + 1 < W by omega,
            show Q ^ 7 < W by dsimp only [Q]; omega, show (n + m + 1) * Q ^ 7 < W by dsimp only [Q]; exact hsz_W,
            show L ^ bits.degree < W by omega, hProd_W, hBits_W])
        refine ⟨ev7, _, .seq sr (.seq sC (.seq sL (.seq sPow (.seq sQ (.seq sPowQ sB))))), ?_, ?_,
          fun z h1 h2 h3 h4 h5 h6 => ?_⟩
        · rw [if_neg hbits_ne0]
          have hkC' : kC ≤ 3 * (TDMachine.logInputSize x + 4) + 5 := by dsimp only [R] at hkC hclR_le; omega
          omega
        · simp [ev7, hbits_eq, L, R, Q, Nat.mul_assoc]
        · simp only [ev7, ev6, ev5, ev4, ev3, Env.set_ne _ _ h1, Env.set_ne _ _ h6, Env.set_ne _ _ h5,
            Env.set_ne _ _ h4, Env.set_ne _ _ h3]
          rw [hpC z h3 h4]; simp [ev1, Env.set_ne _ _ h2]
    obtain ⟨evB, kB, sB, hkB, hBB, hpB⟩ := hBitsStep
    have hBN : evB vN = n := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVN
    have hBM : evB vM = m := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVM
    have hBU : evB vU = U := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVU
    have hBEps : evB vEps = eps := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVEps
    have hBDel : evB vDel = delta := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVDel
    have hBKN : evB vKN = optPairNum κ := by
      rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVKN
    have hBKD : evB vKD = optPairDen κ := by
      rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVKD
    have hBEp : evB vEpA = 0 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVEp
    have hBPi : evB vPiA = 1 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVPi
    have hBCV : evB vCVA = 2 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVCV
    have hBCE : evB vCEA = 3 := by rw [hpB _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hVCE
    have hB_W : optBitsOf bits x < W := by
      rw [hbits_eq]
      have h1 : bits.factor * ((n + m + 1) * (U / eps + 1) ^ 7) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree ≤
          bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree := by
        calc bits.factor * ((n + m + 1) * (U / eps + 1) ^ 7) * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree
            = bits.factor * (n + m + 1) * (U / eps + 1) ^ 7 * (Nat.clog 2 (2 * (2 + n + m + U)) + 1) ^ bits.degree := by ring
          _ ≤ bits.factor * (2 * M + 4) * (M + 2) ^ 7 * (4 * M + 8) ^ bits.degree :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hq7_le)
              (Nat.pow_le_pow_left (by omega) _)
      omega
    have hkN_W : optPairNum κ < W := by have := (optPair_le_max κ).1; omega
    have hkD_W : optPairDen κ < W := by have := (optPair_le_max κ).2; omega
    let secLen := 12 + (4 * m + 3 * n)
    have hsecLen_W : secLen < W := by
      have hsq : (M + 4) ^ 2 = M * M + 8 * M + 16 := by ring
      have := hM_pow 2 (by decide); omega
    let outHdr := [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps, delta,
      optPairNum κ, optPairDen κ]
    have w0 : Exec [] W (.writeOut (.var vBits)) ⟨evB, hp, [], []⟩ ⟨evB, hp, [], [optBitsOf bits x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBB, hB_W])
    have w1 : Exec [] W (writeLitList [2, 1]) ⟨evB, hp, [], [optBitsOf bits x]⟩ ⟨evB, hp, [], [optBitsOf bits x, 2, 1]⟩ 3 :=
      writeLitList_exec [2, 1] _ (by intro a ha; simp at ha; omega)
    have w2 : Exec [] W (.writeOut (.var vN)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1]⟩ ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w2b : Exec [] W (.writeOut (.bin .add (.lit 12) (.bin .add (.bin .mul (.lit 4) (.var vM)) (.bin .mul (.lit 3) (.var vN)))))
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n]⟩ ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, hBN, hBM, show 12 < W by omega, show 4 < W by omega,
        h3W, show n < W by omega, show m < W by omega, show 4 * m < W by omega, show 3 * n < W by omega,
        show 4 * m + 3 * n < W by omega, hsecLen_W, secLen])
    have w3 : Exec [] W (writeLitList [3, 1, 7]) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7]⟩ 4 :=
      writeLitList_exec [3, 1, 7] _ (by intro a ha; simp at ha; omega)
    have w4 : Exec [] W (.writeOut (.var vN)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBN, show n < W by omega])
    have w5 : Exec [] W (.writeOut (.var vM)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBM, show m < W by omega])
    have w6 : Exec [] W (.writeOut (.var vU)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBU, show U < W by omega])
    have w6e : Exec [] W (.writeOut (.var vEps)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBEps, show eps < W by omega])
    have w7 : Exec [] W (.writeOut (.var vDel)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps, delta]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBDel, show delta < W by omega])
    have w8 : Exec [] W (.writeOut (.var vKN)) ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps, delta]⟩
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps, delta, optPairNum κ]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKN, hkN_W])
    have w9 : Exec [] W (.writeOut (.var vKD))
        ⟨evB, hp, [], [optBitsOf bits x, 2, 1, n, secLen, 3, 1, 7, n, m, U, eps, delta, optPairNum κ]⟩
        ⟨evB, hp, [], outHdr⟩ 1 :=
      .writeOut _ (by simp [evalExpr, hBKD, hkD_W, outHdr])
    have hpi_W : ∀ v, piW v < W := fun v => by
      have h1 : piW v ≤ (List.ofFn piW).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
      omega
    have hcv_W : ∀ v, (cV v).getD 0 < W := fun v => by
      have h1 : (cV v).getD 0 ≤ (List.ofFn fun u : Fin n => (cV u).getD 0).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_ofFn.mpr ⟨v, rfl⟩)
      omega
    have hce_W : ∀ e, (cE e).getD 0 < W := fun e => by
      have h1 : (cE e).getD 0 ≤ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun u => (cE u).getD 0).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (w : ℕ), w ∈ l → w ≤ l.foldr max 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons a t ih =>
            intro w hw; simp only [List.foldr_cons]; rcases List.mem_cons.mp hw with rfl | ht
            · exact le_max_left _ _
            · exact le_trans (ih w ht) (le_max_right _ _)
        exact haux _ _ (List.mem_map.mpr ⟨e, Finset.mem_sort _ |>.mpr (by simp), rfl⟩)
      omega
    have hW_tbl : 2 * m + n + 10 < W := by omega
    obtain ⟨evEnd, kT, sT, hkT⟩ := emitArcVertTablesStmt_exec G hEuniv piW cV cE evB outHdr
      hW_tbl hpi_W hcv_W hce_W hBN hBM hBEp hBPi hBCV hBCE
    have hout_eq : outHdr ++ [m] ++
        (List.ofFn fun e : Fin m =>
          let p := G.endpoints ⟨e, hEuniv ▸ Set.mem_univ e⟩;
          [3, p.1.val, p.2.val, (cE ⟨e, hEuniv ▸ Set.mem_univ e⟩).getD 0]).flatten ++
        [n] ++ (List.ofFn fun v : Fin n => [2, piW v, (cV v).getD 0]).flatten =
        Code.encode (Value := ℕ) (optBitsOf bits x, (optMetaOf x, optInnerInOf x)) := by
      change _ = [optBitsOf bits x] ++ (Code.encode (Value := ℕ) (optMetaOf x) ++
        Code.encode (Value := ℕ) (optInnerInOf x))
      have hm_eq : optMetaOf x = [1, n] := by unfold optMetaOf; rw [if_pos hval]
      have hin_eq : optInnerInOf x = Code.encode (Value := ℕ) ((mkCutData G hEuniv piW cV cE κ U delta).toSpectralData eps).sections := by
        unfold optInnerInOf; rw [hdata_eq]
      rw [hm_eq, hin_eq, code_list_nat, code_list_nat, code_optSections_length, code_optSections]
      simp only [outHdr, secLen, mkCutData, DirectedCutData.toSpectralData, hoptNum, hoptDen,
        List.append_assoc, List.cons_append, List.nil_append]
      congr 1; congr 1; congr 1; congr 1; congr 1; omega
    rw [hout_eq] at sT
    have hnm_len : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      have hcx := code_pubOptInput x; dsimp only [x] at hcx; rw [hcx]
      have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVP.1]
      have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
        rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVP.2.1]
      simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
    let kfull := kP + (1 + (1 + (1 + ((kV0 + 2) +
      ((kB + (1 + (3 + (1 + (1 + (4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + kT))))))))))))) + 1)))))
    have hfull : Exec (preOptProg bits).procs W (preOptProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨evEnd, hp, [], Code.encode (Value := ℕ) (optBitsOf bits x, (optMetaOf x, optInnerInOf x))⟩ kfull := by
      rw [hcode_split]
      exact .seq sP (.seq sU (.seq sE (.seq sD (.seq (.seq sV0 sOptChk)
        (.ifTrue (v := 1) (by simp [evalExpr, hV1, h1W]) (by decide)
          (.seq sB (.seq w0 (.seq w1 (.seq w2 (.seq w2b (.seq w3 (.seq w4 (.seq w5
            (.seq w6 (.seq w6e (.seq w7 (.seq w8 (.seq w9 sT))))))))))))))))))
    refine ⟨_, kfull, hfull, ?_, rfl, rfl⟩
    have hbd1 : 4 * bits.degree ≤ 12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
        (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
      have h1 : 1 ≤ ((Code.encode (Value := ℕ) x).length +
          (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
      have h2 := Nat.mul_le_mul_left (12 * bits.degree) h1
      omega
    have hdist : (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) =
        60 * ((Code.encode (Value := ℕ) x).length +
          (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) +
        12 * bits.degree * ((Code.encode (Value := ℕ) x).length +
          (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    rw [if_pos ⟨hVP.1, hVP.2.1⟩] at hkV0
    have hlen_ge10 : 10 ≤ (Code.encode (Value := ℕ) x).length := by
      have hcx := code_pubOptInput x; dsimp only [x] at hcx; rw [hcx]
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hpref_eq : ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ).length =
        pref.length := rfl
    rw [hpref_eq] at hkP
    have hk_le : kfull ≤ 60 * ((Code.encode (Value := ℕ) x).length +
        (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) + 4 * bits.degree := by
      clear hfull hout_eq sT sP sU sE sD sV0 sOptChk sB w0 w1 w2 w2b w3 w4 w5 w6 w6e w7 w8 w9
      dsimp only [kfull]; omega
    omega
  · have hV0 : evV vValid = 0 := by simp [evV, hval]
    let empLit := [0, 2, 0, 0] ++ Code.encode (Value := ℕ) (Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections)
    have hsec : Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections =
        [3, 1, 7, 2, 0, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := code_emptyOptSections
    have hemp_eq : empLit = [0, 2, 0, 0, 18, 3, 1, 7, 2, 0, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 2, 1, 1] := by
      dsimp only [empLit]; rw [code_list_nat, hsec]; rfl
    have hemp_lt : ∀ a ∈ empLit, a < W := by
      intro a ha; rw [hemp_eq] at ha; simp at ha; omega
    have hemp_len : empLit.length = 23 := by rw [hemp_eq]; rfl
    have sInv := writeLitList_exec empLit ⟨evV, hp, [], []⟩ hemp_lt
    have hout_inv : [] ++ empLit = Code.encode (Value := ℕ) (optBitsOf bits x, (optMetaOf x, optInnerInOf x)) := by
      change empLit = [optBitsOf bits x] ++ (Code.encode (Value := ℕ) (optMetaOf x) ++
        Code.encode (Value := ℕ) (optInnerInOf x))
      have hb0 : optBitsOf bits x = 0 := by unfold optBitsOf; rw [if_neg hval]
      have hm0 : optMetaOf x = [0, 0] := by unfold optMetaOf; rw [if_neg hval]
      have hi0 : optInnerInOf x = Code.encode (Value := ℕ) DirectedSpectralData.emptyData.sections := by
        unfold optInnerInOf optInputOf; rw [dif_neg hval]
      rw [hb0, hm0, hi0, code_list_nat]; simp [empLit, List.append_assoc]
    rw [hout_inv] at sInv
    have hkV_len : kV0 ≤ 20 * ((Code.encode (Value := ℕ) x).length + 2) := by
      by_cases hVE : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
      · rw [if_pos hVE] at hkV0
        have hcx := code_pubOptInput x; dsimp only [x] at hcx
        have hcardV : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.1]
        have hcardE : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by
          rw [List.length_map, Finset.length_sort, (set_eq_univ_iff_card_eq _).mp hVE.2]
        have hnm : n + m ≤ (Code.encode (Value := ℕ) x).length := by
          rw [hcx]; simp only [List.length_append, List.length_cons, List.length_nil, hcardV, hcardE]; omega
        omega
      · rw [if_neg hVE] at hkV0; omega
    have hfull_inv : Exec (preOptProg bits).procs W (preOptProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨evV, hp, [], Code.encode (Value := ℕ) (optBitsOf bits x, (optMetaOf x, optInnerInOf x))⟩
        (kP + (1 + (1 + (1 + ((kV0 + 2) + ((empLit.length + 1) + 1)))))) := by
      rw [hcode_split]
      exact .seq sP (.seq sU (.seq sE (.seq sD (.seq (.seq sV0 sOptChk)
        (.ifFalse (by simp [evalExpr, hV0, show 0 < W by omega]) sInv)))))
    refine ⟨_, _, hfull_inv, ?_, rfl, rfl⟩
    have hpref_eq : ([n, m] ++ Code.encode (Value := ℕ) G ++ Code.encode (Value := ℕ) piW ++
        Code.encode (Value := ℕ) cV ++ Code.encode (Value := ℕ) cE ++ Code.encode (Value := ℕ) κ).length =
        pref.length := rfl
    rw [hpref_eq] at hkP
    have hdist : 60 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (60 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if optBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.PreCodec
