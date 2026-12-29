import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMultiExec
import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PosFilter
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordApplications

set_option linter.all false

/-! # Clean input adapters and theorem bridges for `MinCongestionFlow` and `MaxMultiflow`

LLM-generated; not checked by a human.

Provides:
- `MinCongestionInput` and `MaxMultiflowInput` with separate `(s : Fin k → ℕ)`, `(t : Fin k → ℕ)`,
  and `(d : Fin k → ℕ)` functions instead of anonymous tuples.
- Linear-time `AlgoIR` pre-codecs `preCleanPairProg` and `preCleanMultiProg` that parse the
  separate `s`, `t`, (`d`) streams directly into the same heap array `vComA` expected by
  `prePairProg` and `preMultiProg`, reusing their execution proofs via `Exec.deterministic`.
- Public theorem bridges `minCongestionFlowBridge` and `maxMultiflowBridge` directly targeting
  `Formalgo.Flow.{IsMultiFlow, congestion, IsCapMultiFlow, pairDemand}` and `MultiDigraph.netIn`.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PosFilter

-- `WordCodeCompat ℤ` and `WordCodeCompat ℚ` are provided by `CodeCompatBase`.

/-! ## 1. Public input types and converters -/

/-- Clean input for minimum-congestion multicommodity flow with separate `s, t, d : Fin k → ℕ`. -/
abbrev MinCongestionInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × ℚ

/-- Clean input for maximum multicommodity flow with separate `s, t : Fin k → ℕ`. -/
abbrev MaxMultiflowInput :=
  Σ n m k, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (Fin k → ℕ) × (Fin k → ℕ) × ℚ

private def toPairInput (x : MinCongestionInput) : PairInput :=
  let ⟨n, m, k, G, cap, s, t, d, ε⟩ := x
  ⟨n, m, k, G, cap, fun i => (s i, t i, d i), ε⟩

private def toMultiInput (x : MaxMultiflowInput) : MultiflowInput :=
  let ⟨n, m, k, G, cap, s, t, ε⟩ := x
  ⟨n, m, k, G, cap, fun i => (s i, t i), ε⟩

/-! ## 2. Exact `Code.encode (Value := ℕ)` characterizations and metric comparisons -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem code_minCongestionInput (x : MinCongestionInput) :
    let ⟨n, m, k, G, cap, s, t, d, eps⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++
      (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ (k :: List.ofFn d) ++
      [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den] := by
  rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
  dsimp only
  change [n] ++ ([m] ++ ([k] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) s ++
      (Code.encode (Value := ℕ) t ++ (Code.encode (Value := ℕ) d ++ Code.encode (Value := ℕ) eps))))))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_fun_fin_nat, code_fun_fin_nat,
    code_fun_fin_nat, code_rat]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  have hep : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append]; congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]; congr 1
    apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  rw [hcardV, hcardE, hep, hcap]; simp [List.append_assoc]

private theorem code_maxMultiflowInput (x : MaxMultiflowInput) :
    let ⟨n, m, k, G, cap, s, t, eps⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++
      (k :: List.ofFn s) ++ (k :: List.ofFn t) ++
      [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den] := by
  rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
  dsimp only
  change [n] ++ ([m] ++ ([k] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) s ++
      (Code.encode (Value := ℕ) t ++ Code.encode (Value := ℕ) eps)))))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_fun_fin_nat, code_fun_fin_nat, code_rat]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  have hep : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append]; congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]; congr 1
    apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  rw [hcardV, hcardE, hep, hcap]; simp [List.append_assoc]

private theorem flat3_len (k : ℕ) (s t d : Fin k → ℕ) :
    (List.ofFn fun i : Fin k => [s i, t i, d i]).flatten.length = 3 * k := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun i : Fin k => [s i, t i, d i]) = fun _ => 3 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin k => 3) = List.replicate k 3 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem flat2_len (k : ℕ) (s t : Fin k → ℕ) :
    (List.ofFn fun i : Fin k => [s i, t i]).flatten.length = 2 * k := by
  rw [List.length_flatten, List.map_ofFn]
  have hc : (List.length ∘ fun i : Fin k => [s i, t i]) = fun _ => 2 := by funext _; rfl
  have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
    apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
  rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega

private theorem flat3_getElem {k : ℕ} (s t d : Fin k → ℕ) (j : ℕ) (hj : j < 3 * k) :
    ((List.ofFn fun i : Fin k => [s i, t i, d i]).flatten)[j]'(by rw [flat3_len]; exact hj) =
      if j % 3 = 0 then s ⟨j / 3, by omega⟩
      else if j % 3 = 1 then t ⟨j / 3, by omega⟩
      else d ⟨j / 3, by omega⟩ := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | j' + 3 =>
      have h1 : (j' + 3) % 3 = j' % 3 := by omega
      have h2 : (j' + 3) / 3 = j' / 3 + 1 := by omega
      simp only [List.getElem_cons_succ, h1]
      rw [ih (fun i => s i.succ) (fun i => t i.succ) (fun i => d i.succ) j' (by omega)]
      split_ifs <;> congr 1 <;> ext <;> simp [h2]

private theorem flat2_getElem {k : ℕ} (s t : Fin k → ℕ) (j : ℕ) (hj : j < 2 * k) :
    ((List.ofFn fun i : Fin k => [s i, t i]).flatten)[j]'(by rw [flat2_len]; exact hj) =
      if j % 2 = 0 then s ⟨j / 2, by omega⟩ else t ⟨j / 2, by omega⟩ := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
    match j with
    | 0 => simp
    | 1 => simp
    | j' + 2 =>
      have h1 : (j' + 2) % 2 = j' % 2 := by omega
      have h2 : (j' + 2) / 2 = j' / 2 + 1 := by omega
      simp only [List.getElem_cons_succ, h1]
      rw [ih (fun i => s i.succ) (fun i => t i.succ) j' (by omega)]
      split_ifs <;> congr 1 <;> ext <;> simp [h2]

private theorem encode_toPairInput_len (x : MinCongestionInput) :
    (Code.encode (Value := ℕ) (toPairInput x)).length + 2 = (Code.encode (Value := ℕ) x).length := by
  rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
  unfold toPairInput
  rw [code_pairInput, code_minCongestionInput]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn, flat3_len]
  omega

private theorem encode_toPairInput_mem_iff (x : MinCongestionInput) (v : ℕ) :
    v ∈ Code.encode (Value := ℕ) (toPairInput x) ↔ v ∈ Code.encode (Value := ℕ) x := by
  rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
  unfold toPairInput
  rw [code_pairInput, code_minCongestionInput]
  let pref := [n, m, k] ++
    ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length :: G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
    ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length :: G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
    (G.edgeSet.toFinite.toFinset.card :: ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten) ++
    (G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap)
  let tail := [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den]
  change v ∈ pref ++ (k :: (List.ofFn fun i : Fin k => [s i, t i, d i]).flatten) ++ tail ↔
    v ∈ pref ++ (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ (k :: List.ofFn d) ++ tail
  simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ((h | (rfl | ⟨_, ⟨i, rfl⟩, h⟩)) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr h
  · rintro ((((h | (rfl | ⟨i, rfl⟩)) | (rfl | ⟨i, rfl⟩)) | (rfl | ⟨i, rfl⟩)) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨[s i, t i, d i], ⟨i, rfl⟩, by simp⟩))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨[s i, t i, d i], ⟨i, rfl⟩, by simp⟩))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨[s i, t i, d i], ⟨i, rfl⟩, by simp⟩))
    · exact Or.inr h

private theorem inputMetric_toPairInput_le (x : MinCongestionInput) :
    inputMetric (toPairInput x) ≤ inputMetric x := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have h := encode_toPairInput_len x; have hm := length_le_inputMetric x; omega
  · intro v hv; exact le_inputMetric x ((encode_toPairInput_mem_iff x v).mp hv)

private theorem inputMetric_le_toPairInput (x : MinCongestionInput) :
    inputMetric x ≤ inputMetric (toPairInput x) + 2 := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have h := encode_toPairInput_len x; have hm := length_le_inputMetric (toPairInput x); omega
  · intro v hv; exact (le_inputMetric (toPairInput x) ((encode_toPairInput_mem_iff x v).mpr hv)).trans (by omega)

private theorem encode_toMultiInput_len (x : MaxMultiflowInput) :
    (Code.encode (Value := ℕ) (toMultiInput x)).length + 1 = (Code.encode (Value := ℕ) x).length := by
  rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
  unfold toMultiInput
  rw [code_multiInput, code_maxMultiflowInput]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn, flat2_len]
  omega

private theorem encode_toMultiInput_mem_iff (x : MaxMultiflowInput) (v : ℕ) :
    v ∈ Code.encode (Value := ℕ) (toMultiInput x) ↔ v ∈ Code.encode (Value := ℕ) x := by
  rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
  unfold toMultiInput
  rw [code_multiInput, code_maxMultiflowInput]
  let pref := [n, m, k] ++
    ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length :: G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
    ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length :: G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
    (G.edgeSet.toFinite.toFinset.card :: ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten) ++
    (G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap)
  let tail := [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den]
  change v ∈ pref ++ (k :: (List.ofFn fun i : Fin k => [s i, t i]).flatten) ++ tail ↔
    v ∈ pref ++ (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ tail
  simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ((h | (rfl | ⟨_, ⟨i, rfl⟩, h⟩)) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, rfl⟩)))
      · exact Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr h
  · rintro (((h | (rfl | ⟨i, rfl⟩)) | (rfl | ⟨i, rfl⟩)) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨[s i, t i], ⟨i, rfl⟩, by simp⟩))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr ⟨[s i, t i], ⟨i, rfl⟩, by simp⟩))
    · exact Or.inr h

private theorem inputMetric_toMultiInput_le (x : MaxMultiflowInput) :
    inputMetric (toMultiInput x) ≤ inputMetric x := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have h := encode_toMultiInput_len x; have hm := length_le_inputMetric x; omega
  · intro v hv; exact le_inputMetric x ((encode_toMultiInput_mem_iff x v).mp hv)

private theorem inputMetric_le_toMultiInput (x : MaxMultiflowInput) :
    inputMetric x ≤ inputMetric (toMultiInput x) + 1 := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have h := encode_toMultiInput_len x; have hm := length_le_inputMetric (toMultiInput x); omega
  · intro v hv; exact (le_inputMetric (toMultiInput x) ((encode_toMultiInput_mem_iff x v).mpr hv)).trans (by omega)

/-! ## 3. Generic `AlgoIR` stream suffix & strided array-reading helpers -/

private theorem exec_inStream_suffix {procs : List Proc} {W : ℕ} {s : Stmt}
    {st₀ st₁ : State} {k : ℕ} (h : Exec procs W s st₀ st₁ k) :
    ∃ consumed, st₀.inStream = consumed ++ st₁.inStream ∧
      ∀ suf, Exec procs W s { st₀ with inStream := consumed ++ suf }
        { st₁ with inStream := suf } k := by
  induction h with
  | skip st => exact ⟨[], rfl, fun _ => .skip _⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, hs₁⟩ := ih₁
    obtain ⟨c₂, h₂, hs₂⟩ := ih₂
    refine ⟨c₁ ++ c₂, by rw [h₁, h₂, List.append_assoc], fun suf => ?_⟩
    rw [List.append_assoc]
    exact .seq (hs₁ (c₂ ++ suf)) (hs₂ suf)
  | setVar st he => exact ⟨[], rfl, fun _ => .setVar _ he⟩
  | alloc st hl hi hcap => exact ⟨[], rfl, fun _ => .alloc _ hl hi hcap⟩
  | load st hb hi hget hidx hlt => exact ⟨[], rfl, fun suf => .load { st with inStream := [] ++ suf } hb hi hget hidx hlt⟩
  | store st hb hi hv hget hidx => exact ⟨[], rfl, fun suf => .store { st with inStream := [] ++ suf } hb hi hv hget hidx⟩
  | lenOf st hb hget hlt => exact ⟨[], rfl, fun _ => .lenOf _ hb hget hlt⟩
  | ifTrue hc hne _ ih =>
    obtain ⟨c, h1, hs⟩ := ih; exact ⟨c, h1, fun suf => .ifTrue hc hne (hs suf)⟩
  | ifFalse hc _ ih =>
    obtain ⟨c, h1, hs⟩ := ih; exact ⟨c, h1, fun suf => .ifFalse hc (hs suf)⟩
  | whileFalse hc => exact ⟨[], rfl, fun _ => .whileFalse hc⟩
  | whileTrue hc hne _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁, hs₁⟩ := ih₁
    obtain ⟨c₂, h₂, hs₂⟩ := ih₂
    refine ⟨c₁ ++ c₂, by rw [h₁, h₂, List.append_assoc], fun suf => ?_⟩
    rw [List.append_assoc]
    exact .whileTrue hc hne (hs₁ (c₂ ++ suf)) (hs₂ suf)
  | @call _ _ _ _ _ st₀ st₁ _ hpid hargs hplen hretlen _ hret ih =>
    obtain ⟨c, h1, hs⟩ := ih
    exact ⟨c, h1, fun suf => .call (st₀ := { st₀ with inStream := c ++ suf })
      (st₁ := { st₁ with inStream := suf }) hpid hargs hplen hretlen (hs suf) hret⟩
  | withArena _ ih =>
    obtain ⟨c, h1, hs⟩ := ih; exact ⟨c, h1, fun suf => .withArena (hs suf)⟩
  | @readIn _ x rest st hin hlt =>
    exact ⟨[x], by simpa using hin, fun suf => .readIn _ rfl hlt⟩
  | writeOut st he => exact ⟨[], rfl, fun _ => .writeOut _ he⟩

/-- Read `lenV` words into heap block `arrV` at strided positions `stride * i + off`. -/
private def readStrideLoop (arrV lenV idxV tmpV : Var) (stride off : ℕ) : Stmt :=
  .seq (.setVar idxV (.lit 0))
    (.whileLoop (.bin .less (.var idxV) (.var lenV))
      (.seq (.readIn tmpV)
        (.seq (.store (.var arrV)
            (.bin .add (.bin .mul (.lit stride) (.var idxV)) (.lit off))
            (.var tmpV))
          (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))

private theorem readStrideLoop_wf {arrV lenV idxV tmpV : Var} {stride off : ℕ} :
    (readStrideLoop arrV lenV idxV tmpV stride off).wfCalls [] := by
  simp [readStrideLoop, Stmt.wfCalls]

private theorem readStrideLoop_exec {W : ℕ} {arrV lenV idxV tmpV : Var} {stride off k : ℕ}
    (h_al : arrV ≠ lenV) (h_ai : arrV ≠ idxV) (h_at : arrV ≠ tmpV)
    (h_il : idxV ≠ lenV) (h_tl : tmpV ≠ lenV) (h_ti : tmpV ≠ idxV)
    (hpos : 0 < stride) (hoff : off < stride)
    (hW : 1 < W) (hstrideW : stride < W) (hoffW : off < W)
    (hkW : stride * k + off + 1 < W)
    {b : ℕ} {arr : Array ℕ} {f : Fin k → ℕ} {rest : List ℕ} {st : State}
    (hb : st.env arrV = b) (hbW : b < W) (hlen : st.env lenV = k)
    (hget : st.heap[b]? = some arr) (hsz : arr.size = stride * k)
    (hin : st.inStream = List.ofFn f ++ rest) (hvals : ∀ i, f i < W) :
    ∃ (arr' : Array ℕ) (env' : Env) (hsz' : arr'.size = stride * k),
      Exec [] W (readStrideLoop arrV lenV idxV tmpV stride off) st
        ⟨env', st.heap.set b arr', rest, st.outStream⟩ (4 * k + 2) ∧
      (∀ (j : ℕ) (hj : j < stride * k),
        arr'[j]'(by omega) =
          if j % stride = off then f ⟨j / stride, Nat.div_lt_of_lt_mul hj⟩
          else arr[j]'(by omega)) ∧
      env' idxV = k ∧
      env' tmpV = (if h : 0 < k then f ⟨k - 1, by omega⟩ else st.env tmpV) ∧
      (∀ z, z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  have hk_ltW : k < W := by
    have : k ≤ stride * k := Nat.le_mul_of_pos_left k hpos; omega
  have hloop : ∀ (i : ℕ) (hi : i ≤ k) (cur : Array ℕ) (ev : Env) (hp : FullHeap)
      (hcsz : cur.size = stride * k), hp = st.heap.set b cur →
      (∀ (j : ℕ) (hj : j < stride * k),
        cur[j]'(by omega) =
          if j % stride = off ∧ j / stride < i then f ⟨j / stride, Nat.div_lt_of_lt_mul hj⟩
          else arr[j]'(by omega)) →
      ev arrV = b → ev lenV = k → ev idxV = i →
      ev tmpV = (if h : 0 < i then f ⟨i - 1, by omega⟩ else st.env tmpV) →
      (∀ z, z ≠ idxV → z ≠ tmpV → ev z = st.env z) →
      ∃ (arr' : Array ℕ) (env' : Env) (hsz' : arr'.size = stride * k),
        Exec [] W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (.readIn tmpV)
            (.seq (.store (.var arrV)
                (.bin .add (.bin .mul (.lit stride) (.var idxV)) (.lit off))
                (.var tmpV))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨ev, hp, (List.ofFn f).drop i ++ rest, st.outStream⟩
          ⟨env', st.heap.set b arr', rest, st.outStream⟩ (4 * (k - i) + 1) ∧
        (∀ (j : ℕ) (hj : j < stride * k),
          arr'[j]'(by omega) =
            if j % stride = off then f ⟨j / stride, Nat.div_lt_of_lt_mul hj⟩
            else arr[j]'(by omega)) ∧
        env' idxV = k ∧
        env' tmpV = (if h : 0 < k then f ⟨k - 1, by omega⟩ else st.env tmpV) ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro hi cur ev hp hcsz hhp hcur hae hle hie hte hpres
      have hi' : i = k := by omega
      have hdrop : (List.ofFn f).drop i = [] := List.drop_eq_nil_iff.mpr (by simp [hi'])
      rw [hdrop, List.nil_append, hhp]
      refine ⟨cur, ev, hcsz, .whileFalse (by simp [evalExpr, evalBinOp, hle, hie, hi', hk_ltW, hW]),
        fun j hj => ?_, by omega, by simpa [hi'] using hte, hpres⟩
      rw [hcur j hj]
      have hdiv : j / stride < k := Nat.div_lt_of_lt_mul hj
      simp [hi', hdiv]
    | succ d ih =>
      intro hi cur ev hp hcsz hhp hcur hae hle hie hte hpres
      have hilt : i < k := by omega
      have hdrop : (List.ofFn f).drop i = f ⟨i, hilt⟩ :: (List.ofFn f).drop (i + 1) := by
        have h1 := List.drop_eq_getElem_cons (l := List.ofFn f) (i := i) (by simp [hilt])
        simpa using h1
      have hiW : i < W := by omega
      have hsi_lt : stride * i + off < stride * k := by
        have : stride * (i + 1) ≤ stride * k := Nat.mul_le_mul_left stride (by omega)
        have : stride * (i + 1) = stride * i + stride := by ring
        omega
      have hsiW : stride * i < W := by omega
      have hsioW : stride * i + off < W := by omega
      have hcond : evalExpr W ev (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hle, hie, hiW, hk_ltW, hW, hilt]
      let v := f ⟨i, hilt⟩
      have hvW : v < W := hvals ⟨i, hilt⟩
      let ev1 := ev.set tmpV v
      let cur' := cur.set (stride * i + off) v (by omega)
      let ev2 := ev1.set idxV (i + 1)
      have hb_lt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hget).1
      have hhp_get : hp[b]? = some cur := by rw [hhp]; simp [hb_lt]
      have hhp_set : hp.set b cur' = st.heap.set b cur' := by rw [hhp, List.set_set]
      have t1 : Exec [] W (.readIn tmpV)
          ⟨ev, hp, (List.ofFn f).drop i ++ rest, st.outStream⟩
          ⟨ev1, hp, (List.ofFn f).drop (i + 1) ++ rest, st.outStream⟩ 1 :=
        .readIn _ (by rw [hdrop, List.cons_append]) hvW
      have t2 : Exec [] W (.store (.var arrV)
          (.bin .add (.bin .mul (.lit stride) (.var idxV)) (.lit off)) (.var tmpV))
          ⟨ev1, hp, (List.ofFn f).drop (i + 1) ++ rest, st.outStream⟩
          ⟨ev1, st.heap.set b cur', (List.ofFn f).drop (i + 1) ++ rest, st.outStream⟩ 1 := by
        rw [← hhp_set]
        exact .store _
          (by simp [evalExpr, ev1, Env.set_ne _ _ h_at, hae, hbW])
          (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h_ti.symm, hie, hstrideW, hiW, hsiW, hoffW, hsioW])
          (by simp [evalExpr, ev1, hvW]) hhp_get (by omega)
      have t3 : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨ev1, st.heap.set b cur', (List.ofFn f).drop (i + 1) ++ rest, st.outStream⟩
          ⟨ev2, st.heap.set b cur', (List.ofFn f).drop (i + 1) ++ rest, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, ev1, Env.set_ne _ _ h_ti.symm, hie, hiW, hW, show i + 1 < W by omega])
      obtain ⟨arr', env', hsz', hrec, harr', hidx', htmp', hpres'⟩ := ih (i + 1) (by omega)
        (by omega) cur' ev2 (st.heap.set b cur') (by simp [cur', hcsz]) rfl
        (fun j hj => by
          by_cases hjeq : j = stride * i + off
          · subst hjeq
            have hmod : (stride * i + off) % stride = off := by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
            have hdiv : (stride * i + off) / stride = i := by
              rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hoff, Nat.add_zero]
            simp [cur', v, hmod, hdiv]
          · have hne : stride * i + off ≠ j := Ne.symm hjeq
            have hg : cur'[j]'(by simp [cur', hcsz]; omega) = cur[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) hne
            rw [hg, hcur j hj]
            have hnot : ¬ (j % stride = off ∧ j / stride = i) := by
              rintro ⟨hm, hd⟩
              apply hjeq
              rw [← Nat.div_add_mod j stride, hm, hd]
            by_cases hlt1 : j % stride = off ∧ j / stride < i
            · rw [if_pos hlt1, if_pos ⟨hlt1.1, by omega⟩]
            · rw [if_neg hlt1, if_neg (by intro ⟨hm, hd⟩; apply hlt1; exact ⟨hm, by omega⟩)])
        (by simp [ev2, ev1, Env.set_ne _ _ h_ai, Env.set_ne _ _ h_at, hae])
        (by simp [ev2, ev1, Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_tl.symm, hle])
        (by simp [ev2])
        (by simp [ev2, ev1, Env.set_ne _ _ h_ti, v])
        (fun z hz1 hz2 => by simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, hpres z hz1 hz2])
      have hstep : 1 + (1 + (1 + 1)) + (4 * d + 1) = 4 * (d + 1) + 1 := by omega
      rw [← hstep]
      exact ⟨arr', env', hsz', .whileTrue hcond (by decide) (.seq t1 (.seq t2 t3)) hrec,
        harr', hidx', htmp', hpres'⟩
  have hinit : Exec [] W (.setVar idxV (.lit 0)) st
      ⟨st.env.set idxV 0, st.heap, List.ofFn f ++ rest, st.outStream⟩ 1 := by
    have hst : { st with inStream := List.ofFn f ++ rest } = st := by cases st; simpa using hin.symm
    rw [← hst]
    exact .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hheap_eq : st.heap = st.heap.set b arr := by
    have hb_lt : b < st.heap.length := (List.getElem?_eq_some_iff.mp hget).1
    have hba : st.heap[b] = arr := (List.getElem?_eq_some_iff.mp hget).2
    ext j
    by_cases hjb : j = b
    · subst hjb; simp [hb_lt, hba]
    · simp [List.getElem?_set_ne (Ne.symm hjb)]
  obtain ⟨arr', env', hsz', hlp, harr', hidx', htmp', hpres'⟩ := hloop 0 (Nat.zero_le _)
    arr (st.env.set idxV 0) st.heap hsz hheap_eq
    (fun j hj => (if_neg (by intro ⟨_, hlt⟩; exact Nat.not_lt_zero _ hlt)).symm)
    (by simp [Env.set_ne _ _ h_ai, hb])
    (by simp [Env.set_ne _ _ h_il.symm, hlen])
    (by simp) (by simp [Env.set_ne _ _ h_ti])
    (fun z hz1 _ => Env.set_ne _ _ hz1)
  simp only [List.drop_zero, Nat.sub_zero] at hlp
  have hst_steps : 1 + (4 * k + 1) = 4 * k + 2 := by omega
  rw [← hst_steps]
  exact ⟨arr', env', hsz', .seq hinit hlp, harr', hidx', htmp', hpres'⟩

private theorem readArray_exec_exact {W : ℕ} {arrV lenV idxV tmpV : Var}
    (h_al : arrV ≠ lenV) (h_ai : arrV ≠ idxV) (h_at : arrV ≠ tmpV)
    (h_il : idxV ≠ lenV) (h_tl : tmpV ≠ lenV) (h_ti : tmpV ≠ idxV)
    {xs rest : List ℕ} {st : State}
    (hW : 1 < W) (hlen : st.env lenV = xs.length) (hlenW : xs.length + 1 < W)
    (hheapW : st.heap.length < W)
    (hin : st.inStream = xs ++ rest) (hvals : ∀ v ∈ xs, v < W) :
    ∃ env' k,
      Exec [] W (readArray arrV lenV idxV tmpV) st
        ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
      env' arrV = st.heap.length ∧
      env' idxV = xs.length ∧
      env' tmpV = (if h : 0 < xs.length then xs[xs.length - 1] else st.env tmpV) ∧
      (∀ z, z ≠ arrV → z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  let b := st.heap.length
  have halloc : Exec [] W (.alloc arrV (.var lenV) (.lit 0)) st
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩
      (xs.length + 1) := by
    have hst : { st with inStream := xs ++ rest } = st := by cases st; simpa using hin.symm
    rw [← hst]
    exact .alloc _ (by simp [evalExpr, hlen, show xs.length < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) hheapW
  have hzero : Exec [] W (.setVar idxV (.lit 0))
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩
      ⟨(st.env.set arrV b).set idxV 0, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (rem : List ℕ) (i : ℕ) (arr : Array ℕ) (env : Env)
      (hsz : arr.size = xs.length) (hi_le : i ≤ xs.length),
      (∀ j (hj : j < i), arr[j]'(by omega) = xs[j]'(by omega)) →
      env arrV = b → env lenV = xs.length → env idxV = i →
      env tmpV = (if h : 0 < i then xs[i - 1]'(by omega) else st.env tmpV) →
      i + rem.length = xs.length → rem = xs.drop i → (∀ v ∈ rem, v < W) →
      ∃ env' k,
        Exec [] W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (.readIn tmpV)
            (.seq (.store (.var arrV) (.var idxV) (.var tmpV))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap ++ [arr], rem ++ rest, st.outStream⟩
          ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
        env' arrV = b ∧ env' idxV = xs.length ∧
        env' tmpV = (if h : 0 < xs.length then xs[xs.length - 1] else st.env tmpV) ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro rem
    induction rem with
    | nil =>
      intro i arr env hsz hi_le hpref hae hle hie hte hsum _ _
      have hi : i = xs.length := by simp at hsum; omega
      have harr : arr = xs.toArray := by
        apply Array.ext
        · simp [hsz]
        · intro j hj1 hj2; simpa using hpref j (by omega)
      subst harr
      refine ⟨env, 1, .whileFalse (by simp [evalExpr, evalBinOp, hle, hie, hi, show xs.length < W by omega, hW]),
        hae, by omega, by subst hi; exact hte, fun _ _ _ => rfl⟩
    | cons a rem' ih =>
      intro i arr env hsz hi_le hpref hae hle hie _ hsum hdrop hvr
      have hi_lt : i < xs.length := by simp at hsum; omega
      have ha_eq : a = xs[i]'hi_lt := by
        have h1 : (a :: rem')[0] = (xs.drop i)[0]'(by rw [← hdrop]; simp) := by congr 1
        simpa using h1
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hle, hie, show i < W by omega, show xs.length < W by omega, hW, hi_lt]
      have haW : a < W := hvr a List.mem_cons_self
      let env1 := env.set tmpV a
      let arr' := arr.set i a (by omega)
      let env2 := env1.set idxV (i + 1)
      have hread : Exec [] W (.readIn tmpV)
          ⟨env, st.heap ++ [arr], (a :: rem') ++ rest, st.outStream⟩
          ⟨env1, st.heap ++ [arr], rem' ++ rest, st.outStream⟩ 1 := .readIn _ rfl haW
      have hstore : Exec [] W (.store (.var arrV) (.var idxV) (.var tmpV))
          ⟨env1, st.heap ++ [arr], rem' ++ rest, st.outStream⟩
          ⟨env1, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩ 1 := by
        have hset_eq : (st.heap ++ [arr]).set b arr' = st.heap ++ [arr'] := by simp [b]
        rw [← hset_eq]
        exact .store _ (by simp [evalExpr, env1, Env.set_ne _ _ h_at, hae, show b < W from hheapW])
          (by simp [evalExpr, env1, Env.set_ne _ _ h_ti.symm, hie, show i < W by omega])
          (by simp [evalExpr, env1, haW]) (by simp [b]) (by omega)
      have hinc : Exec [] W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨env1, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩
          ⟨env2, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_ti.symm, hie,
          show i < W by omega, hW, show i + 1 < W by omega])
      have hdrop' : rem' = xs.drop (i + 1) := by
        have h1 := List.drop_eq_getElem_cons hi_lt; rw [← hdrop] at h1; exact (List.cons.inj h1).2
      obtain ⟨env', k', hrec, ha', hi', ht', hpres⟩ := ih (i + 1) arr' env2
        (by simp [arr', hsz]) (by omega)
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [arr', ha_eq]
          · have hg : arr'[j]'(by simp [arr', hsz]; omega) = arr[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) (Ne.symm hji)
            rw [hg]; exact hpref j (by omega))
        (by simp [env2, env1, Env.set_ne _ _ h_ai, Env.set_ne _ _ h_at, hae])
        (by simp [env2, env1, Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_tl.symm, hle])
        (by simp [env2])
        (by simp [env2, env1, Env.set_ne _ _ h_ti, ha_eq])
        (by simp at hsum; omega) hdrop' (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
      exact ⟨env', _, .whileTrue hcond (by decide) (.seq hread (.seq hstore hinc)) hrec,
        ha', hi', ht', fun z hz1 hz2 => by rw [hpres z hz1 hz2]; simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]⟩
  obtain ⟨env', k', hlp, ha', hi', ht', hpres⟩ := hloop xs 0 (Array.replicate xs.length 0)
    ((st.env.set arrV b).set idxV 0) (by simp) (Nat.zero_le _)
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (by simp [Env.set_ne _ _ h_ai])
    (by simp [Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_al.symm, hlen])
    (by simp) (by simp [Env.set_ne _ _ h_ti, Env.set_ne _ _ h_at.symm])
    (by omega) (by simp) hvals
  exact ⟨env', _, .seq halloc (.seq hzero hlp), ha', hi', ht',
    fun z h1 h2 h3 => by rw [hpres z h2 h3]; simp [Env.set_ne _ _ h2, Env.set_ne _ _ h1]⟩

/-! ## 4. Clean `AlgoIR` pre-codecs `preCleanPairProg` and `preCleanMultiProg` -/

private abbrev vN : Var := 0
private abbrev vM : Var := 1
private abbrev vK : Var := 2
private abbrev vVCnt : Var := 3
private abbrev vECnt : Var := 4
private abbrev vLen : Var := 5
private abbrev vLen2 : Var := 6
private abbrev vEpA : Var := 7
private abbrev vCapA : Var := 8
private abbrev vComA : Var := 9
private abbrev vEpsSgn : Var := 12
private abbrev vValid : Var := 13
private abbrev vIdx : Var := 14
private abbrev vTmp : Var := 16
private abbrev vEpsNum : Var := 30
private abbrev vEpsDen : Var := 31

/-- Shared graph + capacity prefix parser (identical first 12 steps of `parsePairStmt` and `parseMultiStmt`). -/
private def parseGraphCapStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vM)
      (.seq (.readIn vK)
        (.seq (.readIn vVCnt)
          (.seq (skipN vVCnt vIdx vTmp)
            (.seq (.readIn vECnt)
              (.seq (skipN vECnt vIdx vTmp)
                (.seq (.readIn vLen)
                  (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
                    (.seq (readArray vEpA vLen2 vIdx vTmp)
                      (.seq (.readIn vLen)
                        (readArray vCapA vLen vIdx vTmp)))))))))))

private def tailOrigPairStmt : Stmt :=
  .seq (.readIn vLen)
    (.seq (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
      (.seq (readArray vComA vLen2 vIdx vTmp)
        (.seq (.readIn vEpsSgn)
          (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))

private def tailCleanPairStmt : Stmt :=
  .seq (.readIn vLen)
    (.seq (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
      (.seq (.alloc vComA (.var vLen2) (.lit 0))
        (.seq (readStrideLoop vComA vLen vIdx vTmp 3 0)
          (.seq (.readIn vLen)
            (.seq (readStrideLoop vComA vLen vIdx vTmp 3 1)
              (.seq (.readIn vLen)
                (.seq (readStrideLoop vComA vLen vIdx vTmp 3 2)
                  (.seq (.setVar vIdx (.var vLen2))
                    (.seq (.readIn vEpsSgn)
                      (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))))))))

private def bodyPairStmt (bits : Budget) : Stmt :=
  .seq (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
    (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkPairCommsStmt) .skip)
      (.ifThenElse (.var vValid) (emitPairValidStmt bits) emitPairInvalidStmt))

private def preCleanPairProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 35
  main := .seq (.seq parseGraphCapStmt tailCleanPairStmt) (bodyPairStmt bits)

private def tailOrigMultiStmt : Stmt :=
  .seq (.readIn vLen)
    (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
      (.seq (readArray vComA vLen2 vIdx vTmp)
        (.seq (.readIn vEpsSgn)
          (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))

private def tailCleanMultiStmt : Stmt :=
  .seq (.readIn vLen)
    (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
      (.seq (.alloc vComA (.var vLen2) (.lit 0))
        (.seq (readStrideLoop vComA vLen vIdx vTmp 2 0)
          (.seq (.readIn vLen)
            (.seq (readStrideLoop vComA vLen vIdx vTmp 2 1)
              (.seq (.setVar vIdx (.var vLen2))
                (.seq (.readIn vEpsSgn)
                  (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))))))

private def bodyMultiStmt (bits : Budget) : Stmt :=
  .seq (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .le (.lit 1) (.var vK))
            (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
    (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkMultiPairsStmt) .skip)
      (.ifThenElse (.var vValid) (emitMultiValidStmt bits) emitMultiInvalidStmt))

private def preCleanMultiProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 35
  main := .seq (.seq parseGraphCapStmt tailCleanMultiStmt) (bodyMultiStmt bits)

private theorem preCleanPairProg_wf (bits : Budget) : (preCleanPairProg bits).wf := by
  have horig := prePairProg_wf bits
  have hmain : (prePairProg bits).main = .seq parsePairStmt (bodyPairStmt bits) := rfl
  refine ⟨?_, ?_, by simp [preCleanPairProg]⟩
  · have hbody : (bodyPairStmt bits).maxVar ≤ 35 := by
      have h1 : (prePairProg bits).main.maxVar ≤ 35 := horig.1
      rw [hmain] at h1; exact (le_max_right _ _).trans h1
    change max (max parseGraphCapStmt.maxVar tailCleanPairStmt.maxVar) (bodyPairStmt bits).maxVar ≤ 35
    refine max_le (max_le ?_ ?_) hbody
    · decide
    · decide
  · have hbody : (bodyPairStmt bits).wfCalls [] := by
      have h1 := horig.2.1; rw [hmain] at h1; exact h1.2
    refine ⟨⟨?_, ?_⟩, hbody⟩
    · simp [preCleanPairProg, parseGraphCapStmt, skipN_wf, readArray_wf, Stmt.wfCalls]
    · simp [preCleanPairProg, tailCleanPairStmt, readStrideLoop_wf, Stmt.wfCalls]

private theorem preCleanMultiProg_wf (bits : Budget) : (preCleanMultiProg bits).wf := by
  have horig := preMultiProg_wf bits
  have hmain : (preMultiProg bits).main = .seq parseMultiStmt (bodyMultiStmt bits) := rfl
  refine ⟨?_, ?_, by simp [preCleanMultiProg]⟩
  · have hbody : (bodyMultiStmt bits).maxVar ≤ 35 := by
      have h1 : (preMultiProg bits).main.maxVar ≤ 35 := horig.1
      rw [hmain] at h1; exact (le_max_right _ _).trans h1
    change max (max parseGraphCapStmt.maxVar tailCleanMultiStmt.maxVar) (bodyMultiStmt bits).maxVar ≤ 35
    refine max_le (max_le ?_ ?_) hbody
    · decide
    · decide
  · have hbody : (bodyMultiStmt bits).wfCalls [] := by
      have h1 := horig.2.1; rw [hmain] at h1; exact h1.2
    refine ⟨⟨?_, ?_⟩, hbody⟩
    · simp [preCleanMultiProg, parseGraphCapStmt, skipN_wf, readArray_wf, Stmt.wfCalls]
    · simp [preCleanMultiProg, tailCleanMultiStmt, readStrideLoop_wf, Stmt.wfCalls]

private theorem split_parsePair {W : ℕ} {st₀ st₁ : State} {k : ℕ}
    (h : Exec [] W parsePairStmt st₀ st₁ k) :
    ∃ stMid k₁ k₂,
      Exec [] W parseGraphCapStmt st₀ stMid k₁ ∧
      Exec [] W tailOrigPairStmt stMid st₁ k₂ ∧
      k = k₁ + k₂ := by
  cases h with | seq a1 h =>
  cases h with | seq a2 h =>
  cases h with | seq a3 h =>
  cases h with | seq a4 h =>
  cases h with | seq a5 h =>
  cases h with | seq a6 h =>
  cases h with | seq a7 h =>
  cases h with | seq a8 h =>
  cases h with | seq a9 h =>
  cases h with | seq a10 h =>
  cases h with | seq a11 h =>
  cases h with | seq a12 htail =>
  exact ⟨_, _, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6
    (.seq a7 (.seq a8 (.seq a9 (.seq a10 (.seq a11 a12)))))))))), htail, by omega⟩

private theorem split_parseMulti {W : ℕ} {st₀ st₁ : State} {k : ℕ}
    (h : Exec [] W parseMultiStmt st₀ st₁ k) :
    ∃ stMid k₁ k₂,
      Exec [] W parseGraphCapStmt st₀ stMid k₁ ∧
      Exec [] W tailOrigMultiStmt stMid st₁ k₂ ∧
      k = k₁ + k₂ := by
  cases h with | seq a1 h =>
  cases h with | seq a2 h =>
  cases h with | seq a3 h =>
  cases h with | seq a4 h =>
  cases h with | seq a5 h =>
  cases h with | seq a6 h =>
  cases h with | seq a7 h =>
  cases h with | seq a8 h =>
  cases h with | seq a9 h =>
  cases h with | seq a10 h =>
  cases h with | seq a11 h =>
  cases h with | seq a12 htail =>
  exact ⟨_, _, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6
    (.seq a7 (.seq a8 (.seq a9 (.seq a10 (.seq a11 a12)))))))))), htail, by omega⟩

private theorem parseGraphCapStmt_exec {W n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (rest : List ℕ)
    (hW : 1 < W)
    (hbound : ∀ w ∈
      ([n, m, k] ++
        ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ::
          G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
        ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ::
          G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
        (G.edgeSet.toFinite.toFinset.card ::
          ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten) ++
        (G.edgeSet.toFinite.toFinset.card ::
          (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap)),
      w + 1 < W)
    (heCardW : 2 * G.edgeSet.toFinite.toFinset.card + 1 < W) :
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    ∃ envP kP,
      Exec [] W parseGraphCapStmt
        ⟨Env.empty, [],
          [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
          (eCard :: epFlat) ++ (eCard :: capList) ++ rest, []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], rest, []⟩ kP := by
  intro vList eList eCard epFlat capList
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    rw [Finset.length_sort]; dsimp only [eCard]
    refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
    have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
        (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate eCard 2 := by
      apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
    rw [hc, List.sum_replicate, smul_eq_mul]; omega
  have hcapLen : capList.length = eCard := by dsimp only [capList]; rw [List.length_map, hcardSub]
  have hb : ∀ w, w ∈ [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) → w + 1 < W := hbound
  let r1 := m :: k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ rest
  let r2 := k :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ rest
  let r3 := (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ rest
  let r4 := vList ++ ((eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ rest)
  let r5 := (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ rest
  let r6 := eList ++ ((eCard :: epFlat) ++ (eCard :: capList) ++ rest)
  let r7 := (eCard :: epFlat) ++ (eCard :: capList) ++ rest
  let r8 := epFlat ++ ((eCard :: capList) ++ rest)
  let r9 := (eCard :: capList) ++ rest
  let r10 := capList ++ rest
  let p1 := Env.empty.set vN n; let p2 := p1.set vM m; let p3 := p2.set vK k; let p4 := p3.set vVCnt vList.length
  have a1 : Exec [] W (.readIn vN)
      ⟨Env.empty, [], [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
        (eCard :: epFlat) ++ (eCard :: capList) ++ rest, []⟩ ⟨p1, [], r1, []⟩ 1 :=
    .readIn _ (by simp [r1]) (by have := hb n (by simp); omega)
  have a2 : Exec [] W (.readIn vM) ⟨p1, [], r1, []⟩ ⟨p2, [], r2, []⟩ 1 :=
    .readIn _ rfl (by have := hb m (by simp); omega)
  have a3 : Exec [] W (.readIn vK) ⟨p2, [], r2, []⟩ ⟨p3, [], r3, []⟩ 1 :=
    .readIn _ rfl (by have := hb k (by simp); omega)
  have a4 : Exec [] W (.readIn vVCnt) ⟨p3, [], r3, []⟩ ⟨p4, [], r4, []⟩ 1 :=
    .readIn _ (by simp [r3, r4]) (by have := hb vList.length (by simp); omega)
  obtain ⟨p5, _, a5, _, _⟩ := skipN_exec (procs := []) (W := W) (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := vList) (rest := r5) (st := ⟨p4, [], r4, []⟩) hW
    (by simp [p4]) (hb vList.length (by simp)) rfl (fun w hw => by have := hb w (by simp [hw]); omega)
  let p6 := p5.set vECnt eList.length
  have a6 : Exec [] W (.readIn vECnt) ⟨p5, [], r5, []⟩ ⟨p6, [], r6, []⟩ 1 :=
    .readIn _ (by simp [r5, r6]) (by have := hb eList.length (by simp); omega)
  obtain ⟨p7, _, a7, _, _⟩ := skipN_exec (procs := []) (W := W) (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := eList) (rest := r7) (st := ⟨p6, [], r6, []⟩) hW
    (by simp [p6]) (hb eList.length (by simp)) rfl (fun w hw => by have := hb w (by simp [hw]); omega)
  let p8 := p7.set vLen eCard; let p9 := p8.set vLen2 (eCard + eCard)
  have a8 : Exec [] W (.readIn vLen) ⟨p7, [], r7, []⟩ ⟨p8, [], r8, []⟩ 1 :=
    .readIn _ (by simp [r7, r8]) (by omega)
  have a9 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen))) ⟨p8, [], r8, []⟩ ⟨p9, [], r8, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, p8, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨p10, _, a10, _, _, _⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vEpA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := r9) (st := ⟨p9, [], r8, []⟩) hW (by simp [p9, hepLen]; omega)
    (by omega) (by simp; omega) rfl (fun w hw => by have := hb w (by simp [hw]); omega)
  let p11 := p10.set vLen eCard
  have a11 : Exec [] W (.readIn vLen) ⟨p10, [epFlat.toArray], r9, []⟩ ⟨p11, [epFlat.toArray], r10, []⟩ 1 :=
    .readIn _ (by simp [r9, r10]) (by omega)
  obtain ⟨p12, _, a12, _, _, _⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vCapA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := capList) (rest := rest) (st := ⟨p11, [epFlat.toArray], r10, []⟩) hW (by simp [p11, hcapLen])
    (by omega) (by simp; omega) rfl (fun w hw => by have := hb w (by simp [hw]); omega)
  exact ⟨p12, _, .seq a1 (.seq a2 (.seq a3 (.seq a4 (.seq a5 (.seq a6
    (.seq a7 (.seq a8 (.seq a9 (.seq a10 (.seq a11 a12))))))))))⟩

private theorem preCleanPairProg_exec (bits : Budget) (x : MinCongestionInput) :
    let x' := toPairInput x
    ∃ st steps,
      Exec (preCleanPairProg bits).procs (WPrePair bits x') (preCleanPairProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (pairBitsOf bits x', (pairMetaOf x', pairInnerInOf x')) := by
  classical
  rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
  set x : MinCongestionInput := ⟨n, m, k, G, cap, s, t, d, eps⟩
  set x' : PairInput := toPairInput x
  set W : ℕ := WPrePair bits x'
  have hW_ge : 65536 * (inputMetric x' + 2) ^ 6 + 64 ≤ W := by
    dsimp only [W, WPrePair]; omega
  have hpow16 : inputMetric x' + 2 ≤ (inputMetric x' + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x' + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  have h1W : 1 < W := by omega
  have hlen_x' : (Code.encode (Value := ℕ) x').length ≤ inputMetric x' := length_le_inputMetric x'
  have hval_x' : ∀ v ∈ Code.encode (Value := ℕ) x', v ≤ inputMetric x' := fun v hv => le_inputMetric x' hv
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let commFlat := (List.ofFn fun i : Fin k => [s i, t i, d i]).flatten
  let epsSgn := if eps.num < 0 then 1 else 0
  let epsNum := eps.num.natAbs
  let epsDen := eps.den
  let pref := [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
    (eCard :: epFlat) ++ (eCard :: capList)
  let origRest := (k :: commFlat) ++ [epsSgn, epsNum, epsDen]
  let cleanRest := (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ (k :: List.ofFn d) ++ [epsSgn, epsNum, epsDen]
  have hcode' : Code.encode (Value := ℕ) x' = pref ++ origRest := by
    dsimp only [x', x, toPairInput, pref, origRest, vList, eList, eCard, epFlat, capList, commFlat, epsSgn, epsNum, epsDen]
    rw [code_pairInput]; simp [List.append_assoc]
  have hcode : Code.encode (Value := ℕ) x = pref ++ cleanRest := by
    dsimp only [x, pref, cleanRest, vList, eList, eCard, epFlat, capList, epsSgn, epsNum, epsDen]
    rw [code_minCongestionInput]; simp [List.append_assoc]
  have hmem_x' : ∀ w ∈ pref ++ origRest, w ≤ inputMetric x' := fun w hw => hval_x' w (hcode' ▸ hw)
  have hk_le : k ≤ inputMetric x' := hmem_x' k (by simp [pref])
  have heCard_le : eCard ≤ inputMetric x' := hmem_x' eCard (by simp [pref])
  have hES_le : epsSgn ≤ inputMetric x' := hmem_x' epsSgn (by simp [origRest])
  have hEN_le : epsNum ≤ inputMetric x' := hmem_x' epsNum (by simp [origRest])
  have hED_le : epsDen ≤ inputMetric x' := hmem_x' epsDen (by simp [origRest])
  -- 1. Invert `prePairProg_exec bits x'`
  obtain ⟨stFinal, steps, hOrig, hSteps, hFinIn, hFinOut⟩ := prePairProg_exec bits x'
  have hmain_eq : (prePairProg bits).main = .seq parsePairStmt (bodyPairStmt bits) := rfl
  rw [hmain_eq] at hOrig
  cases hOrig with
  | seq hParseOrig hBody =>
    rename_i stMid kParse kBody
    obtain ⟨st12, kPref, kTailOrig, hPrefOrig, hTailOrig, hkParse⟩ := split_parsePair hParseOrig
    -- 2. Pin down `st12.inStream` and `st12.heap` via `parseGraphCapStmt_exec` + `Exec.deterministic`
    obtain ⟨envP, kP, hPrefExact⟩ := parseGraphCapStmt_exec (W := W) cap origRest h1W
      (fun w hw => by have := hmem_x' w (List.mem_append_left _ hw); omega)
      (by omega)
    have hPrefExact' : Exec [] W parseGraphCapStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x', []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], origRest, []⟩ kP := by
      simpa only [hcode', pref, List.append_assoc] using hPrefExact
    obtain ⟨rfl, rfl⟩ := Exec.deterministic hPrefOrig hPrefExact'
    -- 3. Swap suffix of `parseGraphCapStmt` to `cleanRest`
    obtain ⟨consumed, hcons, hsuf⟩ := exec_inStream_suffix hPrefOrig
    have hcons_eq : consumed = pref := by
      have h1 : pref ++ origRest = consumed ++ origRest := by rw [← hcode']; exact hcons
      exact (List.append_cancel_right h1).symm
    have hPrefClean : Exec [] W parseGraphCapStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], cleanRest, []⟩ kPref := by
      have h := hsuf cleanRest
      rw [hcons_eq, ← hcode] at h
      exact h
    -- 4. Compute exact post-state of `tailOrigPairStmt` and match it with `stMid`
    have hcommLen : commFlat.length = 3 * k := flat3_len k s t d
    have hcommVals : ∀ v ∈ commFlat, v < W := fun v hv => by
      have := hmem_x' v (by simp [origRest, hv]); omega
    have hsVals : ∀ i, s i < W := fun i => hcommVals (s i) (by
      dsimp only [commFlat]; rw [List.mem_flatten]
      exact ⟨[s i, t i, d i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
    have htVals : ∀ i, t i < W := fun i => hcommVals (t i) (by
      dsimp only [commFlat]; rw [List.mem_flatten]
      exact ⟨[s i, t i, d i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
    have hdVals : ∀ i, d i < W := fun i => hcommVals (d i) (by
      dsimp only [commFlat]; rw [List.mem_flatten]
      exact ⟨[s i, t i, d i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
    let hp2 : FullHeap := [epFlat.toArray, capList.toArray]
    let q1 := envP.set vLen k
    let q2 := q1.set vLen2 (3 * k)
    have o1 : Exec [] W (.readIn vLen) ⟨envP, hp2, origRest, []⟩
        ⟨q1, hp2, commFlat ++ [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .readIn _ (by simp [origRest]) (by omega)
    have o2 : Exec [] W (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
        ⟨q1, hp2, commFlat ++ [epsSgn, epsNum, epsDen], []⟩
        ⟨q2, hp2, commFlat ++ [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, q1, show 3 < W by omega, show k < W by omega, show 3 * k < W by omega])
    obtain ⟨q3, _, o3, hq3_com, hq3_idx, hq3_tmp, hq3_pres⟩ := readArray_exec_exact
      (W := W) (arrV := vComA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := commFlat) (rest := [epsSgn, epsNum, epsDen])
      (st := ⟨q2, hp2, commFlat ++ [epsSgn, epsNum, epsDen], []⟩)
      h1W (by simp [q2, hcommLen]) (by omega) (by simp [hp2]; omega) rfl hcommVals
    let q4 := ((q3.set vEpsSgn epsSgn).set vEpsNum epsNum).set vEpsDen epsDen
    have o4 : Exec [] W (.readIn vEpsSgn) ⟨q3, hp2 ++ [commFlat.toArray], [epsSgn, epsNum, epsDen], []⟩
        ⟨q3.set vEpsSgn epsSgn, hp2 ++ [commFlat.toArray], [epsNum, epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have o5 : Exec [] W (.readIn vEpsNum) ⟨q3.set vEpsSgn epsSgn, hp2 ++ [commFlat.toArray], [epsNum, epsDen], []⟩
        ⟨(q3.set vEpsSgn epsSgn).set vEpsNum epsNum, hp2 ++ [commFlat.toArray], [epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have o6 : Exec [] W (.readIn vEpsDen) ⟨(q3.set vEpsSgn epsSgn).set vEpsNum epsNum, hp2 ++ [commFlat.toArray], [epsDen], []⟩
        ⟨q4, hp2 ++ [commFlat.toArray], [], []⟩ 1 := .readIn _ rfl (by omega)
    have hTailOrigExact : Exec [] W tailOrigPairStmt ⟨envP, hp2, origRest, []⟩
        ⟨q4, hp2 ++ [commFlat.toArray], [], []⟩ _ :=
      .seq o1 (.seq o2 (.seq o3 (.seq o4 (.seq o5 o6))))
    obtain ⟨rfl, _⟩ := Exec.deterministic hTailOrig hTailOrigExact
    -- 5. Execute `tailCleanPairStmt` on `cleanRest` to the EXACT same state `⟨q4, hp2 ++ [commFlat.toArray], [], []⟩`
    let cr1 := List.ofFn s ++ ((k :: List.ofFn t) ++ (k :: List.ofFn d) ++ [epsSgn, epsNum, epsDen])
    let cr2 := (k :: List.ofFn t) ++ (k :: List.ofFn d) ++ [epsSgn, epsNum, epsDen]
    let cr3 := List.ofFn t ++ ((k :: List.ofFn d) ++ [epsSgn, epsNum, epsDen])
    let cr4 := (k :: List.ofFn d) ++ [epsSgn, epsNum, epsDen]
    let cr5 := List.ofFn d ++ [epsSgn, epsNum, epsDen]
    have c1 : Exec [] W (.readIn vLen) ⟨envP, hp2, cleanRest, []⟩ ⟨q1, hp2, cr1, []⟩ 1 :=
      .readIn _ (by simp [cleanRest, cr1]) (by omega)
    have c2 : Exec [] W (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
        ⟨q1, hp2, cr1, []⟩ ⟨q2, hp2, cr1, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, q1, show 3 < W by omega, show k < W by omega, show 3 * k < W by omega])
    let q2a := q2.set vComA 2
    let arr0 : Array ℕ := Array.replicate (3 * k) 0
    have c3 : Exec [] W (.alloc vComA (.var vLen2) (.lit 0))
        ⟨q2, hp2, cr1, []⟩ ⟨q2a, hp2 ++ [arr0], cr1, []⟩ (3 * k + 1) :=
      .alloc _ (by simp [evalExpr, q2, show 3 * k < W by omega]) (by simp [evalExpr, show 0 < W by omega])
        (by simp [hp2]; omega)
    obtain ⟨arr1, e1, hsz1, c4, harr1, _, he1_tmp, he1_pres⟩ := readStrideLoop_exec
      (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 3) (off := 0) (k := k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1W (by omega) (by omega) (by omega)
      (b := 2) (arr := arr0) (f := s) (rest := cr2) (st := ⟨q2a, hp2 ++ [arr0], cr1, []⟩)
      (by simp [q2a]) (by omega) (by simp [q2a, q2, q1]) (by simp [hp2]) (by simp [arr0]) rfl hsVals
    have hhp1 : (hp2 ++ [arr0]).set 2 arr1 = hp2 ++ [arr1] := by simp [hp2]
    rw [hhp1] at c4
    let e1' := e1.set vLen k
    have c5 : Exec [] W (.readIn vLen) ⟨e1, hp2 ++ [arr1], cr2, []⟩ ⟨e1', hp2 ++ [arr1], cr3, []⟩ 1 :=
      .readIn _ (by simp [cr2, cr3]) (by omega)
    obtain ⟨arr2, e2, hsz2, c6, harr2, _, he2_tmp, he2_pres⟩ := readStrideLoop_exec
      (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 3) (off := 1) (k := k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1W (by omega) (by omega) (by omega)
      (b := 2) (arr := arr1) (f := t) (rest := cr4) (st := ⟨e1', hp2 ++ [arr1], cr3, []⟩)
      (by simp [e1', he1_pres vComA (by decide) (by decide), q2a]) (by omega) (by simp [e1'])
      (by simp [hp2]) hsz1 rfl htVals
    have hhp2 : (hp2 ++ [arr1]).set 2 arr2 = hp2 ++ [arr2] := by simp [hp2]
    rw [hhp2] at c6
    let e2' := e2.set vLen k
    have c7 : Exec [] W (.readIn vLen) ⟨e2, hp2 ++ [arr2], cr4, []⟩ ⟨e2', hp2 ++ [arr2], cr5, []⟩ 1 :=
      .readIn _ (by simp [cr4, cr5]) (by omega)
    obtain ⟨arr3, e3, hsz3, c8, harr3, _, he3_tmp, he3_pres⟩ := readStrideLoop_exec
      (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 3) (off := 2) (k := k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1W (by omega) (by omega) (by omega)
      (b := 2) (arr := arr2) (f := d) (rest := [epsSgn, epsNum, epsDen]) (st := ⟨e2', hp2 ++ [arr2], cr5, []⟩)
      (by simp [e2', he2_pres vComA (by decide) (by decide), e1', he1_pres vComA (by decide) (by decide), q2a])
      (by omega) (by simp [e2']) (by simp [hp2]) hsz2 rfl hdVals
    have hhp3 : (hp2 ++ [arr2]).set 2 arr3 = hp2 ++ [arr3] := by simp [hp2]
    rw [hhp3] at c8
    have harr3_eq : arr3 = commFlat.toArray := by
      apply Array.ext
      · simp [hsz3, hcommLen]
      · intro j hj1 hj2
        have hj : j < 3 * k := by omega
        rw [harr3 j hj, harr2 j hj, harr1 j hj]
        simp only [List.getElem_toArray]
        rw [flat3_getElem s t d j hj]
        have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
    rw [harr3_eq] at c8
    let e4 := e3.set vIdx (3 * k)
    have he3_len2 : e3 vLen2 = 3 * k := by
      rw [he3_pres vLen2 (by decide) (by decide)]
      simp only [e2', Env.set_ne _ _ (by decide : vLen2 ≠ vLen)]
      rw [he2_pres vLen2 (by decide) (by decide)]
      simp only [e1', Env.set_ne _ _ (by decide : vLen2 ≠ vLen)]
      rw [he1_pres vLen2 (by decide) (by decide)]
      simp [q2a, q2]
    have c9 : Exec [] W (.setVar vIdx (.var vLen2))
        ⟨e3, hp2 ++ [commFlat.toArray], [epsSgn, epsNum, epsDen], []⟩
        ⟨e4, hp2 ++ [commFlat.toArray], [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, he3_len2, show 3 * k < W by omega])
    have he4_eq_q3 : e4 = q3 := by
      funext z
      by_cases hz_idx : z = vIdx
      · subst hz_idx; simp [e4, hq3_idx, hcommLen]
      by_cases hz_tmp : z = vTmp
      · subst hz_tmp
        simp only [e4, Env.set_ne _ _ (by decide : vTmp ≠ vIdx), he3_tmp, hq3_tmp, hcommLen]
        by_cases hk0 : 0 < k
        · have h3k0 : 0 < 3 * k := by omega
          rw [dif_pos hk0, dif_pos h3k0]
          have hget := flat3_getElem s t d (3 * k - 1) (by omega)
          have hmod1 : (3 * k - 1) % 3 = 2 := by omega
          have hdiv1 : (3 * k - 1) / 3 = k - 1 := by omega
          simpa [commFlat, hmod1, hdiv1] using hget.symm
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          simp only [Nat.mul_zero, lt_self_iff_false, ↓reduceDIte] at he2_tmp he1_tmp ⊢
          simp only [e2', Env.set_ne _ _ (by decide : vTmp ≠ vLen), he2_tmp,
            e1', Env.set_ne _ _ (by decide : vTmp ≠ vLen), he1_tmp, q2a,
            Env.set_ne _ _ (by decide : vTmp ≠ vComA)]
      by_cases hz_com : z = vComA
      · subst hz_com
        rw [hq3_com]; simp only [hp2, List.length_cons, List.length_nil]
        simp only [e4, Env.set_ne _ _ (by decide : vComA ≠ vIdx)]
        rw [he3_pres vComA (by decide) (by decide)]
        simp only [e2', Env.set_ne _ _ (by decide : vComA ≠ vLen)]
        rw [he2_pres vComA (by decide) (by decide)]
        simp only [e1', Env.set_ne _ _ (by decide : vComA ≠ vLen)]
        rw [he1_pres vComA (by decide) (by decide)]
        simp [q2a]
      by_cases hz_len : z = vLen
      · subst hz_len
        rw [hq3_pres vLen (by decide) (by decide) (by decide)]
        simp only [e4, Env.set_ne _ _ (by decide : vLen ≠ vIdx)]
        rw [he3_pres vLen (by decide) (by decide)]
        simp [e2', q2, q1]
      · rw [hq3_pres z hz_com hz_idx hz_tmp]
        simp only [e4, Env.set_ne _ _ hz_idx]
        rw [he3_pres z hz_idx hz_tmp]
        simp only [e2', Env.set_ne _ _ hz_len]
        rw [he2_pres z hz_idx hz_tmp]
        simp only [e1', Env.set_ne _ _ hz_len]
        rw [he1_pres z hz_idx hz_tmp]
        simp [q2a, Env.set_ne _ _ hz_com]
    rw [he4_eq_q3] at c9
    have hTailClean : Exec [] W tailCleanPairStmt ⟨envP, hp2, cleanRest, []⟩
        ⟨q4, hp2 ++ [commFlat.toArray], [], []⟩
        (1 + (1 + ((3 * k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1))))))))))) :=
      .seq c1 (.seq c2 (.seq c3 (.seq c4 (.seq c5 (.seq c6 (.seq c7 (.seq c8 (.seq c9 (.seq o4 (.seq o5 o6))))))))))
    refine ⟨stFinal, _, .seq (.seq hPrefClean hTailClean) hBody, ?_, hFinIn, hFinOut⟩
    have hlen_le : (Code.encode (Value := ℕ) x').length ≤ (Code.encode (Value := ℕ) x).length := by
      have := encode_toPairInput_len x; dsimp only [x']; omega
    have hlog_le : TDMachine.logInputSize x' ≤ TDMachine.logInputSize x := by
      change Nat.log 2 (inputMetric x') + 1 ≤ Nat.log 2 (inputMetric x) + 1
      exact Nat.add_le_add_right (Nat.log_mono_right (inputMetric_toPairInput_le x)) 1
    have hif_le : (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x') ≤
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) := by
      split_ifs <;> omega
    have hk_code : 3 * k ≤ (Code.encode (Value := ℕ) x).length := by
      rw [hcode]; simp [cleanRest]; omega
    have hmul_step : (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) =
        (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) +
        15 * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    have horig_le : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x').length +
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x') + 1) ≤
        (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    change kPref + (1 + (1 + ((3 * k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1))))))))))) + kBody ≤
      (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1)
    rw [hmul_step]
    have h1 : kPref + kBody ≤ (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
    have h2 : 1 + (1 + ((3 * k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1)))))))))) ≤
        15 * ((Code.encode (Value := ℕ) x).length +
          (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
    omega

private theorem preCleanMultiProg_exec (bits : Budget) (x : MaxMultiflowInput) :
    let x' := toMultiInput x
    ∃ st steps,
      Exec (preCleanMultiProg bits).procs (WPreMulti bits x') (preCleanMultiProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (multiBitsOf bits x', (multiMetaOf x', multiInnerInOf x')) := by
  classical
  rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
  set x : MaxMultiflowInput := ⟨n, m, k, G, cap, s, t, eps⟩
  set x' : MultiflowInput := toMultiInput x
  set W : ℕ := WPreMulti bits x'
  have hW_ge : 65536 * (inputMetric x' + 2) ^ 6 + 64 ≤ W := by
    dsimp only [W, WPreMulti]; omega
  have hpow16 : inputMetric x' + 2 ≤ (inputMetric x' + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x' + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  have h1W : 1 < W := by omega
  have hval_x' : ∀ v ∈ Code.encode (Value := ℕ) x', v ≤ inputMetric x' := fun v hv => le_inputMetric x' hv
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let pairFlat := (List.ofFn fun i : Fin k => [s i, t i]).flatten
  let epsSgn := if eps.num < 0 then 1 else 0
  let epsNum := eps.num.natAbs
  let epsDen := eps.den
  let pref := [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
    (eCard :: epFlat) ++ (eCard :: capList)
  let origRest := (k :: pairFlat) ++ [epsSgn, epsNum, epsDen]
  let cleanRest := (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen]
  have hcode' : Code.encode (Value := ℕ) x' = pref ++ origRest := by
    dsimp only [x', x, toMultiInput, pref, origRest, vList, eList, eCard, epFlat, capList, pairFlat, epsSgn, epsNum, epsDen]
    rw [code_multiInput]; simp [List.append_assoc]
  have hcode : Code.encode (Value := ℕ) x = pref ++ cleanRest := by
    dsimp only [x, pref, cleanRest, vList, eList, eCard, epFlat, capList, epsSgn, epsNum, epsDen]
    rw [code_maxMultiflowInput]; simp [List.append_assoc]
  have hmem_x' : ∀ w ∈ pref ++ origRest, w ≤ inputMetric x' := fun w hw => hval_x' w (hcode' ▸ hw)
  have hk_le : k ≤ inputMetric x' := hmem_x' k (by simp [pref])
  have heCard_le : eCard ≤ inputMetric x' := hmem_x' eCard (by simp [pref])
  have hES_le : epsSgn ≤ inputMetric x' := hmem_x' epsSgn (by simp [origRest])
  have hEN_le : epsNum ≤ inputMetric x' := hmem_x' epsNum (by simp [origRest])
  have hED_le : epsDen ≤ inputMetric x' := hmem_x' epsDen (by simp [origRest])
  obtain ⟨stFinal, steps, hOrig, hSteps, hFinIn, hFinOut⟩ := preMultiProg_exec bits x'
  have hmain_eq : (preMultiProg bits).main = .seq parseMultiStmt (bodyMultiStmt bits) := rfl
  rw [hmain_eq] at hOrig
  cases hOrig with
  | seq hParseOrig hBody =>
    rename_i stMid kParse kBody
    obtain ⟨st12, kPref, kTailOrig, hPrefOrig, hTailOrig, hkParse⟩ := split_parseMulti hParseOrig
    obtain ⟨envP, kP, hPrefExact⟩ := parseGraphCapStmt_exec (W := W) cap origRest h1W
      (fun w hw => by have := hmem_x' w (List.mem_append_left _ hw); omega)
      (by omega)
    have hPrefExact' : Exec [] W parseGraphCapStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x', []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], origRest, []⟩ kP := by
      simpa only [hcode', pref, List.append_assoc] using hPrefExact
    obtain ⟨rfl, rfl⟩ := Exec.deterministic hPrefOrig hPrefExact'
    obtain ⟨consumed, hcons, hsuf⟩ := exec_inStream_suffix hPrefOrig
    have hcons_eq : consumed = pref := by
      have h1 : pref ++ origRest = consumed ++ origRest := by rw [← hcode']; exact hcons
      exact (List.append_cancel_right h1).symm
    have hPrefClean : Exec [] W parseGraphCapStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], cleanRest, []⟩ kPref := by
      have h := hsuf cleanRest
      rw [hcons_eq, ← hcode] at h
      exact h
    have hpairLen : pairFlat.length = 2 * k := flat2_len k s t
    have hpairVals : ∀ v ∈ pairFlat, v < W := fun v hv => by
      have := hmem_x' v (by simp [origRest, hv]); omega
    have hsVals : ∀ i, s i < W := fun i => hpairVals (s i) (by
      dsimp only [pairFlat]; rw [List.mem_flatten]
      exact ⟨[s i, t i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
    have htVals : ∀ i, t i < W := fun i => hpairVals (t i) (by
      dsimp only [pairFlat]; rw [List.mem_flatten]
      exact ⟨[s i, t i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
    let hp2 : FullHeap := [epFlat.toArray, capList.toArray]
    let q1 := envP.set vLen k
    let q2 := q1.set vLen2 (k + k)
    have o1 : Exec [] W (.readIn vLen) ⟨envP, hp2, origRest, []⟩
        ⟨q1, hp2, pairFlat ++ [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .readIn _ (by simp [origRest]) (by omega)
    have o2 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
        ⟨q1, hp2, pairFlat ++ [epsSgn, epsNum, epsDen], []⟩
        ⟨q2, hp2, pairFlat ++ [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, q1, show k < W by omega, show k + k < W by omega])
    obtain ⟨q3, _, o3, hq3_com, hq3_idx, hq3_tmp, hq3_pres⟩ := readArray_exec_exact
      (W := W) (arrV := vComA) (lenV := vLen2) (idxV := vIdx) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := pairFlat) (rest := [epsSgn, epsNum, epsDen])
      (st := ⟨q2, hp2, pairFlat ++ [epsSgn, epsNum, epsDen], []⟩)
      h1W (by simp [q2, hpairLen]; omega) (by omega) (by simp [hp2]; omega) rfl hpairVals
    let q4 := ((q3.set vEpsSgn epsSgn).set vEpsNum epsNum).set vEpsDen epsDen
    have o4 : Exec [] W (.readIn vEpsSgn) ⟨q3, hp2 ++ [pairFlat.toArray], [epsSgn, epsNum, epsDen], []⟩
        ⟨q3.set vEpsSgn epsSgn, hp2 ++ [pairFlat.toArray], [epsNum, epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have o5 : Exec [] W (.readIn vEpsNum) ⟨q3.set vEpsSgn epsSgn, hp2 ++ [pairFlat.toArray], [epsNum, epsDen], []⟩
        ⟨(q3.set vEpsSgn epsSgn).set vEpsNum epsNum, hp2 ++ [pairFlat.toArray], [epsDen], []⟩ 1 := .readIn _ rfl (by omega)
    have o6 : Exec [] W (.readIn vEpsDen) ⟨(q3.set vEpsSgn epsSgn).set vEpsNum epsNum, hp2 ++ [pairFlat.toArray], [epsDen], []⟩
        ⟨q4, hp2 ++ [pairFlat.toArray], [], []⟩ 1 := .readIn _ rfl (by omega)
    have hTailOrigExact : Exec [] W tailOrigMultiStmt ⟨envP, hp2, origRest, []⟩
        ⟨q4, hp2 ++ [pairFlat.toArray], [], []⟩ _ :=
      .seq o1 (.seq o2 (.seq o3 (.seq o4 (.seq o5 o6))))
    obtain ⟨rfl, _⟩ := Exec.deterministic hTailOrig hTailOrigExact
    let cr1 := List.ofFn s ++ ((k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen])
    let cr2 := (k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen]
    let cr3 := List.ofFn t ++ [epsSgn, epsNum, epsDen]
    have c1 : Exec [] W (.readIn vLen) ⟨envP, hp2, cleanRest, []⟩ ⟨q1, hp2, cr1, []⟩ 1 :=
      .readIn _ (by simp [cleanRest, cr1]) (by omega)
    have c2 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
        ⟨q1, hp2, cr1, []⟩ ⟨q2, hp2, cr1, []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, q1, show k < W by omega, show k + k < W by omega])
    let q2a := q2.set vComA 2
    let arr0 : Array ℕ := Array.replicate (k + k) 0
    have c3 : Exec [] W (.alloc vComA (.var vLen2) (.lit 0))
        ⟨q2, hp2, cr1, []⟩ ⟨q2a, hp2 ++ [arr0], cr1, []⟩ (k + k + 1) :=
      .alloc _ (by simp [evalExpr, q2, show k + k < W by omega]) (by simp [evalExpr, show 0 < W by omega])
        (by simp [hp2]; omega)
    obtain ⟨arr1, e1, hsz1, c4, harr1, _, he1_tmp, he1_pres⟩ := readStrideLoop_exec
      (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 2) (off := 0) (k := k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1W (by omega) (by omega) (by omega)
      (b := 2) (arr := arr0) (f := s) (rest := cr2) (st := ⟨q2a, hp2 ++ [arr0], cr1, []⟩)
      (by simp [q2a]) (by omega) (by simp [q2a, q2, q1]) (by simp [hp2]) (by simp [arr0]; omega) rfl hsVals
    have hhp1 : (hp2 ++ [arr0]).set 2 arr1 = hp2 ++ [arr1] := by simp [hp2]
    rw [hhp1] at c4
    let e1' := e1.set vLen k
    have c5 : Exec [] W (.readIn vLen) ⟨e1, hp2 ++ [arr1], cr2, []⟩ ⟨e1', hp2 ++ [arr1], cr3, []⟩ 1 :=
      .readIn _ (by simp [cr2, cr3]) (by omega)
    obtain ⟨arr2, e2, hsz2, c6, harr2, _, he2_tmp, he2_pres⟩ := readStrideLoop_exec
      (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 2) (off := 1) (k := k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h1W (by omega) (by omega) (by omega)
      (b := 2) (arr := arr1) (f := t) (rest := [epsSgn, epsNum, epsDen]) (st := ⟨e1', hp2 ++ [arr1], cr3, []⟩)
      (by simp [e1', he1_pres vComA (by decide) (by decide), q2a]) (by omega) (by simp [e1'])
      (by simp [hp2]) hsz1 rfl htVals
    have hhp2 : (hp2 ++ [arr1]).set 2 arr2 = hp2 ++ [arr2] := by simp [hp2]
    rw [hhp2] at c6
    have harr2_eq : arr2 = pairFlat.toArray := by
      apply Array.ext
      · simp [hsz2, hpairLen]
      · intro j hj1 hj2
        have hj : j < 2 * k := by omega
        rw [harr2 j hj, harr1 j hj]
        simp only [List.getElem_toArray]
        rw [flat2_getElem s t j hj]
        have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [harr2_eq] at c6
    let e3 := e2.set vIdx (k + k)
    have he2_len2 : e2 vLen2 = k + k := by
      rw [he2_pres vLen2 (by decide) (by decide)]
      simp only [e1', Env.set_ne _ _ (by decide : vLen2 ≠ vLen)]
      rw [he1_pres vLen2 (by decide) (by decide)]
      simp [q2a, q2]
    have c7 : Exec [] W (.setVar vIdx (.var vLen2))
        ⟨e2, hp2 ++ [pairFlat.toArray], [epsSgn, epsNum, epsDen], []⟩
        ⟨e3, hp2 ++ [pairFlat.toArray], [epsSgn, epsNum, epsDen], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, he2_len2, show k + k < W by omega])
    have he3_eq_q3 : e3 = q3 := by
      funext z
      by_cases hz_idx : z = vIdx
      · subst hz_idx; simp [e3, hq3_idx, hpairLen]; omega
      by_cases hz_tmp : z = vTmp
      · subst hz_tmp
        simp only [e3, Env.set_ne _ _ (by decide : vTmp ≠ vIdx), he2_tmp, hq3_tmp, hpairLen]
        by_cases hk0 : 0 < k
        · have h2k0 : 0 < 2 * k := by omega
          rw [dif_pos hk0, dif_pos h2k0]
          have hget := flat2_getElem s t (2 * k - 1) (by omega)
          have hmod1 : (2 * k - 1) % 2 = 1 := by omega
          have hdiv1 : (2 * k - 1) / 2 = k - 1 := by omega
          simpa [pairFlat, hmod1, hdiv1] using hget.symm
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          simp only [Nat.mul_zero, lt_self_iff_false, ↓reduceDIte] at he1_tmp ⊢
          simp only [e1', Env.set_ne _ _ (by decide : vTmp ≠ vLen), he1_tmp, q2a,
            Env.set_ne _ _ (by decide : vTmp ≠ vComA)]
      by_cases hz_com : z = vComA
      · subst hz_com
        rw [hq3_com]; simp only [hp2, List.length_cons, List.length_nil]
        simp only [e3, Env.set_ne _ _ (by decide : vComA ≠ vIdx)]
        rw [he2_pres vComA (by decide) (by decide)]
        simp only [e1', Env.set_ne _ _ (by decide : vComA ≠ vLen)]
        rw [he1_pres vComA (by decide) (by decide)]
        simp [q2a]
      by_cases hz_len : z = vLen
      · subst hz_len
        rw [hq3_pres vLen (by decide) (by decide) (by decide)]
        simp only [e3, Env.set_ne _ _ (by decide : vLen ≠ vIdx)]
        rw [he2_pres vLen (by decide) (by decide)]
        simp [e1', q2, q1]
      · rw [hq3_pres z hz_com hz_idx hz_tmp]
        simp only [e3, Env.set_ne _ _ hz_idx]
        rw [he2_pres z hz_idx hz_tmp]
        simp only [e1', Env.set_ne _ _ hz_len]
        rw [he1_pres z hz_idx hz_tmp]
        simp [q2a, Env.set_ne _ _ hz_com]
    rw [he3_eq_q3] at c7
    have hTailClean : Exec [] W tailCleanMultiStmt ⟨envP, hp2, cleanRest, []⟩
        ⟨q4, hp2 ++ [pairFlat.toArray], [], []⟩
        (1 + (1 + ((k + k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1))))))))) :=
      .seq c1 (.seq c2 (.seq c3 (.seq c4 (.seq c5 (.seq c6 (.seq c7 (.seq o4 (.seq o5 o6))))))))
    refine ⟨stFinal, _, .seq (.seq hPrefClean hTailClean) hBody, ?_, hFinIn, hFinOut⟩
    have hlen_le : (Code.encode (Value := ℕ) x').length ≤ (Code.encode (Value := ℕ) x).length := by
      have := encode_toMultiInput_len x; dsimp only [x']; omega
    have hlog_le : TDMachine.logInputSize x' ≤ TDMachine.logInputSize x := by
      change Nat.log 2 (inputMetric x') + 1 ≤ Nat.log 2 (inputMetric x) + 1
      exact Nat.add_le_add_right (Nat.log_mono_right (inputMetric_toMultiInput_le x)) 1
    have hif_le : (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x') ≤
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) := by
      split_ifs <;> omega
    have hk_code : 2 * k ≤ (Code.encode (Value := ℕ) x).length := by
      rw [hcode]; simp [cleanRest]; omega
    have hmul_step : (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) =
        (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) +
        15 * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
    have horig_le : (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x').length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x') + 1) ≤
        (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    change kPref + (1 + (1 + ((k + k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1))))))))) + kBody ≤
      (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1)
    rw [hmul_step]
    have h1 : kPref + kBody ≤ (80 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
    have h2 : 1 + (1 + ((k + k + 1) + ((4 * k + 2) + (1 + ((4 * k + 2) + (1 + (1 + (1 + 1)))))))) ≤
        15 * ((Code.encode (Value := ℕ) x).length +
          (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) := by omega
    omega

/-! ## 5. Shared mathematical and complexity helpers -/

private theorem natFloor_inv_eq (q : ℚ) : ⌊q⁻¹⌋₊ = q.den / q.num.toNat := by
  by_cases h : 0 < q
  · have hpos : 0 < q.num := Rat.num_pos.mpr h
    have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    have hq_inv : q⁻¹ = (q.den : ℚ) / (q.num.toNat : ℚ) := by
      rw [hnum, ← inv_div, Rat.num_div_den]
    rw [hq_inv, Nat.floor_div_eq_div]
  · push Not at h
    have hinv : q⁻¹ ≤ 0 := inv_nonpos.mpr h
    have hnum0 : q.num.toNat = 0 := by
      have : q.num ≤ 0 := Rat.num_nonpos.mpr h
      omega
    rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hinv zero_lt_one), hnum0, Nat.div_zero]

private theorem cert_output_poly {In Out : Type} [Code In ℕ] [Code Out ℕ]
    {p : Prog} {f : In → Out} {B : In → ℕ}
    (c : Certificate p ⟨fun z y => y = f z⟩ B) :
    ∃ C d : ℕ, ∀ z : In, inputMetric (f z) ≤ C * (inputMetric z + 2) ^ d := by
  obtain ⟨W, T, _, _, ⟨C, d, hpoly⟩, hreal, _⟩ := c.proof
  refine ⟨C, d, fun z => ?_⟩
  obtain ⟨y, st, k, hex, hk, _, hout, rfl⟩ := hreal z
  have hlen : (Code.encode (Value := ℕ) (f z)).length ≤ T z := by
    have h1 := hex.outStream_le; rw [hout] at h1; simp only [List.length_nil, Nat.zero_add] at h1
    exact h1.trans hk
  have hvals : ∀ v ∈ Code.encode (Value := ℕ) (f z), v ≤ W z := fun v hv =>
    Nat.le_of_lt (hex.outputBound (by simp) v (hout ▸ hv))
  exact (inputMetric_le_of_bounds (f z) (by omega) (fun v hv => (hvals v hv).trans (by omega))).trans (hpoly z)

private theorem scaled_nat_div_eq (a U : ℕ) (hU : 0 < U) :
    ((a * U : ℕ) : ℝ) / (U : ℝ) = (a : ℝ) := by
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hUpos.ne']

private theorem rat_eps_scaled_eq (eps : ℚ) (hpos : 0 < eps) (Meff : ℕ) (hMeff : 1 ≤ Meff) :
    ((eps.num.natAbs * Meff : ℕ) : ℝ) / ((Meff * eps.den : ℕ) : ℝ) = (eps : ℝ) := by
  have hMpos : (0 : ℝ) < (Meff : ℝ) := by exact_mod_cast hMeff
  have h1 : ((eps.num.natAbs * Meff : ℕ) : ℝ) / ((Meff * eps.den : ℕ) : ℝ) =
      (eps.num.natAbs : ℝ) / (eps.den : ℝ) := by
    push_cast; rw [mul_comm (Meff : ℝ), mul_div_mul_right _ _ hMpos.ne']
  rw [h1]
  exact (rat_cast_eq_natAbs_div hpos).symm

private theorem div_eps_scaled_eq (eps : ℚ) (hpos : 0 < eps) (Meff : ℕ) (hMeff : 1 ≤ Meff) :
    (Meff * eps.den) / (eps.num.natAbs * Meff) = eps.den / eps.num.toNat := by
  rw [Nat.mul_comm eps.num.natAbs, Nat.mul_div_mul_left _ _ hMeff, rat_toNat_eq_natAbs hpos]

private theorem netIn_eq_inflow_real {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) (f : G.edgeSet → ℚ) (v : Fin n) :
    ((G.netIn f v : ℚ) : ℝ) =
      (BlockFlow.Digraph.mk (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1)
        (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2)).inflow
        (fun e : Fin m => (f ⟨e, hE ▸ Set.mem_univ e⟩ : ℝ)) v := by
  classical
  unfold MultiDigraph.netIn MultiDigraph.inflow MultiDigraph.outflow
    MultiDigraph.head MultiDigraph.tail BlockFlow.Digraph.inflow
  push_cast
  rw [← Finset.sum_sub_distrib]
  let eqv : G.edgeSet ≃ Fin m := Equiv.ofBijective (fun e : G.edgeSet => e.1)
    ⟨fun a b h => Subtype.ext h, fun e => ⟨⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩⟩
  refine Fintype.sum_equiv eqv _ _ fun e => ?_
  have heq : ∀ (u : Fin m) (hu : u = e.1) (hm : u ∈ G.edgeSet),
      (⟨u, hm⟩ : G.edgeSet) = e := fun _ hu _ => Subtype.ext hu
  simp only [heq (eqv e) rfl _]
  split_ifs <;> simp

private theorem netIn_pair_sum_zero {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (f : G.edgeSet → ℝ) : ∑ v : Fin n, G.netIn f v = 0 := by
  classical
  unfold MultiDigraph.netIn
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ v : Fin n, ∑ e : G.edgeSet, if (G.endpoints e).2 = v then f e else 0) =
      ∑ e : G.edgeSet, f e := by rw [Finset.sum_comm]; simp
  have h2 : (∑ v : Fin n, ∑ e : G.edgeSet, if (G.endpoints e).1 = v then f e else 0) =
      ∑ e : G.edgeSet, f e := by rw [Finset.sum_comm]; simp
  have h1' : (∑ v : Fin n, G.inflow f v) = ∑ e : G.edgeSet, f e := by
    unfold MultiDigraph.inflow MultiDigraph.head
    refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_).trans h1
    split_ifs <;> rfl
  have h2' : (∑ v : Fin n, G.outflow f v) = ∑ e : G.edgeSet, f e := by
    unfold MultiDigraph.outflow MultiDigraph.tail
    refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_).trans h2
    split_ifs <;> rfl
  rw [h1', h2', sub_self]

private theorem netIn_s_eq_neg_t {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (f : G.edgeSet → ℝ) {s t : Fin n} (hne : s ≠ t)
    (hcons : ∀ v, v ≠ s → v ≠ t → G.netIn f v = 0) :
    G.netIn f s = -G.netIn f t := by
  have hsum := netIn_pair_sum_zero G f
  have hsplit : ∑ v : Fin n, G.netIn f v = G.netIn f s + G.netIn f t := by
    rw [← Finset.sum_subset (s₁ := {s, t}) (Finset.subset_univ _) (fun v _ hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hcons v hv.1 hv.2), Finset.sum_pair hne]
  linarith

private noncomputable def congestion' {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℚ) (f : Fin k → Fin m → ℚ) : ℚ :=
  open Classical in
  if h : (Finset.univ : Finset G.edgeSet).Nonempty then
    Finset.univ.sup' h fun e => (∑ i, f i e) / cap e
  else 0

private theorem congestion_eq_scaled_real {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) (cap : G.edgeSet → ℕ) (U : ℕ) (hU : 0 < U)
    (f : Fin k → Fin m → ℚ) :
    ((congestion' G (fun e => (cap e : ℚ)) f : ℚ) : ℝ) =
      (if h : 0 < m then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun e : Fin m =>
          (∑ i, (f i e : ℝ)) / (((cap ⟨e, hE ▸ Set.mem_univ e⟩ * U : ℕ) : ℝ) / U)
      else 0) := by
  classical
  unfold congestion'
  by_cases hm : 0 < m
  · have hne : (Finset.univ : Finset G.edgeSet).Nonempty :=
      ⟨⟨⟨0, hm⟩, hE ▸ Set.mem_univ _⟩, Finset.mem_univ _⟩
    rw [dif_pos hne, dif_pos hm]
    apply le_antisymm
    · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup' hne
        (fun e : G.edgeSet => (∑ i, f i e) / (cap e : ℚ))
      rw [he]
      have hcast : (((∑ i, f i e) / (cap e : ℚ) : ℚ) : ℝ) =
          (∑ i, (f i e.1 : ℝ)) / (((cap ⟨e.1, e.2⟩ * U : ℕ) : ℝ) / U) := by
        rw [scaled_nat_div_eq _ U hU]; push_cast; rfl
      rw [hcast]
      exact Finset.le_sup' (f := fun e' : Fin m =>
        (∑ i, (f i e' : ℝ)) / (((cap ⟨e', hE.symm ▸ Set.mem_univ e'⟩ * U : ℕ) : ℝ) / U))
        (Finset.mem_univ e.1)
    · refine Finset.sup'_le _ _ fun e _ => ?_
      rw [scaled_nat_div_eq _ U hU]
      have hle := Rat.cast_le (K := ℝ).mpr (Finset.le_sup'
        (f := fun e' : G.edgeSet => (∑ i, f i e') / (cap e' : ℚ))
        (Finset.mem_univ ⟨e, hE.symm ▸ Set.mem_univ e⟩))
      simpa using hle
  · have hne : ¬ (Finset.univ : Finset G.edgeSet).Nonempty := fun ⟨e, _⟩ =>
      hm (Nat.pos_of_ne_zero (by have := e.1.isLt; omega))
    rw [dif_neg hne, dif_neg hm, Rat.cast_zero]

private theorem nonnegDiff_commFlow_eq {k m : ℕ} (y : InnerOut)
    (hD : 0 < y.2.1)
    (hnn : ∀ i : Fin k, ∀ e : Fin m, 0 ≤ Output.commFlow y (k := k) (m := m) i e) :
    ∀ i : Fin k, ∀ e : Fin m,
      ((((nonnegDiff (y.2.2.1.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (y.2.1 : ℚ) : ℚ) : ℝ) =
        Output.commFlow y (k := k) (m := m) i e := by
  intro i e
  have hDpos : (0 : ℝ) < (y.2.1 : ℝ) := by exact_mod_cast hD
  have hi := hnn i e
  unfold Output.commFlow readNumber at hi ⊢
  set p := y.2.2.1.getD (i.val * m + e.val) (0, 0)
  have hge : (p.2 : ℝ) ≤ (p.1 : ℝ) := by
    have h1 := (div_nonneg_iff.mp hi).resolve_right (fun h => by linarith)
    linarith
  have hle : p.2 ≤ p.1 := by exact_mod_cast hge
  unfold nonnegDiff; push_cast; rw [Nat.cast_sub hle]

private theorem log_poly_bound {a b : ℕ} (ha : a ≤ 64 * b ^ 2) (_ : 2 ≤ b) :
    Nat.clog 2 a + 1 ≤ 12 * (Nat.log 2 b + 1) := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have h2 : b ^ 2 ≤ (2 ^ (Nat.log 2 b + 1)) ^ 2 := Nat.pow_le_pow_left h1.le 2
  rw [← pow_mul] at h2
  have h3 : 64 * b ^ 2 ≤ 2 ^ (2 * (Nat.log 2 b + 1) + 6) := by
    rw [pow_add, show 2 ^ 6 = 64 by decide, Nat.mul_comm 2 (Nat.log 2 b + 1)]; omega
  have hcl : Nat.clog 2 a ≤ 2 * (Nat.log 2 b + 1) + 6 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (ha.trans h3)
  omega

private theorem logInput_bound {A : Type*} [Code A ℕ] (x : A) {b : ℕ}
    (hb : 2 ≤ b) (hmet : inputMetric x ≤ 64 * b ^ 2) :
    TDMachine.logInputSize x ≤ 12 * (Nat.log 2 b + 1) := by
  change Nat.log 2 (inputMetric x) + 1 ≤ 12 * (Nat.log 2 b + 1)
  exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound hmet hb)

private theorem log_post_le_Clog {zM xM mv Cw dw : ℕ}
    (hz : zM + 2 < Cw * (xM + 2) ^ dw) (hxm : xM ≤ mv) :
    Nat.log 2 (2 * zM + 2) + 2 ≤
      (Nat.log 2 (2 * Cw + 2) + 2 * dw + 4) * (Nat.log 2 mv + 1) := by
  have hlt_mv : mv < 2 ^ (Nat.log 2 mv + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) mv
  have h2_le : 2 ≤ 2 ^ (Nat.log 2 mv + 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ Nat.log 2 mv + 1 by omega)
    simpa using this
  have hmv2 : mv + 2 ≤ 2 ^ (2 * (Nat.log 2 mv + 1)) := by
    have h1 : mv + 2 ≤ 2 * 2 ^ (Nat.log 2 mv + 1) := by omega
    have h2 : 2 * 2 ^ (Nat.log 2 mv + 1) ≤ 2 ^ (Nat.log 2 mv + 1) * 2 ^ (Nat.log 2 mv + 1) :=
      Nat.mul_le_mul_right _ h2_le
    have h3 : 2 ^ (Nat.log 2 mv + 1) * 2 ^ (Nat.log 2 mv + 1) = 2 ^ (2 * (Nat.log 2 mv + 1)) := by
      rw [← pow_add, two_mul]
    omega
  have hpow_mv : (xM + 2) ^ dw ≤ 2 ^ (2 * dw * (Nat.log 2 mv + 1)) := by
    calc (xM + 2) ^ dw ≤ (mv + 2) ^ dw := Nat.pow_le_pow_left (by omega) dw
      _ ≤ (2 ^ (2 * (Nat.log 2 mv + 1))) ^ dw := Nat.pow_le_pow_left hmv2 dw
      _ = 2 ^ (2 * (Nat.log 2 mv + 1) * dw) := (pow_mul _ _ _).symm
      _ = 2 ^ (2 * dw * (Nat.log 2 mv + 1)) := by congr 1; ring
  have hCw : 2 * Cw < 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * Cw + 2); omega
  have h2z : 2 * zM + 2 ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1 + 2 * dw * (Nat.log 2 mv + 1)) := by
    rw [pow_add]
    calc 2 * zM + 2 ≤ 2 * (zM + 2) := by omega
      _ ≤ 2 * (Cw * (xM + 2) ^ dw) := Nat.mul_le_mul_left 2 hz.le
      _ = (2 * Cw) * (xM + 2) ^ dw := by ring
      _ ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) * 2 ^ (2 * dw * (Nat.log 2 mv + 1)) :=
          Nat.mul_le_mul hCw.le hpow_mv
  have hlog : Nat.log 2 (2 * zM + 2) ≤ Nat.log 2 (2 * Cw + 2) + 1 + 2 * dw * (Nat.log 2 mv + 1) := by
    have h1 := Nat.log_mono_right (b := 2) h2z
    rw [Nat.log_pow (by decide : 1 < 2)] at h1; exact h1
  have h1le : 1 ≤ Nat.log 2 mv + 1 := by omega
  have hdist : (Nat.log 2 (2 * Cw + 2) + 2 * dw + 4) * (Nat.log 2 mv + 1) =
      (Nat.log 2 (2 * Cw + 2) + 4) * (Nat.log 2 mv + 1) + 2 * dw * (Nat.log 2 mv + 1) := by ring
  have hge : Nat.log 2 (2 * Cw + 2) + 4 ≤ (Nat.log 2 (2 * Cw + 2) + 4) * (Nat.log 2 mv + 1) :=
    Nat.le_mul_of_pos_right _ h1le
  omega

private theorem metric_bits_le_replicate {inL : List ℕ} {r : ℕ} (b : Fin r → Fin 2) :
    inputMetric (inL, List.ofFn fun i : Fin r => (b i).val) ≤
      inputMetric (inL, List.replicate r 1) := by
  let bitsL : List ℕ := List.ofFn fun i : Fin r => (b i).val
  refine inputMetric_le_of_bounds _ ?_ ?_
  · have hl1 : (Code.encode (Value := ℕ) (inL, bitsL)).length =
        (Code.encode (Value := ℕ) (inL, List.replicate r 1)).length := by
      change (Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) bitsL).length =
        (Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) (List.replicate r 1)).length
      simp [code_list_nat, bitsL]
    rw [hl1]; exact length_le_inputMetric _
  · intro v hv
    change v ∈ Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) bitsL at hv
    rw [List.mem_append] at hv
    rcases hv with hv1 | hv2
    · exact le_inputMetric _ (by change v ∈ Code.encode (Value := ℕ) inL ++ _; simp [hv1])
    · rw [code_list_nat, List.mem_cons] at hv2
      rcases hv2 with rfl | hv2
      · exact le_inputMetric _ (by
          change bitsL.length ∈ Code.encode (Value := ℕ) inL ++ Code.encode (Value := ℕ) (List.replicate r 1)
          simp [code_list_nat, bitsL])
      · simp only [bitsL, List.mem_ofFn] at hv2; obtain ⟨i, rfl⟩ := hv2
        have h1 : (b i).val ≤ 1 := by have := (b i).isLt; omega
        have hlen1 : 1 ≤ (Code.encode (Value := ℕ) (inL, List.replicate r 1)).length := by
          change 1 ≤ (Code.encode (Value := ℕ) inL ++ _).length; simp [code_list_nat]
        exact h1.trans (hlen1.trans (length_le_inputMetric _))

private theorem metric_pair_le_add {A B : Type*} [Code A ℕ] [Code B ℕ] (a : A) (b : B) :
    inputMetric (a, b) ≤ inputMetric a + inputMetric b := by
  refine inputMetric_le_of_bounds _ ?_ ?_
  · change (Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (length_le_inputMetric _) (length_le_inputMetric _)
  · intro v hv
    change v ∈ Code.encode (Value := ℕ) a ++ Code.encode (Value := ℕ) b at hv
    rw [List.mem_append] at hv
    rcases hv with h1 | h2
    · exact (le_inputMetric _ h1).trans (Nat.le_add_right _ _)
    · exact (le_inputMetric _ h2).trans (Nat.le_add_left _ _)

private theorem padMeta_metric_le {k m mv M : ℕ}
    (hk : k ≤ M) (hm : m ≤ M) (hmv : mv ≤ 10 * M + 20) :
    inputMetric (padMeta [1, k, m, mv]) ≤ 12 * (M + 2) ^ 3 + 30 := by
  have hlog : Nat.log 2 mv + 1 ≤ 11 * (M + 2) := by
    have := Nat.log_le_self 2 mv; omega
  have hpadL : padMetaLen [1, k, m, mv] ≤ 11 * (M + 2) ^ 3 := by
    dsimp only [padMetaLen]
    calc (k + 1) * (m + 1) * (Nat.log 2 mv + 1)
        ≤ (M + 2) * (M + 2) * (11 * (M + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hlog
      _ = 11 * (M + 2) ^ 3 := by ring
  have hpow3 : M + 2 ≤ (M + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < M + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_list_nat]; unfold padMeta; simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  · intro v hv; rw [code_list_nat] at hv; unfold padMeta at hv
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]; omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem padMeta_zero_metric_le :
    inputMetric (padMeta [0, 0, 0, 0]) ≤ 10 := by
  refine inputMetric_le_of_bounds _ (by rw [code_list_nat]; simp [padMeta, padMetaLen]) ?_
  intro v hv; rw [code_list_nat] at hv; simp [padMeta, padMetaLen] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem WPost_poly_helper {X : Type*} [Code X ℕ]
    (WPre bitsOf : X → ℕ) (innerInOf : X → List ℕ) (COut dOut : ℕ)
    (hPre : ∃ C1 d1 : ℕ, ∀ x, WPre x + bitsOf x ≤ C1 * (inputMetric x + 2) ^ d1)
    (hIn : ∃ C2 d2 : ℕ, ∀ x, inputMetric (innerInOf x, List.replicate (bitsOf x) 1) ≤ C2 * (inputMetric x + 2) ^ d2) :
    let WPost : X → ℕ := fun x =>
      (COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
    ∃ C d : ℕ, ∀ x, WPre x + WPost x + bitsOf x ≤ C * (inputMetric x + 2) ^ d := by
  dsimp only
  obtain ⟨C1, d1, h1⟩ := hPre
  obtain ⟨C2, d2, h2⟩ := hIn
  let dMid := max (dOut * d2) 3
  let D := max d1 (2 * dMid)
  let K := COut * (C2 + 2) ^ dOut + 52
  refine ⟨C1 + K ^ 2 + 20, D, fun x => ?_⟩
  have h1p : 1 ≤ (inputMetric x + 2) ^ D := Nat.pow_pos (by omega)
  have hpd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpd2 : (inputMetric x + 2) ^ (2 * dMid) ≤ (inputMetric x + 2) ^ D := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1m : 1 ≤ (inputMetric x + 2) ^ d2 := Nat.pow_pos (by omega)
  have hadd2 : inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2 ≤ (C2 + 2) * (inputMetric x + 2) ^ d2 := by
    have := h2 x; have e1 : (C2 + 2) * (inputMetric x + 2) ^ d2 = C2 * (inputMetric x + 2) ^ d2 + 2 * (inputMetric x + 2) ^ d2 := by ring
    omega
  have hpowOut : (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut ≤
      (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by
    calc _ ≤ ((C2 + 2) * (inputMetric x + 2) ^ d2) ^ dOut := Nat.pow_le_pow_left hadd2 _
      _ = (C2 + 2) ^ dOut * ((inputMetric x + 2) ^ d2) ^ dOut := mul_pow _ _ _
      _ = (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by rw [← pow_mul, Nat.mul_comm d2 dOut]
  have hpa : (inputMetric x + 2) ^ (dOut * d2) ≤ (inputMetric x + 2) ^ dMid := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hpb : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ dMid :=
    Nat.pow_le_pow_right (by omega) (le_max_right (dOut * d2) 3)
  have hbase : COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40 ≤ K * (inputMetric x + 2) ^ dMid := by
    have h1' : 1 ≤ (inputMetric x + 2) ^ dMid := Nat.pow_pos (by omega)
    have hm1 : COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut ≤
        COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ dMid := by
      calc _ ≤ COut * ((C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2)) := Nat.mul_le_mul_left COut hpowOut
        _ = COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ (dOut * d2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpa
    have hdist : K * (inputMetric x + 2) ^ dMid =
        COut * (C2 + 2) ^ dOut * (inputMetric x + 2) ^ dMid + 52 * (inputMetric x + 2) ^ dMid := by dsimp only [K]; ring
    omega
  have hsq : (COut * (inputMetric (innerInOf x, List.replicate (bitsOf x) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 ≤ K ^ 2 * (inputMetric x + 2) ^ (2 * dMid) := by
    calc _ ≤ (K * (inputMetric x + 2) ^ dMid) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = K ^ 2 * ((inputMetric x + 2) ^ dMid) ^ 2 := mul_pow _ _ _
      _ = K ^ 2 * (inputMetric x + 2) ^ (2 * dMid) := by rw [← pow_mul, Nat.mul_comm dMid 2]
  have hPre_x := (h1 x).trans (Nat.mul_le_mul_left C1 hpd1)
  have hSq_x := hsq.trans (Nat.mul_le_mul_left (K ^ 2) hpd2)
  have hdist : (C1 + K ^ 2 + 20) * (inputMetric x + 2) ^ D =
      C1 * (inputMetric x + 2) ^ D + K ^ 2 * (inputMetric x + 2) ^ D + 20 * (inputMetric x + 2) ^ D := by ring
  omega

private theorem inv_pow_mono_rat {a : ℕ} {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (1 : ℚ) / (B : ℚ) ^ a ≤ 1 / (A : ℚ) ^ a := by
  have hAp : (0 : ℚ) < (A : ℚ) ^ a := pow_pos (by exact_mod_cast hA) a
  have hle : (A : ℚ) ^ a ≤ (B : ℚ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hAB) a
  exact one_div_le_one_div_of_le hAp hle

private theorem pairInnerInOf_mem_le (x : PairInput) {v : ℕ} (hv : v ∈ pairInnerInOf x) :
    v ≤ (inputMetric x + 2) ^ 3 + 10 := by
  unfold pairInnerInOf at hv
  have hpow13 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpow23 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  by_cases hvalid : isValidPair x = true
  · rcases x with ⟨n, m, k, G, cap, comm, eps⟩
    have hall := hvalid; simp only [isValidPair, decide_eq_true_eq] at hall
    have hd : pairDataOf ⟨n, m, k, G, cap, comm, eps⟩ =
        mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
      unfold pairDataOf; rw [dif_pos hvalid]
    rw [hd, code_pairSections] at hv
    have hmem : ∀ w ∈ Code.encode (Value := ℕ) (⟨n, m, k, G, cap, comm, eps⟩ : PairInput), w ≤ inputMetric _ :=
      fun w hw => le_inputMetric _ hw
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hEN : eps.num.natAbs ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := hmem _ (by rw [code_pairInput]; simp)
    have hMle : pairMaxM cap comm ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := by
      unfold pairMaxM
      refine max_le (sSup_range_le _ fun e => hmem _ (by
        rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
        left; left; right; right; exact List.mem_map_of_mem (by simp)))
        (sSup_range_le _ fun i => hmem _ (by
          rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
          left; right; right; rw [List.mem_flatten]
          exact ⟨[(comm i).1, (comm i).2.1, (comm i).2.2], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
    set Meff := max 1 (pairMaxM cap comm)
    set U := Meff * eps.den
    have hMeff_le : Meff ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2 := by dsimp only [Meff]; omega
    have hU_le2 : U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 := by
      dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : eps.num.natAbs * Meff ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    simp only [mkPairData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · dsimp only [U, Meff] at hU_le2 hEps_le2 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h2; obtain ⟨l, hl, hv'⟩ := h2
      rw [List.mem_ofFn] at hl; obtain ⟨e, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).1.isLt; omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).2.isLt; omega
      · have hc : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) :=
          (le_sSup_range cap _).trans ((le_max_left _ _).trans hMle)
        have hmul : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by
          calc cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
    · subst h3; omega
    · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · omega
      · have := (hall.2.2.2.2.2.2.2 i).1; omega
      · have := (hall.2.2.2.2.2.2.2 i).2.1; omega
    · subst h5; omega
    · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl
      · omega
      · have hd1 : (comm i).2.2 ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) :=
          (le_sSup_range (fun j => (comm j).2.2) i).trans ((le_max_right _ _).trans hMle)
        have hmul : (comm i).2.2 * U ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by
          calc (comm i).2.2 * U
              ≤ (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
  · have hd : pairDataOf x = KCommodityPairData.emptyData := by unfold pairDataOf; rw [dif_neg hvalid]
    rw [hd, code_pairSections] at hv
    simp only [KCommodityPairData.emptyData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with (((((h1 | ⟨_, ⟨e, rfl⟩, _⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact Fin.elim0 e
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> omega

private theorem pairInput_metric_le_maxVal (x : PairInput) (hval : isValidPair x = true) :
    inputMetric x ≤ pairMaxVal x := by
  classical
  rcases x with ⟨n, m, k, G, cap, comm, eps⟩
  simp only [isValidPair, decide_eq_true_eq] at hval
  obtain ⟨hV, hE, hk1, hePos, heLe, _, _, hst⟩ := hval
  obtain ⟨hnn, _, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
  have hvC : G.vertexSet.toFinite.toFinset.card = n := by rw [← code_set_fin_eq_univ_iff]; exact hV
  have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hE
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
    rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_pairInput]
    have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hcomL : (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten.length = 3 * k := by
      rw [List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]) = fun _ => 3 := by funext _; rfl
      have hr : (List.ofFn fun _ : Fin k => 3) = List.replicate k 3 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
      hvC, heC, hcardSub, hepL, hcomL, pairMaxVal]
    omega
  · intro v hv; rw [code_pairInput] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    dsimp only [pairMaxVal]
    rcases hv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;> omega
    · rcases h2 with rfl | h2
      · simp only [List.length_map, Finset.length_sort, hvC]; omega
      · rw [List.mem_map] at h2; obtain ⟨u, _, rfl⟩ := h2; have := u.isLt; omega
    · rcases h3 with rfl | h3
      · simp only [List.length_map, Finset.length_sort, heC]; omega
      · rw [List.mem_map] at h3; obtain ⟨e, _, rfl⟩ := h3; have := e.isLt; omega
    · rcases h4 with rfl | h4
      · omega
      · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
        rw [List.mem_map] at hl; obtain ⟨e, _, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
    · rcases h5 with rfl | h5
      · omega
      · rw [List.mem_map] at h5; obtain ⟨e, _, rfl⟩ := h5
        have := (le_sSup_range cap e).trans (le_max_left _ (sSup (Set.range fun i => (comm i).2.2)))
        change cap e ≤ n + 4 * m + 3 * k + 11 + pairMaxM cap comm + eps.den
        unfold pairMaxM; omega
    · rcases h6 with rfl | h6
      · omega
      · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl | rfl
        · have := (hst i).1; omega
        · have := (hst i).2.1; omega
        · have := (le_sSup_range (fun j => (comm j).2.2) i).trans (le_max_right (sSup (Set.range cap)) _)
          change (comm i).2.2 ≤ n + 4 * m + 3 * k + 11 + pairMaxM cap comm + eps.den
          unfold pairMaxM; omega
    · rcases h7 with rfl | rfl | rfl
      · simp [hnn]
      · omega
      · omega

private theorem pair_m_pos_of_feasible {d : KCommodityPairData} {f : Fin d.k → Fin d.m → ℝ}
    (hk : 1 ≤ d.k) (hd : 1 ≤ d.demand ⟨0, hk⟩) (hU : 1 ≤ d.U) (hfeas : d.Feasible f) :
    0 < d.m := by
  by_contra hm0
  have hm : d.m = 0 := by omega
  have h0 := hfeas.2 ⟨0, hk⟩ (d.sink ⟨0, hk⟩)
  simp only [↓reduceIte] at h0
  have hz : d.graph.inflow (f ⟨0, hk⟩) (d.sink ⟨0, hk⟩) = 0 := by
    unfold BlockFlow.Digraph.inflow
    exact Finset.sum_eq_zero fun e _ => Fin.elim0 (hm ▸ e)
  rw [hz] at h0
  have hdpos : (0 : ℝ) < (d.demand ⟨0, hk⟩ : ℝ) / d.U :=
    div_pos (by exact_mod_cast hd) (by exact_mod_cast hU)
  exact hdpos.ne h0

private theorem multiInnerInOf_mem_le (x : MultiflowInput) {v : ℕ} (hv : v ∈ multiInnerInOf x) :
    v ≤ (inputMetric x + 2) ^ 3 + 10 := by
  unfold multiInnerInOf at hv
  have hpow13 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
    simpa only [pow_one] using this
  have hpow23 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  by_cases hvalid : isValidMulti x = true
  · rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
    have hall := hvalid; simp only [isValidMulti, decide_eq_true_eq] at hall
    have hd : multiDataOf ⟨n, m, k, G, cap, pairs, eps⟩ =
        mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
      unfold multiDataOf; rw [dif_pos hvalid]
    rw [hd, code_multiSections] at hv
    have hmem : ∀ w ∈ Code.encode (Value := ℕ) (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput), w ≤ inputMetric _ :=
      fun w hw => le_inputMetric _ hw
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hEN : eps.num.natAbs ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := hmem _ (by rw [code_multiInput]; simp)
    have hMle : multiMaxM cap ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) :=
      sSup_range_le _ fun e => hmem _ (by
        rw [code_multiInput]; simp only [List.mem_append, List.mem_cons]
        left; left; right; right; exact List.mem_map_of_mem (by simp))
    set Meff := max 1 (multiMaxM cap)
    set U := Meff * eps.den
    have hMeff_le : Meff ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2 := by dsimp only [Meff]; omega
    have hU_le2 : U ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 := by
      dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_le (by omega)
    have hEps_le2 : eps.num.natAbs * Meff ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) hMeff_le
    simp only [mkMultiData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (((h1 | h2) | h3) | h4)
    · dsimp only [U, Meff] at hU_le2 hEps_le2 ⊢
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [List.mem_flatten] at h2; obtain ⟨l, hl, hv'⟩ := h2
      rw [List.mem_ofFn] at hl; obtain ⟨e, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).1.isLt; omega
      · have := (G.endpoints ⟨e, hall.2.1 ▸ Set.mem_univ e⟩).2.isLt; omega
      · have hc : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) :=
          (le_sSup_range cap _).trans hMle
        have hmul : cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 3 := by
          calc cap ⟨e, hall.2.1 ▸ Set.mem_univ e⟩ * U
              ≤ (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) *
                (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 2 :=
                Nat.mul_le_mul (by omega) hU_le2
            _ = (inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 2) ^ 3 := by ring
        dsimp only [U, Meff] at hmul ⊢; omega
    · subst h3; omega
    · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
      rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl | rfl
      · omega
      · have := (hall.2.2.2.2.2.2 i).1; omega
      · have := (hall.2.2.2.2.2.2 i).2.1; omega
  · have hd : multiDataOf x = KMultiflowData.emptyData := by unfold multiDataOf; rw [dif_neg hvalid]
    rw [hd, code_multiSections] at hv
    simp only [KMultiflowData.emptyData, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatten, List.mem_ofFn] at hv
    rcases hv with (((h1 | ⟨_, ⟨e, rfl⟩, _⟩) | rfl) | ⟨_, ⟨i, rfl⟩, hl⟩)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact Fin.elim0 e
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> omega

private theorem multiInput_metric_le_maxVal (x : MultiflowInput) (hval : isValidMulti x = true) :
    inputMetric x ≤ multiMaxVal x := by
  classical
  rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
  simp only [isValidMulti, decide_eq_true_eq] at hval
  obtain ⟨hV, hE, hk1, hePos, heLe, _, hst⟩ := hval
  obtain ⟨hnn, _, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
  have hvC : G.vertexSet.toFinite.toFinset.card = n := by rw [← code_set_fin_eq_univ_iff]; exact hV
  have heC : G.edgeSet.toFinite.toFinset.card = m := by rw [← code_set_fin_eq_univ_iff]; exact hE
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
    rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  refine inputMetric_le_of_bounds _ ?_ ?_
  · rw [code_multiInput]
    have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hprL : (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten.length = 2 * k := by
      rw [List.length_flatten, List.map_ofFn]
      have hc : (List.length ∘ fun i : Fin k => [(pairs i).1, (pairs i).2]) = fun _ => 2 := by funext _; rfl
      have hr : (List.ofFn fun _ : Fin k => 2) = List.replicate k 2 := by
        apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
      rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
      hvC, heC, hcardSub, hepL, hprL, multiMaxVal]
    omega
  · intro v hv; rw [code_multiInput] at hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    dsimp only [multiMaxVal]
    rcases hv with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · rcases h1 with rfl | rfl | rfl <;> omega
    · rcases h2 with rfl | h2
      · simp only [List.length_map, Finset.length_sort, hvC]; omega
      · rw [List.mem_map] at h2; obtain ⟨u, _, rfl⟩ := h2; have := u.isLt; omega
    · rcases h3 with rfl | h3
      · simp only [List.length_map, Finset.length_sort, heC]; omega
      · rw [List.mem_map] at h3; obtain ⟨e, _, rfl⟩ := h3; have := e.isLt; omega
    · rcases h4 with rfl | h4
      · omega
      · rw [List.mem_flatten] at h4; obtain ⟨l, hl, hv'⟩ := h4
        rw [List.mem_map] at hl; obtain ⟨e, _, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
    · rcases h5 with rfl | h5
      · omega
      · rw [List.mem_map] at h5; obtain ⟨e, _, rfl⟩ := h5
        have := le_sSup_range cap e
        change cap e ≤ n + 4 * m + 2 * k + 11 + multiMaxM cap + eps.den
        unfold multiMaxM; omega
    · rcases h6 with rfl | h6
      · omega
      · rw [List.mem_flatten] at h6; obtain ⟨l, hl, hv'⟩ := h6
        rw [List.mem_ofFn] at hl; obtain ⟨i, rfl⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
        rcases hv' with rfl | rfl
        · have := (hst i).1; omega
        · have := (hst i).2.1; omega
    · rcases h7 with rfl | rfl | rfl
      · simp [hnn]
      · omega
      · omega

private def noHeapWrite : Stmt → Bool
  | .skip => true
  | .setVar _ _ => true
  | .alloc _ _ _ => false
  | .load _ _ _ => true
  | .store _ _ _ => false
  | .lenOf _ _ => true
  | .readIn _ => true
  | .writeOut _ => true
  | .seq s₁ s₂ => noHeapWrite s₁ && noHeapWrite s₂
  | .ifThenElse _ s₁ s₂ => noHeapWrite s₁ && noHeapWrite s₂
  | .whileLoop _ body => noHeapWrite body
  | .call _ _ _ => false
  | .withArena body => noHeapWrite body

private theorem exec_heap_const {W : ℕ} {s : Stmt} {st₀ st₁ : State} {k : ℕ}
    (h : Exec [] W s st₀ st₁ k) (hnh : noHeapWrite s = true) : st₁.heap = st₀.heap := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ => simp only [noHeapWrite, Bool.and_eq_true] at hnh; exact (ih₂ hnh.2).trans (ih₁ hnh.1)
  | setVar => rfl
  | alloc => simp [noHeapWrite] at hnh
  | load => rfl
  | store => simp [noHeapWrite] at hnh
  | lenOf => rfl
  | ifTrue _ _ _ ih => simp only [noHeapWrite, Bool.and_eq_true] at hnh; exact ih hnh.1
  | ifFalse _ _ ih => simp only [noHeapWrite, Bool.and_eq_true] at hnh; exact ih hnh.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ => simp only [noHeapWrite] at hnh; exact (ih₂ hnh).trans (ih₁ hnh)
  | call hpid => simp at hpid
  | withArena _ ih => simp [ih hnh]
  | readIn => rfl
  | writeOut => rfl

private def noWriteVar (x : Var) : Stmt → Bool
  | .skip => true
  | .setVar dst _ => dst != x
  | .alloc dst _ _ => dst != x
  | .load dst _ _ => dst != x
  | .store _ _ _ => true
  | .lenOf dst _ => dst != x
  | .readIn dst => dst != x
  | .writeOut _ => true
  | .seq s₁ s₂ => noWriteVar x s₁ && noWriteVar x s₂
  | .ifThenElse _ s₁ s₂ => noWriteVar x s₁ && noWriteVar x s₂
  | .whileLoop _ body => noWriteVar x body
  | .call _ _ _ => false
  | .withArena body => noWriteVar x body

private theorem exec_preserves_var {W : ℕ} {x : Var} {s : Stmt} {st₀ st₁ : State} {k : ℕ}
    (h : Exec [] W s st₀ st₁ k) (hnw : noWriteVar x s = true) : st₁.env x = st₀.env x := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ => simp only [noWriteVar, Bool.and_eq_true] at hnw; exact (ih₂ hnw.2).trans (ih₁ hnw.1)
  | setVar => simp only [noWriteVar, bne_iff_ne] at hnw; exact Env.set_ne _ _ (Ne.symm hnw)
  | alloc => simp only [noWriteVar, bne_iff_ne] at hnw; exact Env.set_ne _ _ (Ne.symm hnw)
  | load => simp only [noWriteVar, bne_iff_ne] at hnw; exact Env.set_ne _ _ (Ne.symm hnw)
  | store => rfl
  | lenOf => simp only [noWriteVar, bne_iff_ne] at hnw; exact Env.set_ne _ _ (Ne.symm hnw)
  | ifTrue _ _ _ ih => simp only [noWriteVar, Bool.and_eq_true] at hnw; exact ih hnw.1
  | ifFalse _ _ ih => simp only [noWriteVar, Bool.and_eq_true] at hnw; exact ih hnw.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ => simp only [noWriteVar] at hnw; exact (ih₂ hnw).trans (ih₁ hnw)
  | call hpid => simp at hpid
  | withArena _ ih => exact ih hnw
  | readIn => simp only [noWriteVar, bne_iff_ne] at hnw; exact Env.set_ne _ _ (Ne.symm hnw)
  | writeOut => rfl

private theorem noHeapWrite_computeBits (bits : Budget) : noHeapWrite (computeBitsStmt bits true) = true := by
  have hpow : ∀ a b e, noHeapWrite (computePowConst a b e) = true := fun a b e => by
    induction e with
    | zero => simp [computePowConst, noHeapWrite]
    | succ e ih => simp [computePowConst, noHeapWrite, ih]
  unfold computeBitsStmt; simp only [↓reduceIte]
  split_ifs
  · decide
  · simp [noHeapWrite, computeClog2', computeLog2, hpow]

private theorem noWriteVar_computeBits (bits : Budget) (x : Var) (hx : x = 1 ∨ x = 2 ∨ x = 7 ∨ x = 9) :
    noWriteVar x (computeBitsStmt bits true) = true := by
  have hpow : ∀ e, noWriteVar x (computePowConst 20 27 e) = true := fun e => by
    induction e with
    | zero => rcases hx with rfl | rfl | rfl | rfl <;> decide
    | succ e ih =>
      simp only [computePowConst, noWriteVar, ih, true_and]
      rcases hx with rfl | rfl | rfl | rfl <;> decide
  unfold computeBitsStmt; simp only [↓reduceIte]
  split_ifs
  · rcases hx with rfl | rfl | rfl | rfl <;> decide
  · rcases hx with rfl | rfl | rfl | rfl <;> simp [noWriteVar, computeClog2', computeLog2, hpow]

private def preCleanMultiPosProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 38
  main := .seq (.seq parseGraphCapStmt tailCleanMultiStmt) (bodyMultiPosStmt bits)

private theorem preCleanMultiPosProg_wf (bits : Budget) : (preCleanMultiPosProg bits).wf := by
  have horig := preMultiProg_wf bits
  have hmain : (preMultiProg bits).main = .seq parseMultiStmt (bodyMultiStmt bits) := rfl
  have hbodyMV : (bodyMultiStmt bits).maxVar ≤ 35 := by
    have h1 := horig.1; rw [hmain] at h1; exact (le_max_right _ _).trans h1
  have hbodyWF : (bodyMultiStmt bits).wfCalls [] := by
    have h1 := horig.2.1; rw [hmain] at h1; exact h1.2
  have hvalMV : (emitMultiValidStmt bits).maxVar ≤ 35 := by
    simp only [bodyMultiStmt, Stmt.maxVar, max_le_iff] at hbodyMV
    exact hbodyMV.2.2.2.1
  have hvalWF : (emitMultiValidStmt bits).wfCalls [] := hbodyWF.2.2.1
  have hinvMV : emitMultiInvalidStmt.maxVar ≤ 35 := by
    simp only [bodyMultiStmt, Stmt.maxVar, max_le_iff] at hbodyMV
    exact hbodyMV.2.2.2.2
  have hinvWF : emitMultiInvalidStmt.wfCalls [] := hbodyWF.2.2.2
  rw [emitMultiValidStmt_eq] at hvalMV hvalWF
  rw [emitMultiInvalidStmt_eq] at hinvMV hinvWF
  refine ⟨?_, ?_, by simp [preCleanMultiPosProg]⟩
  · change max (max parseGraphCapStmt.maxVar tailCleanMultiStmt.maxVar) (bodyMultiPosStmt bits).maxVar ≤ 38
    refine max_le (max_le (by decide) (by decide)) ?_
    unfold bodyMultiPosStmt
    simp only [Stmt.maxVar, max_le_iff]
    refine ⟨by decide, ⟨by decide, ⟨by decide, by decide⟩, by decide⟩, ⟨by decide, ?_, ?_⟩⟩
    · unfold emitMultiValidPosStmt
      simp only [Stmt.maxVar, max_le_iff] at hvalMV ⊢
      exact ⟨by omega, by omega, by omega, by omega, emitExtraMetaStmt_maxVar, by omega⟩
    · unfold emitMultiInvalidPosStmt
      simp only [Stmt.maxVar, max_le_iff] at hinvMV ⊢
      exact ⟨by decide, by decide, by omega⟩
  · refine ⟨⟨by simp [preCleanMultiPosProg, parseGraphCapStmt, skipN_wf, readArray_wf, Stmt.wfCalls],
      by simp [preCleanMultiPosProg, tailCleanMultiStmt, readStrideLoop_wf, Stmt.wfCalls]⟩, ?_⟩
    simp only [preCleanMultiPosProg, bodyMultiPosStmt, emitMultiValidPosStmt, emitMultiInvalidPosStmt,
      Stmt.wfCalls] at hbodyWF hvalWF hinvWF ⊢
    exact ⟨trivial, ⟨hbodyWF.2.1.1, trivial⟩,
      ⟨hvalWF.1, hvalWF.2.1, hvalWF.2.2.1, hvalWF.2.2.2.1, emitExtraMetaStmt_wf, hvalWF.2.2.2.2⟩,
      ⟨trivial, trivial, hinvWF.2⟩⟩

private def noWriteOut : Stmt → Bool
  | .skip => true
  | .setVar _ _ => true
  | .alloc _ _ _ => true
  | .load _ _ _ => true
  | .store _ _ _ => true
  | .lenOf _ _ => true
  | .readIn _ => true
  | .writeOut _ => false
  | .seq s₁ s₂ => noWriteOut s₁ && noWriteOut s₂
  | .ifThenElse _ s₁ s₂ => noWriteOut s₁ && noWriteOut s₂
  | .whileLoop _ body => noWriteOut body
  | .call _ _ _ => false
  | .withArena body => noWriteOut body

private theorem exec_outStream_const {W : ℕ} {s : Stmt} {st₀ st₁ : State} {k : ℕ}
    (h : Exec [] W s st₀ st₁ k) (hno : noWriteOut s = true) : st₁.outStream = st₀.outStream := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ => simp only [noWriteOut, Bool.and_eq_true] at hno; exact (ih₂ hno.2).trans (ih₁ hno.1)
  | setVar => rfl
  | alloc => rfl
  | load => rfl
  | store => rfl
  | lenOf => rfl
  | ifTrue _ _ _ ih => simp only [noWriteOut, Bool.and_eq_true] at hno; exact ih hno.1
  | ifFalse _ _ ih => simp only [noWriteOut, Bool.and_eq_true] at hno; exact ih hno.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ => simp only [noWriteOut] at hno; exact (ih₂ hno).trans (ih₁ hno)
  | call hpid => simp at hpid
  | withArena _ ih => exact ih hno
  | readIn => rfl
  | writeOut => simp [noWriteOut] at hno

private theorem noWriteOut_computeBits (bits : Budget) : noWriteOut (computeBitsStmt bits true) = true := by
  have hpow : ∀ a b e, noWriteOut (computePowConst a b e) = true := fun a b e => by
    induction e with
    | zero => simp [computePowConst, noWriteOut]
    | succ e ih => simp [computePowConst, noWriteOut, ih]
  unfold computeBitsStmt; simp only [↓reduceIte]
  split_ifs
  · decide
  · simp [noWriteOut, computeClog2', computeLog2, hpow]

private theorem parseGraphCapStmt_exec_vars {W n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (rest : List ℕ)
    (hW : 1 < W)
    (hbound : ∀ w ∈
      ([n, m, k] ++
        ((G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ::
          G.vertexSet.toFinite.toFinset.sort.map Fin.val) ++
        ((G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ::
          G.edgeSet.toFinite.toFinset.sort.map Fin.val) ++
        (G.edgeSet.toFinite.toFinset.card ::
          ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten) ++
        (G.edgeSet.toFinite.toFinset.card ::
          (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap)),
      w + 1 < W)
    (heCardW : 2 * G.edgeSet.toFinite.toFinset.card + 1 < W) :
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    ∃ envP kP,
      Exec [] W parseGraphCapStmt
        ⟨Env.empty, [],
          [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
          (eCard :: epFlat) ++ (eCard :: capList) ++ rest, []⟩
        ⟨envP, [epFlat.toArray, capList.toArray], rest, []⟩ kP ∧
      envP vM = m ∧ envP vK = k ∧ envP vEpA = 0 := by
  intro vList eList eCard epFlat capList
  obtain ⟨envP, kP, hExec⟩ := parseGraphCapStmt_exec (W := W) cap rest hW hbound heCardW
  refine ⟨envP, kP, hExec, ?_, ?_, ?_⟩
  · cases hExec with | seq a1 h => cases h with | seq a2 h =>
      cases a1 with | readIn _ hin1 _ => cases a2 with | readIn _ hin2 _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hin1
      obtain ⟨_, rfl⟩ := hin1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hin2
      obtain ⟨rfl, _⟩ := hin2
      have hp := exec_preserves_var h (x := vM) (by decide)
      dsimp only at hp; rw [hp]; simp [Env.set]
  · cases hExec with | seq a1 h => cases h with | seq a2 h => cases h with | seq a3 h =>
      cases a1 with | readIn _ hin1 _ => cases a2 with | readIn _ hin2 _ => cases a3 with | readIn _ hin3 _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hin1
      obtain ⟨_, rfl⟩ := hin1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hin2
      obtain ⟨_, rfl⟩ := hin2
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hin3
      obtain ⟨rfl, _⟩ := hin3
      have hp := exec_preserves_var h (x := vK) (by decide)
      dsimp only at hp; rw [hp]; simp [Env.set]
  · cases hExec with | seq a1 h => cases h with | seq a2 h => cases h with | seq a3 h =>
      cases h with | seq a4 h => cases h with | seq a5 h => cases h with | seq a6 h =>
      cases h with | seq a7 h => cases h with | seq a8 h => cases h with | seq a9 h =>
      cases h with | seq a10 h =>
      cases a1; cases a2; cases a3; cases a4
      have hnh5 : noHeapWrite (skipN vVCnt vIdx vTmp) = true := by decide
      have hh5 := exec_heap_const a5 hnh5
      cases a6
      have hnh7 : noHeapWrite (skipN vECnt vIdx vTmp) = true := by decide
      have hh7 := exec_heap_const a7 hnh7
      cases a8; cases a9
      cases a10 with | seq hal hrest10 =>
        cases hal
        have hp1 := exec_preserves_var h (x := vEpA) (by decide)
        have hp2 := exec_preserves_var hrest10 (x := vEpA) (by decide)
        dsimp only at hp1 hp2; rw [hp1, hp2]
        simp [hh7, hh5, Env.set]

set_option maxHeartbeats 1200000 in
private theorem preCleanMultiPosProg_exec (bits : Budget) (x : MaxMultiflowInput) :
    let x' := toMultiInput x
    ∃ st steps,
      Exec (preCleanMultiPosProg bits).procs (WPreMulti bits x') (preCleanMultiPosProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st steps ∧
      steps ≤ (110 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ)
        (multiBitsOf bits x', (multiExtraMetaOf x', (multiMetaOf x', multiInnerInOf x'))) := by
  classical
  rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
  set x : MaxMultiflowInput := ⟨n, m, k, G, cap, s, t, eps⟩
  set x' : MultiflowInput := toMultiInput x
  set W : ℕ := WPreMulti bits x'
  have hW_ge : 65536 * (inputMetric x' + 2) ^ 6 + 64 ≤ W := by dsimp only [W, WPreMulti]; omega
  have hpow16 : inputMetric x' + 2 ≤ (inputMetric x' + 2) ^ 6 := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x' + 2 by omega) (show 1 ≤ 6 by decide)
    simpa only [pow_one] using this
  have h1W : 1 < W := by omega
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  let pairFlat := (List.ofFn fun i : Fin k => [s i, t i]).flatten
  let epsSgn := if eps.num < 0 then 1 else 0
  let epsNum := eps.num.natAbs
  let epsDen := eps.den
  let pref := [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
    (eCard :: epFlat) ++ (eCard :: capList)
  let cleanRest := (k :: List.ofFn s) ++ (k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen]
  have hcode'_eq : Code.encode (Value := ℕ) x' = pref ++ (k :: pairFlat) ++ [epsSgn, epsNum, epsDen] := by
    dsimp only [x', x, toMultiInput, pref, vList, eList, eCard, epFlat, capList, pairFlat, epsSgn, epsNum, epsDen]
    rw [code_multiInput]
  have hcode : Code.encode (Value := ℕ) x = pref ++ cleanRest := by
    dsimp only [x, pref, cleanRest, vList, eList, eCard, epFlat, capList, epsSgn, epsNum, epsDen]
    rw [code_maxMultiflowInput]; simp [List.append_assoc]
  have hmem_x' : ∀ v ∈ Code.encode (Value := ℕ) x', v ≤ inputMetric x' := fun v hv => le_inputMetric x' hv
  have hm_le : m ≤ inputMetric x' := hmem_x' m (by rw [hcode'_eq]; simp [pref])
  have hk_le : k ≤ inputMetric x' := hmem_x' k (by rw [hcode'_eq]; simp [pref])
  have heCard_le : eCard ≤ inputMetric x' := hmem_x' eCard (by rw [hcode'_eq]; simp [pref])
  have hEpVals : ∀ v ∈ epFlat, v < W := fun v hv => by
    have h1 : v ≤ inputMetric x' := hmem_x' v (by rw [hcode'_eq]; simp [pref, hv])
    omega
  have hPrVals : ∀ v ∈ pairFlat, v < W := fun v hv => by
    have h1 : v ≤ inputMetric x' := hmem_x' v (by rw [hcode'_eq]; simp [hv])
    omega
  obtain ⟨stFinal, steps, hClean, hSteps, hFinIn, hFinOut⟩ := preCleanMultiProg_exec bits x
  have hmvClean : (preCleanMultiProg bits).main.maxVar ≤ 35 := (preCleanMultiProg_wf bits).1
  cases hClean with
  | seq hParse hBody =>
    rename_i stP kP kB
    cases hParse with
    | seq hPref hTail =>
      rename_i st1 kPref kTail
      obtain ⟨envP, kP', hPrefExact, hPM, hPK, hPEp⟩ := parseGraphCapStmt_exec_vars (W := W) cap cleanRest h1W
        (fun w hw => by
          have hw' : w ∈ pref := hw
          have h1 : w ≤ inputMetric x' := hmem_x' w (by rw [hcode'_eq]; simp [hw'])
          omega) (by omega)
      have hPrefExact' : Exec [] W parseGraphCapStmt ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
          ⟨envP, [epFlat.toArray, capList.toArray], cleanRest, []⟩ kP' := by
        simpa only [hcode, pref, List.append_assoc] using hPrefExact
      obtain ⟨rfl, rfl⟩ := Exec.deterministic hPref hPrefExact'
      have hTail_noOut : noWriteOut tailCleanMultiStmt = true := by decide
      have hstP_out : stP.outStream = [] := exec_outStream_const hTail hTail_noOut
      have hTail_nwM : noWriteVar vM tailCleanMultiStmt = true := by decide
      have hTail_nwK : noWriteVar vK tailCleanMultiStmt = true := by decide
      have hTail_nwEp : noWriteVar vEpA tailCleanMultiStmt = true := by decide
      have hstP_M : stP.env vM = m := (exec_preserves_var hTail hTail_nwM).trans hPM
      have hstP_K : stP.env vK = k := (exec_preserves_var hTail hTail_nwK).trans hPK
      have hstP_Ep : stP.env vEpA = 0 := (exec_preserves_var hTail hTail_nwEp).trans hPEp
      -- Recover `stP.env vComA = 2` and `stP.heap` from `hTail`
      have hstP_heap_com : stP.env vComA = 2 ∧
          stP.heap[0]? = some epFlat.toArray ∧ stP.heap[2]? = some pairFlat.toArray ∧ stP.inStream = [] := by
        cases hTail with | seq t1 h => cases h with | seq t2 h => cases h with | seq t3 h =>
        let cr1 := List.ofFn s ++ ((k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen])
        have c1 : Exec [] W (.readIn vLen)
            ⟨envP, [epFlat.toArray, capList.toArray], cleanRest, []⟩
            ⟨envP.set vLen k, [epFlat.toArray, capList.toArray], cr1, []⟩ 1 :=
          .readIn _ (by simp [cleanRest, cr1, List.append_assoc]) (by omega)
        obtain ⟨rfl, _⟩ := Exec.deterministic t1 c1
        have c2 : Exec [] W (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
            ⟨envP.set vLen k, [epFlat.toArray, capList.toArray], cr1, []⟩
            ⟨(envP.set vLen k).set vLen2 (k + k), [epFlat.toArray, capList.toArray], cr1, []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, Env.set, show k < W by omega, show k + k < W by omega])
        obtain ⟨rfl, _⟩ := Exec.deterministic t2 c2
        have c3 : Exec [] W (.alloc vComA (.var vLen2) (.lit 0))
            ⟨(envP.set vLen k).set vLen2 (k + k), [epFlat.toArray, capList.toArray], cr1, []⟩
            ⟨((envP.set vLen k).set vLen2 (k + k)).set vComA 2,
              [epFlat.toArray, capList.toArray] ++ [Array.replicate (k + k) 0], cr1, []⟩ (k + k + 1) :=
          .alloc _ (by simp [evalExpr, Env.set, show k + k < W by omega])
            (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
        obtain ⟨rfl, _⟩ := Exec.deterministic t3 c3
        have hcom2 : stP.env vComA = 2 := by
          have hp := exec_preserves_var h (x := vComA) (by decide)
          dsimp only at hp; rw [hp]; simp [Env.set]
        cases h with | seq t4 h => cases h with | seq t5 h => cases h with | seq t6 h =>
        have hhRest := exec_heap_const h (by decide)
        have hpairLen : pairFlat.length = 2 * k := flat2_len k s t
        have hsVals : ∀ i, s i < W := fun i => hPrVals (s i) (by
          dsimp only [pairFlat]; rw [List.mem_flatten]
          exact ⟨[s i, t i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        have htVals : ∀ i, t i < W := fun i => hPrVals (t i) (by
          dsimp only [pairFlat]; rw [List.mem_flatten]
          exact ⟨[s i, t i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
        have hsz0 : (Array.replicate (k + k) 0).size = 2 * k := by simp; omega
        obtain ⟨arr1, e1, hsz1, c4, harr1, _, _, he1_pres⟩ := readStrideLoop_exec
          (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 2) (off := 0) (k := k)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) h1W (by omega) (by omega) (by omega)
          (b := 2) (arr := Array.replicate (k + k) 0) (f := s)
          (rest := (k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen])
          (st := ⟨(((envP.set vLen k).set vLen2 (k + k)).set vComA 2),
            [epFlat.toArray, capList.toArray] ++ [Array.replicate (k + k) 0],
            cr1, []⟩)
          (by simp) (by omega) (by simp) (by simp) hsz0 rfl hsVals
        have hhp1 : ([epFlat.toArray, capList.toArray] ++ [Array.replicate (k + k) 0]).set 2 arr1 =
            [epFlat.toArray, capList.toArray, arr1] := rfl
        rw [hhp1] at c4
        obtain ⟨rfl, _⟩ := Exec.deterministic t4 c4
        have c5 : Exec [] W (.readIn vLen)
            ⟨e1, [epFlat.toArray, capList.toArray, arr1], (k :: List.ofFn t) ++ [epsSgn, epsNum, epsDen], []⟩
            ⟨e1.set vLen k, [epFlat.toArray, capList.toArray, arr1], List.ofFn t ++ [epsSgn, epsNum, epsDen], []⟩ 1 :=
          .readIn _ rfl (by omega)
        obtain ⟨rfl, _⟩ := Exec.deterministic t5 c5
        obtain ⟨arr2, e2, hsz2, c6, harr2, _, _, _⟩ := readStrideLoop_exec
          (W := W) (arrV := vComA) (lenV := vLen) (idxV := vIdx) (tmpV := vTmp) (stride := 2) (off := 1) (k := k)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) h1W (by omega) (by omega) (by omega)
          (b := 2) (arr := arr1) (f := t) (rest := [epsSgn, epsNum, epsDen])
          (st := ⟨e1.set vLen k, [epFlat.toArray, capList.toArray, arr1],
            List.ofFn t ++ [epsSgn, epsNum, epsDen], []⟩)
          (by simp [he1_pres vComA (by decide) (by decide)]) (by omega) (by simp) (by simp) hsz1 rfl htVals
        have hhp2 : [epFlat.toArray, capList.toArray, arr1].set 2 arr2 = [epFlat.toArray, capList.toArray, arr2] := rfl
        rw [hhp2] at c6
        obtain ⟨rfl, _⟩ := Exec.deterministic t6 c6
        have harr2_eq : arr2 = pairFlat.toArray := by
          apply Array.ext (by simp [hsz2, hpairLen])
          intro j hj1 hj2
          have hj : j < 2 * k := by omega
          rw [harr2 j hj, harr1 j hj]; simp only [List.getElem_toArray]
          rw [flat2_getElem s t j hj]
          have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [h0]
          · simp [h1]
        have hin0 : stP.inStream = [] := by
          cases h with | seq a7 h => cases h with | seq a8 h => cases h with | seq a9 a10 =>
          cases a7
          cases a8 with | readIn _ h8 _ => cases a9 with | readIn _ h9 _ => cases a10 with | readIn _ h10 _ =>
          simp only [List.cons.injEq] at h8; obtain ⟨_, rfl⟩ := h8
          simp only [List.cons.injEq] at h9; obtain ⟨_, rfl⟩ := h9
          simp only [List.cons.injEq] at h10; exact h10.2.symm
        rw [hhRest, harr2_eq]; exact ⟨hcom2, rfl, rfl, hin0⟩
      have hParseMV : (Stmt.seq parseGraphCapStmt tailCleanMultiStmt).maxVar ≤ 35 := (le_max_left _ _).trans hmvClean
      have hstP_ge : ∀ z, 35 ≤ z → stP.env z = 0 := fun z hz =>
        exec_preserves_ge (.seq hPref hTail) z (hParseMV.trans hz) rfl
      cases hBody with
      | seq hb1 hBody2 =>
        cases hBody2 with
        | seq hb2 hb3 =>
          rename_i stB1 kB1 stB2 kB2 kB3
          have hstB2_hp : stB2.heap = stP.heap :=
            (exec_heap_const hb2 (by decide)).trans (exec_heap_const hb1 (by decide))
          have hstB2_out : stB2.outStream = [] :=
            (exec_outStream_const hb2 (by decide)).trans ((exec_outStream_const hb1 (by decide)).trans hstP_out)
          have hstB2_ge : ∀ z, 35 ≤ z → stB2.env z = 0 := fun z hz =>
            (exec_preserves_ge hb2 z ((by decide : _ ≤ 35).trans hz) rfl).trans
              ((exec_preserves_ge hb1 z ((by decide : _ ≤ 35).trans hz) rfl).trans (hstP_ge z hz))
          have hstB2_M : stB2.env vM = m :=
            (exec_preserves_var hb2 (x := vM) (by decide)).trans ((exec_preserves_var hb1 (x := vM) (by decide)).trans hstP_M)
          have hstB2_K : stB2.env vK = k :=
            (exec_preserves_var hb2 (x := vK) (by decide)).trans ((exec_preserves_var hb1 (x := vK) (by decide)).trans hstP_K)
          have hstB2_Ep : stB2.env vEpA = 0 :=
            (exec_preserves_var hb2 (x := vEpA) (by decide)).trans ((exec_preserves_var hb1 (x := vEpA) (by decide)).trans hstP_Ep)
          have hstB2_Com : stB2.env vComA = 2 :=
            (exec_preserves_var hb2 (x := vComA) (by decide)).trans ((exec_preserves_var hb1 (x := vComA) (by decide)).trans hstP_heap_com.1)
          cases hb3 with
          | ifTrue hc3 hne3 hValExec =>
            rename_i kVal
            rw [emitMultiValidStmt_eq] at hValExec
            cases hValExec with
            | seq hv1 hv2345 =>
              cases hv2345 with
              | seq hv2 hv345 =>
                cases hv345 with
                | seq hv3 hv45 =>
                  cases hv45 with
                  | seq hv4 hv5 =>
                    rename_i stV1 kV1 stV2 kV2 stV3 kV3 stV4 kV4 kV5
                    cases hv4 with
                    | writeOut _ heBits =>
                      rename_i bVal
                      have hstV3_hp : stV3.heap = stP.heap :=
                        (exec_heap_const hv3 (noHeapWrite_computeBits bits)).trans
                          ((exec_heap_const hv2 (by decide)).trans ((exec_heap_const hv1 (by decide)).trans hstB2_hp))
                      have hstV3_out : stV3.outStream = [] :=
                        (exec_outStream_const hv3 (noWriteOut_computeBits bits)).trans
                          ((exec_outStream_const hv2 (by decide)).trans ((exec_outStream_const hv1 (by decide)).trans hstB2_out))
                      have hvalMV : (emitMultiValidStmt bits).maxVar ≤ 35 := by
                        have hbMV : (bodyMultiStmt bits).maxVar ≤ 35 := (le_max_right _ _).trans hmvClean
                        simp only [bodyMultiStmt, Stmt.maxVar, max_le_iff] at hbMV
                        exact hbMV.2.2.2.1
                      rw [emitMultiValidStmt_eq] at hvalMV
                      simp only [Stmt.maxVar, max_le_iff] at hvalMV
                      have hv2_mv : (Stmt.setVar 34 (.bin .add
                          (.bin .add (.bin .add (.bin .add (.var 0) (.bin .mul (.lit 4) (.var 1)))
                            (.bin .mul (.lit 2) (.var 2))) (.lit 11))
                          (.bin .add (.var 32) (.var 31)))).maxVar ≤ 35 := by decide
                      have hstV3_ge : ∀ z, 35 ≤ z → stV3.env z = 0 := fun z hz =>
                        (exec_preserves_ge hv3 z (hvalMV.2.2.1.trans hz) rfl).trans
                          ((exec_preserves_ge hv2 z (hv2_mv.trans hz) rfl).trans
                            ((exec_preserves_ge hv1 z (hvalMV.1.trans hz) rfl).trans (hstB2_ge z hz)))
                      have hstV3_M : stV3.env vM = m :=
                        (exec_preserves_var hv3 (noWriteVar_computeBits bits 1 (Or.inl rfl))).trans
                          ((exec_preserves_var hv2 (x := vM) (by decide)).trans ((exec_preserves_var hv1 (x := vM) (by decide)).trans hstB2_M))
                      have hstV3_K : stV3.env vK = k :=
                        (exec_preserves_var hv3 (noWriteVar_computeBits bits 2 (Or.inr (Or.inl rfl)))).trans
                          ((exec_preserves_var hv2 (x := vK) (by decide)).trans ((exec_preserves_var hv1 (x := vK) (by decide)).trans hstB2_K))
                      have hstV3_Ep : stV3.env vEpA = 0 :=
                        (exec_preserves_var hv3 (noWriteVar_computeBits bits 7 (Or.inr (Or.inr (Or.inl rfl))))).trans
                          ((exec_preserves_var hv2 (x := vEpA) (by decide)).trans ((exec_preserves_var hv1 (x := vEpA) (by decide)).trans hstB2_Ep))
                      have hstV3_Com : stV3.env vComA = 2 :=
                        (exec_preserves_var hv3 (noWriteVar_computeBits bits 9 (Or.inr (Or.inr (Or.inr rfl))))).trans
                          ((exec_preserves_var hv2 (x := vComA) (by decide)).trans ((exec_preserves_var hv1 (x := vComA) (by decide)).trans hstB2_Com))
                      obtain ⟨prod5, hprod5, hrep5⟩ := exec_outStream_replace hv5
                      have hfin_eq : [bVal] ++ prod5 =
                          [multiBitsOf bits x'] ++ Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') := by
                        have h1 := hprod5.symm.trans hFinOut
                        simp only [hstV3_out, List.nil_append] at h1
                        exact h1
                      have hbits_eq : bVal = multiBitsOf bits x' := (List.cons.inj hfin_eq).1
                      have hprod5_eq : prod5 = Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') := (List.cons.inj hfin_eq).2
                      have hval_true : isValidMulti x' = true := by
                        cases hv5 with | seq w4 h => cases h with | seq w1 h =>
                          cases w4 with | writeOut _ he4 => cases w1 with | writeOut _ he1 =>
                          change evalExpr W _ _ = _ at he4 he1
                          simp only [evalExpr, show 4 < W by omega, h1W, ↓reduceIte, Option.some.injEq] at he4 he1
                          subst he4; subst he1
                          obtain ⟨pr, hpr, _⟩ := exec_outStream_replace h
                          have h1 := hpr.symm.trans hFinOut
                          simp only [hstV3_out, List.nil_append, List.cons_append] at h1
                          have h1' : [bVal, 4, 1] ++ pr =
                              [multiBitsOf bits x'] ++ (Code.encode (Value := ℕ) (multiMetaOf x') ++ Code.encode (Value := ℕ) (multiInnerInOf x')) := by
                            simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
                            exact h1
                          by_contra hnv
                          have hnv' : isValidMulti x' = false := Bool.eq_false_iff.mpr hnv
                          have hm0 : multiMetaOf x' = [0, 0, 0, 0] := by unfold multiMetaOf; rw [hnv']; rfl
                          rw [hm0, code_list_nat] at h1'
                          simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1'
                          have := (List.cons.inj (List.cons.inj (List.cons.inj h1').2).2).1
                          omega
                      have hEuniv : G.edgeSet = Set.univ := by
                        have hall := hval_true; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
                        exact hall.2.1
                      have heCard_eq : eCard = m := by
                        dsimp only [eCard]
                        have h1 : G.edgeSet.toFinite.toFinset = Finset.univ := (by ext e; simp [hEuniv])
                        rw [h1, Finset.card_univ, Fintype.card_fin]
                      have hEpLen : epFlat.length = 2 * m := by
                        dsimp only [epFlat]; rw [List.length_flatten, List.map_map]
                        have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
                          rw [Finset.length_sort]; refine Eq.trans ?_ heCard_eq; dsimp only [eCard]
                          refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
                            (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
                        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
                            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
                          apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
                        rw [hc, List.sum_replicate, smul_eq_mul]; omega
                      have hPrLen : pairFlat.length = 2 * k := flat2_len k s t
                      have hstV3_in : stV3.inStream = [] := by
                        have hnoRead : ∀ {s : Stmt} {st₀ st₁ k}, Exec [] W s st₀ st₁ k → st₀.inStream = [] → st₁.inStream = [] := by
                          intro s st₀ st₁ k he h0
                          obtain ⟨c, hc, _⟩ := exec_inStream_suffix he
                          rw [h0] at hc; exact (List.append_eq_nil_iff.mp hc.symm).2
                        have hB20 : stB2.inStream = [] := hnoRead hb2 (hnoRead hb1 hstP_heap_com.2.2.2)
                        exact hnoRead hv3 (hnoRead hv2 (hnoRead hv1 hB20))
                      have hstV3_eq : { stV3 with outStream := stV3.outStream ++ [bVal] } =
                          ⟨stV3.env, stV3.heap, [], [bVal]⟩ := by
                        cases stV3; simp_all
                      obtain ⟨kEx, sEx, hkEx⟩ := emitExtraMetaStmt_exec (W := W) (m := m) (k := k)
                        (epFlat := epFlat) (pairFlat := pairFlat) (env := stV3.env) (hp := stV3.heap)
                        (pref := [bVal]) h1W (by omega) hEpLen hPrLen hEpVals hPrVals
                        hstV3_M hstV3_K hstV3_Ep hstV3_Com
                        (hstV3_hp ▸ hstP_heap_com.2.1) (hstV3_hp ▸ hstP_heap_com.2.2.1)
                        (hstV3_ge 35 (by decide)) (hstV3_ge 36 (by decide)) (hstV3_ge 37 (by decide))
                      have hsinks_eq : (List.ofFn fun i : Fin k => pairFlat[2 * i.val + 1]'(by rw [hPrLen]; omega)) = List.ofFn t := by
                        apply List.ext_getElem (by simp) (fun i hi1 _ => by
                          simp only [List.length_ofFn] at hi1
                          simp only [List.getElem_ofFn]
                          have hget := flat2_getElem s t (2 * i + 1) (by omega)
                          have hmod : (2 * i + 1) % 2 = 1 := by omega
                          have hdiv : (2 * i + 1) / 2 = i := by omega
                          simpa [pairFlat, hmod, hdiv] using hget)
                      have hextra_eq : epFlat ++ (List.ofFn fun i : Fin k => pairFlat[2 * i.val + 1]'(by rw [hPrLen]; omega)) =
                          multiExtraMetaOf x' := by
                        rw [hsinks_eq]; unfold multiExtraMetaOf; rw [if_pos hval_true]
                        dsimp only [x', x, toMultiInput, epFlat]
                      rw [hextra_eq] at sEx
                      have hv5' := hrep5 ([bVal] ++ Code.encode (Value := ℕ) (multiExtraMetaOf x'))
                      have hstV3_eq2 : { { stV3 with outStream := stV3.outStream ++ [bVal] } with
                          outStream := [bVal] ++ Code.encode (Value := ℕ) (multiExtraMetaOf x') } =
                          ⟨stV3.env, stV3.heap, [], [bVal] ++ Code.encode (Value := ℕ) (multiExtraMetaOf x')⟩ := by
                        cases stV3; simp_all
                      rw [hstV3_eq2] at hv5'
                      have hWriteBits : Exec [] W (.writeOut (.var 29)) stV3 ⟨stV3.env, stV3.heap, [], [bVal]⟩ 1 := by
                        rw [← hstV3_eq]; exact .writeOut stV3 heBits
                      have hFull : Exec (preCleanMultiPosProg bits).procs W (preCleanMultiPosProg bits).main
                          ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
                          { stFinal with outStream := [bVal] ++ Code.encode (Value := ℕ) (multiExtraMetaOf x') ++ prod5 }
                          _ :=
                        .seq (.seq hPref hTail) (.seq hb1 (.seq hb2 (.ifTrue hc3 hne3
                          (.seq hv1 (.seq hv2 (.seq hv3 (.seq hWriteBits (.seq sEx hv5'))))))))
                      refine ⟨_, _, hFull, ?_, hFinIn, ?_⟩
                      · have h2mk : 8 * m + 6 * k + 12 ≤ 15 * ((Code.encode (Value := ℕ) x).length + 1) := by
                          rw [hcode]; simp only [pref, cleanRest, List.length_append, List.length_cons, List.length_nil,
                            List.length_ofFn, hEpLen]; omega
                        have hmul : (110 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
                            (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) =
                            (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
                              (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) +
                            15 * ((Code.encode (Value := ℕ) x).length +
                              (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
                        dsimp only [x'] at *; omega
                      · rw [hbits_eq, hprod5_eq]
                        change [multiBitsOf bits x'] ++ Code.encode (Value := ℕ) (multiExtraMetaOf x') ++
                            Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') =
                          [multiBitsOf bits x'] ++ (Code.encode (Value := ℕ) (multiExtraMetaOf x') ++
                            Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x'))
                        rw [List.append_assoc]
          | ifFalse hc3 hInvExec =>
            rename_i kInv
            rw [emitMultiInvalidStmt_eq] at hInvExec
            cases hInvExec with
            | seq hw0 hInvTail =>
              rename_i stI0 kI0 kInvTail
              cases hw0 with
              | writeOut _ he0 =>
                rename_i z0
                have hz0 : z0 = 0 := by simp [evalExpr, show 0 < W by omega] at he0; exact he0.2.symm
                subst hz0
                obtain ⟨prodI, hprodI, hrepI⟩ := exec_outStream_replace hInvTail
                have hfin_eq : [0] ++ prodI =
                    [multiBitsOf bits x'] ++ Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') := by
                  have h1 := hprodI.symm.trans hFinOut
                  simp only [hstB2_out, List.nil_append] at h1
                  exact h1
                have hbits0 : 0 = multiBitsOf bits x' := (List.cons.inj hfin_eq).1
                have hprodI_eq : prodI = Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') := (List.cons.inj hfin_eq).2
                have hval_false : isValidMulti x' = false := by
                  cases hInvTail with | seq w4 h => cases h with | seq w0' h =>
                    cases w4 with | writeOut _ he4 => cases w0' with | writeOut _ he0' =>
                    change evalExpr W _ _ = _ at he4 he0'
                    simp only [evalExpr, show 4 < W by omega, show 0 < W by omega, ↓reduceIte, Option.some.injEq] at he4 he0'
                    subst he4; subst he0'
                    obtain ⟨pr, hpr, _⟩ := exec_outStream_replace h
                    have h1 := hpr.symm.trans hFinOut
                    simp only [hstB2_out, List.nil_append, List.cons_append] at h1
                    have h1' : [0, 4, 0] ++ pr =
                        [multiBitsOf bits x'] ++ (Code.encode (Value := ℕ) (multiMetaOf x') ++ Code.encode (Value := ℕ) (multiInnerInOf x')) := by
                      simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
                      exact h1
                    by_contra hv
                    have hv' : isValidMulti x' = true := Bool.eq_true_of_not_eq_false hv
                    have hm1 : multiMetaOf x' = [1, k, m, multiMaxVal x'] := by unfold multiMetaOf; rw [hv']; rfl
                    rw [hm1, code_list_nat] at h1'
                    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at h1'
                    have := (List.cons.inj (List.cons.inj (List.cons.inj h1').2).2).1
                    omega
                have hextra0 : multiExtraMetaOf x' = [] := by unfold multiExtraMetaOf; simp [hval_false]
                have hw0a : Exec [] W (.writeOut (.lit 0)) stB2 { stB2 with outStream := [0] } 1 := by
                  have h := Exec.writeOut (procs := []) (W := W) (valE := .lit 0) (v := 0) stB2 (by simp [evalExpr, show 0 < W by omega])
                  simpa [hstB2_out] using h
                have hw0b : Exec [] W (.writeOut (.lit 0)) { stB2 with outStream := [0] } { stB2 with outStream := [0, 0] } 1 := by
                  have h := Exec.writeOut (procs := []) (W := W) (valE := .lit 0) (v := 0) { stB2 with outStream := [0] }
                    (by simp [evalExpr, show 0 < W by omega])
                  simpa using h
                have hInvTail' : Exec [] W emitMultiInvalidTail { stB2 with outStream := [0, 0] }
                    { stFinal with outStream := [0, 0] ++ prodI } kInvTail :=
                  hrepI [0, 0]
                have hFull : Exec (preCleanMultiPosProg bits).procs W (preCleanMultiPosProg bits).main
                    ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
                    { stFinal with outStream := [0, 0] ++ prodI }
                    _ :=
                  .seq (.seq hPref hTail) (.seq hb1 (.seq hb2 (.ifFalse hc3 (.seq hw0a (.seq hw0b hInvTail')))))
                refine ⟨_, _, hFull, ?_, hFinIn, ?_⟩
                · have hmul : (110 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
                      (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) =
                      (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
                        (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) +
                      15 * ((Code.encode (Value := ℕ) x).length +
                        (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1) := by ring
                  dsimp only [x'] at *; omega
                · rw [← hbits0, hprodI_eq, hextra0]
                  change [0, 0] ++ Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x') =
                    [0] ++ (Code.encode (Value := ℕ) ([] : List ℕ) ++ Code.encode (Value := ℕ) (multiMetaOf x', multiInnerInOf x'))
                  rw [code_list_nat]; rfl

/-! ## 6. Public theorem bridges `minCongestionFlowBridge` and `maxMultiflowBridge` -/

set_option maxHeartbeats 1600000 in
theorem minCongestionFlowBridge
    (spec : IOSpec MinCongestionInput (Option (Σ k m, Fin k → Fin m → ℚ)))
    (hspec : ∀ (x : MinCongestionInput) output,
      let ⟨n, m, k, G, cap, s, t, d, ε⟩ := x
      (G.IsFull → 0 < k → 0 < ε → ε ≤ 1 → (∀ e, 0 < cap e) → (∀ i, 0 < d i) →
        ∀ (hs : ∀ i, s i < n) (ht : ∀ i, t i < n), (∀ i, s i ≠ t i) →
          (output = none ∧ ¬ ∃ g : Fin k → Fin m → ℚ,
            (∀ i (e : G.edgeSet), 0 ≤ g i e) ∧
            ∀ i v, G.netIn (fun e => g i e) v =
              (Pi.single (M := fun _ => ℚ) (⟨t i, ht i⟩ : Fin n) (d i : ℚ) -
                Pi.single (M := fun _ => ℚ) (⟨s i, hs i⟩ : Fin n) (d i : ℚ)) v) ∨
          ∃ f : Fin k → Fin m → ℚ, output = some ⟨k, m, f⟩ ∧
            ((∀ i (e : G.edgeSet), 0 ≤ f i e) ∧
              ∀ i v, G.netIn (fun e => f i e) v =
                (Pi.single (M := fun _ => ℚ) (⟨t i, ht i⟩ : Fin n) (d i : ℚ) -
                  Pi.single (M := fun _ => ℚ) (⟨s i, hs i⟩ : Fin n) (d i : ℚ)) v) ∧
            ∀ g : Fin k → Fin m → ℚ,
              ((∀ i (e : G.edgeSet), 0 ≤ g i e) ∧
                ∀ i v, G.netIn (fun e => g i e) v =
                  (Pi.single (M := fun _ => ℚ) (⟨t i, ht i⟩ : Fin n) (d i : ℚ) -
                    Pi.single (M := fun _ => ℚ) (⟨s i, hs i⟩ : Fin n) (d i : ℚ)) v) →
              congestion' G (fun e => (cap e : ℚ)) f ≤
                (1 + ε) * congestion' G (fun e => (cap e : ℚ)) g) →
      spec.valid x output) :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, k, _, cap, _, _, d, ε⟩ =>
        let U := max (⨆ e, cap e) (⨆ i, d i)
        (K * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ b : ℕ)) := by
  classical
  let a : ℕ := 1
  obtain ⟨time, bits, B, run, pSol, solBudget, ⟨solCert⟩, hle, hfail, hcorr, hbud⟩ :=
    BlockFlow.Word.Applications.Multi.tKCommodityPair a
  let wrappedCert := Certificate.wrapPadMeta solCert
  obtain ⟨COut, dOut, hOutBound⟩ := cert_output_poly solCert
  let dTot := max time.degree bits.degree + 2
  let logU : MinCongestionInput → ℕ := fun ⟨n, m, k, _, cap, _, _, d, ε⟩ =>
    Nat.log 2 ((k + 1) * (n + m + 1) + max (sSup (Set.range cap)) (sSup (Set.range d)) + ε.den + 2) + 1
  let budget : MinCongestionInput → ℕ := fun x =>
    let ⟨n, m, k, _, _, _, _, _, ε⟩ := x
    ((k + 1) * (n + m + 1)) * (ε.den / ε.num.toNat + 1) * (logU x) ^ dTot
  let WPost : MinCongestionInput → ℕ := fun x =>
    (COut * (inputMetric (pairInnerInOf (toPairInput x), List.replicate (pairBitsOf bits (toPairInput x)) 1) + 2) ^ dOut +
      12 * (inputMetric x + 2) ^ 3 + 40) ^ 2 + 10
  have hWPost1 : ∀ x, 1 ≤ WPost x := fun _ => by dsimp only [WPost]; omega
  have hWPostBound : ∀ x (b : Fin (pairBitsOf bits (toPairInput x)) → Fin 2),
      (inputMetric (padMeta (pairMetaOf (toPairInput x)),
        run (pairInnerInOf (toPairInput x), List.ofFn fun i => (b i).val)) + 2) ^ 2 + 10 < WPost x := by
    intro x b
    let x' := toPairInput x
    let bitsL : List ℕ := List.ofFn fun i => (b i).val
    have hOut := (hOutBound (pairInnerInOf x', bitsL)).trans
      (Nat.mul_le_mul_left COut (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_bits_le_replicate b) 2) dOut))
    have hMeta : inputMetric (padMeta (pairMetaOf x')) ≤ 12 * (inputMetric x + 2) ^ 3 + 30 := by
      have hm_le : inputMetric x' ≤ inputMetric x := inputMetric_toPairInput_le x
      unfold pairMetaOf; split_ifs with hv
      · rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
        let comm : Fin k → ℕ × ℕ × ℕ := fun i => (s i, t i, d i)
        have hm_le' : inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) ≤
            inputMetric (⟨n, m, k, G, cap, s, t, d, eps⟩ : MinCongestionInput) := hm_le
        have hm1 : k ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
        have hm2 : m ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
        have hm3 : pairMaxVal ⟨n, m, k, G, cap, comm, eps⟩ ≤ 10 * inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) + 20 := by
          have hn : n ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
          have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := le_inputMetric _ (by rw [code_pairInput]; simp)
          have hMle : pairMaxM cap comm ≤ inputMetric (⟨n, m, k, G, cap, comm, eps⟩ : PairInput) := by
            unfold pairMaxM
            refine max_le (sSup_range_le _ fun e => le_inputMetric _ (by
              rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
              left; left; right; right; exact List.mem_map_of_mem (by simp)))
              (sSup_range_le _ fun i => le_inputMetric _ (by
                rw [code_pairInput]; simp only [List.mem_append, List.mem_cons]
                left; right; right; rw [List.mem_flatten]
                exact ⟨[(comm i).1, (comm i).2.1, (comm i).2.2], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩))
          dsimp only [pairMaxVal]; omega
        exact padMeta_metric_le (M := inputMetric (⟨n, m, k, G, cap, s, t, d, eps⟩ : MinCongestionInput))
          (hm1.trans hm_le') (hm2.trans hm_le') (hm3.trans (by omega))
      · exact padMeta_zero_metric_le.trans (by omega)
    have hPair := metric_pair_le_add (padMeta (pairMetaOf x')) (run (pairInnerInOf x', bitsL))
    have hlt : inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', bitsL)) + 2 <
        COut * (inputMetric (pairInnerInOf x', List.replicate (pairBitsOf bits x') 1) + 2) ^ dOut +
        12 * (inputMetric x + 2) ^ 3 + 40 := by
      have hOut' : inputMetric (run (pairInnerInOf x', bitsL)) ≤
          COut * (inputMetric (pairInnerInOf x', List.replicate (pairBitsOf bits x') 1) + 2) ^ dOut := hOut
      omega
    have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    dsimp only [WPost, x', bitsL] at *; omega
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : MinCongestionInput,
      WPrePair bits (toPairInput x) + WPost x + pairBitsOf bits (toPairInput x) ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := WPrePair_poly bits
    have hPreClean : ∃ C1 d1 : ℕ, ∀ x : MinCongestionInput,
        WPrePair bits (toPairInput x) + pairBitsOf bits (toPairInput x) ≤ C1 * (inputMetric x + 2) ^ d1 :=
      ⟨C1, d1, fun x => (h1 (toPairInput x)).trans
        (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left (by have := inputMetric_toPairInput_le x; omega) d1))⟩
    refine WPost_poly_helper (fun x => WPrePair bits (toPairInput x)) (fun x => pairBitsOf bits (toPairInput x))
      (fun x => pairInnerInOf (toPairInput x)) COut dOut hPreClean ⟨25 + C1, max d1 3, fun x => ?_⟩
    let x' := toPairInput x
    have hm_le : inputMetric x' ≤ inputMetric x := inputMetric_toPairInput_le x
    have hb1 : pairBitsOf bits x' ≤ C1 * (inputMetric x + 2) ^ d1 :=
      ((Nat.le_add_left _ _).trans (h1 x')).trans
        (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left (by omega) d1))
    have hdims : (pairDataOf x').m ≤ inputMetric x + 2 ∧ (pairDataOf x').k ≤ inputMetric x + 2 := by
      have hm : x'.2.1 ≤ inputMetric x' := le_inputMetric x' (by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
      have hk : x'.2.2.1 ≤ inputMetric x' := le_inputMetric x' (by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; rw [code_pairInput]; simp)
      have hm' : x'.2.1 ≤ inputMetric x := hm.trans hm_le
      have hk' : x'.2.2.1 ≤ inputMetric x := hk.trans hm_le
      unfold pairDataOf; split_ifs
      · rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; dsimp only [x', toPairInput, mkPairData] at hm' hk' ⊢; omega
      · simp [KCommodityPairData.emptyData]
    have hsecL : (pairInnerInOf x').length = 11 + 4 * (pairDataOf x').m + 5 * (pairDataOf x').k :=
      code_pairSections_length (pairDataOf x')
    have hpow1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ max d1 3 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) ((show 1 ≤ 3 by decide).trans (le_max_right d1 3))
      simpa using this
    have hpow3 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_right d1 3)
    have hpowd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_left d1 3)
    have hC1 : C1 * (inputMetric x + 2) ^ d1 ≤ C1 * (inputMetric x + 2) ^ max d1 3 := Nat.mul_le_mul_left C1 hpowd1
    have hdist : (25 + C1) * (inputMetric x + 2) ^ max d1 3 =
        25 * (inputMetric x + 2) ^ max d1 3 + C1 * (inputMetric x + 2) ^ max d1 3 := by ring
    refine inputMetric_le_of_bounds _ ?_ ?_
    · change (Code.encode (Value := ℕ) (pairInnerInOf x') ++
        Code.encode (Value := ℕ) (List.replicate (pairBitsOf bits x') 1)).length ≤ _
      rw [List.length_append, code_list_nat, code_list_nat]; simp only [List.length_cons, List.length_replicate, hsecL]; omega
    · intro v hv
      change v ∈ Code.encode (Value := ℕ) (pairInnerInOf x') ++
        Code.encode (Value := ℕ) (List.replicate (pairBitsOf bits x') 1) at hv
      rw [List.mem_append, code_list_nat, code_list_nat] at hv
      simp only [List.mem_cons, List.mem_replicate] at hv
      rcases hv with (rfl | hv1) | (rfl | ⟨_, rfl⟩)
      · omega
      · have hmem1 := pairInnerInOf_mem_le x' hv1
        have h3 : (inputMetric x' + 2) ^ 3 ≤ (inputMetric x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      · simp only [List.length_replicate]; omega
      · omega
  obtain ⟨Cw, dw, hCw⟩ := hPrePostPoly
  let Clog := Nat.log 2 (2 * Cw + 2) + 2 * dw + 4
  let Kinv := solBudget (Code.encode (Value := ℕ) KCommodityPairData.emptyData.sections, []) + 80
  have hBoundAll : ∃ M : ℕ, ∀ x : MinCongestionInput,
      (∀ b : Fin (pairBitsOf bits (toPairInput x)) → Fin 2,
        solBudget (pairInnerInOf (toPairInput x), List.ofFn fun i => (b i).val) +
          padMetaBudget (pairMetaOf (toPairInput x)) ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + pairBitsOf bits (toPairInput x) +
        (if pairBitsOf bits (toPairInput x) = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨12000 * time.factor * 12 ^ time.degree + Kinv + 200, fun x => ?_⟩
    rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
    set x : MinCongestionInput := ⟨n, m, k, G, cap, s, t, d, eps⟩
    set x' : PairInput := toPairInput x
    set q : ℕ := eps.den / eps.num.toNat
    have hlog1 : 1 ≤ logU x := by dsimp only [logU]; omega
    have hbud1 : 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.pow_pos hlog1)
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 14 * ((k + 1) * (n + m + 1)) := by
      dsimp only [x]; rw [code_minCongestionInput]
      have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ G.vertexSet.toFinite.toFinset
      have heC : G.edgeSet.toFinite.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ G.edgeSet.toFinite.toFinset
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
        rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
        have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
          apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
        omega
      have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by simp [hcardSub]); intro i _ _; simp
        rw [hc, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
        List.length_ofFn, hcardSub, hepL]
      have h1 : n + 4 * m + 3 * k + 13 ≤ 14 * ((k + 1) * (n + m + 1)) := by nlinarith
      omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤ 14 * budget x := by
      have h1 : (k + 1) * (n + m + 1) ≤ budget x := by
        dsimp only [budget]
        exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlog1))
      omega
    by_cases hval : isValidPair x' = true
    · have hall := hval; simp only [isValidPair, x', x, toPairInput, decide_eq_true_eq] at hall
      obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hdem, hst⟩ := hall
      obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      set comm : Fin k → ℕ × ℕ × ℕ := fun i => (s i, t i, d i)
      set Mval := pairMaxM cap comm
      set Meff := max 1 Mval
      set U := Meff * eps.den
      set epsInt := eps.num.natAbs * Meff
      set B0 := (k + 1) * (n + m + 1) + Mval + eps.den + 2
      have hlogU_eq : logU x = Nat.log 2 B0 + 1 := rfl
      have hB0_2 : 2 ≤ B0 := Nat.le_add_left 2 _
      have hB0_knm : (k + 1) * (n + m + 1) ≤ B0 := by dsimp only [B0]; omega
      have hB0_M : Mval ≤ B0 := by dsimp only [B0]; omega
      have hB0_den : eps.den ≤ B0 := by dsimp only [B0]; omega
      have hMeff1 : 1 ≤ Meff := le_max_left 1 Mval
      have hMeff_B0 : Meff ≤ B0 := by dsimp only [Meff]; omega
      have hU_B0 : U ≤ B0 ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_B0 hB0_den
      have hq_eq : U / epsInt = q := div_eps_scaled_eq eps hePos Meff hMeff1
      have hB0_q : q + 1 ≤ B0 := by have hqle : q ≤ eps.den := Nat.div_le_self _ _; dsimp only [B0]; omega
      have hd_eq : pairDataOf x' = mkPairData cap comm eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
        unfold pairDataOf; rw [dif_pos hval]; rfl
      have hlinB0 : B0 ≤ B0 ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < B0 by omega) (show 1 ≤ 2 by decide); simpa using this
      have hclM : Nat.clog 2 (m + 2) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact log_poly_bound (by have hm : m + 2 ≤ (k + 1) * (n + m + 1) + 2 := by nlinarith
                                 clear * - hm hB0_knm hlinB0; omega) hB0_2
      have hpExp_le : (pairDataOf x').pExp ≤ 48 * (q + 1) * logU x := by
        rw [hd_eq]; dsimp only [KCommodityPairData.pExp, mkPairData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * (q + 1) * (12 * logU x) := Nat.mul_le_mul_left _ hclM
          _ = 48 * (q + 1) * logU x := by ring
      have hpExp_B0 : (pairDataOf x').pExp ≤ 8 * B0 ^ 2 := by
        rw [hd_eq]; dsimp only [KCommodityPairData.pExp, mkPairData]
        change 4 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hmB : m + 3 ≤ 2 * B0 := by
          have hm : m ≤ (k + 1) * (n + m + 1) := by nlinarith
          have hB0_3 : 3 ≤ B0 := by
            have : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
            dsimp only [B0]; omega
          omega
        calc 4 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 4 * B0 * (2 * B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hB0_q) (by clear * - hcl hmB; omega)
          _ = 8 * B0 ^ 2 := by ring
      have hR_le : PublicInput.R (pairInputOf x') ≤ 16 * B0 ^ 2 := by
        change (pairDataOf x').R ≤ _; unfold KCommodityPairData.R
        have hN_le : (pairDataOf x').N ≤ 2 * B0 ^ 2 := by
          rw [hd_eq]; dsimp only [KCommodityPairData.N, mkPairData]
          change 2 + k * n + k * m + U ≤ 2 * B0 ^ 2
          have h1 : k * n + k * m ≤ (k + 1) * (n + m + 1) := by nlinarith
          clear * - hB0_knm hU_B0 h1 hlinB0; omega
        clear * - hN_le hpExp_B0; omega
      have hlog_le : logScale (pairInputOf x') ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hclP : Nat.clog 2 (pairDataOf x').pExp + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hsz_le : PublicInput.size (pairInputOf x') ≤ 12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by
        change ((pairDataOf x').k * (pairDataOf x').n +
          (pairDataOf x').k * (pairDataOf x').m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x').pExp + 4)) +
          (pairDataOf x').m * (1 + (Nat.clog 2 (pairDataOf x').pExp + 4)) + 1) * (pairDataOf x').pExp *
          (Nat.sqrt (1 / 1) + 1) ≤ _
        have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
        have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
        have hkn : (pairDataOf x').k * (pairDataOf x').n ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have hkm : (pairDataOf x').k * (pairDataOf x').m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have hm1 : (pairDataOf x').m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkPairData]; nlinarith
        have h1s : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
        have hbr : (pairDataOf x').k * (pairDataOf x').n +
            (pairDataOf x').k * (pairDataOf x').m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (pairDataOf x').pExp + 4)) +
            (pairDataOf x').m * (1 + (Nat.clog 2 (pairDataOf x').pExp + 4)) + 1 ≤
            10 * ((k + 1) * (n + m + 1)) * (12 * logU x) := by
          rw [hsq1, mul_one]; clear * - hkn hkm hm1 h1s hclP hlog1; nlinarith
        rw [hsq11]
        calc _ ≤ (10 * ((k + 1) * (n + m + 1)) * (12 * logU x)) * (48 * (q + 1) * logU x) * 2 :=
              Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hpExp_le)
          _ = 11520 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have htime_le : time.eval (pairInputOf x') ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
        unfold Budget.eval
        have hpow : (logScale (pairInputOf x')) ^ time.degree ≤ 12 ^ time.degree * (logU x) ^ time.degree := by
          calc _ ≤ (12 * logU x) ^ time.degree := Nat.pow_le_pow_left hlog_le _
            _ = _ := mul_pow _ _ _
        have hpow2 : (logU x) ^ 2 * (logU x) ^ time.degree ≤ (logU x) ^ dTot := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hlog1 (by dsimp only [dTot]; omega)
        calc time.factor * PublicInput.size (pairInputOf x') * (logScale (pairInputOf x')) ^ time.degree
            ≤ time.factor * (12000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2) *
              (12 ^ time.degree * (logU x) ^ time.degree) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpow
          _ = 12000 * time.factor * 12 ^ time.degree *
              (((k + 1) * (n + m + 1)) * (q + 1) * ((logU x) ^ 2 * (logU x) ^ time.degree)) := by ring
          _ ≤ 12000 * time.factor * 12 ^ time.degree * budget x :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      have hmaxV_B0 : pairMaxVal x' ≤ 12 * B0 := by
        dsimp only [pairMaxVal, x', x, toPairInput]
        have h1 : n + 4 * m + 3 * k + 11 ≤ 11 * ((k + 1) * (n + m + 1)) := by nlinarith
        dsimp only [B0, Mval, comm] at *; omega
      have hlogIn : TDMachine.logInputSize x ≤ 12 * logU x := by
        rw [hlogU_eq]
        have hm := (inputMetric_le_toPairInput x).trans (Nat.add_le_add_right (pairInput_metric_le_maxVal x' hval) 2)
        exact logInput_bound x hB0_2 (by omega)
      have hlogMV : Nat.log 2 (pairMaxVal x') + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound (by omega) hB0_2)
      have hbl_eq : pairBitsOf bits x' = bits.eval (pairInputOf x') := by unfold pairBitsOf; rw [if_pos hval]
      have hpadB : padMetaBudget (pairMetaOf x') ≤ 140 * budget x := by
        have hm1 : pairMetaOf x' = [1, k, m, pairMaxVal x'] := by unfold pairMetaOf; rw [if_pos hval]; rfl
        rw [hm1]; simp only [padMetaBudget, padMetaLen, padMetaLog, List.length_cons, List.length_nil]
        have hkm1 : (k + 1) * (m + 1) ≤ (k + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hlogD : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        have hprod : (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x') + 1) ≤ 12 * budget x := by
          calc (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x') + 1)
              ≤ ((k + 1) * (n + m + 1)) * (12 * logU x) := Nat.mul_le_mul hkm1 hlogMV
            _ = 12 * (((k + 1) * (n + m + 1)) * logU x) := by ring
            _ ≤ 12 * (((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ dTot) := by
                refine Nat.mul_le_mul_left 12 ?_
                calc ((k + 1) * (n + m + 1)) * logU x
                    ≤ ((k + 1) * (n + m + 1) * (q + 1)) * logU x :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
                  _ ≤ _ := Nat.mul_le_mul_left _ hlogD
        have hlogB : Nat.log 2 (pairMaxVal x') ≤ 12 * budget x := by
          have h1 : (Nat.log 2 (pairMaxVal x') + 1) ≤ (k + 1) * (m + 1) * (Nat.log 2 (pairMaxVal x') + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          omega
        omega
      have hlogU_b : logU x ≤ budget x := by
        dsimp only [budget]
        have h1 : 1 ≤ ((k + 1) * (n + m + 1)) * (q + 1) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        let t : Trial KCommodityPairInput bits.eval := ⟨pairInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
        have hdata : (pairInnerInOf x', List.ofFn fun i => (b i).val) =
            (Code.encode (Value := ℕ) (PublicInput.encode t.input), (List.ofFn t.bits).map Fin.val) := by
          refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, t]); intro i _ _; simp [t]
        rw [hdata]; have hb1 := (hbud t).trans htime_le; omega
      · have hbl_le : pairBitsOf bits x' ≤ 12000 * time.factor * 12 ^ time.degree * budget x := by
          rw [hbl_eq]; exact (hle (pairInputOf x')).trans htime_le
        have hif : (if pairBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) ≤ 12 * budget x := by
          split_ifs <;> omega
        omega
    · have hb0 : pairBitsOf bits x' = 0 := by unfold pairBitsOf; rw [if_neg hval]
      have hm0 : pairMetaOf x' = [0, 0, 0, 0] := by unfold pairMetaOf; rw [if_neg hval]
      have hpad0 : padMetaBudget (pairMetaOf x') = 56 := by rw [hm0]; rfl
      have hin0 : pairInnerInOf x' = Code.encode (Value := ℕ) KCommodityPairData.emptyData.sections := by
        unfold pairInnerInOf pairDataOf; rw [dif_neg hval]
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hbud1
      have hM1 : (12000 * time.factor * 12 ^ time.degree + Kinv + 200) * budget x =
          12000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 200 * budget x := by ring
      constructor
      · intro b
        have hbits0 : (List.ofFn fun i : Fin (pairBitsOf bits x') => (b i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hb0]
        rw [hin0, hbits0, hpad0]; dsimp only [Kinv] at hKinv_b hM1 ⊢; omega
      · rw [hb0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hBoundAll
  let bad : ∀ x : MinCongestionInput, (Fin (pairBitsOf bits (toPairInput x)) → Fin 2) → Prop := fun x b =>
    postPairOut (padMeta (pairMetaOf (toPairInput x)),
      run (pairInnerInOf (toPairInput x), List.ofFn fun i => (b i).val)) = none
  obtain ⟨C, hLV⟩ := solvableLasVegas_of_certificate
    (preCleanPairProg bits) postPairProg (preCleanPairProg_wf bits) postPairProg_wf
    (fun x => pairBitsOf bits (toPairInput x))
    (fun x => (pairMetaOf (toPairInput x), pairInnerInOf (toPairInput x)))
    (fun z => (padMeta z.1.1, run (z.1.2, z.2))) postPairOut
    (fun x => WPrePair bits (toPairInput x))
    (fun x => (95 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if pairBitsOf bits (toPairInput x) = 0 then 0 else TDMachine.logInputSize x) + 1))
    (95 + 10 * bits.degree)
    (fun x => by unfold WPrePair; omega)
    (fun _ => le_rfl)
    (preCleanPairProg_exec bits)
    wrappedCert
    WPost (30 + 30 * (Clog + 2 * dw)) hWPost1
    (fun x b =>
      postPairProg_exec (padMeta (pairMetaOf (toPairInput x))) _ (Clog := Clog + 2 * dw)
        (by
          let x' := toPairInput x
          by_cases hv : isValidPair x' = true
          · refine ⟨1, x'.2.2.1, x'.2.1, pairMaxVal x',
              List.replicate (padMetaLen [1, x'.2.2.1, x'.2.1, pairMaxVal x']) 0,
              by unfold pairMetaOf; rw [if_pos hv]; rfl, Or.inr rfl, fun _ => ?_⟩
            rw [List.length_replicate]; dsimp only [padMetaLen]
            have hltW : inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2 < WPost x := by
              have h1 := hWPostBound x b
              have h2 : inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2 ≤
                  (inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2) ^ 2 :=
                Nat.le_self_pow (by decide : 2 ≠ 0) _
              dsimp only [x'] at h2 ⊢
              omega
            have hltC : inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2 <
                Cw * (inputMetric x + 2) ^ dw :=
              lt_of_lt_of_le hltW ((by omega : WPost x ≤ WPrePair bits x' + WPost x + pairBitsOf bits x').trans (hCw x))
            have hxm : inputMetric x ≤ pairMaxVal x' + 2 :=
              (inputMetric_le_toPairInput x).trans (Nat.add_le_add_right (pairInput_metric_le_maxVal x' hv) 2)
            have hmv_ge : 1 ≤ pairMaxVal x' := by rcases x with ⟨_,_,_,_,_,_,_,_,_⟩; dsimp only [x', toPairInput, pairMaxVal]; omega
            have hpow2 : (inputMetric x + 2) ^ dw ≤ (2 * (pairMaxVal x' + 2)) ^ dw :=
              Nat.pow_le_pow_left (by omega) dw
            have hltC' : inputMetric (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2 <
                (Cw * 2 ^ dw) * (pairMaxVal x' + 2) ^ dw := by
              have : (2 * (pairMaxVal x' + 2)) ^ dw = 2 ^ dw * (pairMaxVal x' + 2) ^ dw := mul_pow _ _ _
              calc _ < Cw * (inputMetric x + 2) ^ dw := hltC
                _ ≤ Cw * (2 ^ dw * (pairMaxVal x' + 2) ^ dw) := Nat.mul_le_mul_left Cw (this ▸ hpow2)
                _ = (Cw * 2 ^ dw) * (pairMaxVal x' + 2) ^ dw := by ring
            have hlog := log_post_le_Clog hltC' (le_refl (pairMaxVal x'))
            have hlogCw : Nat.log 2 (2 * (Cw * 2 ^ dw) + 2) ≤ Nat.log 2 (2 * Cw + 2) + 2 * dw := by
              have hle2 : 2 * (Cw * 2 ^ dw) + 2 ≤ (2 * Cw + 2) * 2 ^ dw := by
                have h1 : 1 ≤ 2 ^ dw := Nat.pow_pos (by decide)
                have h2 : (2 * Cw + 2) * 2 ^ dw = 2 * (Cw * 2 ^ dw) + 2 * 2 ^ dw := by ring
                omega
              have hlt1 : 2 * Cw + 2 < 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
              have hle3 : 2 * (Cw * 2 ^ dw) + 2 ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1 + dw) := by
                rw [pow_add]; exact hle2.trans (Nat.mul_le_mul_right _ hlt1.le)
              have h1 := Nat.log_mono_right (b := 2) hle3
              rw [Nat.log_pow (by decide : 1 < 2)] at h1
              by_cases hdw0 : dw = 0
              · subst hdw0; simp
              · omega
            have hlog' : Nat.log 2 (2 * inputMetric (padMeta (pairMetaOf x'),
                run (pairInnerInOf x', List.ofFn fun i => (b i).val)) + 2) + 2 ≤
                (Clog + 2 * dw) * (Nat.log 2 (pairMaxVal x') + 1) :=
              hlog.trans (Nat.mul_le_mul_right _ (by dsimp only [Clog]; omega))
            calc (x'.2.2.1 + 1) * (x'.2.1 + 1) * (Nat.log 2 (2 * inputMetric _ + 2) + 2)
                ≤ (x'.2.2.1 + 1) * (x'.2.1 + 1) * ((Clog + 2 * dw) * (Nat.log 2 (pairMaxVal x') + 1)) :=
                  Nat.mul_le_mul_left _ hlog'
              _ = (Clog + 2 * dw) * ((x'.2.2.1 + 1) * (x'.2.1 + 1) * (Nat.log 2 (pairMaxVal x') + 1)) := by ring
          · exact ⟨0, 0, 0, 0, [], by unfold pairMetaOf; rw [if_neg hv]; simp [padMeta, padMetaLen], Or.inl rfl, fun h => by omega⟩)
        (hWPostBound x b))
    ⟨Cw, dw, hCw⟩
    (fun x => M * budget x)
    (fun x b => (hM x).1 b)
    (fun x => (2 * M) * budget x)
    (fun x => by
      have h2 := (hM x).2
      have hd : (2 * M) * budget x = M * budget x + M * budget x := by ring
      omega)
    spec
    (fun ⟨n, m, k, _⟩ => 1 / ((k * (n + m) + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x b y hy => by
      apply hspec
      rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
      dsimp only
      intro ⟨hV, hE⟩ hk1 hePos heLe hcaps hdem hsrc hsink hne
      let comm : Fin k → ℕ × ℕ × ℕ := fun i => (s i, t i, d i)
      let x' : PairInput := ⟨n, m, k, G, cap, comm, eps⟩
      have hval : isValidPair x' = true := by
        simp only [isValidPair, x', comm, decide_eq_true_eq]
        exact ⟨hV, hE, hk1, hePos, heLe, hcaps, hdem, fun i => ⟨hsrc i, hsink i, hne i⟩⟩
      have hbl_eq : pairBitsOf bits x' = bits.eval (pairInputOf x') := by unfold pairBitsOf; rw [if_pos hval]
      let tr : Trial KCommodityPairInput bits.eval := ⟨pairInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
      have hdata : (pairInnerInOf x', List.ofFn fun i => (b i).val) =
          (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) := by
        refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, tr, x', comm, toPairInput]); intro i _ _; simp [tr]
      set out := run (pairInnerInOf x', List.ofFn fun i => (b i).val)
      have hmeta : padMeta (pairMetaOf x') = [1, k, m, pairMaxVal x'] ++
          List.replicate (padMetaLen [1, k, m, pairMaxVal x']) 0 := by unfold pairMetaOf; rw [if_pos hval]; rfl
      change postPairOut (padMeta (pairMetaOf x'), out) = some y at hy
      rw [hmeta] at hy
      have hfl1 : out.1 = 1 := by
        rcases out with ⟨fl, D, fs, ps⟩
        unfold postPairOut at hy; simp only [List.cons_append] at hy
        split_ifs at hy with h1 h2
        · exact h1.1
        · exact h2.1
      have hacc0 : KCommodityPairInput.accepts (pairInputOf x') out := by
        have hc := hcorr tr; rw [← hdata] at hc
        rcases hc with ⟨_, ha⟩ | ⟨h0, _⟩
        · exact ha
        · dsimp only [out] at hfl1; omega
      have hd_eq : pairDataOf x' = mkPairData cap comm eps hE hsrc hsink := by
        unfold pairDataOf; dsimp only [x']; rw [dif_pos hval]
      have hin_eq : pairInputOf x' =
          ⟨mkPairData cap comm eps hE hsrc hsink, hd_eq ▸ (pairInputOf x').2⟩ := Subtype.ext hd_eq
      have hacc : KCommodityPairInput.accepts ⟨mkPairData cap comm eps hE hsrc hsink,
          hd_eq ▸ (pairInputOf x').2⟩ out := hin_eq ▸ hacc0
      set Meff := max 1 (pairMaxM cap comm)
      set U := Meff * eps.den
      have hMeff1 : 1 ≤ Meff := le_max_left 1 _
      have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
      have hpd : ∀ i v, (((Pi.single (M := fun _ => ℚ) (⟨t i, hsink i⟩ : Fin n) (d i : ℚ) -
            Pi.single (M := fun _ => ℚ) (⟨s i, hsrc i⟩ : Fin n) (d i : ℚ)) v : ℚ) : ℝ) =
          if v = ⟨t i, hsink i⟩ then (d i : ℝ) else if v = ⟨s i, hsrc i⟩ then -(d i : ℝ) else 0 := fun i v => by
        have hst : (⟨s i, hsrc i⟩ : Fin n) ≠ ⟨t i, hsink i⟩ := fun h => hne i (congrArg Fin.val h)
        simp only [Pi.sub_apply]
        by_cases h1 : v = ⟨t i, hsink i⟩
        · subst h1; simp [Pi.single_apply, hst.symm]
        · by_cases h2 : v = ⟨s i, hsrc i⟩
          · subst h2; simp [Pi.single_apply, hst]
          · simp [Pi.single_apply, h1, h2]
      have hfeasToData : ∀ (g : Fin k → Fin m → ℚ),
          ((∀ i (e : G.edgeSet), 0 ≤ g i e) ∧
            ∀ i v, G.netIn (fun e => g i e) v =
              (Pi.single (M := fun _ => ℚ) (⟨t i, hsink i⟩ : Fin n) (d i : ℚ) -
                Pi.single (M := fun _ => ℚ) (⟨s i, hsrc i⟩ : Fin n) (d i : ℚ)) v) →
          (mkPairData cap comm eps hE hsrc hsink).Feasible (fun i e => (g i e : ℝ)) := by
        rintro g ⟨hg0, hgc⟩
        refine ⟨fun i e => Rat.cast_nonneg.mpr (hg0 i ⟨e, hE.symm ▸ Set.mem_univ e⟩), fun i v => ?_⟩
        dsimp only [mkPairData, KCommodityPairData.graph, comm]
        rw [← netIn_eq_inflow_real hE (fun e => g i e.1) v, scaled_nat_div_eq _ _ hUpos]
        have h1 : ((G.netIn (fun e => g i e.1) v : ℚ) : ℝ) =
            (((Pi.single (M := fun _ => ℚ) (⟨t i, hsink i⟩ : Fin n) (d i : ℚ) -
              Pi.single (M := fun _ => ℚ) (⟨s i, hsrc i⟩ : Fin n) (d i : ℚ)) v : ℚ) : ℝ) :=
          congrArg (Rat.cast (K := ℝ)) (hgc i v)
        rw [h1]; exact hpd i v
      have hepsEq : ((mkPairData cap comm eps hE hsrc hsink).eps : ℝ) /
          ((mkPairData cap comm eps hE hsrc hsink).U : ℝ) = (eps : ℝ) :=
        rat_eps_scaled_eq eps hePos Meff hMeff1
      rcases out with ⟨fl, D, fs, ps⟩
      unfold postPairOut at hy; simp only [List.cons_append] at hy
      split_ifs at hy with h1 h2
      · injection hy with hy'; subst hy'
        rcases hacc with ⟨hD, hflen, hfeas, hopt⟩ | ⟨_, hfs0, _⟩
        · let f : Fin k → Fin m → ℚ := fun i e => ((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
          have hfEq : (fun i e => (f i e : ℝ)) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) := by
            funext i e; exact nonnegDiff_commFlow_eq (fl, D, fs, ps) hD hfeas.1 i e
          have hfEq_at : ∀ i e, (f i e : ℝ) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i e :=
            fun i e => congrFun (congrFun hfEq i) e
          right
          refine ⟨f, rfl, ⟨fun i e => ?_, fun i v => ?_⟩, fun g hg => ?_⟩
          · have h0 := hfeas.1 i e.1; dsimp only [mkPairData] at h0; rw [← hfEq_at i e.1] at h0; exact Rat.cast_nonneg.mp h0
          · apply Rat.cast_injective (α := ℝ)
            rw [netIn_eq_inflow_real hE (fun e => f i e.1) v, hpd i v]
            have hf2 := hfeas.2 i v
            dsimp only [mkPairData, KCommodityPairData.graph, comm] at hf2
            rw [scaled_nat_div_eq _ _ hUpos] at hf2
            have hf_i : (fun e : Fin m => (f i e : ℝ)) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i :=
              funext fun e => hfEq_at i e
            rw [hf_i]; convert hf2
          · have ho := hopt (fun i e => (g i e : ℝ)) (hfeasToData g hg)
            dsimp only [KCommodityPairData.ε, KCommodityPairData.congestion, mkPairData] at ho
            have hc1 := congestion_eq_scaled_real hE cap U hUpos f
            have hc2 := congestion_eq_scaled_real hE cap U hUpos g
            have h1R : ((congestion' G (fun e => (cap e : ℚ)) f : ℚ) : ℝ) ≤
                (1 + (eps : ℝ)) * ((congestion' G (fun e => (cap e : ℚ)) g : ℚ) : ℝ) := by
              rw [hc1, hc2, ← hepsEq]
              convert ho using 2
              · congr 1; funext e; congr 1; exact Finset.sum_congr rfl fun i _ => hfEq_at i e
              · rfl
            exact_mod_cast h1R
        · dsimp only at hfs0; exfalso; have : 0 < k * m := Nat.mul_pos hk1 h1.2.1; rw [hfs0] at h1; simp at h1; omega
      · injection hy with hy'; subst hy'
        rcases hacc with ⟨hD, hflen, hfeas, _⟩ | ⟨_, _, hno⟩
        · exfalso
          have hmpos : 0 < m := pair_m_pos_of_feasible
            (d := mkPairData cap comm eps hE hsrc hsink) hk1 (Nat.mul_pos (hdem ⟨0, hk1⟩) hUpos) hUpos hfeas
          exact h1 ⟨h2.1, hmpos, hD, hflen⟩
        · left; refine ⟨rfl, ?_⟩; rintro ⟨g, hg⟩; exact hno ⟨_, hfeasToData g hg⟩)
    (fun x => by
      rcases x with ⟨n, m, k, G, cap, s, t, d, eps⟩
      set x : MinCongestionInput := ⟨n, m, k, G, cap, s, t, d, eps⟩
      set x' : PairInput := toPairInput x
      let comm : Fin k → ℕ × ℕ × ℕ := fun i => (s i, t i, d i)
      by_cases hval : isValidPair x' = true
      · have hbl_eq : pairBitsOf bits x' = bits.eval (pairInputOf x') := by unfold pairBitsOf; rw [if_pos hval]
        have hmeta : padMeta (pairMetaOf x') = [1, k, m, pairMaxVal x'] ++
            List.replicate (padMetaLen [1, k, m, pairMaxVal x']) 0 := by unfold pairMetaOf; rw [if_pos hval]; rfl
        have hsub : ∀ b : Fin (pairBitsOf bits x') → Fin 2, bad x b →
            B ⟨pairInputOf x', fun i => b (i.cast hbl_eq.symm)⟩ := by
          intro b hbad
          let tr : Trial KCommodityPairInput bits.eval := ⟨pairInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
          have hdata : (pairInnerInOf x', List.ofFn fun i => (b i).val) =
              (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) := by
            refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, tr]); intro i _ _; simp [tr]
          have hc := hcorr tr
          rcases hc with ⟨hfl1, hacc⟩ | ⟨_, hB⟩
          · exfalso
            dsimp only [bad] at hbad; change postPairOut (padMeta (pairMetaOf x'), run (pairInnerInOf x', List.ofFn fun i => (b i).val)) = none at hbad
            rw [hmeta, hdata] at hbad
            rcases h : run (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) with ⟨fl, D, fs, ps⟩
            rw [h] at hfl1 hacc hbad
            have hall := hval; simp only [isValidPair, x', x, toPairInput, decide_eq_true_eq] at hall
            have hd_eq : pairDataOf x' =
                mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
              unfold pairDataOf; rw [dif_pos hval]; rfl
            have hin_eq : pairInputOf x' =
                ⟨mkPairData cap comm eps hall.2.1
                  (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1),
                 hd_eq ▸ (pairInputOf x').2⟩ := Subtype.ext hd_eq
            have hacc' : KCommodityPairInput.accepts ⟨mkPairData cap comm eps hall.2.1
                (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1),
                hd_eq ▸ (pairInputOf x').2⟩ (fl, D, fs, ps) := hin_eq ▸ hacc
            dsimp only at hfl1
            have hUpos : 0 < max 1 (pairMaxM cap comm) * eps.den := Nat.mul_pos (le_max_left 1 _) eps.den_pos
            rcases hacc' with ⟨hD, hflen, hfeas, _⟩ | ⟨hD1, hfs0, _⟩
            · dsimp only at hD
              have hm_pos : 0 < m := pair_m_pos_of_feasible
                (d := mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1))
                hall.2.2.1 (Nat.mul_pos (hall.2.2.2.2.2.2.1 ⟨0, hall.2.2.1⟩) hUpos) hUpos hfeas
              have hkm_eq : fs.length = k * m := hflen
              unfold postPairOut at hbad; simp [hfl1, hm_pos, hD, hkm_eq] at hbad
            · dsimp only at hD1 hfs0
              unfold postPairOut at hbad; simp only [List.cons_append, hfl1, hD1, hfs0, List.length_nil] at hbad
              split_ifs at hbad <;> simp at *
          · exact hB
        let e : (Fin (pairBitsOf bits x') → Fin 2) ≃ (Fin (bits.eval (pairInputOf x')) → Fin 2) :=
          Equiv.arrowCongr (finCongr hbl_eq) (Equiv.refl _)
        have hcard : (Finset.univ.filter fun b => bad x b).card ≤
            (Finset.univ.filter fun b : Fin (bits.eval (pairInputOf x')) → Fin 2 => B ⟨pairInputOf x', b⟩).card := by
          have hinj : ((Finset.univ.filter fun b => bad x b).image e).card =
              (Finset.univ.filter fun b => bad x b).card := Finset.card_image_of_injective _ e.injective
          rw [← hinj]
          refine Finset.card_le_card fun b' hb' => ?_
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          obtain ⟨b, hbad, rfl⟩ := hb'; exact hsub b hbad
        have hRge : k * (n + m) + 2 ≤ PublicInput.R (pairInputOf x') := by
          have hall := hval; simp only [isValidPair, x', x, toPairInput, decide_eq_true_eq] at hall
          have hd_eq : pairDataOf x' =
              mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1) := by
            unfold pairDataOf; rw [dif_pos hval]; rfl
          change k * (n + m) + 2 ≤ (pairDataOf x').R
          rw [hd_eq]; unfold KCommodityPairData.R KCommodityPairData.N; dsimp only [mkPairData]
          have : k * (n + m) = k * n + k * m := by ring
          omega
        have hf1 : ((Finset.univ.filter fun b => bad x b).card : ℚ) / 2 ^ pairBitsOf bits x' ≤
            1 / (PublicInput.R (pairInputOf x') : ℚ) ^ a := by
          rw [show (2 : ℚ) ^ pairBitsOf bits x' = (2 : ℚ) ^ bits.eval (pairInputOf x') by rw [hbl_eq]]
          have hcardQ : ((Finset.univ.filter fun b => bad x b).card : ℚ) ≤
              ((Finset.univ.filter fun b : Fin (bits.eval (pairInputOf x')) → Fin 2 => B ⟨pairInputOf x', b⟩).card : ℚ) := by
            exact_mod_cast hcard
          exact (div_le_div_of_nonneg_right hcardQ (by positivity)).trans (hfail (pairInputOf x'))
        have hmono := inv_pow_mono_rat (a := a) (show 1 ≤ k * (n + m) + 2 by omega) hRge
        have hcast : ((k * (n + m) + 2 : ℕ) : ℚ) = (k * (n + m) + 2 : ℚ) := by push_cast; ring
        rw [hcast] at hmono
        exact hf1.trans hmono
      · have hzero : Finset.univ.filter (fun b => bad x b) = ∅ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [bad]; change postPairOut (padMeta (pairMetaOf x'), _) ≠ none
          unfold pairMetaOf; rw [if_neg hval]; simp [padMeta, padMetaLen, postPairOut]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        exact div_nonneg zero_le_one (pow_nonneg (by norm_cast; omega) a))
    (fun ⟨n, m, k, _⟩ => by
      have hm : (2 : ℚ) ≤ (k * (n + m) + 2 : ℚ) := by norm_cast; omega
      simpa [a] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hm)
  refine ⟨C * (2 * M), dTot, ?_⟩
  have hrew : (fun x : MinCongestionInput => ((C * (2 * M * budget x) : ℕ) : ℝ)) =
      (fun ⟨n, m, k, _, cap, _, _, d, ε⟩ =>
        let U := max (⨆ e, cap e) (⨆ i, d i)
        ((C * (2 * M) * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ dTot : ℕ) : ℝ)) := by
    funext ⟨n, m, k, G, cap, s, t, d, ε⟩; congr 1; dsimp only [budget, logU]; simp only [iSup]; rw [natFloor_inv_eq]; ring
  rw [hrew] at hLV
  exact hLV

private theorem extraMeta_metric_le (x : MaxMultiflowInput) :
    inputMetric (multiExtraMetaOf (toMultiInput x)) ≤ 4 * (inputMetric x + 2) := by
  classical
  set x' := toMultiInput x
  unfold multiExtraMetaOf
  split_ifs with hv
  · rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
    have hall := hv; simp only [isValidMulti, x', toMultiInput, decide_eq_true_eq] at hall
    have heC : G.edgeSet.toFinite.toFinset.card = m := by have h1 : G.edgeSet.toFinite.toFinset = Finset.univ := (by ext e; simp [hall.2.1]); rw [h1, Finset.card_univ, Fintype.card_fin]
    have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
      rw [Finset.length_sort]; refine Eq.trans ?_ heC
      refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
        (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
    have hepLen : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
      rw [List.length_flatten, List.map_map]
      have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
        apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
      rw [hc, List.sum_replicate, smul_eq_mul]; omega
    have hn : n ≤ inputMetric (⟨n, m, k, G, cap, s, t, eps⟩ : MaxMultiflowInput) :=
      le_inputMetric _ (by rw [code_maxMultiflowInput]; simp)
    have hm : m ≤ inputMetric (⟨n, m, k, G, cap, s, t, eps⟩ : MaxMultiflowInput) :=
      le_inputMetric _ (by rw [code_maxMultiflowInput]; simp)
    have hk : k ≤ inputMetric (⟨n, m, k, G, cap, s, t, eps⟩ : MaxMultiflowInput) :=
      le_inputMetric _ (by rw [code_maxMultiflowInput]; simp)
    dsimp only [x', toMultiInput]
    refine inputMetric_le_of_bounds _ ?_ ?_
    · rw [code_list_nat]; simp only [List.length_cons, List.length_append, List.length_ofFn, hepLen]; omega
    · intro v hv'
      rw [code_list_nat] at hv'
      simp only [List.mem_cons, List.mem_append, List.length_append, List.length_ofFn, hepLen,
        List.mem_flatten, List.mem_map, List.mem_ofFn] at hv'
      rcases hv' with rfl | ⟨_, ⟨e, _, rfl⟩, hl⟩ | ⟨i, rfl⟩
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · have := (G.endpoints e).1.isLt; omega
        · have := (G.endpoints e).2.isLt; omega
      · have := (hall.2.2.2.2.2.2 i).2.1; omega
  · refine inputMetric_le_of_bounds _ (by rw [code_list_nat]; simp; omega) ?_
    intro v hv'; rw [code_list_nat] at hv'; simp at hv'; omega

private theorem commEndpointSum_eq_netIn {n m k D : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) (hD : 0 < D) (t : Fin k → ℕ) (ht : ∀ i, t i < n)
    (fs : List (ℕ × ℕ)) (i : Fin k) :
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let extra := epFlat ++ List.ofFn t
    let fRaw : Fin k → Fin m → ℚ := fun j e =>
      ((nonnegDiff (fs.getD (j.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
    (commEndpointSum extra fs m i.val 0 ≤ commEndpointSum extra fs m i.val 1) ↔
      0 ≤ G.netIn (fun e => fRaw i e.1) ⟨t i, ht i⟩ := by
  classical
  intro epFlat extra fRaw
  have hsortE : (Set.finite_univ.toFinset : Finset G.edgeSet).sort =
      List.ofFn fun e : Fin m => (⟨e, hE ▸ Set.mem_univ e⟩ : G.edgeSet) := by
    have hperm : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.Perm
        (List.ofFn fun e : Fin m => (⟨e, hE ▸ Set.mem_univ e⟩ : G.edgeSet)) := by
      have hnd1 := (Set.finite_univ.toFinset : Finset G.edgeSet).sort_nodup (r := (· ≤ ·))
      have hnd2 : (List.ofFn fun e : Fin m => (⟨e, hE ▸ Set.mem_univ e⟩ : G.edgeSet)).Nodup :=
        List.nodup_ofFn.mpr fun a b h => congrArg Subtype.val h
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun e => ?_
      simp only [Finset.mem_sort, Set.Finite.mem_toFinset, Set.mem_univ, List.mem_ofFn, true_iff]
      exact ⟨e.1, Subtype.ext rfl⟩
    refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      ((Set.finite_univ.toFinset : Finset G.edgeSet).pairwise_sort (· ≤ ·)) ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_ofFn]
    exact Fin.le_def.mpr (Nat.le_of_lt hab)
  have hEpLen : epFlat.length = 2 * m := by
    dsimp only [epFlat]; rw [hsortE, List.map_ofFn, List.length_flatten, List.map_ofFn]
    have hr : (List.ofFn fun _ : Fin m => (2 : ℕ)) = List.replicate m 2 :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    simp only [Function.comp_def, List.length_cons, List.length_nil, hr, List.sum_replicate, smul_eq_mul]; omega
  have hEpGet : ∀ e : Fin m,
      epFlat[2 * e.val]'(by rw [hEpLen]; omega) = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val ∧
      epFlat[2 * e.val + 1]'(by rw [hEpLen]; omega) = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val := by
    intro e
    have h1 := flat2_getElem
      (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val)
      (fun e : Fin m => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val)
    have hep_eq : epFlat = (List.ofFn fun e : Fin m =>
        [(G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val, (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val]).flatten := by
      dsimp only [epFlat]; rw [hsortE, List.map_ofFn]; rfl
    have h0 := h1 (2 * e.val) (by omega)
    have h2 := h1 (2 * e.val + 1) (by omega)
    constructor
    · simp only [hep_eq]
      rw [h0]; simp [show (2 * e.val) % 2 = 0 by omega, show (2 * e.val) / 2 = e.val by omega]
    · simp only [hep_eq]
      rw [h2]; simp [show (2 * e.val + 1) % 2 = 1 by omega, show (2 * e.val + 1) / 2 = e.val by omega]
  have hsink_eq : extra.getD (2 * m + i.val) 0 = t i := by
    have hlt : 2 * m + i.val < extra.length := by simp [extra, hEpLen]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [extra]
    rw [List.getElem_append_right (by omega)]
    simp [hEpLen]
  have htail_eq : ∀ e : Fin m, extra.getD (2 * e.val + 0) 0 = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val := fun e => by
    have hlt : 2 * e.val + 0 < extra.length := by simp [extra, hEpLen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [extra]
    rw [List.getElem_append_left (by omega)]
    simpa only [Nat.add_zero] using (hEpGet e).1
  have hhead_eq : ∀ e : Fin m, extra.getD (2 * e.val + 1) 0 = (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val := fun e => by
    have hlt : 2 * e.val + 1 < extra.length := by simp [extra, hEpLen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [extra]
    rw [List.getElem_append_left (by omega)]
    exact (hEpGet e).2
  let eqv : Fin m ≃ G.edgeSet :=
    ⟨fun e => ⟨e, hE ▸ Set.mem_univ e⟩, fun e => e.1, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  have hDpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hOutEq : ((commEndpointSum extra fs m i.val 0 : ℕ) : ℚ) / (D : ℚ) =
      G.outflow (fun e => fRaw i e.1) ⟨t i, ht i⟩ := by
    unfold commEndpointSum MultiDigraph.outflow
    rw [Nat.cast_sum, Finset.sum_div, ← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsink_eq, htail_eq e]
    have hiff : (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1.val = t i ↔ G.tail (eqv e) = ⟨t i, ht i⟩ := by
      unfold MultiDigraph.tail; dsimp only [eqv]; exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h : G.tail (eqv e) = ⟨t i, ht i⟩
    · rw [if_pos (hiff.mpr h), if_pos h]; rfl
    · rw [if_neg (mt hiff.mp h), if_neg h]; simp
  have hInEq : ((commEndpointSum extra fs m i.val 1 : ℕ) : ℚ) / (D : ℚ) =
      G.inflow (fun e => fRaw i e.1) ⟨t i, ht i⟩ := by
    unfold commEndpointSum MultiDigraph.inflow
    rw [Nat.cast_sum, Finset.sum_div, ← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsink_eq, hhead_eq e]
    have hiff : (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2.val = t i ↔ G.head (eqv e) = ⟨t i, ht i⟩ := by
      unfold MultiDigraph.head; dsimp only [eqv]; exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h : G.head (eqv e) = ⟨t i, ht i⟩
    · rw [if_pos (hiff.mpr h), if_pos h]; rfl
    · rw [if_neg (mt hiff.mp h), if_neg h]; simp
  rw [MultiDigraph.netIn, sub_nonneg, ← hOutEq, ← hInEq, div_le_div_iff_of_pos_right hDpos]
  exact_mod_cast Iff.rfl

set_option maxHeartbeats 1600000 in
theorem maxMultiflowBridge
    (spec : IOSpec MaxMultiflowInput (Σ k m, Fin k → Fin m → ℚ))
    (hspec : ∀ (x : MaxMultiflowInput) output,
      let ⟨n, m, k, G, cap, s, t, ε⟩ := x
      (G.IsFull → 0 < k → 0 < ε → ε ≤ 1 → (∀ e, 0 < cap e) →
        ∀ (hs : ∀ i, s i < n) (ht : ∀ i, t i < n), (∀ i, s i ≠ t i) →
          ∃ f : Fin k → Fin m → ℚ, output = ⟨k, m, f⟩ ∧
            ((∀ i (e : G.edgeSet), 0 ≤ f i e) ∧
              (∀ e : G.edgeSet, ∑ i, f i e ≤ cap e) ∧
              (∀ i v, v ≠ ⟨s i, hs i⟩ → v ≠ ⟨t i, ht i⟩ → G.netIn (fun e => f i e) v = 0) ∧
              ∀ i, 0 ≤ G.netIn (fun e => f i e) ⟨t i, ht i⟩) ∧
            ∀ g : Fin k → Fin m → ℚ,
              ((∀ i (e : G.edgeSet), 0 ≤ g i e) ∧
                (∀ e : G.edgeSet, ∑ i, g i e ≤ cap e) ∧
                (∀ i v, v ≠ ⟨s i, hs i⟩ → v ≠ ⟨t i, ht i⟩ → G.netIn (fun e => g i e) v = 0) ∧
                ∀ i, 0 ≤ G.netIn (fun e => g i e) ⟨t i, ht i⟩) →
              (1 - ε) * (∑ i, G.netIn (fun e => g i e) ⟨t i, ht i⟩) ≤
                ∑ i, G.netIn (fun e => f i e) ⟨t i, ht i⟩) →
      spec.valid x output) :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, k, _, cap, _, _, ε⟩ =>
        let U := ⨆ e, cap e
        (K * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ b : ℕ)) := by
  classical
  let a : ℕ := 1
  obtain ⟨time, bits, B, run, pSol, solBudget, ⟨solCert⟩, hle, hfail, hcorr, hbud⟩ :=
    BlockFlow.Word.Applications.Multi.tKMultiflow a
  let wrappedCert := Certificate.prependList (Certificate.wrapPadMeta solCert)
  obtain ⟨COut, dOut, hOutBound⟩ := cert_output_poly solCert
  let dTot := max time.degree bits.degree + 2
  let logU : MaxMultiflowInput → ℕ := fun ⟨n, m, k, _, cap, _, _, ε⟩ =>
    Nat.log 2 ((k + 1) * (n + m + 1) + multiMaxM cap + ε.den + 2) + 1
  let budget : MaxMultiflowInput → ℕ := fun x =>
    let ⟨n, m, k, _, _, _, _, ε⟩ := x
    ((k + 1) * (n + m + 1)) * (ε.den / ε.num.toNat + 1) * (logU x) ^ dTot
  let WPost : MaxMultiflowInput → ℕ := fun x =>
    (COut * (inputMetric (multiInnerInOf (toMultiInput x), List.replicate (multiBitsOf bits (toMultiInput x)) 1) + 2) ^ dOut +
      20 * (inputMetric x + 2) ^ 3 + 50) ^ 2 + 20
  have hWPost1 : ∀ x, 1 ≤ WPost x := fun _ => by dsimp only [WPost]; omega
  have hWPostBound : ∀ x (b : Fin (multiBitsOf bits (toMultiInput x)) → Fin 2),
      (inputMetric (multiExtraMetaOf (toMultiInput x),
        (padMeta (multiMetaOf (toMultiInput x)),
          run (multiInnerInOf (toMultiInput x), List.ofFn fun i => (b i).val))) + 4) ^ 2 + 20 < WPost x := by
    intro x b
    let x' := toMultiInput x
    let bitsL : List ℕ := List.ofFn fun i => (b i).val
    have hOut := (hOutBound (multiInnerInOf x', bitsL)).trans
      (Nat.mul_le_mul_left COut (Nat.pow_le_pow_left (Nat.add_le_add_right (metric_bits_le_replicate b) 2) dOut))
    have hEx : inputMetric (multiExtraMetaOf x') ≤ 4 * (inputMetric x + 2) ^ 3 := by
      have h1 := extraMeta_metric_le x
      have hpow : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 3 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 3 by decide)
        simpa only [pow_one] using this
      dsimp only [x']; omega
    have hMeta : inputMetric (padMeta (multiMetaOf x')) ≤ 12 * (inputMetric x + 2) ^ 3 + 30 := by
      have hm_le : inputMetric x' ≤ inputMetric x := inputMetric_toMultiInput_le x
      unfold multiMetaOf; split_ifs with hv
      · rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
        let pairs : Fin k → ℕ × ℕ := fun i => (s i, t i)
        have hm_le' : inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) ≤
            inputMetric (⟨n, m, k, G, cap, s, t, eps⟩ : MaxMultiflowInput) := hm_le
        have hm1 : k ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
        have hm2 : m ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
        have hm3 : multiMaxVal ⟨n, m, k, G, cap, pairs, eps⟩ ≤ 10 * inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) + 20 := by
          have hn : n ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
          have hED : eps.den ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := le_inputMetric _ (by rw [code_multiInput]; simp)
          have hMle : multiMaxM cap ≤ inputMetric (⟨n, m, k, G, cap, pairs, eps⟩ : MultiflowInput) := by
            unfold multiMaxM
            exact sSup_range_le _ fun e => le_inputMetric _ (by
              rw [code_multiInput]; simp only [List.mem_append, List.mem_cons]
              left; left; right; right; exact List.mem_map_of_mem (by simp))
          dsimp only [multiMaxVal]; omega
        exact padMeta_metric_le (M := inputMetric (⟨n, m, k, G, cap, s, t, eps⟩ : MaxMultiflowInput))
          (hm1.trans hm_le') (hm2.trans hm_le') (hm3.trans (by omega))
      · exact padMeta_zero_metric_le.trans (by omega)
    have hPair1 := metric_pair_le_add (padMeta (multiMetaOf x')) (run (multiInnerInOf x', bitsL))
    have hPair2 := metric_pair_le_add (multiExtraMetaOf x') (padMeta (multiMetaOf x'), run (multiInnerInOf x', bitsL))
    have hlt : inputMetric (multiExtraMetaOf x', (padMeta (multiMetaOf x'), run (multiInnerInOf x', bitsL))) + 4 <
        COut * (inputMetric (multiInnerInOf x', List.replicate (multiBitsOf bits x') 1) + 2) ^ dOut +
        20 * (inputMetric x + 2) ^ 3 + 50 := by
      have hOut' : inputMetric (run (multiInnerInOf x', bitsL)) ≤
          COut * (inputMetric (multiInnerInOf x', List.replicate (multiBitsOf bits x') 1) + 2) ^ dOut := hOut
      omega
    have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    dsimp only [WPost, x', bitsL] at *; omega
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : MaxMultiflowInput,
      WPreMulti bits (toMultiInput x) + WPost x + multiBitsOf bits (toMultiInput x) ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := WPreMulti_poly bits
    have hPreClean : ∃ C1 d1 : ℕ, ∀ x : MaxMultiflowInput,
        WPreMulti bits (toMultiInput x) + multiBitsOf bits (toMultiInput x) ≤ C1 * (inputMetric x + 2) ^ d1 :=
      ⟨C1, d1, fun x => (h1 (toMultiInput x)).trans
        (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left (by have := inputMetric_toMultiInput_le x; omega) d1))⟩
    have hIn : ∃ C2 d2 : ℕ, ∀ x : MaxMultiflowInput,
        inputMetric (multiInnerInOf (toMultiInput x), List.replicate (multiBitsOf bits (toMultiInput x)) 1) ≤
          C2 * (inputMetric x + 2) ^ d2 := by
      refine ⟨25 + C1, max d1 3, fun x => ?_⟩
      let x' := toMultiInput x
      have hm_le : inputMetric x' ≤ inputMetric x := inputMetric_toMultiInput_le x
      have hb1 : multiBitsOf bits x' ≤ C1 * (inputMetric x + 2) ^ d1 :=
        ((Nat.le_add_left _ _).trans (h1 x')).trans
          (Nat.mul_le_mul_left C1 (Nat.pow_le_pow_left (by omega) d1))
      have hdims : (multiDataOf x').m ≤ inputMetric x + 2 ∧ (multiDataOf x').k ≤ inputMetric x + 2 := by
        have hm : x'.2.1 ≤ inputMetric x' := le_inputMetric x' (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
        have hk : x'.2.2.1 ≤ inputMetric x' := le_inputMetric x' (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_multiInput]; simp)
        have hm' : x'.2.1 ≤ inputMetric x := hm.trans hm_le
        have hk' : x'.2.2.1 ≤ inputMetric x := hk.trans hm_le
        unfold multiDataOf; split_ifs
        · rcases x with ⟨_,_,_,_,_,_,_,_⟩; dsimp only [x', toMultiInput, mkMultiData] at hm' hk' ⊢; omega
        · simp [KMultiflowData.emptyData]
      have hsecL : (multiInnerInOf x').length = 10 + 4 * (multiDataOf x').m + 3 * (multiDataOf x').k :=
        code_multiSections_length (multiDataOf x')
      have hpow1 : inputMetric x + 2 ≤ (inputMetric x + 2) ^ max d1 3 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) ((show 1 ≤ 3 by decide).trans (le_max_right d1 3))
        simpa using this
      have hpow3 : (inputMetric x + 2) ^ 3 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_right d1 3)
      have hpowd1 : (inputMetric x + 2) ^ d1 ≤ (inputMetric x + 2) ^ max d1 3 := Nat.pow_le_pow_right (by omega) (le_max_left d1 3)
      have hC1 : C1 * (inputMetric x + 2) ^ d1 ≤ C1 * (inputMetric x + 2) ^ max d1 3 := Nat.mul_le_mul_left C1 hpowd1
      have hdist : (25 + C1) * (inputMetric x + 2) ^ max d1 3 =
          25 * (inputMetric x + 2) ^ max d1 3 + C1 * (inputMetric x + 2) ^ max d1 3 := by ring
      refine inputMetric_le_of_bounds _ ?_ ?_
      · change (Code.encode (Value := ℕ) (multiInnerInOf x') ++
          Code.encode (Value := ℕ) (List.replicate (multiBitsOf bits x') 1)).length ≤ _
        rw [List.length_append, code_list_nat, code_list_nat]; simp only [List.length_cons, List.length_replicate, hsecL]; omega
      · intro v hv
        change v ∈ Code.encode (Value := ℕ) (multiInnerInOf x') ++
          Code.encode (Value := ℕ) (List.replicate (multiBitsOf bits x') 1) at hv
        rw [List.mem_append, code_list_nat, code_list_nat] at hv
        simp only [List.mem_cons, List.mem_replicate] at hv
        rcases hv with (rfl | hv1) | (rfl | ⟨_, rfl⟩)
        · omega
        · have hmem1 := multiInnerInOf_mem_le x' hv1
          have h3 : (inputMetric x' + 2) ^ 3 ≤ (inputMetric x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        · simp only [List.length_replicate]; omega
        · omega
    obtain ⟨C0, d0, h0⟩ := WPost_poly_helper (fun x => WPreMulti bits (toMultiInput x)) (fun x => multiBitsOf bits (toMultiInput x))
      (fun x => multiInnerInOf (toMultiInput x)) COut dOut hPreClean hIn
    refine ⟨4 * C0 + 2000, max d0 6, fun x => ?_⟩
    have h0x := h0 x
    have hpd0 : (inputMetric x + 2) ^ d0 ≤ (inputMetric x + 2) ^ max d0 6 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp6 : (inputMetric x + 2) ^ 6 ≤ (inputMetric x + 2) ^ max d0 6 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hp1 : 1 ≤ (inputMetric x + 2) ^ max d0 6 := Nat.pow_pos (by omega)
    set A := COut * (inputMetric (multiInnerInOf (toMultiInput x), List.replicate (multiBitsOf bits (toMultiInput x)) 1) + 2) ^ dOut
    set B3 := (inputMetric x + 2) ^ 3
    have hWle : WPost x ≤ 4 * ((A + 12 * B3 + 40) ^ 2 + 10) + 2000 := by
      have h1 : WPost x = (A + 20 * B3 + 50) ^ 2 + 20 := rfl
      have : A + 20 * B3 + 50 ≤ 2 * (A + 12 * B3 + 40) := by omega
      have hsq := Nat.pow_le_pow_left this 2
      have h2sq : (2 * (A + 12 * B3 + 40)) ^ 2 = 4 * (A + 12 * B3 + 40) ^ 2 := by ring
      omega
    have hC0x : 4 * (WPreMulti bits (toMultiInput x) + ((A + 12 * B3 + 40) ^ 2 + 10) + multiBitsOf bits (toMultiInput x)) ≤
        4 * C0 * (inputMetric x + 2) ^ max d0 6 := by
      calc _ ≤ 4 * (C0 * (inputMetric x + 2) ^ d0) := Nat.mul_le_mul_left 4 h0x
        _ = 4 * C0 * (inputMetric x + 2) ^ d0 := by ring
        _ ≤ 4 * C0 * (inputMetric x + 2) ^ max d0 6 := Nat.mul_le_mul_left _ hpd0
    have hdist : (4 * C0 + 2000) * (inputMetric x + 2) ^ max d0 6 =
        4 * C0 * (inputMetric x + 2) ^ max d0 6 + 2000 * (inputMetric x + 2) ^ max d0 6 := by ring
    omega
  obtain ⟨Cw, dw, hCw⟩ := hPrePostPoly
  let Clog := Nat.log 2 (2 * Cw + 2) + 2 * dw + 4
  let Kinv := solBudget (Code.encode (Value := ℕ) KMultiflowData.emptyData.sections, []) + 80
  have hBoundAll : ∃ M : ℕ, ∀ x : MaxMultiflowInput,
      (∀ b : Fin (multiBitsOf bits (toMultiInput x)) → Fin 2,
        (solBudget (multiInnerInOf (toMultiInput x), List.ofFn fun i => (b i).val) +
          padMetaBudget (multiMetaOf (toMultiInput x))) +
          4 * (multiExtraMetaOf (toMultiInput x)).length + 7 ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + multiBitsOf bits (toMultiInput x) +
        (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨50000 * time.factor * 12 ^ time.degree + Kinv + 250, fun x => ?_⟩
    rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
    set x : MaxMultiflowInput := ⟨n, m, k, G, cap, s, t, eps⟩
    set x' : MultiflowInput := toMultiInput x
    set q : ℕ := eps.den / eps.num.toNat
    have hlog1 : 1 ≤ logU x := by dsimp only [logU]; omega
    have hbud1 : 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.pow_pos hlog1)
    have hknm_b : (k + 1) * (n + m + 1) ≤ budget x := by
      dsimp only [budget]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hlog1))
    have hExLen_b : 4 * (multiExtraMetaOf x').length + 7 ≤ 20 * budget x := by
      unfold multiExtraMetaOf; split_ifs with hv
      · have hall := hv; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
        have heC : G.edgeSet.toFinite.toFinset.card = m := by have h1 : G.edgeSet.toFinite.toFinset = Finset.univ := (by ext e; simp [hall.2.1]); rw [h1, Finset.card_univ, Fintype.card_fin]
        have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
          rw [Finset.length_sort]; refine Eq.trans ?_ heC
          refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
            (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
        have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
            let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
          rw [List.length_flatten, List.map_map]
          have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
              (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
            apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
          rw [hc, List.sum_replicate, smul_eq_mul]; omega
        have hx' : x' = toMultiInput ⟨n, m, k, G, cap, s, t, eps⟩ := rfl
        rw [hx']; dsimp only [toMultiInput]
        simp only [List.length_append, List.length_ofFn, hepL]
        have : 4 * (2 * m + k) + 7 ≤ 20 * ((k + 1) * (n + m + 1)) := by nlinarith
        omega
      · simp; omega
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 14 * ((k + 1) * (n + m + 1)) := by
      dsimp only [x]; rw [code_maxMultiflowInput]
      have hvC : G.vertexSet.toFinite.toFinset.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ G.vertexSet.toFinite.toFinset
      have heC : G.edgeSet.toFinite.toFinset.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ G.edgeSet.toFinite.toFinset
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]; have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
        rw [h1, Finset.card_univ]; have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
        have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
          apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
        omega
      have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by simp [hcardSub]); intro i _ _; simp
        rw [hc, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, Finset.length_sort,
        List.length_ofFn, hcardSub, hepL]
      have h1 : n + 4 * m + 2 * k + 12 ≤ 14 * ((k + 1) * (n + m + 1)) := by nlinarith
      omega
    have hlen_b : (Code.encode (Value := ℕ) x).length ≤ 14 * budget x := by omega
    by_cases hval : isValidMulti x' = true
    · have hall := hval; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
      obtain ⟨hV, hE, hk1, hePos, heLe, hcaps, hst⟩ := hall
      obtain ⟨_, heN1, heNle⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      set pairs : Fin k → ℕ × ℕ := fun i => (s i, t i)
      set Mval := multiMaxM cap
      set Meff := max 1 Mval
      set U := Meff * eps.den
      set epsInt := eps.num.natAbs * Meff
      set B0 := (k + 1) * (n + m + 1) + Mval + eps.den + 2
      have hlogU_eq : logU x = Nat.log 2 B0 + 1 := rfl
      have hB0_2 : 2 ≤ B0 := Nat.le_add_left 2 _
      have hB0_knm : (k + 1) * (n + m + 1) ≤ B0 := by dsimp only [B0]; omega
      have hB0_M : Mval ≤ B0 := by dsimp only [B0]; omega
      have hB0_den : eps.den ≤ B0 := by dsimp only [B0]; omega
      have hMeff1 : 1 ≤ Meff := le_max_left 1 Mval
      have hMeff_B0 : Meff ≤ B0 := by dsimp only [Meff]; omega
      have hU_B0 : U ≤ B0 ^ 2 := by dsimp only [U]; rw [sq]; exact Nat.mul_le_mul hMeff_B0 hB0_den
      have hq_eq : U / epsInt = q := div_eps_scaled_eq eps hePos Meff hMeff1
      have hB0_q : q + 1 ≤ B0 := by have hqle : q ≤ eps.den := Nat.div_le_self _ _; dsimp only [B0]; omega
      have hd_eq : multiDataOf x' = mkMultiData cap pairs eps hE (fun i => (hst i).1) (fun i => (hst i).2.1) := by
        unfold multiDataOf; rw [dif_pos hval]; rfl
      have hlinB0 : B0 ≤ B0 ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < B0 by omega) (show 1 ≤ 2 by decide); simpa using this
      have hclM : Nat.clog 2 (m + 2) + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact log_poly_bound (by have hm : m + 2 ≤ (k + 1) * (n + m + 1) + 2 := by nlinarith
                                 clear * - hm hB0_knm hlinB0; omega) hB0_2
      have hpExp_le : (multiDataOf x').pExp ≤ 96 * (q + 1) * logU x := by
        rw [hd_eq]; dsimp only [KMultiflowData.pExp, mkMultiData]
        change 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        calc 8 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 8 * (q + 1) * (12 * logU x) := Nat.mul_le_mul_left _ hclM
          _ = 96 * (q + 1) * logU x := by ring
      have hpExp_B0 : (multiDataOf x').pExp ≤ 16 * B0 ^ 2 := by
        rw [hd_eq]; dsimp only [KMultiflowData.pExp, mkMultiData]
        change 8 * (U / epsInt + 1) * (Nat.clog 2 (m + 2) + 1) ≤ _
        rw [hq_eq]
        have hcl : Nat.clog 2 (m + 2) ≤ m + 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
        have hmB : m + 3 ≤ 2 * B0 := by
          have hm : m ≤ (k + 1) * (n + m + 1) := by nlinarith
          have hB0_3 : 3 ≤ B0 := by
            have : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
            dsimp only [B0]; omega
          omega
        calc 8 * (q + 1) * (Nat.clog 2 (m + 2) + 1)
            ≤ 8 * B0 * (2 * B0) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hB0_q) (by clear * - hcl hmB; omega)
          _ = 16 * B0 ^ 2 := by ring
      have hR_le : PublicInput.R (multiInputOf x') ≤ 32 * B0 ^ 2 := by
        change (multiDataOf x').R ≤ _; unfold KMultiflowData.R
        have hN_le : (multiDataOf x').N ≤ 2 * B0 ^ 2 := by
          rw [hd_eq]; dsimp only [KMultiflowData.N, mkMultiData]
          change 2 + k * n + k * m + U ≤ 2 * B0 ^ 2
          have h1 : k * n + k * m ≤ (k + 1) * (n + m + 1) := by nlinarith
          clear * - hB0_knm hU_B0 h1 hlinB0; omega
        clear * - hN_le hpExp_B0; omega
      have hlog_le : logScale (multiInputOf x') ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hclP : Nat.clog 2 (multiDataOf x').pExp + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]; exact log_poly_bound (by omega) hB0_2
      have hsz_le : PublicInput.size (multiInputOf x') ≤ 50000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by
        change (((multiDataOf x').k * (multiDataOf x').n + 2) +
          ((multiDataOf x').k * (multiDataOf x').m + 2 * (multiDataOf x').k) * 1 ^ 2 *
            (1 ^ 2 + (Nat.clog 2 (multiDataOf x').pExp + 4)) +
          (multiDataOf x').m * (1 + (Nat.clog 2 (multiDataOf x').pExp + 4)) + 1) * (multiDataOf x').pExp *
          (Nat.sqrt (1 / 1) + 1) ≤ _
        have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
        have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
        have hkn : (multiDataOf x').k * (multiDataOf x').n ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have hkm : (multiDataOf x').k * (multiDataOf x').m + 2 * (multiDataOf x').k ≤ 3 * ((k + 1) * (n + m + 1)) := by
          rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have hm1 : (multiDataOf x').m ≤ (k + 1) * (n + m + 1) := by rw [hd_eq]; dsimp only [mkMultiData]; nlinarith
        have h1s : 1 ≤ (k + 1) * (n + m + 1) := by nlinarith
        have hbr : ((multiDataOf x').k * (multiDataOf x').n + 2) +
            ((multiDataOf x').k * (multiDataOf x').m + 2 * (multiDataOf x').k) * 1 ^ 2 *
              (1 ^ 2 + (Nat.clog 2 (multiDataOf x').pExp + 4)) +
            (multiDataOf x').m * (1 + (Nat.clog 2 (multiDataOf x').pExp + 4)) + 1 ≤
            20 * ((k + 1) * (n + m + 1)) * (12 * logU x) := by
          rw [hsq1, mul_one]; clear * - hkn hkm hm1 h1s hclP hlog1; nlinarith
        rw [hsq11]
        calc _ ≤ (20 * ((k + 1) * (n + m + 1)) * (12 * logU x)) * (96 * (q + 1) * logU x) * 2 :=
              Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hpExp_le)
          _ = 46080 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      have htime_le : time.eval (multiInputOf x') ≤ 50000 * time.factor * 12 ^ time.degree * budget x := by
        unfold Budget.eval
        have hpow : (logScale (multiInputOf x')) ^ time.degree ≤ 12 ^ time.degree * (logU x) ^ time.degree := by
          calc _ ≤ (12 * logU x) ^ time.degree := Nat.pow_le_pow_left hlog_le _
            _ = _ := mul_pow _ _ _
        have hpow2 : (logU x) ^ 2 * (logU x) ^ time.degree ≤ (logU x) ^ dTot := by
          rw [← pow_add]; exact Nat.pow_le_pow_right hlog1 (by dsimp only [dTot]; omega)
        calc time.factor * PublicInput.size (multiInputOf x') * (logScale (multiInputOf x')) ^ time.degree
            ≤ time.factor * (50000 * ((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ 2) *
              (12 ^ time.degree * (logU x) ^ time.degree) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le) hpow
          _ = 50000 * time.factor * 12 ^ time.degree *
              (((k + 1) * (n + m + 1)) * (q + 1) * ((logU x) ^ 2 * (logU x) ^ time.degree)) := by ring
          _ ≤ 50000 * time.factor * 12 ^ time.degree * budget x :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow2)
      have hmaxV_B0 : multiMaxVal x' ≤ 12 * B0 := by
        dsimp only [multiMaxVal, x', x, toMultiInput]
        have h1 : n + 4 * m + 2 * k + 11 ≤ 11 * ((k + 1) * (n + m + 1)) := by nlinarith
        dsimp only [B0, Mval] at *; omega
      have hlogIn : TDMachine.logInputSize x ≤ 12 * logU x := by
        rw [hlogU_eq]
        have hm := (inputMetric_le_toMultiInput x).trans (Nat.add_le_add_right (multiInput_metric_le_maxVal x' hval) 1)
        exact logInput_bound x hB0_2 (by omega)
      have hlogMV : Nat.log 2 (multiMaxVal x') + 1 ≤ 12 * logU x := by
        rw [hlogU_eq]
        exact (Nat.add_le_add_right (Nat.log_le_clog 2 _) 1).trans (log_poly_bound (by omega) hB0_2)
      have hbl_eq : multiBitsOf bits x' = bits.eval (multiInputOf x') := by unfold multiBitsOf; rw [if_pos hval]
      have hpadB : padMetaBudget (multiMetaOf x') ≤ 140 * budget x := by
        have hm1 : multiMetaOf x' = [1, k, m, multiMaxVal x'] := by unfold multiMetaOf; rw [if_pos hval]; rfl
        rw [hm1]; simp only [padMetaBudget, padMetaLen, padMetaLog, List.length_cons, List.length_nil]
        have hkm1 : (k + 1) * (m + 1) ≤ (k + 1) * (n + m + 1) := Nat.mul_le_mul_left _ (by omega)
        have hlogD : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        have hprod : (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x') + 1) ≤ 12 * budget x := by
          calc (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x') + 1)
              ≤ ((k + 1) * (n + m + 1)) * (12 * logU x) := Nat.mul_le_mul hkm1 hlogMV
            _ = 12 * (((k + 1) * (n + m + 1)) * logU x) := by ring
            _ ≤ 12 * (((k + 1) * (n + m + 1)) * (q + 1) * (logU x) ^ dTot) := by
                refine Nat.mul_le_mul_left 12 ?_
                calc ((k + 1) * (n + m + 1)) * logU x
                    ≤ ((k + 1) * (n + m + 1) * (q + 1)) * logU x :=
                      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
                  _ ≤ _ := Nat.mul_le_mul_left _ hlogD
        have hlogB : Nat.log 2 (multiMaxVal x') ≤ 12 * budget x := by
          have h1 : (Nat.log 2 (multiMaxVal x') + 1) ≤ (k + 1) * (m + 1) * (Nat.log 2 (multiMaxVal x') + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          omega
        omega
      have hlogU_b : logU x ≤ budget x := by
        dsimp only [budget]
        have h1 : 1 ≤ ((k + 1) * (n + m + 1)) * (q + 1) := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : logU x ≤ (logU x) ^ dTot := by
          have := Nat.pow_le_pow_right hlog1 (show 1 ≤ dTot by dsimp only [dTot]; omega); simpa using this
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      have hM1 : (50000 * time.factor * 12 ^ time.degree + Kinv + 250) * budget x =
          50000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 250 * budget x := by ring
      constructor
      · intro b
        let tr : Trial KMultiflowInput bits.eval := ⟨multiInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
        have hdata : (multiInnerInOf x', List.ofFn fun i => (b i).val) =
            (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) := by
          refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, tr]); intro i _ _; simp [tr]
        rw [hdata]; have hb1 := (hbud tr).trans htime_le; omega
      · have hbl_le : multiBitsOf bits x' ≤ 50000 * time.factor * 12 ^ time.degree * budget x := by
          rw [hbl_eq]; exact (hle (multiInputOf x')).trans htime_le
        have hif : (if multiBitsOf bits x' = 0 then 0 else TDMachine.logInputSize x) ≤ 12 * budget x := by
          split_ifs <;> omega
        omega
    · have hb0 : multiBitsOf bits x' = 0 := by unfold multiBitsOf; rw [if_neg hval]
      have hm0 : multiMetaOf x' = [0, 0, 0, 0] := by unfold multiMetaOf; rw [if_neg hval]
      have hpad0 : padMetaBudget (multiMetaOf x') = 56 := by rw [hm0]; rfl
      have hin0 : multiInnerInOf x' = Code.encode (Value := ℕ) KMultiflowData.emptyData.sections := by
        unfold multiInnerInOf multiDataOf; rw [dif_neg hval]
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hbud1
      have hM1 : (50000 * time.factor * 12 ^ time.degree + Kinv + 250) * budget x =
          50000 * time.factor * 12 ^ time.degree * budget x + Kinv * budget x + 250 * budget x := by ring
      constructor
      · intro b
        have hbits0 : (List.ofFn fun i : Fin (multiBitsOf bits x') => (b i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [hb0]
        rw [hin0, hbits0, hpad0]; dsimp only [Kinv] at hKinv_b hM1 ⊢; omega
      · rw [hb0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hBoundAll
  let bad : ∀ x : MaxMultiflowInput, (Fin (multiBitsOf bits (toMultiInput x)) → Fin 2) → Prop := fun x b =>
    postFlowPosOut (multiExtraMetaOf (toMultiInput x),
      (padMeta (multiMetaOf (toMultiInput x)),
        run (multiInnerInOf (toMultiInput x), List.ofFn fun i => (b i).val))) = none
  obtain ⟨C, hLV⟩ := solvableLasVegas_of_certificate
    (preCleanMultiPosProg bits) postFlowPosProg (preCleanMultiPosProg_wf bits) postFlowPosProg_wf
    (fun x => multiBitsOf bits (toMultiInput x))
    (fun x => (multiExtraMetaOf (toMultiInput x), (multiMetaOf (toMultiInput x), multiInnerInOf (toMultiInput x))))
    (fun z => (z.1.1, (padMeta z.1.2.1, run (z.1.2.2, z.2)))) postFlowPosOut
    (fun x => WPreMulti bits (toMultiInput x))
    (fun x => (110 + 10 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
      (if multiBitsOf bits (toMultiInput x) = 0 then 0 else TDMachine.logInputSize x) + 1))
    (110 + 10 * bits.degree)
    (fun x => by unfold WPreMulti; omega)
    (fun _ => le_rfl)
    (preCleanMultiPosProg_exec bits)
    wrappedCert
    WPost (60 + 60 * (Clog + 2 * dw)) hWPost1
    (fun x b =>
      postFlowPosProg_exec (multiExtraMetaOf (toMultiInput x)) (padMeta (multiMetaOf (toMultiInput x))) _
        (Clog := Clog + 2 * dw)
        (by
          let x' := toMultiInput x
          by_cases hv : isValidMulti x' = true
          · refine ⟨1, x'.2.2.1, x'.2.1, multiMaxVal x',
              List.replicate (padMetaLen [1, x'.2.2.1, x'.2.1, multiMaxVal x']) 0,
              by unfold multiMetaOf; rw [if_pos hv]; rfl, Or.inr rfl, fun _ => ?_⟩
            rw [List.length_replicate]; dsimp only [padMetaLen]
            have hltW : inputMetric (multiExtraMetaOf x',
                (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 2 < WPost x := by
              have h1 := hWPostBound x b
              have h2 : inputMetric (multiExtraMetaOf x',
                  (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 4 ≤
                  (inputMetric (multiExtraMetaOf x',
                    (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 4) ^ 2 :=
                Nat.le_self_pow (by decide : 2 ≠ 0) _
              dsimp only [x'] at h2 ⊢; omega
            have hltC : inputMetric (multiExtraMetaOf x',
                (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 2 <
                Cw * (inputMetric x + 2) ^ dw :=
              lt_of_lt_of_le hltW ((by omega : WPost x ≤ WPreMulti bits x' + WPost x + multiBitsOf bits x').trans (hCw x))
            have hxm : inputMetric x ≤ multiMaxVal x' + 1 :=
              (inputMetric_le_toMultiInput x).trans (Nat.add_le_add_right (multiInput_metric_le_maxVal x' hv) 1)
            have hmv_ge : 1 ≤ multiMaxVal x' := by rcases x with ⟨_,_,_,_,_,_,_,_⟩; dsimp only [x', toMultiInput, multiMaxVal]; omega
            have hpow2 : (inputMetric x + 2) ^ dw ≤ (2 * (multiMaxVal x' + 2)) ^ dw :=
              Nat.pow_le_pow_left (by omega) dw
            have hltC' : inputMetric (multiExtraMetaOf x',
                (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 2 <
                (Cw * 2 ^ dw) * (multiMaxVal x' + 2) ^ dw := by
              have : (2 * (multiMaxVal x' + 2)) ^ dw = 2 ^ dw * (multiMaxVal x' + 2) ^ dw := mul_pow _ _ _
              calc _ < Cw * (inputMetric x + 2) ^ dw := hltC
                _ ≤ Cw * (2 ^ dw * (multiMaxVal x' + 2) ^ dw) := Nat.mul_le_mul_left Cw (this ▸ hpow2)
                _ = (Cw * 2 ^ dw) * (multiMaxVal x' + 2) ^ dw := by ring
            have hlog := log_post_le_Clog hltC' (le_refl (multiMaxVal x'))
            have hlogCw : Nat.log 2 (2 * (Cw * 2 ^ dw) + 2) ≤ Nat.log 2 (2 * Cw + 2) + 2 * dw := by
              have hle2 : 2 * (Cw * 2 ^ dw) + 2 ≤ (2 * Cw + 2) * 2 ^ dw := by
                have h1 : 1 ≤ 2 ^ dw := Nat.pow_pos (by decide)
                have h2 : (2 * Cw + 2) * 2 ^ dw = 2 * (Cw * 2 ^ dw) + 2 * 2 ^ dw := by ring
                omega
              have hlt1 : 2 * Cw + 2 < 2 ^ (Nat.log 2 (2 * Cw + 2) + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
              have hle3 : 2 * (Cw * 2 ^ dw) + 2 ≤ 2 ^ (Nat.log 2 (2 * Cw + 2) + 1 + dw) := by
                rw [pow_add]; exact hle2.trans (Nat.mul_le_mul_right _ hlt1.le)
              have h1 := Nat.log_mono_right (b := 2) hle3
              rw [Nat.log_pow (by decide : 1 < 2)] at h1
              by_cases hdw0 : dw = 0
              · subst hdw0; simp
              · omega
            have hlog' : Nat.log 2 (2 * inputMetric (multiExtraMetaOf x',
                (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) + 2) + 2 ≤
                (Clog + 2 * dw) * (Nat.log 2 (multiMaxVal x') + 1) :=
              hlog.trans (Nat.mul_le_mul_right _ (by dsimp only [Clog]; omega))
            calc (x'.2.2.1 + 1) * (x'.2.1 + 1) * (Nat.log 2 (2 * inputMetric _ + 2) + 2)
                ≤ (x'.2.2.1 + 1) * (x'.2.1 + 1) * ((Clog + 2 * dw) * (Nat.log 2 (multiMaxVal x') + 1)) :=
                  Nat.mul_le_mul_left _ hlog'
              _ = (Clog + 2 * dw) * ((x'.2.2.1 + 1) * (x'.2.1 + 1) * (Nat.log 2 (multiMaxVal x') + 1)) := by ring
              _ ≤ (Clog + 2 * dw) * ((x'.2.2.1 + 1) * (x'.2.1 + 1) * (Nat.log 2 (multiMaxVal x') + 1) + 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_succ _)
          · exact ⟨0, 0, 0, 0, [], by unfold multiMetaOf; rw [if_neg hv]; simp [padMeta, padMetaLen], Or.inl rfl, fun h => by omega⟩)
        (hWPostBound x b))
    ⟨Cw, dw, hCw⟩
    (fun x => M * budget x)
    (fun x b => (hM x).1 b)
    (fun x => (2 * M) * budget x)
    (fun x => by
      have h2 := (hM x).2
      have hd : (2 * M) * budget x = M * budget x + M * budget x := by ring
      omega)
    spec
    (fun ⟨n, m, k, _⟩ => 1 / ((k * (n + m) + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x b y hy => by
      apply hspec
      rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
      dsimp only
      intro ⟨hV, hE⟩ hk1 hePos heLe hcaps hsrc hsink hne
      let pairs : Fin k → ℕ × ℕ := fun i => (s i, t i)
      let x' : MultiflowInput := ⟨n, m, k, G, cap, pairs, eps⟩
      have hval : isValidMulti x' = true := by
        simp only [isValidMulti, x', pairs, decide_eq_true_eq]
        exact ⟨hV, hE, hk1, hePos, heLe, hcaps, fun i => ⟨hsrc i, hsink i, hne i⟩⟩
      have hbl_eq : multiBitsOf bits x' = bits.eval (multiInputOf x') := by unfold multiBitsOf; rw [if_pos hval]
      let tr : Trial KMultiflowInput bits.eval := ⟨multiInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
      have hdata : (multiInnerInOf x', List.ofFn fun i => (b i).val) =
          (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) := by
        refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, tr, x', pairs, toMultiInput]); intro i _ _; simp [tr]
      set out := run (multiInnerInOf x', List.ofFn fun i => (b i).val)
      have hmeta : padMeta (multiMetaOf x') = [1, k, m, multiMaxVal x'] ++
          List.replicate (padMetaLen [1, k, m, multiMaxVal x']) 0 := by unfold multiMetaOf; rw [if_pos hval]; rfl
      let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
        let p := G.endpoints e; [p.1.val, p.2.val]).flatten
      have hextra : multiExtraMetaOf x' = epFlat ++ List.ofFn t := by
        unfold multiExtraMetaOf; rw [if_pos hval]
      change postFlowPosOut (multiExtraMetaOf x', (padMeta (multiMetaOf x'), out)) = some y at hy
      rw [hmeta, hextra] at hy
      have hfl1 : out.1 = 1 := by
        rcases out with ⟨fl, D, fs, ps⟩
        unfold postFlowPosOut at hy; simp only [List.cons_append] at hy
        split_ifs at hy with h1; exact h1.1
      have hacc0 : KMultiflowInput.accepts (multiInputOf x') out := by
        have hc := hcorr tr; rw [← hdata] at hc
        rcases hc with ⟨_, ha⟩ | ⟨h0, _⟩
        · exact ha
        · dsimp only [out] at hfl1; omega
      have hd_eq : multiDataOf x' = mkMultiData cap pairs eps hE hsrc hsink := by
        unfold multiDataOf; dsimp only [x']; rw [dif_pos hval]
      have hin_eq : multiInputOf x' =
          ⟨mkMultiData cap pairs eps hE hsrc hsink, hd_eq ▸ (multiInputOf x').2⟩ := Subtype.ext hd_eq
      have hacc : KMultiflowInput.accepts ⟨mkMultiData cap pairs eps hE hsrc hsink,
          hd_eq ▸ (multiInputOf x').2⟩ out := hin_eq ▸ hacc0
      set Meff := max 1 (multiMaxM cap)
      set U := Meff * eps.den
      have hMeff1 : 1 ≤ Meff := le_max_left 1 _
      have hUpos : 0 < U := Nat.mul_pos hMeff1 eps.den_pos
      have hepsEq : ((mkMultiData cap pairs eps hE hsrc hsink).eps : ℝ) /
          ((mkMultiData cap pairs eps hE hsrc hsink).U : ℝ) = (eps : ℝ) :=
        rat_eps_scaled_eq eps hePos Meff hMeff1
      rcases out with ⟨fl, D, fs, ps⟩
      unfold postFlowPosOut at hy; simp only [List.cons_append] at hy
      split_ifs at hy with h1
      injection hy with hy'; subst hy'
      obtain ⟨hD, hflen, hfeas, hopt⟩ := hacc
      let extra := epFlat ++ List.ofFn t
      let fRaw : Fin k → Fin m → ℚ := fun i e =>
        ((nonnegDiff (fs.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
      let keep : Fin k → Prop := fun i =>
        commEndpointSum extra fs m i.val 0 ≤ commEndpointSum extra fs m i.val 1
      let f : Fin k → Fin m → ℚ := fun i e => if keep i then fRaw i e else 0
      have hfRawEq : (fun i e => (fRaw i e : ℝ)) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) := by
        funext i e; exact nonnegDiff_commFlow_eq (fl, D, fs, ps) hD hfeas.1 i e
      have hfRawEq_at : ∀ i e, (fRaw i e : ℝ) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i e :=
        fun i e => congrFun (congrFun hfRawEq i) e
      have hfRaw_nn : ∀ i (e : G.edgeSet), 0 ≤ fRaw i e.1 := fun i e => by
        have h0 := hfeas.1 i e.1; dsimp only [mkMultiData] at h0
        rw [← hfRawEq_at i e.1] at h0; exact Rat.cast_nonneg.mp h0
      have hkeep_iff : ∀ i : Fin k, keep i ↔ 0 ≤ G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩ := fun i =>
        commEndpointSum_eq_netIn hE hD t hsink fs i
      have hnetIn_zero : ∀ v : Fin n, G.netIn (fun _ : G.edgeSet => (0 : ℚ)) v = 0 := fun v => by
        unfold MultiDigraph.netIn MultiDigraph.inflow MultiDigraph.outflow; simp
      have hnetIn_f : ∀ i (v : Fin n),
          G.netIn (fun e => f i e.1) v = if keep i then G.netIn (fun e => fRaw i e.1) v else 0 := fun i v => by
        by_cases hk : keep i
        · simp only [hk, ↓reduceIte, f]
        · simp only [hk, ↓reduceIte, f]; exact hnetIn_zero v
      refine ⟨f, rfl, ⟨fun i e => ?_, fun e => ?_, fun i v h1v h2v => ?_, fun i => ?_⟩, fun g ⟨hg0, hgcap, hgcons, _⟩ => ?_⟩
      · dsimp only [f]; split_ifs
        · exact hfRaw_nn i e
        · exact le_rfl
      · have hle_raw : ∑ i : Fin k, f i e.1 ≤ ∑ i : Fin k, fRaw i e.1 :=
          Finset.sum_le_sum fun i _ => by dsimp only [f]; split_ifs <;> [exact le_rfl; exact hfRaw_nn i e]
        refine hle_raw.trans ?_
        apply Rat.cast_le (K := ℝ).mp
        rw [Rat.cast_sum]
        have hcap_e := hfeas.2.1 e.1
        dsimp only [mkMultiData] at hcap_e
        rw [scaled_nat_div_eq _ _ hUpos] at hcap_e
        have hsum_f : (∑ i : Fin k, (fRaw i e.1 : ℝ)) = ∑ i : Fin k, Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i e.1 :=
          Finset.sum_congr rfl fun i _ => hfRawEq_at i e.1
        rw [hsum_f]
        exact_mod_cast hcap_e
      · rw [hnetIn_f]
        split_ifs
        · apply Rat.cast_injective (α := ℝ)
          rw [netIn_eq_inflow_real hE (fun e => fRaw i e.1) v, Rat.cast_zero]
          have hf2 := hfeas.2.2.1 i v h1v h2v
          dsimp only [mkMultiData, KMultiflowData.graph, pairs] at hf2
          have hf_i : (fun e : Fin m => (fRaw i e : ℝ)) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i :=
            funext fun e => hfRawEq_at i e
          rw [hf_i]; convert hf2
        · rfl
      · rw [hnetIn_f]
        split_ifs with hk
        · exact (hkeep_iff i).mp hk
        · exact le_rfl
      · have hst : ∀ i, (⟨s i, hsrc i⟩ : Fin n) ≠ ⟨t i, hsink i⟩ := fun i h => hne i (congrArg Fin.val h)
        have hg_feas : (mkMultiData cap pairs eps hE hsrc hsink).Feasible (fun i e => (g i e : ℝ)) := by
          refine ⟨fun i e => Rat.cast_nonneg.mpr (hg0 i ⟨e, hE.symm ▸ Set.mem_univ e⟩), fun e => ?_, fun i v h1v h2v => ?_, fun i => ?_⟩
          · dsimp only [mkMultiData]; rw [scaled_nat_div_eq _ _ hUpos]
            have h : (∑ i : Fin k, (g i e : ℝ)) ≤ (cap ⟨e, hE.symm ▸ Set.mem_univ e⟩ : ℝ) := by
              exact_mod_cast hgcap ⟨e, hE.symm ▸ Set.mem_univ e⟩
            exact h
          · dsimp only [mkMultiData, KMultiflowData.graph, pairs]
            rw [← netIn_eq_inflow_real hE (fun e => g i e.1) v, hgcons i v h1v h2v, Rat.cast_zero]
          · dsimp only [mkMultiData, KMultiflowData.graph, pairs]
            rw [← netIn_eq_inflow_real hE (fun e => g i e.1) _, ← netIn_eq_inflow_real hE (fun e => g i e.1) _]
            have hnetR : ∀ v, G.netIn (fun e => (g i e.1 : ℝ)) v = ((G.netIn (fun e => g i e.1) v : ℚ) : ℝ) := fun v => by
              unfold MultiDigraph.netIn MultiDigraph.inflow MultiDigraph.outflow
              push_cast; congr 1 <;> refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
            rw [← hnetR, ← hnetR]
            exact netIn_s_eq_neg_t G (fun e => (g i e.1 : ℝ)) (hst i) fun v h1v h2v => by
              rw [hnetR, hgcons i v h1v h2v, Rat.cast_zero]
        have ho := hopt (fun i e => (g i e : ℝ)) hg_feas
        dsimp only [KMultiflowData.ε, KMultiflowData.totalValue, mkMultiData, KMultiflowData.graph, pairs] at ho hepsEq
        rw [hepsEq] at ho
        have hsum_g : (∑ i : Fin k, ((G.netIn (fun e => g i e.1) ⟨t i, hsink i⟩ : ℚ) : ℝ)) =
            ∑ i : Fin k, (BlockFlow.Digraph.mk (fun e : Fin m => (G.endpoints ⟨e, hE.symm ▸ Set.mem_univ e⟩).1)
              (fun e : Fin m => (G.endpoints ⟨e, hE.symm ▸ Set.mem_univ e⟩).2)).inflow
              (fun e : Fin m => (g i e : ℝ)) ⟨t i, hsink i⟩ :=
          Finset.sum_congr rfl fun i _ => netIn_eq_inflow_real hE (fun e => g i e.1) _
        have hsum_fRaw : (∑ i : Fin k, ((G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩ : ℚ) : ℝ)) =
            ∑ i : Fin k, (BlockFlow.Digraph.mk (fun e : Fin m => (G.endpoints ⟨e, hE.symm ▸ Set.mem_univ e⟩).1)
              (fun e : Fin m => (G.endpoints ⟨e, hE.symm ▸ Set.mem_univ e⟩).2)).inflow
              (Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i) ⟨t i, hsink i⟩ :=
          Finset.sum_congr rfl fun i _ => by
            rw [netIn_eq_inflow_real hE (fun e => fRaw i e.1) _]
            have hf_i : (fun e : Fin m => (fRaw i e : ℝ)) = Output.commFlow (fl, D, fs, ps) (k := k) (m := m) i :=
              funext fun e => hfRawEq_at i e
            rw [hf_i]
        have h1R : (1 - (eps : ℝ)) * (∑ i : Fin k, ((G.netIn (fun e => g i e.1) ⟨t i, hsink i⟩ : ℚ) : ℝ)) ≤
            ∑ i : Fin k, ((G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩ : ℚ) : ℝ) := by
          rw [hsum_g, hsum_fRaw]; exact ho
        have h1Q : (1 - eps) * (∑ i : Fin k, G.netIn (fun e => g i e.1) ⟨t i, hsink i⟩) ≤
            ∑ i : Fin k, G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩ := by exact_mod_cast h1R
        have hge_f : ∑ i : Fin k, G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩ ≤
            ∑ i : Fin k, G.netIn (fun e => f i e.1) ⟨t i, hsink i⟩ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hnetIn_f]
          by_cases hk : keep i
          · rw [if_pos hk]
          · rw [if_neg hk]
            have hneg : ¬ (0 ≤ G.netIn (fun e => fRaw i e.1) ⟨t i, hsink i⟩) := mt (hkeep_iff i).mpr hk
            exact le_of_not_ge hneg
        exact h1Q.trans hge_f)
    (fun x => by
      rcases x with ⟨n, m, k, G, cap, s, t, eps⟩
      set x : MaxMultiflowInput := ⟨n, m, k, G, cap, s, t, eps⟩
      set x' : MultiflowInput := toMultiInput x
      let pairs : Fin k → ℕ × ℕ := fun i => (s i, t i)
      by_cases hval : isValidMulti x' = true
      · have hbl_eq : multiBitsOf bits x' = bits.eval (multiInputOf x') := by unfold multiBitsOf; rw [if_pos hval]
        have hmeta : padMeta (multiMetaOf x') = [1, k, m, multiMaxVal x'] ++
            List.replicate (padMetaLen [1, k, m, multiMaxVal x']) 0 := by unfold multiMetaOf; rw [if_pos hval]; rfl
        have hExLen : (multiExtraMetaOf x').length = 2 * m + k := by
          have hall := hval; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
          have heC : G.edgeSet.toFinite.toFinset.card = m := by have h1 : G.edgeSet.toFinite.toFinset = Finset.univ := (by ext e; simp [hall.2.1]); rw [h1, Finset.card_univ, Fintype.card_fin]
          have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = m := by
            rw [Finset.length_sort]; refine Eq.trans ?_ heC
            refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
              (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
          have hepL : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
              let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length = 2 * m := by
            rw [List.length_flatten, List.map_map]
            have hc : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
                (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) = List.replicate m 2 := by
              apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub]); intro i _ _; simp
            rw [hc, List.sum_replicate, smul_eq_mul]; omega
          unfold multiExtraMetaOf; rw [if_pos hval]
          dsimp only [x', x, toMultiInput]
          rw [List.length_append, List.length_ofFn, hepL]
        have hsub : ∀ b : Fin (multiBitsOf bits x') → Fin 2, bad x b →
            B ⟨multiInputOf x', fun i => b (i.cast hbl_eq.symm)⟩ := by
          intro b hbad
          let tr : Trial KMultiflowInput bits.eval := ⟨multiInputOf x', fun i => b (i.cast hbl_eq.symm)⟩
          have hdata : (multiInnerInOf x', List.ofFn fun i => (b i).val) =
              (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) := by
            refine Prod.ext rfl ?_; apply List.ext_getElem (by simp [hbl_eq, tr]); intro i _ _; simp [tr]
          have hc := hcorr tr
          rcases hc with ⟨hfl1, hacc⟩ | ⟨_, hB⟩
          · exfalso
            dsimp only [bad] at hbad
            change postFlowPosOut (multiExtraMetaOf x', (padMeta (multiMetaOf x'), run (multiInnerInOf x', List.ofFn fun i => (b i).val))) = none at hbad
            rw [hmeta, hdata] at hbad
            rcases h : run (Code.encode (Value := ℕ) (PublicInput.encode tr.input), (List.ofFn tr.bits).map Fin.val) with ⟨fl, D, fs, ps⟩
            rw [h] at hfl1 hacc hbad
            have hall := hval; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
            have hd_eq : multiDataOf x' =
                mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
              unfold multiDataOf; rw [dif_pos hval]; rfl
            have hin_eq : multiInputOf x' =
                ⟨mkMultiData cap pairs eps hall.2.1
                  (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1),
                 hd_eq ▸ (multiInputOf x').2⟩ := Subtype.ext hd_eq
            have hacc' : KMultiflowInput.accepts ⟨mkMultiData cap pairs eps hall.2.1
                (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1),
                hd_eq ▸ (multiInputOf x').2⟩ (fl, D, fs, ps) := hin_eq ▸ hacc
            obtain ⟨hD, hflen, _, _⟩ := hacc'
            dsimp only at hfl1 hD
            have hkm_eq : fs.length = k * m := hflen
            unfold postFlowPosOut at hbad; simp [hfl1, hD, hkm_eq, hExLen] at hbad
          · exact hB
        let e : (Fin (multiBitsOf bits x') → Fin 2) ≃ (Fin (bits.eval (multiInputOf x')) → Fin 2) :=
          Equiv.arrowCongr (finCongr hbl_eq) (Equiv.refl _)
        have hcard : (Finset.univ.filter fun b => bad x b).card ≤
            (Finset.univ.filter fun b : Fin (bits.eval (multiInputOf x')) → Fin 2 => B ⟨multiInputOf x', b⟩).card := by
          have hinj : ((Finset.univ.filter fun b => bad x b).image e).card =
              (Finset.univ.filter fun b => bad x b).card := Finset.card_image_of_injective _ e.injective
          rw [← hinj]
          refine Finset.card_le_card fun b' hb' => ?_
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hb' ⊢
          obtain ⟨b, hbad, rfl⟩ := hb'; exact hsub b hbad
        have hRge : k * (n + m) + 2 ≤ PublicInput.R (multiInputOf x') := by
          have hall := hval; simp only [isValidMulti, x', x, toMultiInput, decide_eq_true_eq] at hall
          have hd_eq : multiDataOf x' =
              mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1) := by
            unfold multiDataOf; rw [dif_pos hval]; rfl
          change k * (n + m) + 2 ≤ (multiDataOf x').R
          rw [hd_eq]; unfold KMultiflowData.R KMultiflowData.N; dsimp only [mkMultiData]
          have : k * (n + m) = k * n + k * m := by ring
          omega
        have hf1 : ((Finset.univ.filter fun b => bad x b).card : ℚ) / 2 ^ multiBitsOf bits x' ≤
            1 / (PublicInput.R (multiInputOf x') : ℚ) ^ a := by
          rw [show (2 : ℚ) ^ multiBitsOf bits x' = (2 : ℚ) ^ bits.eval (multiInputOf x') by rw [hbl_eq]]
          have hcardQ : ((Finset.univ.filter fun b => bad x b).card : ℚ) ≤
              ((Finset.univ.filter fun b : Fin (bits.eval (multiInputOf x')) → Fin 2 => B ⟨multiInputOf x', b⟩).card : ℚ) := by
            exact_mod_cast hcard
          exact (div_le_div_of_nonneg_right hcardQ (by positivity)).trans (hfail (multiInputOf x'))
        have hmono := inv_pow_mono_rat (a := a) (show 1 ≤ k * (n + m) + 2 by omega) hRge
        have hcast : ((k * (n + m) + 2 : ℕ) : ℚ) = (k * (n + m) + 2 : ℚ) := by push_cast; ring
        rw [hcast] at hmono
        exact hf1.trans hmono
      · have hzero : Finset.univ.filter (fun b => bad x b) = ∅ := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [bad]; change postFlowPosOut (multiExtraMetaOf x', (padMeta (multiMetaOf x'), _)) ≠ none
          unfold multiMetaOf; rw [if_neg hval]; simp [padMeta, padMetaLen, postFlowPosOut]
        rw [hzero, Finset.card_empty, Nat.cast_zero, zero_div]
        exact div_nonneg zero_le_one (pow_nonneg (by norm_cast; omega) a))
    (fun ⟨n, m, k, _⟩ => by
      have hm : (2 : ℚ) ≤ (k * (n + m) + 2 : ℚ) := by norm_cast; omega
      simpa [a] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hm)
  refine ⟨C * (2 * M), dTot, ?_⟩
  have hrew : (fun x : MaxMultiflowInput => ((C * (2 * M * budget x) : ℕ) : ℝ)) =
      (fun ⟨n, m, k, _, cap, _, _, ε⟩ =>
        let U := ⨆ e, cap e
        ((C * (2 * M) * ((k + 1) * (n + m + 1)) * (⌊ε⁻¹⌋₊ + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + U + ε.den + 2) + 1) ^ dTot : ℕ) : ℝ)) := by
    funext ⟨n, m, k, G, cap, s, t, ε⟩; congr 1; dsimp only [budget, logU, multiMaxM]; simp only [iSup]; rw [natFloor_inv_eq]; ring
  rw [hrew] at hLV
  exact hLV

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity
