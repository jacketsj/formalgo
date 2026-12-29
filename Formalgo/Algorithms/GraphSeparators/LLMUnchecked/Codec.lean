import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codec for `GraphSeparators`

LLM-generated; not checked by a human.

Reads a `SimpleGraph (Fin n)` adjacency list in a single linear pass using a two-level heap table
(`adjPtrs[n]`, `degs[n]`, and one row array per vertex), validates `2 ≤ n`, sets `U := n` and
`delta := 1`, computes `bits.eval`, and emits `UnifiedVertexCutData.sections`. Reuses `postCutProg`
from `Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec` verbatim for output decoding.
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Codec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec
open BlockFlow.Word.DirectedSpectral

/-- Public input matching `GraphSeparators.Input`. -/
abbrev PubInput := Σ n, SimpleGraph (Fin n)

/-- Public output matching `GraphSeparators.Output`. -/
abbrev PubOutput := Σ n, Set (Fin n)

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-! ## 1. Canonical arc list and `UnifiedVertexCutData` construction -/

/-- Sorted list of neighbors of `u` in `Γ`. -/
noncomputable def adjVerts {n : ℕ} (Γ : SimpleGraph (Fin n)) (u : Fin n) : List (Fin n) :=
  ({v : Fin n | Γ.Adj u v} : Set (Fin n)).toFinite.toFinset.sort

/-- Sorted list of neighbor indices (`ℕ`) of `u` in `Γ`. -/
noncomputable def adjList {n : ℕ} (Γ : SimpleGraph (Fin n)) (u : Fin n) : List ℕ :=
  (adjVerts Γ u).map Fin.val

/-- Canonical directed arc list `(u, v)` obtained by concatenating sorted adjacency lists. -/
noncomputable def adjPairs {n : ℕ} (Γ : SimpleGraph (Fin n)) : List (Fin n × Fin n) :=
  (List.ofFn fun u : Fin n => (adjVerts Γ u).map fun v => (u, v)).flatten

theorem mem_adjVerts {n : ℕ} (Γ : SimpleGraph (Fin n)) (u v : Fin n) :
    v ∈ adjVerts Γ u ↔ Γ.Adj u v := by
  simp [adjVerts, Finset.mem_sort]

theorem mem_adjPairs {n : ℕ} (Γ : SimpleGraph (Fin n)) (u v : Fin n) :
    (u, v) ∈ adjPairs Γ ↔ Γ.Adj u v := by
  simp only [adjPairs, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨u', rfl⟩, hmem⟩
    obtain ⟨w, hw, hpair⟩ := List.mem_map.mp hmem
    have hu : u' = u := congrArg Prod.fst hpair
    have hv : w = v := congrArg Prod.snd hpair
    subst hu; subst hv
    exact (mem_adjVerts Γ u' w).mp hw
  · intro huv
    exact ⟨(adjVerts Γ u).map fun w => (u, w), ⟨u, rfl⟩,
      List.mem_map.mpr ⟨v, (mem_adjVerts Γ u v).mpr huv, rfl⟩⟩

theorem nodup_adjPairs {n : ℕ} (Γ : SimpleGraph (Fin n)) : (adjPairs Γ).Nodup := by
  unfold adjPairs
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hl
    exact (Finset.sort_nodup _ _).map (fun _ _ h => congrArg Prod.snd h)
  · rw [List.pairwise_ofFn]
    intro u₁ u₂ hlt
    intro p hp₁ hp₂
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact (ne_of_lt hlt) (congrArg Prod.fst h2).symm

theorem adjVerts_length {n : ℕ} (Γ : SimpleGraph (Fin n)) (u : Fin n) :
    (adjVerts Γ u).length =
      (open Classical in (Finset.univ.filter fun v : Fin n => Γ.Adj u v).card) := by
  classical
  unfold adjVerts
  rw [Finset.length_sort]
  congr 1; ext v; simp

theorem adjPairs_length_eq_sum_deg {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    (adjPairs Γ).length =
      (open Classical in ∑ u : Fin n, (Finset.univ.filter fun v : Fin n => Γ.Adj u v).card) := by
  classical
  unfold adjPairs
  rw [List.length_flatten, List.map_ofFn]
  have hcomp : (List.length ∘ fun u : Fin n => (adjVerts Γ u).map fun v => (u, v)) =
      fun u : Fin n => (Finset.univ.filter fun v : Fin n => Γ.Adj u v).card := by
    funext u; simp [adjVerts_length]
  rw [hcomp, List.sum_ofFn]

theorem adjPairs_length_eq_two_mul_edgeCard {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    (adjPairs Γ).length = 2 * Γ.edgeSet.ncard := by
  classical
  rw [adjPairs_length_eq_sum_deg]
  have hdeg : ∀ u : Fin n,
      (Finset.univ.filter fun v : Fin n => Γ.Adj u v).card = Γ.degree u := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1; ext v; simp [SimpleGraph.mem_neighborSet]
  simp_rw [hdeg]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  congr 1
  rw [← Set.ncard_coe_finset Γ.edgeFinset, SimpleGraph.coe_edgeFinset]

/-- Construct `UnifiedVertexCutData` from `(Γ, U, delta)` using `adjPairs Γ`. -/
noncomputable def mkSepData {n : ℕ} (Γ : SimpleGraph (Fin n)) (U delta : ℕ) :
    UnifiedVertexCutData where
  n := n
  m := (adjPairs Γ).length
  U := U
  delta := delta
  tail e := ((adjPairs Γ)[e.val]'e.isLt).1
  head e := ((adjPairs Γ)[e.val]'e.isLt).2

theorem mkSepData_isBidirected {n : ℕ} (Γ : SimpleGraph (Fin n)) (U delta : ℕ) :
    DirectedSpectralCuts.Math.IsBidirectedOf (mkSepData Γ U delta).toDigraph Γ where
  adj_of_arc e := (mem_adjPairs Γ _ _).mp (List.getElem_mem e.isLt)
  exists_arc u v huv := by
    have hmem : (u, v) ∈ adjPairs Γ := (mem_adjPairs Γ u v).mpr huv
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  injective e₁ e₂ ht hh := by
    have hp : (adjPairs Γ)[e₁.val]'e₁.isLt = (adjPairs Γ)[e₂.val]'e₂.isLt := Prod.ext ht hh
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_adjPairs Γ)).mp hp)

/-- Decidable validity test checked by `preSepProg`. -/
def isValidSep (x : PubInput) : Bool :=
  decide (2 ≤ x.1)

/-- `UnifiedVertexCutData` selected for `x` (falls back to `emptyData` when invalid). -/
noncomputable def sepDataOf (x : PubInput) : UnifiedVertexCutData :=
  if isValidSep x then mkSepData x.2 x.1 1 else UnifiedVertexCutData.emptyData

theorem sepDataOf_valid (x : PubInput) : (sepDataOf x).Valid := by
  unfold sepDataOf
  split_ifs with h
  · simp only [isValidSep, decide_eq_true_eq] at h
    exact ⟨h, by simp [mkSepData]; omega, by simp [mkSepData], by simp [mkSepData]; omega⟩
  · exact UnifiedVertexCutData.emptyData_valid

/-- Valid `UnifiedVertexCutInput` constructed from `x`. -/
noncomputable def sepInputOf (x : PubInput) : UnifiedVertexCutInput :=
  ⟨sepDataOf x, sepDataOf_valid x⟩

/-- Random bit budget requested by `preSepProg` (`0` on invalid inputs). -/
noncomputable def sepBitsOf (bits : Budget) (x : PubInput) : ℕ :=
  if isValidSep x then bits.eval (sepInputOf x) else 0

/-- Metadata `[1, n]` on valid inputs, `[0, 0]` on invalid inputs (shared with `postCutProg`). -/
def sepMetaOf (x : PubInput) : List ℕ :=
  if isValidSep x then [1, x.1] else [0, 0]

/-- Inner flat encoding `Code.encode (sepDataOf x).sections`. -/
noncomputable def sepInnerInOf (x : PubInput) : List ℕ :=
  Code.encode (Value := ℕ) (sepDataOf x).sections

/-! ## 2. Exact `Code.encode` characterizations -/

theorem code_pubSepInput (x : PubInput) :
    let ⟨n, Γ⟩ := x
    Code.encode (Value := ℕ) x =
      [n, n] ++ (List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u).flatten := by
  rcases x with ⟨n, Γ⟩
  dsimp only
  change [n] ++ Code.encode (Value := ℕ) Γ = _
  rw [code_simpleGraph_eq]
  have hrow : (List.ofFn fun u : Fin n =>
      Code.encode (Value := ℕ) ({v : Fin n | Γ.Adj u v} : Set (Fin n))) =
      List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, code_set_fin, adjList, adjVerts, List.length_map, Finset.length_sort]
  rw [hrow]; simp [List.append_assoc]

theorem code_sepSections (u : UnifiedVertexCutData) :
    Code.encode (Value := ℕ) u.sections =
      [2, 1, 4, u.n, u.m, u.U, u.delta, u.m] ++
        (List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten := by
  have henc1 : ∀ l : List ℕ, Code.encode (Value := ℕ) l = l.length :: l := code_list_nat
  have henc2 : ∀ ll : List (List ℕ),
      Code.encode (Value := ℕ) ll = ll.length :: (ll.map fun r => r.length :: r).flatten := fun ll => by
    change [ll.length] ++ ll.flatMap (fun r => Code.encode (Value := ℕ) r) = _
    simp only [henc1, flatMap_eq_flatten_map, List.singleton_append]
  have henc3 : ∀ lll : List (List (List ℕ)),
      Code.encode (Value := ℕ) lll =
        lll.length :: (lll.map fun t => t.length :: (t.map fun r => r.length :: r).flatten).flatten := fun lll => by
    change [lll.length] ++ lll.flatMap (fun t => Code.encode (Value := ℕ) t) = _
    simp only [henc2, flatMap_eq_flatten_map, List.singleton_append]
  rw [henc3]; unfold UnifiedVertexCutData.sections
  simp [List.map_ofFn, Function.comp_def, List.append_assoc]

theorem code_sepSections_length (u : UnifiedVertexCutData) :
    (Code.encode (Value := ℕ) u.sections).length = 8 + 3 * u.m := by
  rw [code_sepSections]
  have h1 : (List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten.length = 3 * u.m := by
    rw [List.length_flatten, List.map_ofFn]
    have hc : (List.length ∘ fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]) = fun _ => 3 := by
      funext _; rfl
    have hr : (List.ofFn fun _ : Fin u.m => 3) = List.replicate u.m 3 := by
      apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    rw [hc, hr, List.sum_replicate, smul_eq_mul]; omega
  simp only [List.length_append, List.length_cons, List.length_nil, h1]

theorem mkSepData_arcs_flatten {n : ℕ} (Γ : SimpleGraph (Fin n)) (U delta : ℕ) :
    (List.ofFn fun e : Fin (mkSepData Γ U delta).m =>
        [2, ((mkSepData Γ U delta).tail e).val, ((mkSepData Γ U delta).head e).val]).flatten =
      (List.ofFn fun u : Fin n =>
        ((adjList Γ u).map fun v => [2, u.val, v]).flatten).flatten := by
  have h1 : (List.ofFn fun e : Fin (mkSepData Γ U delta).m =>
      [2, ((mkSepData Γ U delta).tail e).val, ((mkSepData Γ U delta).head e).val]) =
      (adjPairs Γ).map fun p => [2, p.1.val, p.2.val] := by
    apply List.ext_getElem (by simp [mkSepData])
    intro i hi _
    simp [mkSepData]
  rw [h1]
  unfold adjPairs
  rw [List.map_flatten, List.flatten_flatten, List.map_ofFn, List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  simp [Function.comp_def, adjList]

theorem code_emptySepSections :
    Code.encode (Value := ℕ) UnifiedVertexCutData.emptyData.sections =
      [2, 1, 4, 2, 0, 1, 1, 0] := by
  rw [code_sepSections]; simp [UnifiedVertexCutData.emptyData]

/-! ## 3. Linear-time `AlgoIR` pre-codec `preSepProg` -/

-- Variable layout (`mainLocals := 16`)
private abbrev vN       : Var := 0
private abbrev vN2      : Var := 1
private abbrev vAdjPtrs : Var := 2
private abbrev vDegs    : Var := 3
private abbrev vM       : Var := 4
private abbrev vU0      : Var := 5
private abbrev vD       : Var := 6
private abbrev vRow     : Var := 7
private abbrev vIdx     : Var := 8
private abbrev vTmp     : Var := 9
private abbrev vU       : Var := 10
private abbrev vDel     : Var := 11
private abbrev vArg     : Var := 12
private abbrev vClR     : Var := 13
private abbrev vPowR    : Var := 14
private abbrev vR       : Var := 15

/-- Parse `[n, n] ++ rows` into `vN`, `vM`, `vAdjPtrs[0..n-1]`, `vDegs[0..n-1]`,
setting `vU := n` and `vDel := 1`, with row arrays at heap indices `2, 3, ..., n + 1`. -/
private def parseSepStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vN2)
      (.seq (.alloc vAdjPtrs (.var vN) (.lit 0))
        (.seq (.alloc vDegs (.var vN) (.lit 0))
          (.seq (.setVar vM (.lit 0))
            (.seq (.setVar vU0 (.lit 0))
              (.seq (.whileLoop (.bin .less (.var vU0) (.var vN))
                (.seq (.readIn vD)
                  (.seq (.store (.var vDegs) (.var vU0) (.var vD))
                    (.seq (.setVar vM (.bin .add (.var vM) (.var vD)))
                      (.seq (readArray vRow vD vIdx vTmp)
                        (.seq (.store (.var vAdjPtrs) (.var vU0) (.var vRow))
                          (.setVar vU0 (.bin .add (.var vU0) (.lit 1)))))))))
                (.seq (.setVar vU (.var vN))
                  (.setVar vDel (.lit 1)))))))))

/-- Emit flattened arcs `[[2, u, v], ...]` from `vAdjPtrs` and `vDegs`. -/
private def emitArcsStmt : Stmt :=
  .seq (.setVar vU0 (.lit 0))
    (.whileLoop (.bin .less (.var vU0) (.var vN))
      (.seq (.load vD (.var vDegs) (.var vU0))
        (.seq (.load vRow (.var vAdjPtrs) (.var vU0))
          (.seq (.setVar vIdx (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vIdx) (.var vD))
              (.seq (.load vTmp (.var vRow) (.var vIdx))
                (.seq (.writeOut (.lit 2))
                  (.seq (.writeOut (.var vU0))
                    (.seq (.writeOut (.var vTmp))
                      (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
              (.setVar vU0 (.bin .add (.var vU0) (.lit 1))))))))

private def emitValidHeaderAndBody : Stmt :=
  .seq (.writeOut (.lit 2))
    (.seq (.writeOut (.lit 1))
      (.seq (.writeOut (.var vN))
        (.seq (.writeOut (.bin .add (.lit 8) (.bin .mul (.lit 3) (.var vM))))
          (.seq (.writeOut (.lit 2))
            (.seq (.writeOut (.lit 1))
              (.seq (.writeOut (.lit 4))
                (.seq (.writeOut (.var vN))
                  (.seq (.writeOut (.var vM))
                    (.seq (.writeOut (.var vU))
                      (.seq (.writeOut (.var vDel))
                        (.seq (.writeOut (.var vM))
                          emitArcsStmt)))))))))))

private def validSepBranch (bits : Budget) : Stmt :=
  if bits.factor = 0 then
    .seq (.writeOut (.lit 0)) emitValidHeaderAndBody
  else
    .seq (.setVar vArg (.bin .mul (.lit 2)
        (.bin .add (.bin .add (.bin .add (.lit 2) (.var vN)) (.var vM)) (.var vU))))
      (.seq (computeClog2' vArg vClR vIdx vTmp)
        (.seq (.setVar vArg (.bin .add (.var vClR) (.lit 1)))
          (.seq (computePowConst vArg vPowR bits.degree)
            (.seq (.setVar vR (.bin .mul (.lit bits.factor)
                (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vPowR))))
              (.seq (.writeOut (.var vR)) emitValidHeaderAndBody)))))

private def invalidSepBranch : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 2))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 8))
            (.seq (.writeOut (.lit 2))
              (.seq (.writeOut (.lit 1))
                (.seq (.writeOut (.lit 4))
                  (.seq (.writeOut (.lit 2))
                    (.seq (.writeOut (.lit 0))
                      (.seq (.writeOut (.lit 1))
                        (.seq (.writeOut (.lit 1))
                          (.writeOut (.lit 0)))))))))))))

private def preSepMain (bits : Budget) : Stmt :=
  .seq parseSepStmt
    (.ifThenElse
      (.bin .le (.lit 2) (.var vN))
      (validSepBranch bits)
      invalidSepBranch)

/-- Linear-time pre-codec translating `GraphSeparators.Input` into
`(sepBitsOf bits x, (sepMetaOf x, sepInnerInOf x))`. -/
def preSepProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 16
  main := preSepMain bits

theorem preSepProg_wf (bits : Budget) : (preSepProg bits).wf := by
  refine ⟨?_, ?_, by simp [preSepProg]⟩
  · have hpow : (computePowConst vArg vPowR bits.degree).maxVar ≤ 16 := by
      induction bits.degree with
      | zero => decide
      | succ d ih =>
        change max (computePowConst vArg vPowR d).maxVar
          (max (vPowR + 1) (max (vPowR + 1) (vArg + 1))) ≤ 16
        exact max_le ih (by decide)
    have h1 : parseSepStmt.maxVar ≤ 16 := by decide
    have h2 : emitValidHeaderAndBody.maxVar ≤ 16 := by decide
    have h3 : invalidSepBranch.maxVar ≤ 16 := by decide
    have h4 : (computeClog2' vArg vClR vIdx vTmp).maxVar ≤ 16 := by decide
    have hvb : (validSepBranch bits).maxVar ≤ 16 := by
      unfold validSepBranch; split_ifs
      · simp only [Stmt.maxVar, Expr.maxVar]
        repeat (first | refine max_le ?_ ?_ | exact h2 | decide)
      · simp only [Stmt.maxVar, Expr.maxVar]
        repeat (first | refine max_le ?_ ?_ | exact hpow | exact h2 | exact h4 | decide)
    change (preSepMain bits).maxVar ≤ 16
    unfold preSepMain; simp only [Stmt.maxVar, Expr.maxVar]
    repeat (first | refine max_le ?_ ?_ | exact h1 | exact h3 | exact hvb | decide)
  · unfold preSepProg preSepMain validSepBranch
    split_ifs
    · simp [parseSepStmt, emitValidHeaderAndBody, emitArcsStmt, invalidSepBranch,
        readArray_wf, Stmt.wfCalls]
    · simp [parseSepStmt, emitValidHeaderAndBody, emitArcsStmt, invalidSepBranch,
        readArray_wf, computeClog2'_wf, computePowConst_wf, Stmt.wfCalls]

/-! ## 4. Word-cap polynomial bound and exact execution proof -/

/-- Ambient word cap for `preSepProg bits` on input `x`. -/
noncomputable def WPreSep (bits : Budget) (x : PubInput) : ℕ :=
  let d := sepDataOf x
  let logS := Nat.clog 2 d.R + 1
  max (sepBitsOf bits x + 16)
    (16 * inputMetric x + 4 * bits.factor + 4 * logS ^ bits.degree + 64)

theorem WPreSep_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : PubInput, WPreSep bits x + sepBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
  have hn_le : ∀ x : PubInput, x.1 ≤ inputMetric x := fun ⟨n, Γ⟩ =>
    le_inputMetric (⟨n, Γ⟩ : PubInput) (by rw [code_pubSepInput]; simp)
  have hm_le : ∀ x : PubInput, (adjPairs x.2).length ≤ inputMetric x := by
    intro ⟨n, Γ⟩
    have hlen : (Code.encode (Value := ℕ) (⟨n, Γ⟩ : PubInput)).length ≤
        inputMetric (⟨n, Γ⟩ : PubInput) := length_le_inputMetric _
    rw [code_pubSepInput] at hlen
    have hrows : (adjPairs Γ).length ≤
        (List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u).flatten.length := by
      unfold adjPairs
      rw [List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn,
        List.sum_ofFn, List.sum_ofFn]
      apply Finset.sum_le_sum; intro u _
      simp [adjList]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    dsimp only
    omega
  have hR_le : ∀ x : PubInput, (sepDataOf x).R ≤ 6 * (inputMetric x + 2) := by
    intro x
    have hn := hn_le x; have hm := hm_le x
    unfold sepDataOf UnifiedVertexCutData.R
    split_ifs
    · simp only [mkSepData]; omega
    · simp only [UnifiedVertexCutData.emptyData]; omega
  have hsz_le : ∀ x : PubInput, (sepDataOf x).n + (sepDataOf x).m + 1 ≤ 2 * (inputMetric x + 2) := by
    intro x
    have hn := hn_le x; have hm := hm_le x
    unfold sepDataOf; split_ifs
    · simp only [mkSepData]; omega
    · simp only [UnifiedVertexCutData.emptyData]; omega
  have hlog_le : ∀ x : PubInput, Nat.clog 2 (sepDataOf x).R + 1 ≤ 7 * (inputMetric x + 2) := by
    intro x
    have hR := hR_le x
    have hclog : Nat.clog 2 (sepDataOf x).R ≤ (sepDataOf x).R :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    omega
  refine ⟨(10 * bits.factor + 16) * 7 ^ bits.degree + 100, bits.degree + 2, fun x => ?_⟩
  have hlog := hlog_le x; have hsz := hsz_le x
  have hpow : (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree ≤
      7 ^ bits.degree * (inputMetric x + 2) ^ bits.degree := by
    calc (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree
        ≤ (7 * (inputMetric x + 2)) ^ bits.degree := Nat.pow_le_pow_left hlog _
      _ = 7 ^ bits.degree * (inputMetric x + 2) ^ bits.degree := Nat.mul_pow _ _ _
  have hpow1 : (inputMetric x + 2) ^ bits.degree ≤ (inputMetric x + 2) ^ (bits.degree + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (bits.degree + 2) := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ bits.degree + 2 by omega)
    simpa only [pow_one] using this
  have h1p : 1 ≤ (inputMetric x + 2) ^ (bits.degree + 2) := Nat.pow_pos (by omega)
  have h7p : 1 ≤ 7 ^ bits.degree := Nat.pow_pos (by decide)
  have hbits_le : sepBitsOf bits x ≤
      2 * bits.factor * 7 ^ bits.degree * (inputMetric x + 2) ^ (bits.degree + 2) := by
    unfold sepBitsOf
    split_ifs
    · change bits.factor * ((sepDataOf x).n + (sepDataOf x).m + 1) *
        (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree ≤ _
      calc bits.factor * ((sepDataOf x).n + (sepDataOf x).m + 1) *
            (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree
          ≤ bits.factor * (2 * (inputMetric x + 2)) *
              (7 ^ bits.degree * (inputMetric x + 2) ^ bits.degree) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz) hpow
        _ = 2 * bits.factor * 7 ^ bits.degree * (inputMetric x + 2) ^ (bits.degree + 1) := by
            rw [pow_succ]; ring
        _ ≤ 2 * bits.factor * 7 ^ bits.degree * (inputMetric x + 2) ^ (bits.degree + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.zero_le _
  have h1 : 4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree ≤
      (4 * 7 ^ bits.degree) * (inputMetric x + 2) ^ (bits.degree + 2) :=
    calc 4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree
        ≤ 4 * (7 ^ bits.degree * (inputMetric x + 2) ^ bits.degree) := Nat.mul_le_mul_left 4 hpow
      _ = (4 * 7 ^ bits.degree) * (inputMetric x + 2) ^ bits.degree := by ring
      _ ≤ (4 * 7 ^ bits.degree) * (inputMetric x + 2) ^ (bits.degree + 2) := Nat.mul_le_mul_left _ hpow1
  have h2 : 16 * inputMetric x + 4 * bits.factor + 80 ≤
      (4 * bits.factor * 7 ^ bits.degree + 96) * (inputMetric x + 2) ^ (bits.degree + 2) := by
    have hbf : 4 * bits.factor ≤ 4 * bits.factor * 7 ^ bits.degree := Nat.le_mul_of_pos_right _ h7p
    have hbfp : 4 * bits.factor * 7 ^ bits.degree + 80 ≤
        (4 * bits.factor * 7 ^ bits.degree + 80) * (inputMetric x + 2) ^ (bits.degree + 2) :=
      Nat.le_mul_of_pos_right _ h1p
    have hdist : (4 * bits.factor * 7 ^ bits.degree + 96) * (inputMetric x + 2) ^ (bits.degree + 2) =
        (4 * bits.factor * 7 ^ bits.degree + 80) * (inputMetric x + 2) ^ (bits.degree + 2) +
        16 * (inputMetric x + 2) ^ (bits.degree + 2) := by ring
    omega
  have hWle : WPreSep bits x ≤ (sepBitsOf bits x + 16) +
      (16 * inputMetric x + 4 * bits.factor +
        4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree + 64) := by
    unfold WPreSep; dsimp only; omega
  have hdist : ((10 * bits.factor + 16) * 7 ^ bits.degree + 100) * (inputMetric x + 2) ^ (bits.degree + 2) =
      2 * (2 * bits.factor * 7 ^ bits.degree * (inputMetric x + 2) ^ (bits.degree + 2)) +
      (4 * 7 ^ bits.degree) * (inputMetric x + 2) ^ (bits.degree + 2) +
      (4 * bits.factor * 7 ^ bits.degree + 96) * (inputMetric x + 2) ^ (bits.degree + 2) +
      ((2 * bits.factor + 12) * 7 ^ bits.degree + 4) * (inputMetric x + 2) ^ (bits.degree + 2) := by ring
  calc WPreSep bits x + sepBitsOf bits x
      ≤ (sepBitsOf bits x + 16) + (16 * inputMetric x + 4 * bits.factor +
          4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree + 64) + sepBitsOf bits x := by omega
    _ = 2 * sepBitsOf bits x + 4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree +
        (16 * inputMetric x + 4 * bits.factor + 80) := by omega
    _ ≤ 2 * (2 * bits.factor * 7 ^ bits.degree * (inputMetric x + 2) ^ (bits.degree + 2)) +
        (4 * 7 ^ bits.degree) * (inputMetric x + 2) ^ (bits.degree + 2) +
        (4 * bits.factor * 7 ^ bits.degree + 96) * (inputMetric x + 2) ^ (bits.degree + 2) := by gcongr
    _ ≤ ((10 * bits.factor + 16) * 7 ^ bits.degree + 100) * (inputMetric x + 2) ^ (bits.degree + 2) := by rw [hdist]; omega

/-- Exact linear-time execution of `parseSepStmt`. -/
private theorem parseSepStmt_exec {W n : ℕ} (Γ : SimpleGraph (Fin n))
    (hW_gt : 8 < W)
    (hnW : n + 4 < W) (hmW : (adjPairs Γ).length + 4 < W)
    (hvals : ∀ u : Fin n, (adjList Γ u).length < W ∧ ∀ v ∈ adjList Γ u, v < W) :
    let rows : List (Array ℕ) := List.ofFn fun u : Fin n => (adjList Γ u).toArray
    let ptrs : Array ℕ := Array.ofFn fun u : Fin n => 2 + u.val
    let degs : Array ℕ := Array.ofFn fun u : Fin n => (adjList Γ u).length
    ∃ env k,
      Exec [] W parseSepStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) (⟨n, Γ⟩ : PubInput), []⟩
        ⟨env, [ptrs, degs] ++ rows, [], []⟩ k ∧
      k ≤ 16 * (n + (adjPairs Γ).length) + 16 ∧
      env vN = n ∧ env vM = (adjPairs Γ).length ∧
      env vAdjPtrs = 0 ∧ env vDegs = 1 ∧ env vU = n ∧ env vDel = 1 := by
  intro rows ptrs degs
  have hcode := code_pubSepInput (⟨n, Γ⟩ : PubInput)
  dsimp only at hcode
  let rowStreams : List (List ℕ) := List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u
  let sumDeg : ℕ → ℕ := fun i =>
    ((List.ofFn fun u : Fin n => (adjList Γ u).length).take i).sum
  have hsum_full : sumDeg n = (adjPairs Γ).length := by
    simp only [sumDeg, List.take_of_length_le (by simp : (List.ofFn fun u : Fin n => (adjList Γ u).length).length ≤ n)]
    unfold adjPairs
    rw [List.length_flatten, List.map_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi _; simp [adjList]
  have hsum_succ : ∀ i (hi : i < n),
      sumDeg (i + 1) = sumDeg i + (adjList Γ ⟨i, hi⟩).length := by
    intro i hi
    simp only [sumDeg]
    rw [List.take_succ_eq_append_getElem (by simp [hi]), List.sum_append, List.sum_singleton]
    simp
  have hsum_le : ∀ i, i ≤ n → sumDeg i ≤ (adjPairs Γ).length := by
    intro i hi
    rw [← hsum_full]
    have hsplit : List.ofFn (fun u : Fin n => (adjList Γ u).length) =
        (List.ofFn fun u : Fin n => (adjList Γ u).length).take i ++
        (List.ofFn fun u : Fin n => (adjList Γ u).length).drop i :=
      (List.take_append_drop i _).symm
    have h1 : sumDeg n = sumDeg i + ((List.ofFn fun u : Fin n => (adjList Γ u).length).drop i).sum := by
      simp only [sumDeg]
      rw [List.take_of_length_le (by simp)]
      conv_lhs => rw [hsplit]
      rw [List.sum_append]
    omega
  -- Initial setup before loop
  let r0 := rowStreams.flatten
  let e1 := Env.empty.set vN n
  let e2 := e1.set vN2 n
  let e3 := e2.set vAdjPtrs 0
  let e4 := e3.set vDegs 1
  let e5 := e4.set vM 0
  let e6 := e5.set vU0 0
  have s1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) (⟨n, Γ⟩ : PubInput), []⟩
      ⟨e1, [], n :: r0, []⟩ 1 :=
    .readIn _ (by rw [hcode]; simp [r0, rowStreams]) (by omega)
  have s2 : Exec [] W (.readIn vN2) ⟨e1, [], n :: r0, []⟩ ⟨e2, [], r0, []⟩ 1 :=
    .readIn _ rfl (by omega)
  have s3 : Exec [] W (.alloc vAdjPtrs (.var vN) (.lit 0)) ⟨e2, [], r0, []⟩
      ⟨e3, [Array.replicate n 0], r0, []⟩ (n + 1) :=
    .alloc _ (by simp [evalExpr, e2, e1, show n < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
  have s4 : Exec [] W (.alloc vDegs (.var vN) (.lit 0)) ⟨e3, [Array.replicate n 0], r0, []⟩
      ⟨e4, [Array.replicate n 0, Array.replicate n 0], r0, []⟩ (n + 1) :=
    .alloc _ (by simp [evalExpr, e3, e2, e1, show n < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) (by simp; omega)
  have s5 : Exec [] W (.setVar vM (.lit 0))
      ⟨e4, [Array.replicate n 0, Array.replicate n 0], r0, []⟩
      ⟨e5, [Array.replicate n 0, Array.replicate n 0], r0, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s6 : Exec [] W (.setVar vU0 (.lit 0))
      ⟨e5, [Array.replicate n 0, Array.replicate n 0], r0, []⟩
      ⟨e6, [Array.replicate n 0, Array.replicate n 0], r0, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  -- Loop reading `n` rows
  have hloop : ∀ (rem : ℕ) (i : ℕ) (pA dA : Array ℕ) (e : Env)
      (hi : i + rem = n) (hpA : pA.size = n) (hdA : dA.size = n),
      (∀ j (hj : j < i), pA[j]'(by omega) = 2 + j ∧ dA[j]'(by omega) = (adjList Γ ⟨j, by omega⟩).length) →
      e vN = n → e vAdjPtrs = 0 → e vDegs = 1 → e vM = sumDeg i → e vU0 = i →
      ∃ env' k,
        Exec [] W (.whileLoop (.bin .less (.var vU0) (.var vN))
          (.seq (.readIn vD)
            (.seq (.store (.var vDegs) (.var vU0) (.var vD))
              (.seq (.setVar vM (.bin .add (.var vM) (.var vD)))
                (.seq (readArray vRow vD vIdx vTmp)
                  (.seq (.store (.var vAdjPtrs) (.var vU0) (.var vRow))
                    (.setVar vU0 (.bin .add (.var vU0) (.lit 1)))))))))
          ⟨e, [pA, dA] ++ rows.take i, (rowStreams.drop i).flatten, []⟩
          ⟨env', [ptrs, degs] ++ rows, [], []⟩ k ∧
        k ≤ 10 * rem + 6 * ((adjPairs Γ).length - sumDeg i) + 1 ∧
        env' vN = n ∧ env' vM = (adjPairs Γ).length ∧
        env' vAdjPtrs = 0 ∧ env' vDegs = 1 := by
    intro rem
    induction rem with
    | zero =>
      intro i pA dA e hi hpA hdA hpref hN hP hD hM hU0
      have hi_eq : i = n := by omega
      have hp_eq : pA = ptrs := by
        apply Array.ext (by simp [ptrs, hpA])
        intro j hj1 hj2; simp [ptrs, (hpref j (by omega)).1]
      have hd_eq : dA = degs := by
        apply Array.ext (by simp [degs, hdA])
        intro j hj1 hj2; simp [degs, (hpref j (by omega)).2]
      have htk : rows.take i = rows := by rw [hi_eq]; exact List.take_of_length_le (by simp [rows])
      have hdr : (rowStreams.drop i).flatten = [] := by
        rw [hi_eq, List.drop_of_length_le (by simp [rowStreams])]; rfl
      rw [hp_eq, hd_eq, htk, hdr]
      refine ⟨e, 1, .whileFalse ?_, by omega, hN, by rw [hM, hi_eq, hsum_full], hP, hD⟩
      simp [evalExpr, evalBinOp, hU0, hN, hi_eq, show n < W by omega, show 1 < W by omega]
    | succ rem ih =>
      intro i pA dA e hi hpA hdA hpref hN hP hD hM hU0
      have hi_lt : i < n := by omega
      let u : Fin n := ⟨i, hi_lt⟩
      let du := (adjList Γ u).length
      have hduW : du < W := (hvals u).1
      have hsum_next : sumDeg i + du = sumDeg (i + 1) := (hsum_succ i hi_lt).symm
      have hsum_next_le : sumDeg (i + 1) ≤ (adjPairs Γ).length := hsum_le (i + 1) (by omega)
      have hcond : evalExpr W e (.bin .less (.var vU0) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hU0, hN, show i < W by omega, show n < W by omega,
          show 1 < W by omega, hi_lt]
      have hdrop_eq : (rowStreams.drop i).flatten =
          du :: (adjList Γ u ++ (rowStreams.drop (i + 1)).flatten) := by
        have hd1 : rowStreams.drop i = (du :: adjList Γ u) :: rowStreams.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [rowStreams, hi_lt])]
          simp [rowStreams, du, u]
        rw [hd1, List.flatten_cons]; simp [List.append_assoc]
      let restAfter := (rowStreams.drop (i + 1)).flatten
      let hp0 := [pA, dA] ++ rows.take i
      let dA' := dA.set i du (by omega)
      let hp1 := [pA, dA'] ++ rows.take i
      let e_1 := e.set vD du
      let e_2 := e_1.set vM (sumDeg i + du)
      have hs1 : Exec [] W (.readIn vD) ⟨e, hp0, (rowStreams.drop i).flatten, []⟩
          ⟨e_1, hp0, adjList Γ u ++ restAfter, []⟩ 1 :=
        .readIn _ hdrop_eq hduW
      have hs2 : Exec [] W (.store (.var vDegs) (.var vU0) (.var vD))
          ⟨e_1, hp0, adjList Γ u ++ restAfter, []⟩ ⟨e_1, hp1, adjList Γ u ++ restAfter, []⟩ 1 := by
        have hset : hp0.set 1 dA' = hp1 := by simp [hp0, hp1]
        rw [← hset]
        exact .store _ (by simp [evalExpr, e_1, hD, show 1 < W by omega])
          (by simp [evalExpr, e_1, hU0, show i < W by omega])
          (by simp [evalExpr, e_1, hduW]) (by simp [hp0]) (by omega)
      have hs3 : Exec [] W (.setVar vM (.bin .add (.var vM) (.var vD)))
          ⟨e_1, hp1, adjList Γ u ++ restAfter, []⟩ ⟨e_2, hp1, adjList Γ u ++ restAfter, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e_1, hM, show sumDeg i < W by omega,
          hduW, show sumDeg i + du < W by omega])
      have hhp1_len : hp1.length = 2 + i := by simp [hp1, rows]; omega
      obtain ⟨e_3, kR, hs4, hkR, hrow3, hpres3⟩ := readArray_exec (procs := []) (W := W)
        (arrV := vRow) (lenV := vD) (idxV := vIdx) (tmpV := vTmp)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (xs := adjList Γ u) (rest := restAfter) (st := ⟨e_2, hp1, adjList Γ u ++ restAfter, []⟩)
        (by omega) (by simp [e_2, e_1, du]) (by omega) (by dsimp only; rw [hhp1_len]; omega) rfl (hvals u).2
      have hhp2_eq : hp1 ++ [(adjList Γ u).toArray] = [pA, dA'] ++ rows.take (i + 1) := by
        simp only [hp1, List.append_assoc]; congr 1
        rw [List.take_succ_eq_append_getElem (by simp [rows, hi_lt])]
        simp [rows, u]
      let pA' := pA.set i (2 + i) (by omega)
      let hp3 := [pA', dA'] ++ rows.take (i + 1)
      have hs5 : Exec [] W (.store (.var vAdjPtrs) (.var vU0) (.var vRow))
          ⟨e_3, hp1 ++ [(adjList Γ u).toArray], restAfter, []⟩ ⟨e_3, hp3, restAfter, []⟩ 1 := by
        rw [hhp2_eq]
        have hset : ([pA, dA'] ++ rows.take (i + 1)).set 0 pA' = hp3 := by simp [hp3]
        rw [← hset]
        have hP3 : e_3 vAdjPtrs = 0 := by
          rw [hpres3 vAdjPtrs (by decide) (by decide) (by decide)]; simp [e_2, e_1, hP]
        have hU3 : e_3 vU0 = i := by
          rw [hpres3 vU0 (by decide) (by decide) (by decide)]; simp [e_2, e_1, hU0]
        have hR3 : e_3 vRow = 2 + i := by
          rw [hrow3]; exact hhp1_len
        exact .store _
          (by simp [evalExpr, hP3, show 0 < W by omega])
          (by simp [evalExpr, hU3, show i < W by omega])
          (by simp [evalExpr, hR3, show 2 + i < W by omega])
          (by simp) (by omega)
      let e_4 := e_3.set vU0 (i + 1)
      have hs6 : Exec [] W (.setVar vU0 (.bin .add (.var vU0) (.lit 1)))
          ⟨e_3, hp3, restAfter, []⟩ ⟨e_4, hp3, restAfter, []⟩ 1 := by
        have hU3 : e_3 vU0 = i := by
          rw [hpres3 vU0 (by decide) (by decide) (by decide)]; simp [e_2, e_1, hU0]
        exact .setVar _ (by
          simp [evalExpr, evalBinOp, hU3, show i < W by omega, show 1 < W by omega, show i + 1 < W by omega])
      obtain ⟨env', k', hrec, hk', hN', hM', hP', hD'⟩ := ih (i + 1) pA' dA' e_4
        (by omega) (by simp [pA', hpA]) (by simp [dA', hdA])
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [pA', dA', du, u]
          · have hne : i ≠ j := Ne.symm hji
            have hp_get : pA'[j]'(by simp [pA', hpA]; omega) = pA[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) hne
            have hd_get : dA'[j]'(by simp [dA', hdA]; omega) = dA[j]'(by omega) :=
              Array.getElem_set_ne (by omega) (by omega) hne
            rw [hp_get, hd_get]; exact hpref j (by omega))
        (by simp only [e_4, Env.set_ne _ _ (by decide : vN ≠ vU0)]
            rw [hpres3 vN (by decide) (by decide) (by decide)]; simp [e_2, e_1, hN])
        (by simp only [e_4, Env.set_ne _ _ (by decide : vAdjPtrs ≠ vU0)]
            rw [hpres3 vAdjPtrs (by decide) (by decide) (by decide)]; simp [e_2, e_1, hP])
        (by simp only [e_4, Env.set_ne _ _ (by decide : vDegs ≠ vU0)]
            rw [hpres3 vDegs (by decide) (by decide) (by decide)]; simp [e_2, e_1, hD])
        (by simp only [e_4, Env.set_ne _ _ (by decide : vM ≠ vU0)]
            rw [hpres3 vM (by decide) (by decide) (by decide)]; simp [e_2, hsum_next])
        (by simp [e_4])
      refine ⟨env', 1 + (1 + (1 + (1 + (kR + (1 + 1))))) + k',
        .whileTrue hcond (by decide)
          (.seq hs1 (.seq hs2 (.seq hs3 (.seq hs4 (.seq hs5 hs6))))) hrec,
        by omega, hN', hM', hP', hD'⟩
  obtain ⟨e7, kL, hL, hkL, hN7, hM7, hP7, hD7⟩ := hloop n 0
    (Array.replicate n 0) (Array.replicate n 0) e6 (by omega) (by simp) (by simp)
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (by simp [e6, e5, e4, e3, e2, e1]) (by simp [e6, e5, e4, e3])
    (by simp [e6, e5, e4]) (by simp [e6, e5, sumDeg]) (by simp [e6])
  let e8 := e7.set vU n
  let e9 := e8.set vDel 1
  have s7 : Exec [] W (.setVar vU (.var vN)) ⟨e7, [ptrs, degs] ++ rows, [], []⟩
      ⟨e8, [ptrs, degs] ++ rows, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, hN7, show n < W by omega])
  have s8 : Exec [] W (.setVar vDel (.lit 1)) ⟨e8, [ptrs, degs] ++ rows, [], []⟩
      ⟨e9, [ptrs, degs] ++ rows, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 1 < W by omega])
  have hsum0 : sumDeg 0 = 0 := by simp [sumDeg]
  refine ⟨e9, _, .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq hL (.seq s7 s8))))))),
    by omega, by simp [e9, e8, hN7], by simp [e9, e8, hM7], by simp [e9, e8, hP7],
    by simp [e9, e8, hD7], by simp [e9, e8], by simp [e9]⟩

/-- Exact linear-time execution of `emitArcsStmt`. -/
private theorem emitArcsStmt_exec {W n : ℕ} (Γ : SimpleGraph (Fin n))
    {env : Env} {out : List ℕ}
    (hW_gt : 8 < W) (hnW : n + 4 < W)
    (hN : env vN = n) (hP : env vAdjPtrs = 0) (hD : env vDegs = 1)
    (hvals : ∀ u : Fin n, (adjList Γ u).length + 2 < W ∧ ∀ v ∈ adjList Γ u, v < W) :
    let rows : List (Array ℕ) := List.ofFn fun u : Fin n => (adjList Γ u).toArray
    let ptrs : Array ℕ := Array.ofFn fun u : Fin n => 2 + u.val
    let degs : Array ℕ := Array.ofFn fun u : Fin n => (adjList Γ u).length
    let arcFlat := (List.ofFn fun u : Fin n =>
      ((adjList Γ u).map fun v => [2, u.val, v]).flatten).flatten
    ∃ env' k,
      Exec [] W emitArcsStmt
        ⟨env, [ptrs, degs] ++ rows, [], out⟩
        ⟨env', [ptrs, degs] ++ rows, [], out ++ arcFlat⟩ k ∧
      k ≤ 8 * n + 8 * (adjPairs Γ).length + 4 := by
  intro rows ptrs degs arcFlat
  let hp := [ptrs, degs] ++ rows
  let rowOut : List (List ℕ) := List.ofFn fun u : Fin n =>
    ((adjList Γ u).map fun v => [2, u.val, v]).flatten
  have hhp_ptrs : hp[0]? = some ptrs := by simp [hp]
  have hhp_degs : hp[1]? = some degs := by simp [hp]
  have hhp_row : ∀ u : Fin n, hp[2 + u.val]? = some (adjList Γ u).toArray := by
    intro u
    have h1 : hp[2 + u.val]? = rows[u.val]? := by
      dsimp only [hp]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [h1, List.getElem?_eq_getElem (by simp [rows, u.isLt])]
    simp [rows]
  -- Inner loop emitting `[2, u, v]` for each `v ∈ adjList Γ u`
  have hinner : ∀ (u : Fin n) (e : Env) (out0 : List ℕ),
      e vU0 = u.val → e vD = (adjList Γ u).length → e vRow = 2 + u.val →
      ∃ e' k,
        Exec [] W (.seq (.setVar vIdx (.lit 0))
          (.whileLoop (.bin .less (.var vIdx) (.var vD))
            (.seq (.load vTmp (.var vRow) (.var vIdx))
              (.seq (.writeOut (.lit 2))
                (.seq (.writeOut (.var vU0))
                  (.seq (.writeOut (.var vTmp))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
          ⟨e, hp, [], out0⟩
          ⟨e', hp, [], out0 ++ ((adjList Γ u).map fun v => [2, u.val, v]).flatten⟩ k ∧
        k = 6 * (adjList Γ u).length + 2 ∧
        (∀ z, z ≠ vIdx → z ≠ vTmp → e' z = e z) := by
    intro u e out0 hU0 hDu hRw
    have hduW : (adjList Γ u).length + 2 < W := (hvals u).1
    have hloopI : ∀ (rem : ℕ) (j : ℕ) (e0 : Env) (o0 : List ℕ),
        j + rem = (adjList Γ u).length →
        e0 vU0 = u.val → e0 vD = (adjList Γ u).length → e0 vRow = 2 + u.val → e0 vIdx = j →
        ∃ e' k,
          Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vD))
            (.seq (.load vTmp (.var vRow) (.var vIdx))
              (.seq (.writeOut (.lit 2))
                (.seq (.writeOut (.var vU0))
                  (.seq (.writeOut (.var vTmp))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
            ⟨e0, hp, [], o0⟩
            ⟨e', hp, [], o0 ++ (((adjList Γ u).drop j).map fun v => [2, u.val, v]).flatten⟩ k ∧
          k = 6 * rem + 1 ∧
          (∀ z, z ≠ vIdx → z ≠ vTmp → e' z = e0 z) := by
      intro rem
      induction rem with
      | zero =>
        intro j e0 o0 hj hU hDu0 hRw0 hI
        have hj_eq : j = (adjList Γ u).length := by omega
        rw [hj_eq, List.drop_length, List.map_nil, List.flatten_nil, List.append_nil]
        refine ⟨e0, 1, .whileFalse ?_, rfl, fun _ _ _ => rfl⟩
        simp [evalExpr, evalBinOp, hI, hDu0, hj_eq, show (adjList Γ u).length < W by omega, show 1 < W by omega]
      | succ rem ih =>
        intro j e0 o0 hj hU hDu0 hRw0 hI
        have hj_lt : j < (adjList Γ u).length := by omega
        let v := (adjList Γ u)[j]'hj_lt
        have hvW : v < W := (hvals u).2 v (List.getElem_mem hj_lt)
        have hcond : evalExpr W e0 (.bin .less (.var vIdx) (.var vD)) = some 1 := by
          simp [evalExpr, evalBinOp, hI, hDu0, show j < W by omega,
            show (adjList Γ u).length < W by omega, show 1 < W by omega, hj_lt]
        let e1 := e0.set vTmp v
        let e2 := e1.set vIdx (j + 1)
        have s1 : Exec [] W (.load vTmp (.var vRow) (.var vIdx)) ⟨e0, hp, [], o0⟩ ⟨e1, hp, [], o0⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vRow) (idxE := .var vIdx)
            (b := 2 + u.val) (idx := j) (a := (adjList Γ u).toArray) ⟨e0, hp, [], o0⟩
            (by simp [evalExpr, hRw0, show 2 + u.val < W by omega])
            (by simp [evalExpr, hI, show j < W by omega]) (hhp_row u) (by simpa using hj_lt) (by simpa [v] using hvW)
          simpa [e1, v] using h
        have s2 : Exec [] W (.writeOut (.lit 2)) ⟨e1, hp, [], o0⟩ ⟨e1, hp, [], o0 ++ [2]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, show 2 < W by omega])
        have s3 : Exec [] W (.writeOut (.var vU0)) ⟨e1, hp, [], o0 ++ [2]⟩
            ⟨e1, hp, [], o0 ++ [2] ++ [u.val]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, e1, hU, show u.val < W by omega])
        have s4 : Exec [] W (.writeOut (.var vTmp)) ⟨e1, hp, [], o0 ++ [2] ++ [u.val]⟩
            ⟨e1, hp, [], o0 ++ [2] ++ [u.val] ++ [v]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, e1, hvW])
        have s5 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨e1, hp, [], o0 ++ [2] ++ [u.val] ++ [v]⟩
            ⟨e2, hp, [], o0 ++ [2] ++ [u.val] ++ [v]⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e1, hI, show j < W by omega,
            show 1 < W by omega, show j + 1 < W by omega])
        obtain ⟨e', k', hrec, hk', hpres⟩ := ih (j + 1) e2 (o0 ++ [2] ++ [u.val] ++ [v]) (by omega)
          (by simp [e2, e1, hU]) (by simp [e2, e1, hDu0]) (by simp [e2, e1, hRw0]) (by simp [e2])
        have hdrop : (((adjList Γ u).drop j).map fun w => [2, u.val, w]).flatten =
            [2, u.val, v] ++ (((adjList Γ u).drop (j + 1)).map fun w => [2, u.val, w]).flatten := by
          rw [List.drop_eq_getElem_cons hj_lt]; rfl
        have hout_eq : o0 ++ [2] ++ [u.val] ++ [v] ++
            (((adjList Γ u).drop (j + 1)).map fun w => [2, u.val, w]).flatten =
            o0 ++ (((adjList Γ u).drop j).map fun w => [2, u.val, w]).flatten := by
          rw [hdrop]; simp [List.append_assoc]
        rw [hout_eq] at hrec
        refine ⟨e', 1 + (1 + (1 + (1 + (1 + 1)))) + k',
          .whileTrue hcond (by decide) (.seq s1 (.seq s2 (.seq s3 (.seq s4 s5)))) hrec,
          by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]; simp [e2, e1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
    let e0 := e.set vIdx 0
    have s0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨e, hp, [], out0⟩ ⟨e0, hp, [], out0⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨e', k', hlp, hk', hpres⟩ := hloopI (adjList Γ u).length 0 e0 out0 (by omega)
      (by simp [e0, hU0]) (by simp [e0, hDu]) (by simp [e0, hRw]) (by simp [e0])
    simp only [List.drop_zero] at hlp
    refine ⟨e', 1 + k', .seq s0 hlp, by omega, fun z hz1 hz2 => ?_⟩
    rw [hpres z hz1 hz2]; simp [e0, Env.set_ne _ _ hz1]
  -- Outer loop over `u = 0..n-1`
  let sumDegRem : ℕ → ℕ := fun i =>
    ((List.ofFn fun u : Fin n => (adjList Γ u).length).drop i).sum
  have hsumRem0 : sumDegRem 0 = (adjPairs Γ).length := by
    simp only [sumDegRem, List.drop_zero]
    unfold adjPairs; rw [List.length_flatten, List.map_ofFn]
    congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [adjList]
  have hsumRem_step : ∀ i (hi : i < n),
      sumDegRem i = (adjList Γ ⟨i, hi⟩).length + sumDegRem (i + 1) := by
    intro i hi
    simp only [sumDegRem]
    rw [List.drop_eq_getElem_cons (by simp [hi]), List.sum_cons]; simp
  have houter : ∀ (rem : ℕ) (i : ℕ) (e : Env) (o0 : List ℕ),
      i + rem = n → e vN = n → e vAdjPtrs = 0 → e vDegs = 1 → e vU0 = i →
      ∃ e' k,
        Exec [] W (.whileLoop (.bin .less (.var vU0) (.var vN))
          (.seq (.load vD (.var vDegs) (.var vU0))
            (.seq (.load vRow (.var vAdjPtrs) (.var vU0))
              (.seq (.setVar vIdx (.lit 0))
                (.seq (.whileLoop (.bin .less (.var vIdx) (.var vD))
                  (.seq (.load vTmp (.var vRow) (.var vIdx))
                    (.seq (.writeOut (.lit 2))
                      (.seq (.writeOut (.var vU0))
                        (.seq (.writeOut (.var vTmp))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))
                  (.setVar vU0 (.bin .add (.var vU0) (.lit 1))))))))
          ⟨e, hp, [], o0⟩
          ⟨e', hp, [], o0 ++ (rowOut.drop i).flatten⟩ k ∧
        k ≤ 8 * rem + 6 * sumDegRem i + 1 := by
    intro rem
    induction rem with
    | zero =>
      intro i e o0 hi hN0 hP0 hD0 hU0
      have hi_eq : i = n := by omega
      rw [hi_eq, List.drop_of_length_le (by simp [rowOut]), List.flatten_nil, List.append_nil]
      refine ⟨e, 1, .whileFalse ?_, by omega⟩
      simp [evalExpr, evalBinOp, hU0, hN0, hi_eq, show n < W by omega, show 1 < W by omega]
    | succ rem ih =>
      intro i e o0 hi hN0 hP0 hD0 hU0
      have hi_lt : i < n := by omega
      let u : Fin n := ⟨i, hi_lt⟩
      have hcond : evalExpr W e (.bin .less (.var vU0) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hU0, hN0, show i < W by omega, show n < W by omega,
          show 1 < W by omega, hi_lt]
      let e1 := e.set vD (adjList Γ u).length
      let e2 := e1.set vRow (2 + i)
      have hs1 : Exec [] W (.load vD (.var vDegs) (.var vU0)) ⟨e, hp, [], o0⟩ ⟨e1, hp, [], o0⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vD) (blkE := .var vDegs) (idxE := .var vU0)
          (b := 1) (idx := i) (a := degs) ⟨e, hp, [], o0⟩
          (by simp [evalExpr, hD0, show 1 < W by omega])
          (by simp [evalExpr, hU0, show i < W by omega]) hhp_degs (by simp [degs, hi_lt])
          (by simp [degs]; have := (hvals u).1; dsimp only [u] at *; omega)
        simpa [e1, degs, u] using h
      have hs2 : Exec [] W (.load vRow (.var vAdjPtrs) (.var vU0)) ⟨e1, hp, [], o0⟩ ⟨e2, hp, [], o0⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vRow) (blkE := .var vAdjPtrs) (idxE := .var vU0)
          (b := 0) (idx := i) (a := ptrs) ⟨e1, hp, [], o0⟩
          (by simp [evalExpr, e1, hP0, show 0 < W by omega])
          (by simp [evalExpr, e1, hU0, show i < W by omega]) hhp_ptrs (by simp [ptrs, hi_lt])
          (by simp [ptrs]; omega)
        simpa [e2, ptrs] using h
      obtain ⟨e3, kI, hsI, hkI, hpresI⟩ := hinner u e2 o0
        (by simp [e2, e1, hU0, u]) (by simp [e2, e1]) (by simp [e2, u])
      -- Note: `.seq (.setVar vIdx (.lit 0)) (.seq (.whileLoop ...) inc)` vs `.seq (hinner) inc`
      -- Reassociate `hsI` (which is `.seq s0 hlp`)!
      cases hsI with
      | seq hI0 hIlp =>
        let e4 := e3.set vU0 (i + 1)
        have hU3 : e3 vU0 = i := by rw [hpresI vU0 (by decide) (by decide)]; simp [e2, e1, hU0]
        have hsInc : Exec [] W (.setVar vU0 (.bin .add (.var vU0) (.lit 1)))
            ⟨e3, hp, [], o0 ++ ((adjList Γ u).map fun v => [2, u.val, v]).flatten⟩
            ⟨e4, hp, [], o0 ++ ((adjList Γ u).map fun v => [2, u.val, v]).flatten⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hU3, show i < W by omega,
            show 1 < W by omega, show i + 1 < W by omega])
        obtain ⟨e', k', hrec, hk'⟩ := ih (i + 1) e4
          (o0 ++ ((adjList Γ u).map fun v => [2, u.val, v]).flatten) (by omega)
          (by simp only [e4, Env.set_ne _ _ (by decide : vN ≠ vU0)]
              rw [hpresI vN (by decide) (by decide)]; simp [e2, e1, hN0])
          (by simp only [e4, Env.set_ne _ _ (by decide : vAdjPtrs ≠ vU0)]
              rw [hpresI vAdjPtrs (by decide) (by decide)]; simp [e2, e1, hP0])
          (by simp only [e4, Env.set_ne _ _ (by decide : vDegs ≠ vU0)]
              rw [hpresI vDegs (by decide) (by decide)]; simp [e2, e1, hD0])
          (by simp [e4])
        have hdrop : (rowOut.drop i).flatten =
            ((adjList Γ u).map fun v => [2, u.val, v]).flatten ++ (rowOut.drop (i + 1)).flatten := by
          rw [List.drop_eq_getElem_cons (by simp [rowOut, hi_lt]), List.flatten_cons]
          simp [rowOut, u]
        have hout_eq : o0 ++ ((adjList Γ u).map fun v => [2, u.val, v]).flatten ++
            (rowOut.drop (i + 1)).flatten = o0 ++ (rowOut.drop i).flatten := by
          rw [hdrop, List.append_assoc]
        rw [hout_eq] at hrec
        have hstep := hsumRem_step i hi_lt
        dsimp only [u] at hkI
        refine ⟨e', _, .whileTrue hcond (by decide)
          (.seq hs1 (.seq hs2 (.seq hI0 (.seq hIlp hsInc)))) hrec, by omega⟩
  let e0 := env.set vU0 0
  have s0 : Exec [] W (.setVar vU0 (.lit 0)) ⟨env, hp, [], out⟩ ⟨e0, hp, [], out⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨e', k', hlp, hk'⟩ := houter n 0 e0 out (by omega)
    (by simp [e0, hN]) (by simp [e0, hP]) (by simp [e0, hD]) (by simp [e0])
  simp only [List.drop_zero] at hlp
  rw [hsumRem0] at hk'
  refine ⟨e', 1 + k', .seq s0 hlp, by omega⟩

set_option maxHeartbeats 800000 in
-- Multi-stage pre-codec execution proof for `GraphSeparators`.
/-- Exact linear-time execution of `preSepProg bits` on EVERY `x : PubInput`. -/
theorem preSepProg_exec (bits : Budget) (x : PubInput) :
    ∃ st k,
      Exec (preSepProg bits).procs (WPreSep bits x) (preSepProg bits).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if sepBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (sepBitsOf bits x, (sepMetaOf x, sepInnerInOf x)) := by
  rcases x with ⟨n, Γ⟩
  set x : PubInput := ⟨n, Γ⟩
  set W := WPreSep bits x
  have hW_bits : sepBitsOf bits x + 16 ≤ W := le_max_left _ _
  have hW_met : 16 * inputMetric x + 4 * bits.factor +
      4 * (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree + 64 ≤ W := le_max_right _ _
  have hW_gt : 8 < W := by omega
  have hmet_len : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_lt : ∀ v ∈ Code.encode (Value := ℕ) x, v < W := fun v hv =>
    lt_of_le_of_lt (le_inputMetric x hv) (by omega)
  have hcode := code_pubSepInput x
  dsimp only [x] at hcode
  have hn_le_met : n ≤ inputMetric x := le_inputMetric x (by rw [hcode]; simp)
  have hm_le_len : (adjPairs Γ).length + n + 2 ≤ (Code.encode (Value := ℕ) x).length := by
    rw [hcode]
    have hrows : (adjPairs Γ).length + n =
        (List.ofFn fun u : Fin n => (adjList Γ u).length :: adjList Γ u).flatten.length := by
      unfold adjPairs
      rw [List.length_flatten, List.length_flatten, List.map_ofFn, List.map_ofFn]
      have h1 : (∑ u : Fin n, ((adjList Γ u).length + 1)) =
          (∑ u : Fin n, (adjList Γ u).length) + n := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      have h2 : (List.length ∘ fun u : Fin n => (adjVerts Γ u).map fun v => (u, v)) =
          fun u : Fin n => (adjList Γ u).length := by funext u; simp [adjList]
      have h3 : (List.length ∘ fun u : Fin n => (adjList Γ u).length :: adjList Γ u) =
          fun u : Fin n => (adjList Γ u).length + 1 := by funext u; simp
      rw [h2, h3, List.sum_ofFn, List.sum_ofFn, h1]
    simp only [List.length_append, List.length_cons, List.length_nil, ← hrows]
    omega
  have hvals : ∀ u : Fin n, (adjList Γ u).length + 2 < W ∧ ∀ v ∈ adjList Γ u, v < W := by
    intro u
    have hrow_mem : ((adjList Γ u).length :: adjList Γ u) ∈
        (List.ofFn fun u' : Fin n => (adjList Γ u').length :: adjList Γ u') :=
      List.mem_ofFn.mpr ⟨u, rfl⟩
    have hdl : (adjList Γ u).length ≤ inputMetric x :=
      le_inputMetric x (by
        rw [hcode]
        exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, hrow_mem, List.mem_cons_self⟩))
    refine ⟨by omega, fun v hv => ?_⟩
    exact hval_lt v (by
      rw [hcode]
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, hrow_mem, List.mem_cons_of_mem _ hv⟩))
  obtain ⟨e1, kP, hP, hkP, hN1, hM1, hAP1, hD1, hU1, hDel1⟩ :=
    parseSepStmt_exec (W := W) Γ hW_gt
      (by omega) (by omega) (fun u => ⟨by have := (hvals u).1; omega, (hvals u).2⟩)
  let hp := [Array.ofFn fun u : Fin n => 2 + u.val,
             Array.ofFn fun u : Fin n => (adjList Γ u).length] ++
            (List.ofFn fun u : Fin n => (adjList Γ u).toArray)
  -- Split on `isValidSep x`
  by_cases hval : isValidSep x = true
  · have hvp : 2 ≤ n := by
      simpa [isValidSep, x] using hval
    have hcond : evalExpr W e1 (.bin .le (.lit 2) (.var vN)) = some 1 := by
      simp [evalExpr, evalBinOp, hN1, hvp,
        show 1 < W by omega, show 2 < W by omega, show n < W by omega]
    have hdata : sepDataOf x = mkSepData Γ n 1 := by unfold sepDataOf; rw [if_pos hval]
    have hmeta : sepMetaOf x = [1, n] := by unfold sepMetaOf; rw [if_pos hval]
    have hsec : sepInnerInOf x =
        [2, 1, 4, n, (adjPairs Γ).length, n, 1, (adjPairs Γ).length] ++
          (List.ofFn fun u : Fin n => ((adjList Γ u).map fun v => [2, u.val, v]).flatten).flatten := by
      unfold sepInnerInOf; rw [hdata, code_sepSections, mkSepData_arcs_flatten]; rfl
    have hsec_len : (sepInnerInOf x).length = 8 + 3 * (adjPairs Γ).length := by
      unfold sepInnerInOf; rw [hdata, code_sepSections_length]; rfl
    -- Helper: run `emitValidHeaderAndBody` from any env preserving `vN, vM, vAdjPtrs, vDegs, vU, vDel`
    have runBody : ∀ (e : Env) (out0 : List ℕ),
        e vN = n → e vM = (adjPairs Γ).length → e vAdjPtrs = 0 → e vDegs = 1 →
        e vU = n → e vDel = 1 →
        ∃ e' k,
          Exec [] W emitValidHeaderAndBody ⟨e, hp, [], out0⟩
            ⟨e', hp, [], out0 ++ [2, 1, n, 8 + 3 * (adjPairs Γ).length] ++ sepInnerInOf x⟩ k ∧
          k ≤ 8 * n + 8 * (adjPairs Γ).length + 20 := by
      intro e out0 hNe hMe hAPe hDe hUe hDele
      have w1 : Exec [] W (.writeOut (.lit 2)) ⟨e, hp, [], out0⟩ ⟨e, hp, [], out0 ++ [2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 2 < W by omega])
      have w2 : Exec [] W (.writeOut (.lit 1)) ⟨e, hp, [], out0 ++ [2]⟩ ⟨e, hp, [], out0 ++ [2] ++ [1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have w3 : Exec [] W (.writeOut (.var vN)) ⟨e, hp, [], out0 ++ [2] ++ [1]⟩
          ⟨e, hp, [], out0 ++ [2] ++ [1] ++ [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hNe, show n < W by omega])
      have w4 : Exec [] W (.writeOut (.bin .add (.lit 8) (.bin .mul (.lit 3) (.var vM))))
          ⟨e, hp, [], out0 ++ [2] ++ [1] ++ [n]⟩
          ⟨e, hp, [], out0 ++ [2] ++ [1] ++ [n] ++ [8 + 3 * (adjPairs Γ).length]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, evalBinOp, hMe, show 8 < W by omega, show 3 < W by omega,
          show (adjPairs Γ).length < W by omega, show 3 * (adjPairs Γ).length < W by omega,
          show 8 + 3 * (adjPairs Γ).length < W by omega])
      let o4 := out0 ++ [2] ++ [1] ++ [n] ++ [8 + 3 * (adjPairs Γ).length]
      have w5 : Exec [] W (.writeOut (.lit 2)) ⟨e, hp, [], o4⟩ ⟨e, hp, [], o4 ++ [2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 2 < W by omega])
      have w6 : Exec [] W (.writeOut (.lit 1)) ⟨e, hp, [], o4 ++ [2]⟩ ⟨e, hp, [], o4 ++ [2] ++ [1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have w7 : Exec [] W (.writeOut (.lit 4)) ⟨e, hp, [], o4 ++ [2] ++ [1]⟩ ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 4 < W by omega])
      have w8 : Exec [] W (.writeOut (.var vN)) ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4]⟩
          ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hNe, show n < W by omega])
      have w9 : Exec [] W (.writeOut (.var vM)) ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n]⟩
          ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hMe, show (adjPairs Γ).length < W by omega])
      have w10 : Exec [] W (.writeOut (.var vU)) ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length]⟩
          ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hUe, show n < W by omega])
      have w11 : Exec [] W (.writeOut (.var vDel)) ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n]⟩
          ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n] ++ [1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hDele, show 1 < W by omega])
      have w12 : Exec [] W (.writeOut (.var vM)) ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n] ++ [1]⟩
          ⟨e, hp, [], o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n] ++ [1] ++ [(adjPairs Γ).length]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hMe, show (adjPairs Γ).length < W by omega])
      obtain ⟨e', kA, hA, hkA⟩ := emitArcsStmt_exec (W := W) Γ hW_gt (by omega) hNe hAPe hDe hvals
        (out := o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n] ++ [1] ++ [(adjPairs Γ).length])
      have hout_eq : o4 ++ [2] ++ [1] ++ [4] ++ [n] ++ [(adjPairs Γ).length] ++ [n] ++ [1] ++ [(adjPairs Γ).length] ++
          (List.ofFn fun u : Fin n => ((adjList Γ u).map fun v => [2, u.val, v]).flatten).flatten =
          out0 ++ [2, 1, n, 8 + 3 * (adjPairs Γ).length] ++ sepInnerInOf x := by
        dsimp only [o4]; rw [hsec]; simp [List.append_assoc]
      rw [hout_eq] at hA
      exact ⟨e', _, .seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5 (.seq w6
        (.seq w7 (.seq w8 (.seq w9 (.seq w10 (.seq w11 (.seq w12 hA))))))))))), by omega⟩
    have henc_out : ∀ r : ℕ,
        [r] ++ [2, 1, n, 8 + 3 * (adjPairs Γ).length] ++ sepInnerInOf x =
          Code.encode (Value := ℕ) (r, (sepMetaOf x, sepInnerInOf x)) := fun r => by
      change _ = [r] ++ (Code.encode (Value := ℕ) (sepMetaOf x) ++ Code.encode (Value := ℕ) (sepInnerInOf x))
      rw [hmeta, code_list_nat, code_list_nat, hsec_len]; simp [List.append_assoc]
    -- Split on `bits.factor = 0`
    unfold preSepProg preSepMain validSepBranch
    dsimp only
    by_cases hbf0 : bits.factor = 0
    · rw [if_pos hbf0]
      have hbits0 : sepBitsOf bits x = 0 := by
        unfold sepBitsOf; rw [if_pos hval]
        change bits.factor * _ * _ = 0; rw [hbf0]; simp
      have wr0 : Exec [] W (.writeOut (.lit 0)) ⟨e1, hp, [], []⟩ ⟨e1, hp, [], [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨e2, kB, hB, hkB⟩ := runBody e1 [0] hN1 hM1 hAP1 hD1 hU1 hDel1
      rw [henc_out 0] at hB
      have h64 : 64 * ((Code.encode (Value := ℕ) x).length + 1) ≤
          (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length + 0 + 1) := by
        rw [Nat.add_zero]; exact Nat.mul_le_mul_right _ (by omega)
      exact ⟨_, _, .seq hP (.ifTrue hcond (by decide) (.seq wr0 hB)), by rw [hbits0, if_pos rfl]; omega, rfl, by rw [hbits0]⟩
    · rw [if_neg hbf0]
      -- Nonzero `bits.factor`: compute `R`, `clog 2 R + 1`, power, and `bits.eval`
      let Rval := 2 * (2 + n + (adjPairs Γ).length + n)
      have hR_eq : (sepDataOf x).R = Rval := by rw [hdata]; rfl
      have hR_pos : 0 < Rval := by dsimp only [Rval]; omega
      have hR_le_W : 2 * Rval + 4 < W := by dsimp only [Rval]; omega
      let e2 := e1.set vArg Rval
      have hsArg1 : Exec [] W (.setVar vArg (.bin .mul (.lit 2)
          (.bin .add (.bin .add (.bin .add (.lit 2) (.var vN)) (.var vM)) (.var vU))))
          ⟨e1, hp, [], []⟩ ⟨e2, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hN1, hM1, hU1, Rval,
          show 2 < W by omega, show n < W by omega, show (adjPairs Γ).length < W by omega,
          show 2 + n < W by omega,
          show 2 + n + (adjPairs Γ).length < W by omega,
          show 2 + n + (adjPairs Γ).length + n < W by omega, show Rval < W by omega])
      have hclog_R_le : Nat.clog 2 Rval ≤ Rval :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
      obtain ⟨e3, kC, hC, hkC, hCl3, hpresC⟩ := computeClog2'_exec (procs := []) (W := W)
        (xV := vArg) (resV := vClR) (curV := vIdx) (tmpV := vTmp)
        (by decide) (by decide) (by decide)
        (x := Rval) (st := ⟨e2, hp, [], []⟩) (by omega) (by simp [e2]) (by omega) (by omega)
      let logS := Nat.clog 2 Rval + 1
      have hlogS_le_W : logS + 2 < W := by omega
      let e4 := e3.set vArg logS
      have hsArg2 : Exec [] W (.setVar vArg (.bin .add (.var vClR) (.lit 1)))
          ⟨e3, hp, [], []⟩ ⟨e4, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hCl3, logS,
          show Nat.clog 2 Rval < W by omega, show 1 < W by omega, show logS < W by omega])
      have hpow_lt_W : logS ^ bits.degree < W := by
        have : logS = Nat.clog 2 (sepDataOf x).R + 1 := by rw [hR_eq]
        rw [this]; omega
      obtain ⟨e5, kPow, hPow, hkPow, hPow5, hpresPow⟩ := computePowConst_exec (procs := []) (W := W)
        (baseV := vArg) (resV := vPowR) (by decide) bits.degree (b := logS)
        (st := ⟨e4, hp, [], []⟩) (by omega) (by simp [e4]) (by omega) hpow_lt_W
      have hN5 : e5 vN = n := by
        rw [hpresPow vN (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vN ≠ vArg)]
        rw [hpresC vN (by decide) (by decide) (by decide)]; simp [e2, hN1]
      have hM5 : e5 vM = (adjPairs Γ).length := by
        rw [hpresPow vM (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vM ≠ vArg)]
        rw [hpresC vM (by decide) (by decide) (by decide)]; simp [e2, hM1]
      have hAP5 : e5 vAdjPtrs = 0 := by
        rw [hpresPow vAdjPtrs (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vAdjPtrs ≠ vArg)]
        rw [hpresC vAdjPtrs (by decide) (by decide) (by decide)]; simp [e2, hAP1]
      have hD5 : e5 vDegs = 1 := by
        rw [hpresPow vDegs (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vDegs ≠ vArg)]
        rw [hpresC vDegs (by decide) (by decide) (by decide)]; simp [e2, hD1]
      have hU5 : e5 vU = n := by
        rw [hpresPow vU (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vU ≠ vArg)]
        rw [hpresC vU (by decide) (by decide) (by decide)]; simp [e2, hU1]
      have hDel5 : e5 vDel = 1 := by
        rw [hpresPow vDel (by decide)]; dsimp only; simp only [e4, Env.set_ne _ _ (by decide : vDel ≠ vArg)]
        rw [hpresC vDel (by decide) (by decide) (by decide)]; simp [e2, hDel1]
      have hbits_eq : sepBitsOf bits x = bits.factor * ((n + (adjPairs Γ).length + 1) * logS ^ bits.degree) := by
        unfold sepBitsOf; rw [if_pos hval]
        change bits.factor * ((sepDataOf x).n + (sepDataOf x).m + 1) *
          (Nat.clog 2 (sepDataOf x).R + 1) ^ bits.degree = _
        rw [hR_eq, hdata]; simp only [mkSepData]; ring
      have hbf_pos : 1 ≤ bits.factor := Nat.pos_of_ne_zero hbf0
      have hprod_lt_W : (n + (adjPairs Γ).length + 1) * logS ^ bits.degree < W := by
        have h1 : (n + (adjPairs Γ).length + 1) * logS ^ bits.degree ≤
            bits.factor * ((n + (adjPairs Γ).length + 1) * logS ^ bits.degree) :=
          Nat.le_mul_of_pos_left _ hbf_pos
        omega
      let e6 := e5.set vR (sepBitsOf bits x)
      have hsR : Exec [] W (.setVar vR (.bin .mul (.lit bits.factor)
          (.bin .mul (.bin .add (.bin .add (.var vN) (.var vM)) (.lit 1)) (.var vPowR))))
          ⟨e5, hp, [], []⟩ ⟨e6, hp, [], []⟩ 1 :=
        .setVar _ (by
          simp [evalExpr, evalBinOp, hN5, hM5, hPow5, hbits_eq,
            show bits.factor < W by omega, show n < W by omega, show (adjPairs Γ).length < W by omega,
            show 1 < W by omega, show n + (adjPairs Γ).length < W by omega,
            show n + (adjPairs Γ).length + 1 < W by omega, hpow_lt_W, hprod_lt_W,
            show bits.factor * ((n + (adjPairs Γ).length + 1) * logS ^ bits.degree) < W by omega])
      have wrR : Exec [] W (.writeOut (.var vR)) ⟨e6, hp, [], []⟩ ⟨e6, hp, [], [sepBitsOf bits x]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e6, show sepBitsOf bits x < W by omega])
      obtain ⟨e7, kB, hB, hkB⟩ := runBody e6 [sepBitsOf bits x]
        (by simp [e6, hN5]) (by simp [e6, hM5]) (by simp [e6, hAP5])
        (by simp [e6, hD5]) (by simp [e6, hU5]) (by simp [e6, hDel5])
      rw [henc_out (sepBitsOf bits x)] at hB
      -- Bound `Nat.clog 2 Rval ≤ TDMachine.logInputSize x + 6`
      have hbits_pos : 0 < sepBitsOf bits x := by
        rw [hbits_eq]
        exact Nat.mul_pos hbf_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hclog_le : Nat.clog 2 Rval ≤ TDMachine.logInputSize x + 6 := by
        have hR_le : Rval ≤ 8 * (inputMetric x + 2) := by dsimp only [Rval]; omega
        have h2pow : inputMetric x + 2 ≤ 2 ^ (TDMachine.logInputSize x + 2) := by
          have hlog_def : TDMachine.logInputSize x = Nat.log 2 (inputMetric x) + 1 := rfl
          have hlt : inputMetric x < 2 ^ (Nat.log 2 (inputMetric x) + 1) :=
            Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
          have hpow1 : 2 ^ (Nat.log 2 (inputMetric x) + 1) ≤ 2 ^ (TDMachine.logInputSize x + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow2 : 2 ^ (TDMachine.logInputSize x + 2) = 2 * 2 ^ (TDMachine.logInputSize x + 1) := by
            rw [Nat.pow_succ]; omega
          have hge2 : 2 ≤ 2 ^ (TDMachine.logInputSize x + 1) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hR_pow : Rval ≤ 2 ^ (TDMachine.logInputSize x + 5) := by
          calc Rval ≤ 8 * (inputMetric x + 2) := hR_le
            _ ≤ 8 * 2 ^ (TDMachine.logInputSize x + 2) := Nat.mul_le_mul_left 8 h2pow
            _ = 2 ^ (TDMachine.logInputSize x + 5) := by
                have : 8 = 2 ^ 3 := by decide
                rw [this, ← Nat.pow_add]; congr 1; omega
        exact ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hR_pow).trans (by omega)
      have hif : (if sepBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) =
          TDMachine.logInputSize x := if_neg (Nat.ne_of_gt hbits_pos)
      refine ⟨_, _, .seq hP (.ifTrue hcond (by decide)
        (.seq hsArg1 (.seq hC (.seq hsArg2 (.seq hPow (.seq hsR (.seq wrR hB))))))), ?_, rfl, rfl⟩
      rw [hif]
      have hdeg_le : bits.degree ≤ bits.degree * ((Code.encode (Value := ℕ) x).length +
          TDMachine.logInputSize x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hdist : (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
            TDMachine.logInputSize x + 1) =
          64 * ((Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1) +
          12 * (bits.degree * ((Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1)) := by ring
      omega
  · -- Invalid input branch
    have hnot : ¬ (2 ≤ n) := by
      simpa [isValidSep, x] using hval
    have hcond : evalExpr W e1 (.bin .le (.lit 2) (.var vN)) = some 0 := by
      simp [evalExpr, evalBinOp, hN1, hnot,
        show 0 < W by omega, show 1 < W by omega, show 2 < W by omega, show n < W by omega]
    have hinv : Exec [] W invalidSepBranch ⟨e1, hp, [], []⟩
        ⟨e1, hp, [], [0, 2, 0, 0, 8, 2, 1, 4, 2, 0, 1, 1, 0]⟩ 13 := by
      unfold invalidSepBranch
      exact .seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
        (.seq (.writeOut _ (by simp [evalExpr, show 2 < W by omega]))
          (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
            (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
              (.seq (.writeOut _ (by simp [evalExpr, show 8 < W by omega]))
                (.seq (.writeOut _ (by simp [evalExpr, show 2 < W by omega]))
                  (.seq (.writeOut _ (by simp [evalExpr, show 1 < W by omega]))
                    (.seq (.writeOut _ (by simp [evalExpr, show 4 < W by omega]))
                      (.seq (.writeOut _ (by simp [evalExpr, show 2 < W by omega]))
                        (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
                          (.seq (.writeOut _ (by simp [evalExpr, show 1 < W by omega]))
                            (.seq (.writeOut _ (by simp [evalExpr, show 1 < W by omega]))
                              (.writeOut _ (by simp [evalExpr, show 0 < W by omega])))))))))))))
    have hout_eq : [0, 2, 0, 0, 8, 2, 1, 4, 2, 0, 1, 1, 0] =
        Code.encode (Value := ℕ) (sepBitsOf bits x, (sepMetaOf x, sepInnerInOf x)) := by
      have hb : sepBitsOf bits x = 0 := by unfold sepBitsOf; rw [if_neg hval]
      have hm : sepMetaOf x = [0, 0] := by unfold sepMetaOf; rw [if_neg hval]
      have hi : sepInnerInOf x = [2, 1, 4, 2, 0, 1, 1, 0] := by
        unfold sepInnerInOf sepDataOf; rw [if_neg hval]; exact code_emptySepSections
      rw [hb, hm, hi]
      change _ = [0] ++ (Code.encode (Value := ℕ) [0, 0] ++
        Code.encode (Value := ℕ) [2, 1, 4, 2, 0, 1, 1, 0])
      rw [code_list_nat, code_list_nat]; rfl
    rw [hout_eq] at hinv
    refine ⟨_, _, .seq hP (.ifFalse hcond hinv), ?_, rfl, rfl⟩
    have hdist : (64 + 12 * bits.degree) * ((Code.encode (Value := ℕ) x).length +
        (if sepBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1) ≥
        64 * ((Code.encode (Value := ℕ) x).length + 1) := by
      have : 64 ≤ 64 + 12 * bits.degree := by omega
      have : (Code.encode (Value := ℕ) x).length + 1 ≤
          (Code.encode (Value := ℕ) x).length +
            (if sepBitsOf bits x = 0 then 0 else TDMachine.logInputSize x) + 1 := by omega
      exact Nat.mul_le_mul ‹_› ‹_›
    omega

end Formalgo.Algorithms.GraphSeparators.LLMUnchecked.Codec
