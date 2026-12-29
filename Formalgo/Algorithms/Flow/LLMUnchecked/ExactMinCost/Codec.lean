import Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Region
import Formalgo.Data.MultiDigraph

set_option linter.all false

/-! # Linear-time `AlgoIR` pre- and post-codecs for Exact Integral Minimum-Cost Flow

LLM-generated; not checked by a human.

Bridges the public `MultiDigraph` + native `ℤ` input/output encoding:
- `PubInput := Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × (G.edgeSet → ℤ) × (Fin n → ℤ)`
- `PubOutput := Option (Σ m, Fin m → ℕ)`

to the compiled boosting solver `ExactMinCost.exactMinCostSolver` (`ExactData × List ℕ → ExactOut`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Codec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
open BlockFlow.MaxFlow.Public

/-- Public input type matching `Formalgo.Algorithms.Flow.MinCostInput`. -/
abbrev PubInput :=
  Σ n m, Σ G : MultiDigraph (Fin n) (Fin m),
    (G.edgeSet → ℕ) × (G.edgeSet → ℤ) × (Fin n → ℤ)

/-- Public output type matching `Formalgo.Algorithms.Flow.MinCostOutput`. -/
abbrev PubOutput := Option (Σ m, Fin m → ℕ)

/-- Validity predicate checked in linear time by `preProg`: `G.vertexSet = univ ∧ G.edgeSet = univ`. -/
noncomputable def isValidInput (x : PubInput) : Bool :=
  open Classical in
  decide (x.2.2.1.vertexSet = Set.univ ∧ x.2.2.1.edgeSet = Set.univ)

/-- Build `ExactMCData` from a valid `PubInput`. -/
def mkExactMCData {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ) : ExactMCData where
  n := n
  m := m
  tail e := (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
  head e := (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
  cap e := cap ⟨e, hE ▸ Set.mem_univ e⟩
  cost e := cost ⟨e, hE ▸ Set.mem_univ e⟩
  dem := dem

/-- Dummy `ExactData` used on invalid inputs (`n = 0, m = 0, U = 1`). -/
def dummyExactData : ExactData :=
  (((0, 0), (1, 0, 1), (0, 0, 0)), ([], []))

/-- Exact tape length for `x`: `totalTapeFor A b C_tape d_tape d` on valid inputs, `0` on invalid. -/
noncomputable def tapeLenOf (A b C_tape d_tape : ℕ) (x : PubInput) : ℕ :=
  open Classical in
  if h : x.2.2.1.vertexSet = Set.univ ∧ x.2.2.1.edgeSet = Set.univ then
    totalTapeFor A b C_tape d_tape
      (mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.2)
  else 0

/-- Metadata forwarded around the solver: `[1, m]` on valid inputs, `[0, 0]` on invalid. -/
noncomputable def metaOf (x : PubInput) : List ℕ :=
  if isValidInput x then [1, x.2.1] else [0, 0]

/-- Inner `ExactData` constructed from `x` (or `dummyExactData` on invalid inputs). -/
noncomputable def innerDataOf (A b C_tape d_tape : ℕ) (x : PubInput) : ExactData :=
  open Classical in
  if h : x.2.2.1.vertexSet = Set.univ ∧ x.2.2.1.edgeSet = Set.univ then
    let d := mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.2
    exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U)
  else dummyExactData

/-- Semantic post-processor: `none` = abstain (when valid and `flag = 0`); `some none` = infeasible
(or invalid input dummy); `some (some ⟨m, f⟩)` = certified optimal flow. -/
def postOut : List ℕ × ExactOut → Option PubOutput
  | ([1, m], (flag, feasFlag, flows)) =>
    if flag = 0 then none
    else if feasFlag = 0 then some none
    else some (some ⟨m, fun e => flows.getD e.val 0⟩)
  | _ => some none

/-! ## 1. Exact `Code.encode (Value := ℕ)` characterizations -/

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_exactData (x : ExactData) :
    Code.encode (Value := ℕ) x =
      [edN x, edM x, edU x, edRoundBits x, edPow2B x, edBoostT x, edMfTapeLen x, edSubTapeLen x,
       (edEdges x).length] ++
      (edEdges x).flatMap (fun e => [e.1.1, e.1.2, e.2.1, e.2.2.1, e.2.2.2]) ++
      [(edDems x).length] ++
      (edDems x).flatMap (fun p => [p.1, p.2]) := by
  rcases x with ⟨⟨⟨n, m⟩, ⟨U, rb, p2⟩, ⟨bt, mfT, subT⟩⟩, ⟨edges, dems⟩⟩
  change ((([n] ++ [m]) ++ ([U] ++ ([rb] ++ [p2]))) ++ ([bt] ++ ([mfT] ++ [subT]))) ++
    (([edges.length] ++ edges.flatMap (fun e => ([e.1.1] ++ [e.1.2]) ++ ([e.2.1] ++ ([e.2.2.1] ++ [e.2.2.2])))) ++
     ([dems.length] ++ dems.flatMap (fun p => [p.1] ++ [p.2]))) = _
  simp [edN, edM, edU, edRoundBits, edPow2B, edBoostT, edMfTapeLen, edSubTapeLen, edEdges, edDems,
    List.append_assoc]

theorem code_exactOut (o : ExactOut) :
    Code.encode (Value := ℕ) o = [o.1, o.2.1, o.2.2.length] ++ o.2.2 := by
  rcases o with ⟨fl, feas, flows⟩
  change [fl] ++ ([feas] ++ Code.encode (Value := ℕ) flows) = _
  rw [code_list_nat]; simp

theorem code_pubOutput (o : PubOutput) :
    Code.encode (Value := ℕ) o =
      match o with
      | none => [0]
      | some ⟨m, f⟩ => [1, m, m] ++ List.ofFn f := by
  cases o with
  | none => exact code_option_eq none
  | some s =>
    rcases s with ⟨m, f⟩
    rw [code_option_eq]
    change 1 :: ([m] ++ Code.encode (Value := ℕ) f) = _
    rw [code_fun_fin_nat]; simp

theorem code_pubInput (x : PubInput) :
    let ⟨n, m, G, cap, cost, dem⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
    let demFlat := (List.ofFn fun v : Fin n =>
      [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (G.edgeSet.toFinite.toFinset.card :: epFlat) ++
      (G.edgeSet.toFinite.toFinset.card :: capList) ++
      (G.edgeSet.toFinite.toFinset.card :: costFlat) ++
      (n :: demFlat) := by
  classical
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  dsimp only
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) cost ++ Code.encode (Value := ℕ) dem)))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_fun_fin_int]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by
    simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by
    simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    omega
  have hep : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append]
    congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]
    congr 1; apply List.map_congr_left; intro e _
    simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card ::
        (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  have hcost : Code.encode (Value := ℕ) cost =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cost).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cost).flatMap (Code.encode (Value := ℕ)) = _
    rw [List.length_map, hcardSub, List.singleton_append]
    congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]
    congr 1; apply List.map_congr_left; intro e _
    exact code_int (cost e)
  have hdem : (List.ofFn dem).flatMap (fun z => [if z < 0 then 1 else 0, z.natAbs]) =
      (List.ofFn fun v : Fin n => [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten := by
    rw [flatMap_eq_flatten_map, List.map_ofFn]; rfl
  rw [hcardV, hcardE, hep, hcap, hcost, hdem]
  simp [List.append_assoc]

/-! ## 2. Exact closed-form helper equalities for `ExactMCData` parameters -/

theorem subSizeBound_eq (n m : ℕ) :
    subSizeBound n m = 27 * n + 12 * m + 6 := by
  unfold subSizeBound Formalgo.Algorithms.BlockConvexFlow.Word.solverSize
  have hsq : Nat.sqrt (5 / 1) = 2 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide : 5 / 1 < 3 * 3)))
      (Nat.le_sqrt.mpr (by decide : 2 * 2 ≤ 5 / 1))
  rw [hsq]; ring

theorem feasNetwork_capMax_eq (d : ExactMCData) :
    (instanceOf d.feasNetwork).capMax =
      max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) := by
  unfold BlockFlow.MaxFlow.Input.capMax instanceOf ExactMCData.feasNetwork
  dsimp only
  apply le_antisymm
  · refine Finset.sup_le fun e _ => ?_
    split_ifs with h1 h2
    · exact (Finset.le_sup (f := d.cap) (Finset.mem_univ ⟨e.val, h1⟩)).trans (le_max_left _ _)
    · have hle : (-d.dem ⟨e.val - d.m, by omega⟩).toNat ≤ (d.dem ⟨e.val - d.m, by omega⟩).natAbs := by omega
      exact hle.trans ((Finset.le_sup (f := fun v => (d.dem v).natAbs) (Finset.mem_univ _)).trans (le_max_right _ _))
    · have hle : (d.dem ⟨e.val - (d.m + d.n), by omega⟩).toNat ≤ (d.dem ⟨e.val - (d.m + d.n), by omega⟩).natAbs := by omega
      exact hle.trans ((Finset.le_sup (f := fun v => (d.dem v).natAbs) (Finset.mem_univ _)).trans (le_max_right _ _))
  · refine max_le (Finset.sup_le fun e _ => ?_) (Finset.sup_le fun v _ => ?_)
    · have hmem := Finset.le_sup (f := fun i : Fin (d.m + 2 * d.n) =>
        if h1 : i.val < d.m then d.cap ⟨i.val, h1⟩
        else if h2 : i.val < d.m + d.n then (-d.dem ⟨i.val - d.m, by omega⟩).toNat
        else (d.dem ⟨i.val - (d.m + d.n), by omega⟩).toNat)
        (Finset.mem_univ ⟨e.val, by omega⟩)
      simpa [e.isLt] using hmem
    · by_cases hlt : d.dem v < 0
      · have hmem := Finset.le_sup (f := fun i : Fin (d.m + 2 * d.n) =>
          if h1 : i.val < d.m then d.cap ⟨i.val, h1⟩
          else if h2 : i.val < d.m + d.n then (-d.dem ⟨i.val - d.m, by omega⟩).toNat
          else (d.dem ⟨i.val - (d.m + d.n), by omega⟩).toNat)
          (Finset.mem_univ ⟨d.m + v.val, by omega⟩)
        have heq : (d.dem v).natAbs = (-d.dem v).toNat := by omega
        rw [heq]
        simpa [show ¬ (d.m + v.val < d.m) by omega, show d.m + v.val < d.m + d.n by omega] using hmem
      · have hmem := Finset.le_sup (f := fun i : Fin (d.m + 2 * d.n) =>
          if h1 : i.val < d.m then d.cap ⟨i.val, h1⟩
          else if h2 : i.val < d.m + d.n then (-d.dem ⟨i.val - d.m, by omega⟩).toNat
          else (d.dem ⟨i.val - (d.m + d.n), by omega⟩).toNat)
          (Finset.mem_univ ⟨d.m + d.n + v.val, by omega⟩)
        have heq : (d.dem v).natAbs = (d.dem v).toNat := by omega
        rw [heq]
        simpa [show ¬ (d.m + d.n + v.val < d.m) by omega,
          show ¬ (d.m + d.n + v.val < d.m + d.n) by omega,
          show d.m + d.n + v.val - (d.m + d.n) = v.val by omega] using hmem

theorem mfTapeFor_eq (A b : ℕ) (d : ExactMCData) :
    let mF := d.m + 2 * d.n
    let maxFeas := max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs)
    let lbl := max (Nat.log 2 (d.n + 2) + 1)
      (4 + 3 * Nat.clog 2 (3 * mF + 4) + Nat.clog 2 (maxFeas + 3))
    mfTapeFor A b d = (mF + 1) * (A * (lbl + 1) ^ b) := by
  dsimp only
  unfold mfTapeFor Setup.length BlockFlow.MaxFlow.Pack.labelBits
    BlockFlow.MaxFlow.Input.inputBits
  rw [feasNetwork_capMax_eq]
  simp only [instanceOf, ExactMCData.feasNetwork, Nat.log2_eq_log_two]

/-! ## 3. `postProg`: `(metaOf x, ExactOut) → Option PubOutput` -/

private abbrev pMLen  : Var := 0
private abbrev pValid : Var := 1
private abbrev pM     : Var := 2
private abbrev pFlag  : Var := 3
private abbrev pFeas  : Var := 4
private abbrev pFLen  : Var := 5
private abbrev pFArr  : Var := 6
private abbrev pIdx   : Var := 7
private abbrev pTmp   : Var := 8

private def emitFlowsLoop : Stmt :=
  .seq (.setVar pIdx (.lit 0))
    (.whileLoop (.bin .less (.var pIdx) (.var pM))
      (.seq (.ifThenElse (.bin .less (.var pIdx) (.var pFLen))
          (.seq (.load pTmp (.var pFArr) (.var pIdx)) (.writeOut (.var pTmp)))
          (.writeOut (.lit 0)))
        (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))))

/-- Linear-time `AlgoIR` post-codec for exact integral min-cost flow. -/
def postProg : Prog where
  procs := []
  mainLocals := 9
  main :=
    .seq (.readIn pMLen)
      (.seq (.readIn pValid)
        (.seq (.readIn pM)
          (.seq (.readIn pFlag)
            (.seq (.readIn pFeas)
              (.seq (.readIn pFLen)
                (.seq (readArray pFArr pFLen pIdx pTmp)
                  (.ifThenElse (.bin .eq (.var pValid) (.lit 0))
                    (.seq (.writeOut (.lit 1)) (.writeOut (.lit 0)))
                    (.ifThenElse (.bin .eq (.var pFlag) (.lit 0))
                      (.writeOut (.lit 0))
                      (.ifThenElse (.bin .eq (.var pFeas) (.lit 0))
                        (.seq (.writeOut (.lit 1)) (.writeOut (.lit 0)))
                        (.seq (.writeOut (.lit 1))
                          (.seq (.writeOut (.lit 1))
                            (.seq (.writeOut (.var pM))
                              (.seq (.writeOut (.var pM))
                                emitFlowsLoop)))))))))))))

theorem postProg_wf : postProg.wf := by
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · decide
  · simp [postProg, readArray_wf, emitFlowsLoop, Stmt.wfCalls]

theorem postProg_exec (x : PubInput) (out : ExactOut) {W : ℕ}
    (hW : inputMetric (metaOf x, out) + 10 < W)
    (hlen : out.1 ≠ 0 → out.2.1 ≠ 0 → isValidInput x = true → x.2.1 ≤ out.2.2.length) :
    ∃ st k,
      Exec postProg.procs W postProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (metaOf x, out), []⟩ st k ∧
      k ≤ 25 * ((Code.encode (Value := ℕ) (metaOf x, out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postOut (metaOf x, out)) := by
  rcases out with ⟨flag, feas, flows⟩
  set z : List ℕ × ExactOut := (metaOf x, (flag, feas, flows))
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hval_lt : ∀ v ∈ Code.encode (Value := ℕ) z, v < W := fun v hv =>
    lt_of_le_of_lt (le_inputMetric z hv) (by omega)
  have h1W : 1 < W := by omega
  have hmeta_shape : ∃ v mVal, metaOf x = [v, mVal] ∧ mVal ≤ x.2.1 ∧ (v = 0 ∨ v = 1) := by
    unfold metaOf
    split_ifs
    · exact ⟨1, x.2.1, rfl, le_rfl, Or.inr rfl⟩
    · exact ⟨0, 0, rfl, Nat.zero_le _, Or.inl rfl⟩
  obtain ⟨v, mVal, hmeta, hmVal_le, hv01⟩ := hmeta_shape
  have hcode_z : Code.encode (Value := ℕ) z = [2, v, mVal, flag, feas, flows.length] ++ flows := by
    change Code.encode (Value := ℕ) (metaOf x) ++ Code.encode (Value := ℕ) (flag, feas, flows) = _
    rw [hmeta, code_list_nat, code_exactOut]; simp
  have hmem : ∀ w, w ∈ [2, v, mVal, flag, feas, flows.length] ++ flows → w < W :=
    fun w hw => hval_lt w (hcode_z ▸ hw)
  have hvW : v < W := hmem v (by simp)
  have hmW : mVal < W := hmem mVal (by simp)
  have hflW : flag < W := hmem flag (by simp)
  have hfeW : feas < W := hmem feas (by simp)
  have hflenW : flows.length < W := hmem flows.length (by simp)
  have hlen_z : (Code.encode (Value := ℕ) z).length = flows.length + 6 := by rw [hcode_z]; simp
  have hflowsW : ∀ w ∈ flows, w < W := fun w hw => hmem w (by simp [hw])
  have hm1W : mVal + 1 < W := by
    have : mVal ≤ inputMetric z := le_inputMetric z (hcode_z ▸ by simp)
    omega
  have hflen1W : flows.length + 1 < W := by omega
  -- Read header 6 words
  let e1 := Env.empty.set pMLen 2
  let e2 := e1.set pValid v
  let e3 := e2.set pM mVal
  let e4 := e3.set pFlag flag
  let e5 := e4.set pFeas feas
  let e6 := e5.set pFLen flows.length
  have hr1 : Exec [] W (.readIn pMLen) ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
      ⟨e1, [], [v, mVal, flag, feas, flows.length] ++ flows, []⟩ 1 :=
    .readIn _ (by rw [hcode_z]; rfl) (hmem 2 (by simp))
  have hr2 : Exec [] W (.readIn pValid) ⟨e1, [], [v, mVal, flag, feas, flows.length] ++ flows, []⟩
      ⟨e2, [], [mVal, flag, feas, flows.length] ++ flows, []⟩ 1 :=
    .readIn _ rfl hvW
  have hr3 : Exec [] W (.readIn pM) ⟨e2, [], [mVal, flag, feas, flows.length] ++ flows, []⟩
      ⟨e3, [], [flag, feas, flows.length] ++ flows, []⟩ 1 :=
    .readIn _ rfl hmW
  have hr4 : Exec [] W (.readIn pFlag) ⟨e3, [], [flag, feas, flows.length] ++ flows, []⟩
      ⟨e4, [], [feas, flows.length] ++ flows, []⟩ 1 :=
    .readIn _ rfl hflW
  have hr5 : Exec [] W (.readIn pFeas) ⟨e4, [], [feas, flows.length] ++ flows, []⟩
      ⟨e5, [], flows.length :: flows, []⟩ 1 :=
    .readIn _ rfl hfeW
  have hr6 : Exec [] W (.readIn pFLen) ⟨e5, [], flows.length :: flows, []⟩
      ⟨e6, [], flows, []⟩ 1 :=
    .readIn _ rfl hflenW
  obtain ⟨e7, kArr, hArr, hkArr, hFArr7, hpres7⟩ := readArray_exec (procs := []) (W := W)
    (arrV := pFArr) (lenV := pFLen) (idxV := pIdx) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := flows) (rest := []) (st := ⟨e6, [], flows ++ [], []⟩)
    h1W (by simp [e6]) hflen1W (by simp; omega) rfl hflowsW
  simp only [List.append_nil] at hArr
  have hv7 : e7 pValid = v := by
    rw [hpres7 pValid (by decide) (by decide) (by decide)]
    simp [e6, e5, e4, e3, e2]
  have hm7 : e7 pM = mVal := by
    rw [hpres7 pM (by decide) (by decide) (by decide)]
    simp [e6, e5, e4, e3]
  have hfl7 : e7 pFlag = flag := by
    rw [hpres7 pFlag (by decide) (by decide) (by decide)]
    simp [e6, e5, e4]
  have hfe7 : e7 pFeas = feas := by
    rw [hpres7 pFeas (by decide) (by decide) (by decide)]
    simp [e6, e5]
  have hflen7 : e7 pFLen = flows.length := by
    rw [hpres7 pFLen (by decide) (by decide) (by decide)]
    simp [e6]
  have hPref : Exec [] W
      (.seq (.readIn pMLen) (.seq (.readIn pValid) (.seq (.readIn pM)
        (.seq (.readIn pFlag) (.seq (.readIn pFeas) (.seq (.readIn pFLen)
          (readArray pFArr pFLen pIdx pTmp)))))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
      ⟨e7, [flows.toArray], [], []⟩ (1 + (1 + (1 + (1 + (1 + (1 + kArr)))))) :=
    .seq hr1 (.seq hr2 (.seq hr3 (.seq hr4 (.seq hr5 (.seq hr6 hArr)))))
  rcases hv01 with rfl | rfl
  · -- Invalid input (`v = 0`)
    have hc : evalExpr W e7 (.bin .eq (.var pValid) (.lit 0)) = some 1 := by
      simp [evalExpr, evalBinOp, hv7, show 0 < W by omega, h1W]
    have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e7, [flows.toArray], [], []⟩
        ⟨e7, [flows.toArray], [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have hw2 : Exec [] W (.writeOut (.lit 0)) ⟨e7, [flows.toArray], [], [1]⟩
        ⟨e7, [flows.toArray], [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hout : Code.encode (Value := ℕ) (postOut (metaOf x, (flag, feas, flows))) = [1, 0] := by
      rw [hmeta]; simp [postOut, code_option_eq]
    refine ⟨⟨e7, [flows.toArray], [], [1, 0]⟩, _,
      .seq hr1 (.seq hr2 (.seq hr3 (.seq hr4 (.seq hr5 (.seq hr6 (.seq hArr
        (.ifTrue hc (by decide) (.seq hw1 hw2)))))))),
      by omega, rfl, hout.symm⟩
  · -- Valid input (`v = 1`)
    have hcV : evalExpr W e7 (.bin .eq (.var pValid) (.lit 0)) = some 0 := by
      simp [evalExpr, evalBinOp, hv7, show 0 < W by omega, h1W]
    by_cases hfl0 : flag = 0
    · -- Abstain (`flag = 0`)
      have hcF : evalExpr W e7 (.bin .eq (.var pFlag) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, hfl7, hfl0, show 0 < W by omega, h1W]
      have hw0 : Exec [] W (.writeOut (.lit 0)) ⟨e7, [flows.toArray], [], []⟩
          ⟨e7, [flows.toArray], [], [0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hout : Code.encode (Value := ℕ) (postOut (metaOf x, (flag, feas, flows))) = [0] := by
        rw [hmeta]; simp [postOut, hfl0, code_option_eq]
      refine ⟨⟨e7, [flows.toArray], [], [0]⟩, _,
        .seq hr1 (.seq hr2 (.seq hr3 (.seq hr4 (.seq hr5 (.seq hr6 (.seq hArr
          (.ifFalse hcV (.ifTrue hcF (by decide) hw0)))))))),
        by omega, rfl, hout.symm⟩
    · -- Non-abstaining (`flag ≠ 0`)
      have hcF : evalExpr W e7 (.bin .eq (.var pFlag) (.lit 0)) = some 0 := by
        simp [evalExpr, evalBinOp, hfl7, hfl0, hflW, show 0 < W by omega, h1W]
      by_cases hfe0 : feas = 0
      · -- Certified infeasible (`feas = 0`)
        have hcFe : evalExpr W e7 (.bin .eq (.var pFeas) (.lit 0)) = some 1 := by
          simp [evalExpr, evalBinOp, hfe7, hfe0, show 0 < W by omega, h1W]
        have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e7, [flows.toArray], [], []⟩
            ⟨e7, [flows.toArray], [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
        have hw2 : Exec [] W (.writeOut (.lit 0)) ⟨e7, [flows.toArray], [], [1]⟩
            ⟨e7, [flows.toArray], [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
        have hout : Code.encode (Value := ℕ) (postOut (metaOf x, (flag, feas, flows))) = [1, 0] := by
          rw [hmeta]; simp [postOut, hfl0, hfe0, code_option_eq]
        refine ⟨⟨e7, [flows.toArray], [], [1, 0]⟩, _,
          .seq hr1 (.seq hr2 (.seq hr3 (.seq hr4 (.seq hr5 (.seq hr6 (.seq hArr
            (.ifFalse hcV (.ifFalse hcF (.ifTrue hcFe (by decide) (.seq hw1 hw2)))))))))),
          by omega, rfl, hout.symm⟩
      · -- Certified optimal flow (`feas ≠ 0`)
        have hcFe : evalExpr W e7 (.bin .eq (.var pFeas) (.lit 0)) = some 0 := by
          simp [evalExpr, evalBinOp, hfe7, hfe0, hfeW, show 0 < W by omega, h1W]
        have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e7, [flows.toArray], [], []⟩
            ⟨e7, [flows.toArray], [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
        have hw2 : Exec [] W (.writeOut (.lit 1)) ⟨e7, [flows.toArray], [], [1]⟩
            ⟨e7, [flows.toArray], [], [1, 1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
        have hw3 : Exec [] W (.writeOut (.var pM)) ⟨e7, [flows.toArray], [], [1, 1]⟩
            ⟨e7, [flows.toArray], [], [1, 1, mVal]⟩ 1 := .writeOut _ (by simp [evalExpr, hm7, hmW])
        have hw4 : Exec [] W (.writeOut (.var pM)) ⟨e7, [flows.toArray], [], [1, 1, mVal]⟩
            ⟨e7, [flows.toArray], [], [1, 1, mVal, mVal]⟩ 1 :=
          .writeOut _ (by simp [evalExpr, hm7, hmW])
        -- Loop emitting `mVal` flow entries `flows.getD i 0`
        have hEmit : ∀ (i : ℕ) (env : Env) (out : List ℕ),
            i ≤ mVal → env pM = mVal → env pFLen = flows.length → env pFArr = 0 → env pIdx = i →
            ∃ env' k',
              Exec [] W (.whileLoop (.bin .less (.var pIdx) (.var pM))
                (.seq (.ifThenElse (.bin .less (.var pIdx) (.var pFLen))
                    (.seq (.load pTmp (.var pFArr) (.var pIdx)) (.writeOut (.var pTmp)))
                    (.writeOut (.lit 0)))
                  (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))))
                ⟨env, [flows.toArray], [], out⟩
                ⟨env', [flows.toArray], [], out ++ ((List.range mVal).drop i).map fun j => flows.getD j 0⟩ k' ∧
              k' ≤ 5 * (mVal - i) + 1 := by
          intro i
          induction hrem : mVal - i generalizing i with
          | zero =>
            intro env out hi hm' _ _ hie
            have hi' : i = mVal := by omega
            have hd : (List.range mVal).drop i = [] := List.drop_eq_nil_iff.mpr (by simp [hi'])
            rw [hd, List.map_nil, List.append_nil]
            exact ⟨env, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hm', hi', hmW, h1W]), by omega⟩
          | succ d ih =>
            intro env out hi hm' hfl' hfa' hie
            have hi_lt : i < mVal := by omega
            have hcond : evalExpr W env (.bin .less (.var pIdx) (.var pM)) = some 1 := by
              simp [evalExpr, evalBinOp, hie, hm', show i < W by omega, hmW, h1W, hi_lt]
            have hdrop : (List.range mVal).drop i = i :: (List.range mVal).drop (i + 1) := by
              rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
            by_cases hif : i < flows.length
            · have hfvW : flows[i]'hif < W := hflowsW _ (List.getElem_mem hif)
              let env1 := env.set pTmp (flows[i]'hif)
              let env2 := env1.set pIdx (i + 1)
              have hcIn : evalExpr W env (.bin .less (.var pIdx) (.var pFLen)) = some 1 := by
                simp [evalExpr, evalBinOp, hie, hfl', show i < W by omega, hflenW, h1W, hif]
              have hld : Exec [] W (.load pTmp (.var pFArr) (.var pIdx))
                  ⟨env, [flows.toArray], [], out⟩ ⟨env1, [flows.toArray], [], out⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := pTmp) (blkE := .var pFArr)
                  (idxE := .var pIdx) (b := 0) (idx := i) (a := flows.toArray)
                  ⟨env, [flows.toArray], [], out⟩
                  (by simp [evalExpr, hfa', show 0 < W by omega])
                  (by simp [evalExpr, hie, show i < W by omega]) (by simp)
                  (by simpa using hif) (by simpa using hfvW)
                simpa [env1] using h
              have hwr : Exec [] W (.writeOut (.var pTmp))
                  ⟨env1, [flows.toArray], [], out⟩ ⟨env1, [flows.toArray], [], out ++ [flows[i]'hif]⟩ 1 :=
                .writeOut _ (by simp [evalExpr, env1, hfvW])
              have hinc : Exec [] W (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))
                  ⟨env1, [flows.toArray], [], out ++ [flows[i]'hif]⟩
                  ⟨env2, [flows.toArray], [], out ++ [flows[i]'hif]⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ (by decide : pIdx ≠ pTmp),
                  hie, show i < W by omega, h1W, show i + 1 < W by omega])
              obtain ⟨env', k', hrec, hk'⟩ := ih (i + 1) (by omega) env2 (out ++ [flows[i]'hif])
                (by omega)
                (by simp [env2, env1, Env.set_ne _ _ (by decide : pM ≠ pIdx), Env.set_ne _ _ (by decide : pM ≠ pTmp), hm'])
                (by simp [env2, env1, Env.set_ne _ _ (by decide : pFLen ≠ pIdx), Env.set_ne _ _ (by decide : pFLen ≠ pTmp), hfl'])
                (by simp [env2, env1, Env.set_ne _ _ (by decide : pFArr ≠ pIdx), Env.set_ne _ _ (by decide : pFArr ≠ pTmp), hfa'])
                (by simp [env2])
              have hgetD : flows.getD i 0 = flows[i]'hif := List.getD_eq_getElem _ _ hif
              have houtEq : out ++ [flows[i]'hif] ++ ((List.range mVal).drop (i + 1)).map (fun j => flows.getD j 0) =
                  out ++ ((List.range mVal).drop i).map (fun j => flows.getD j 0) := by
                rw [hdrop, List.map_cons, hgetD]; simp
              rw [houtEq] at hrec
              exact ⟨env', 1 + ((1 + (1 + 1)) + 1) + k',
                .whileTrue hcond (by decide) (.seq (.ifTrue hcIn (by decide) (.seq hld hwr)) hinc) hrec, by omega⟩
            · let env2 := env.set pIdx (i + 1)
              have hcIn : evalExpr W env (.bin .less (.var pIdx) (.var pFLen)) = some 0 := by
                simp [evalExpr, evalBinOp, hie, hfl', show i < W by omega, hflenW, h1W, hif]
              have hwr : Exec [] W (.writeOut (.lit 0))
                  ⟨env, [flows.toArray], [], out⟩ ⟨env, [flows.toArray], [], out ++ [0]⟩ 1 :=
                .writeOut _ (by simp [evalExpr, show 0 < W by omega])
              have hinc : Exec [] W (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))
                  ⟨env, [flows.toArray], [], out ++ [0]⟩
                  ⟨env2, [flows.toArray], [], out ++ [0]⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, h1W, show i + 1 < W by omega])
              obtain ⟨env', k', hrec, hk'⟩ := ih (i + 1) (by omega) env2 (out ++ [0]) (by omega)
                (by simp [env2, Env.set_ne _ _ (by decide : pM ≠ pIdx), hm'])
                (by simp [env2, Env.set_ne _ _ (by decide : pFLen ≠ pIdx), hfl'])
                (by simp [env2, Env.set_ne _ _ (by decide : pFArr ≠ pIdx), hfa'])
                (by simp [env2])
              have hgetD : flows.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
              have houtEq : out ++ [0] ++ ((List.range mVal).drop (i + 1)).map (fun j => flows.getD j 0) =
                  out ++ ((List.range mVal).drop i).map (fun j => flows.getD j 0) := by
                rw [hdrop, List.map_cons, hgetD]; simp
              rw [houtEq] at hrec
              exact ⟨env', 1 + ((1 + 1) + 1) + k',
                .whileTrue hcond (by decide) (.seq (.ifFalse hcIn hwr) hinc) hrec, by omega⟩
        have hs0 : Exec [] W (.setVar pIdx (.lit 0))
            ⟨e7, [flows.toArray], [], [1, 1, mVal, mVal]⟩
            ⟨e7.set pIdx 0, [flows.toArray], [], [1, 1, mVal, mVal]⟩ 1 :=
          .setVar _ (by simp [evalExpr, show 0 < W by omega])
        obtain ⟨env', kL, hLoop, hkL⟩ := hEmit 0 (e7.set pIdx 0) [1, 1, mVal, mVal] (Nat.zero_le _)
          (by simp [Env.set_ne _ _ (by decide : pM ≠ pIdx), hm7])
          (by simp [Env.set_ne _ _ (by decide : pFLen ≠ pIdx), hflen7])
          (by simp [Env.set_ne _ _ (by decide : pFArr ≠ pIdx), hFArr7]) (by simp)
        have hlist_eq : ((List.range mVal).drop 0).map (fun j => flows.getD j 0) =
            List.ofFn (fun e : Fin mVal => flows.getD e.val 0) := by
          apply List.ext_getElem (by simp)
          intro i hi _; simp
        have hout : [1, 1, mVal, mVal] ++ ((List.range mVal).drop 0).map (fun j => flows.getD j 0) =
            Code.encode (Value := ℕ) (postOut (metaOf x, (flag, feas, flows))) := by
          rw [hmeta, hlist_eq]
          simp only [postOut, if_neg hfl0, if_neg hfe0]
          rw [code_option_eq]
          dsimp only
          rw [code_pubOutput]
          rfl
        rw [hout] at hLoop
        have hval_true : isValidInput x = true := by
          by_contra hnf
          have h0 : metaOf x = [0, 0] := by unfold metaOf; rw [if_neg hnf]
          rw [h0] at hmeta; cases hmeta
        have hm_le_fl : mVal ≤ flows.length := hmVal_le.trans (hlen hfl0 hfe0 hval_true)
        refine ⟨⟨env', [flows.toArray], [], Code.encode (Value := ℕ) (postOut (metaOf x, (flag, feas, flows)))⟩, _,
          .seq hr1 (.seq hr2 (.seq hr3 (.seq hr4 (.seq hr5 (.seq hr6 (.seq hArr
            (.ifFalse hcV (.ifFalse hcF (.ifFalse hcFe
              (.seq hw1 (.seq hw2 (.seq hw3 (.seq hw4 (.seq hs0 hLoop)))))))))))))),
          by omega, rfl, rfl⟩

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Codec
