import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codec for `kCommodityFlow` (general-demand `k`-commodity flow)

LLM-generated; not checked by a human.

Parses `CommInput` (with `dem : Fin k → Fin n → ℤ`, `eps : ℚ`, and no artificial `U`), computes
the exact scaling `M_eff = max 1 M`, `U_int = M_eff * eps.den`, `eps_int = eps.num.natAbs * M_eff`,
checks inflow balance, and emits `(bits, ([valid, k, m, maxVal], innerSections))` in linear time.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

/-! ## 1. Validity, `KCommodityData` construction, and stream encoding -/

noncomputable def commMaxM {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (dem : Fin k → Fin n → ℤ) (start : Fin k → G.edgeSet → ℕ) : ℕ :=
  max (sSup (Set.range cap))
    (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
         (sSup (Set.range fun p : Fin k × G.edgeSet => start p.1 p.2)))

noncomputable def isValidComm (x : CommInput) : Bool :=
  open Classical in
  let ⟨n, _, k, G, cap, dem, start, eps⟩ := x
  decide (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
    1 ≤ k ∧ 0 < eps ∧ eps ≤ 1 ∧
    (∀ e, 1 ≤ cap e) ∧
    (∀ i e, 1 ≤ start i e) ∧
    (∀ (i : Fin k) (v : Fin n),
      ((∑ e : G.edgeSet, if (G.endpoints e).2 = v then start i e else 0 : ℕ) : ℤ) -
      ((∑ e : G.edgeSet, if (G.endpoints e).1 = v then start i e else 0 : ℕ) : ℤ) = dem i v))

noncomputable def mkCommData {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (dem : Fin k → Fin n → ℤ) (start : Fin k → G.edgeSet → ℕ)
    (eps : ℚ) (hE : G.edgeSet = Set.univ) : KCommodityData :=
  let Meff := max 1 (commMaxM cap dem start)
  let U := Meff * eps.den
  { n := n
    m := m
    k := k
    U := U
    eps := eps.num.natAbs * Meff
    tail := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
    head := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
    cap := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩ * U
    demand := fun i v => dem i v * (U : ℤ)
    start := fun i e => ((start i ⟨e, hE ▸ Set.mem_univ e⟩ * U : ℕ) : ℤ) }

noncomputable def commDataOf (x : CommInput) : KCommodityData :=
  open Classical in
  if h : isValidComm x = true then
    let ⟨_, _, _, G, cap, dem, start, eps⟩ := x
    have hE : G.edgeSet = Set.univ := by
      simp only [isValidComm, decide_eq_true_eq] at h; exact h.2.1
    mkCommData cap dem start eps hE
  else KCommodityData.emptyData

theorem commDataOf_valid (x : CommInput) : (commDataOf x).Valid := by
  classical
  unfold commDataOf
  split_ifs with h
  · rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
    simp only [isValidComm, decide_eq_true_eq] at h
    obtain ⟨_, hE, hk, hePos, heLe, hcap, hst, hbal⟩ := h
    obtain ⟨_, he1, heDen⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    set Meff := max 1 (commMaxM cap dem start)
    set U := Meff * eps.den
    have hMeff1 : 1 ≤ Meff := le_max_left 1 _
    have hDen1 : 1 ≤ eps.den := eps.den_pos
    have hU1 : 1 ≤ U := Nat.mul_pos hMeff1 hDen1
    have hMeffU : Meff ≤ U := Nat.le_mul_of_pos_right Meff hDen1
    refine ⟨hk, Nat.mul_pos he1 hMeff1, ?_, fun e => Nat.mul_pos (hcap _) hU1, fun e => ?_,
      fun i v => ?_, fun i e => ?_, fun i e => ?_, fun i v => ?_⟩
    · dsimp only [mkCommData]
      calc eps.num.natAbs * Meff ≤ eps.den * Meff := Nat.mul_le_mul_right Meff heDen
        _ = Meff * eps.den := Nat.mul_comm _ _
    · dsimp only [mkCommData]
      have hce : cap ⟨e, hE ▸ Set.mem_univ e⟩ ≤ U :=
        ((le_sSup_range cap _).trans (le_max_left _ _)).trans ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hce
    · dsimp only [mkCommData]
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hdv : (dem i v).natAbs ≤ U :=
        ((le_sSup_range (fun p : Fin k × Fin n => (dem p.1 p.2).natAbs) (i, v)).trans
          ((le_max_left _ _).trans (le_max_right _ _))).trans ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hdv
    · dsimp only [mkCommData]
      have h1 : 1 ≤ start i ⟨e, hE ▸ Set.mem_univ e⟩ * U := Nat.mul_pos (hst i _) hU1
      exact_mod_cast h1
    · dsimp only [mkCommData]
      rw [Int.natAbs_natCast]
      have hse : start i ⟨e, hE ▸ Set.mem_univ e⟩ ≤ U :=
        ((le_sSup_range (fun p : Fin k × G.edgeSet => start p.1 p.2) (i, ⟨e, hE ▸ Set.mem_univ e⟩)).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hse
    · have hb := hbal i v
      have hsumH : (∑ e : G.edgeSet, if (G.endpoints e).2 = v then start i e else 0) =
          ∑ e : Fin m, if (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2 = v then
            start i ⟨e, hE ▸ Set.mem_univ e⟩ else 0 := by
        refine Fintype.sum_equiv (Equiv.ofBijective (fun e : G.edgeSet => e.1)
          ⟨fun a b hab => Subtype.ext hab, fun e => ⟨⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩⟩) _ _ fun _ => rfl
      have hsumT : (∑ e : G.edgeSet, if (G.endpoints e).1 = v then start i e else 0) =
          ∑ e : Fin m, if (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1 = v then
            start i ⟨e, hE ▸ Set.mem_univ e⟩ else 0 := by
        refine Fintype.sum_equiv (Equiv.ofBijective (fun e : G.edgeSet => e.1)
          ⟨fun a b hab => Subtype.ext hab, fun e => ⟨⟨e, hE ▸ Set.mem_univ e⟩, rfl⟩⟩) _ _ fun _ => rfl
      rw [hsumH, hsumT] at hb
      simp only [mkCommData, KCommodityData.graph, BlockFlow.Digraph.inflow, Finset.sum_sub_distrib]
      rw [← hb, sub_mul]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> (refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp)
  · exact KCommodityData.emptyData_valid

noncomputable def commInputOf (x : CommInput) : KCommodityInput :=
  ⟨commDataOf x, commDataOf_valid x⟩

noncomputable def commMaxVal (x : CommInput) : ℕ :=
  let ⟨n, m, k, _, cap, dem, start, eps⟩ := x
  n + 4 * m + 2 * k + 2 * k * n + k * m + 12 + commMaxM cap dem start + eps.den

noncomputable def commBitsOf (bits : Budget) (x : CommInput) : ℕ :=
  if isValidComm x then bits.eval (commInputOf x) else 0

noncomputable def commMetaOf (x : CommInput) : List ℕ :=
  if isValidComm x then [1, x.2.2.1, x.2.1, commMaxVal x] else [0, 0, 0, 0]

noncomputable def commInnerInOf (x : CommInput) : List ℕ :=
  Code.encode (Value := ℕ) (commDataOf x).sections

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_commInput (x : CommInput) :
    let ⟨n, m, k, G, cap, dem, start, eps⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let demBlocks := (List.ofFn fun i : Fin k =>
      n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten
    let startBlocks := (List.ofFn fun i : Fin k =>
      eCard :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten
    Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: demBlocks) ++ (k :: startBlocks) ++
      [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den] := by
  rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  dsimp only
  change [n] ++ ([m] ++ ([k] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) dem ++
      (Code.encode (Value := ℕ) start ++ Code.encode (Value := ℕ) eps)))))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_rat]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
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
  have hdem : Code.encode (Value := ℕ) dem =
      k :: (List.ofFn fun i : Fin k =>
        n :: (List.ofFn fun v : Fin n => [if dem i v < 0 then 1 else 0, (dem i v).natAbs]).flatten).flatten := by
    rw [code_fun_fin]; congr 1
    rw [flatMap_eq_flatten_map, List.map_ofFn]; congr 1
    apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_ofFn, Function.comp_def]
    rw [code_fun_fin_int]; congr 1; rw [flatMap_eq_flatten_map, List.map_ofFn]; rfl
  have hst : Code.encode (Value := ℕ) start =
      k :: (List.ofFn fun i : Fin k =>
        G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start i)).flatten := by
    rw [code_fun_fin]; congr 1
    rw [flatMap_eq_flatten_map, List.map_ofFn]; congr 1
    apply List.ext_getElem (by simp); intro i hi _
    simp only [List.getElem_ofFn, Function.comp_def]
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start ⟨i, by simpa using hi⟩)).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map (start ⟨i, by simpa using hi⟩)).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  rw [hcardV, hcardE, hep, hcap, hdem, hst]; simp [List.append_assoc]

/-! ## 2. `preCommProg` IR program -/

private abbrev vN : Var := 0
private abbrev vM : Var := 1
private abbrev vK : Var := 2
private abbrev vVCnt : Var := 3
private abbrev vECnt : Var := 4
private abbrev vLen : Var := 5
private abbrev vLen2 : Var := 6
private abbrev vEpA : Var := 7
private abbrev vCapA : Var := 8
private abbrev vDemA : Var := 9
private abbrev vU : Var := 10
private abbrev vEps : Var := 11
private abbrev vEpsSgn : Var := 12
private abbrev vValid : Var := 13
private abbrev vIdx : Var := 14
private abbrev vPos : Var := 15
private abbrev vTmp : Var := 16
private abbrev vA : Var := 17
private abbrev vB : Var := 18
private abbrev vC : Var := 19
private abbrev vArg : Var := 20
private abbrev vClM : Var := 21
private abbrev vPExp : Var := 22
private abbrev vClP : Var := 23
private abbrev vNval : Var := 24
private abbrev vRval : Var := 25
private abbrev vClR : Var := 26
private abbrev vPowR : Var := 27
private abbrev vSize : Var := 28
private abbrev vBits : Var := 29
private abbrev vEpsNum : Var := 30
private abbrev vEpsDen : Var := 31
private abbrev vMval : Var := 32
private abbrev vMeff : Var := 33
private abbrev vMaxV : Var := 34
private abbrev vStA : Var := 35
private abbrev vInP : Var := 36
private abbrev vInN : Var := 37
private abbrev vECard : Var := 38
private abbrev vRowLen : Var := 39
private abbrev vI : Var := 40
private abbrev vJ : Var := 41

/-- Read `cntV` length-prefixed rows of width `rowLenV` (each preceded by one tag word) into a
fresh flat array `arrV` of length `cntV * rowLenV`. -/
def readFlatBlocks (arrV cntV rowLenV curV iV jV tmpV : Var) : Stmt :=
  .seq (.alloc arrV (.bin .mul (.var cntV) (.var rowLenV)) (.lit 0))
    (.seq (.setVar curV (.lit 0))
      (.seq (.setVar iV (.lit 0))
        (.whileLoop (.bin .less (.var iV) (.var cntV))
          (.seq (.readIn tmpV)
            (.seq (.setVar jV (.lit 0))
              (.seq (.whileLoop (.bin .less (.var jV) (.var rowLenV))
                (.seq (.readIn tmpV)
                  (.seq (.store (.var arrV) (.var curV) (.var tmpV))
                    (.seq (.setVar curV (.bin .add (.var curV) (.lit 1)))
                      (.setVar jV (.bin .add (.var jV) (.lit 1)))))))
                (.setVar iV (.bin .add (.var iV) (.lit 1)))))))))

theorem readFlatBlocks_wf (arrV cntV rowLenV curV iV jV tmpV : Var) :
    (readFlatBlocks arrV cntV rowLenV curV iV jV tmpV).wfCalls [] := by
  simp [readFlatBlocks, Stmt.wfCalls]

def parseCommStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vM)
      (.seq (.readIn vK)
        (.seq (.readIn vVCnt)
          (.seq (skipN vVCnt vIdx vTmp)
            (.seq (.readIn vECnt)
              (.seq (skipN vECnt vIdx vTmp)
                (.seq (.readIn vECard)
                  (.seq (.setVar vLen2 (.bin .add (.var vECard) (.var vECard)))
                    (.seq (readArray vEpA vLen2 vIdx vTmp)
                      (.seq (.readIn vLen)
                        (.seq (readArray vCapA vLen vIdx vTmp)
                          (.seq (.readIn vLen)
                            (.seq (.setVar vRowLen (.bin .add (.var vN) (.var vN)))
                              (.seq (readFlatBlocks vDemA vLen vRowLen vPos vI vJ vTmp)
                                (.seq (.readIn vLen)
                                  (.seq (readFlatBlocks vStA vLen vECard vPos vI vJ vTmp)
                                    (.seq (.readIn vEpsSgn)
                                      (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))))))))))))))))

/-- Validate `1 ≤ start[i, e]` and exact integer inflow balance for all commodities `i = 0..k-1`,
while updating `vMval` to include all `start[i, e]` and `(dem i v).natAbs` values. -/
def checkCommFlowStmt : Stmt :=
  .seq (.alloc vInP (.var vN) (.lit 0))
    (.seq (.alloc vInN (.var vN) (.lit 0))
      (.seq (.setVar vI (.lit 0))
        (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vI) (.var vK)))
          (.seq (.setVar vJ (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vJ) (.var vN))
              (.seq (.store (.var vInP) (.var vJ) (.lit 0))
                (.seq (.store (.var vInN) (.var vJ) (.lit 0))
                  (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))
              (.seq (.setVar vJ (.lit 0))
                (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vM)))
                  (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                    (.seq (.load vC (.var vStA) (.var vPos))
                      (.seq (.ifThenElse (.bin .le (.lit 1) (.var vC))
                          (.seq (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                            (.seq (.setVar vPos (.bin .add (.var vJ) (.var vJ)))
                              (.seq (.load vA (.var vEpA) (.var vPos))
                                (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                                  (.seq (.load vB (.var vEpA) (.var vPos))
                                    (.seq (.load vTmp (.var vInP) (.var vB))
                                      (.seq (.store (.var vInP) (.var vB) (.bin .add (.var vTmp) (.var vC)))
                                        (.seq (.load vTmp (.var vInN) (.var vA))
                                          (.store (.var vInN) (.var vA) (.bin .add (.var vTmp) (.var vC)))))))))))
                          (.setVar vValid (.lit 0)))
                        (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))
                  (.seq (.setVar vJ (.lit 0))
                    (.seq (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vJ) (.var vN)))
                      (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                        (.seq (.load vA (.var vDemA) (.var vPos))
                          (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                            (.seq (.load vB (.var vDemA) (.var vPos))
                              (.seq (.load vC (.var vInP) (.var vJ))
                                (.seq (.load vTmp (.var vInN) (.var vJ))
                                  (.seq (.ifThenElse
                                      (.bin .or
                                        (.bin .and (.bin .eq (.var vA) (.lit 0))
                                          (.bin .eq (.var vC) (.bin .add (.var vTmp) (.var vB))))
                                        (.bin .and (.bin .ne (.var vA) (.lit 0))
                                          (.bin .eq (.bin .add (.var vC) (.var vB)) (.var vTmp))))
                                      (.ifThenElse (.bin .less (.var vMval) (.var vB)) (.setVar vMval (.var vB)) .skip)
                                      (.setVar vValid (.lit 0)))
                                    (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))))
                      (.setVar vI (.bin .add (.var vI) (.lit 1))))))))))))

def computeCommBitsStmt (bits : Budget) : Stmt :=
  if bits.factor = 0 then .setVar vBits (.lit 0) else
  let sizeExpr : Expr :=
    .bin .mul
      (.bin .mul
        (.bin .add
          (.bin .add
            (.bin .add (.var vK) (.bin .mul (.var vK) (.var vN)))
            (.bin .mul (.bin .mul (.var vK) (.var vM)) (.bin .add (.var vClP) (.lit 5))))
          (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1)))
        (.var vPExp))
      (.lit 2)
  .seq (.setVar vArg (.bin .add (.var vM) (.lit 2)))
    (.seq (computeClog2' vArg vClM vIdx vTmp)
      (.seq (.setVar vPExp (.bin .mul (.lit 4)
          (.bin .mul (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1))
            (.bin .add (.var vClM) (.lit 1)))))
        (.seq (computeClog2' vPExp vClP vIdx vTmp)
          (.seq (.setVar vNval (.bin .add
              (.bin .add (.bin .add (.lit 2) (.var vK)) (.bin .mul (.var vK) (.var vN)))
              (.bin .add (.bin .mul (.var vK) (.var vM)) (.var vU))))
            (.seq (.ifThenElse (.bin .less (.var vNval) (.var vPExp))
                (.setVar vRval (.bin .mul (.lit 2) (.var vPExp)))
                (.setVar vRval (.bin .mul (.lit 2) (.var vNval))))
              (.seq (computeClog2' vRval vClR vIdx vTmp)
                (.seq (.setVar vArg (.bin .add (.var vClR) (.lit 1)))
                  (.seq (computePowConst vArg vPowR bits.degree)
                    (.seq (.setVar vSize sizeExpr)
                      (.setVar vBits (.bin .mul (.bin .mul (.lit bits.factor) (.var vSize)) (.var vPowR))))))))))))

def emitCommValidStmt (bits : Budget) : Stmt :=
  .seq computeScaleStmt
    (.seq (.setVar vMaxV (.bin .add
        (.bin .add
          (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
            (.bin .mul (.lit 2) (.var vK)))
          (.bin .add (.bin .mul (.lit 2) (.bin .mul (.var vK) (.var vN)))
            (.bin .add (.bin .mul (.var vK) (.var vM)) (.lit 12))))
        (.bin .add (.var vMval) (.var vEpsDen))))
      (.seq (computeCommBitsStmt bits)
        (.seq (.writeOut (.var vBits))
          (.seq (.writeOut (.lit 4))
            (.seq (.writeOut (.lit 1))
              (.seq (.writeOut (.var vK))
                (.seq (.writeOut (.var vM))
                  (.seq (.writeOut (.var vMaxV))
                    (.seq (.writeOut (.bin .add
                        (.bin .add (.bin .add (.lit 9) (.bin .mul (.lit 4) (.var vM)))
                          (.bin .mul (.lit 2) (.var vK)))
                        (.bin .add (.bin .mul (.lit 3) (.bin .mul (.var vK) (.var vN)))
                          (.bin .mul (.lit 3) (.bin .mul (.var vK) (.var vM))))))
                      (.seq (.writeOut (.bin .add (.lit 2) (.bin .mul (.lit 2) (.var vK))))
                        (.seq (.writeOut (.lit 1))
                          (.seq (.writeOut (.lit 5))
                            (.seq (.writeOut (.var vN))
                              (.seq (.writeOut (.var vM))
                                (.seq (.writeOut (.var vK))
                                  (.seq (.writeOut (.var vU))
                                    (.seq (.writeOut (.var vEps))
                                      (.seq emitEdgeSectionStmt
                                        (.seq (.setVar vI (.lit 0))
                                          (.seq (.whileLoop (.bin .less (.var vI) (.var vK))
                                            (.seq (.writeOut (.var vN))
                                              (.seq (.setVar vJ (.lit 0))
                                                (.seq (.whileLoop (.bin .less (.var vJ) (.var vN))
                                                  (.seq (.setVar vPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var vI) (.var vN)) (.var vJ))))
                                                    (.seq (.load vA (.var vDemA) (.var vPos))
                                                      (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                                                        (.seq (.load vB (.var vDemA) (.var vPos))
                                                          (.seq (.writeOut (.lit 2))
                                                            (.seq (.ifThenElse (.bin .ne (.var vA) (.lit 0))
                                                                (.seq (.writeOut (.lit 0)) (.writeOut (.bin .mul (.var vB) (.var vU))))
                                                                (.seq (.writeOut (.bin .mul (.var vB) (.var vU))) (.writeOut (.lit 0))))
                                                              (.setVar vJ (.bin .add (.var vJ) (.lit 1))))))))))
                                                  (.setVar vI (.bin .add (.var vI) (.lit 1)))))))
                                            (.seq (.setVar vI (.lit 0))
                                              (.whileLoop (.bin .less (.var vI) (.var vK))
                                                (.seq (.writeOut (.var vM))
                                                  (.seq (.setVar vJ (.lit 0))
                                                    (.seq (.whileLoop (.bin .less (.var vJ) (.var vM))
                                                      (.seq (.setVar vPos (.bin .add (.bin .mul (.var vI) (.var vM)) (.var vJ)))
                                                        (.seq (.load vC (.var vStA) (.var vPos))
                                                          (.seq (.writeOut (.lit 2))
                                                            (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                                                              (.seq (.writeOut (.lit 0))
                                                                (.setVar vJ (.bin .add (.var vJ) (.lit 1)))))))))
                                                      (.setVar vI (.bin .add (.var vI) (.lit 1))))))))))))))))))))))))))))

def emitCommInvalidStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 4))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.seq (.writeOut (.lit 0))
              (.seq (.writeOut (.lit 11))
                (.seq (.writeOut (.lit 4))
                  (.seq (.writeOut (.lit 1))
                    (.seq (.writeOut (.lit 5))
                      (.seq (.writeOut (.lit 0))
                        (.seq (.writeOut (.lit 0))
                          (.seq (.writeOut (.lit 1))
                            (.seq (.writeOut (.lit 1))
                              (.seq (.writeOut (.lit 1))
                                (.seq (.writeOut (.lit 0))
                                  (.seq (.writeOut (.lit 0))
                                    (.writeOut (.lit 0))))))))))))))))))

def preCommProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 42
  main :=
    .seq parseCommStmt
      (.seq (.setVar vValid
          (.bin .and (.bin .eq (.var vVCnt) (.var vN))
            (.bin .and (.bin .eq (.var vECnt) (.var vM))
              (.bin .and (.bin .le (.lit 1) (.var vK))
                (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
                  (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                    (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
        (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkCommFlowStmt) .skip)
          (.ifThenElse (.var vValid) (emitCommValidStmt bits) emitCommInvalidStmt)))

theorem preCommProg_wf (bits : Budget) : (preCommProg bits).wf := by
  refine ⟨?_, ?_, by simp [preCommProg]⟩
  · have hpow : (computePowConst vArg vPowR bits.degree).maxVar ≤ 42 := by
      induction bits.degree with
      | zero => decide
      | succ e ih =>
        change max (computePowConst vArg vPowR e).maxVar (max (vPowR + 1) (max (vPowR + 1) (vArg + 1))) ≤ 42
        exact max_le ih (by decide)
    simp only [preCommProg, parseCommStmt, checkCapsStmt, checkCommFlowStmt, emitCommValidStmt,
      emitCommInvalidStmt, emitEdgeSectionStmt, computeScaleStmt, computeCommBitsStmt, skipN,
      readArray, readFlatBlocks, computeClog2', Stmt.maxVar, Expr.maxVar]
    split_ifs <;> repeat (first | apply max_le | exact hpow | simp only [Expr.maxVar] | decide)
  · unfold preCommProg emitCommValidStmt computeCommBitsStmt
    split_ifs
    · simp [parseCommStmt, checkCapsStmt, checkCommFlowStmt, emitCommInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, readFlatBlocks_wf, Stmt.wfCalls]
    · simp [parseCommStmt, checkCapsStmt, checkCommFlowStmt, emitCommInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, readFlatBlocks_wf,
        computeClog2'_wf, computePowConst_wf, Stmt.wfCalls]

/-! ## 3. Polynomial workspace bound `WPreComm` -/

noncomputable def WPreComm (bits : Budget) (x : CommInput) : ℕ :=
  commBitsOf bits x +
    65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (commInputOf x)) ^ bits.degree + 4 * bits.factor + 64

theorem WPreComm_poly (bits : Budget) :
    ∃ C d : ℕ, ∀ x : CommInput, WPreComm bits x + commBitsOf bits x ≤ C * (inputMetric x + 2) ^ d := by
  have hdims : ∀ x : CommInput,
      (commDataOf x).n ≤ inputMetric x + 2 ∧ (commDataOf x).m ≤ inputMetric x + 2 ∧
      (commDataOf x).k ≤ inputMetric x + 2 ∧ (commDataOf x).U ≤ (inputMetric x + 2) ^ 2 ∧
      (commDataOf x).U / (commDataOf x).eps ≤ inputMetric x + 2 := by
    intro x
    have hn : x.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
    have hm : x.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
    have hk : x.2.2.1 ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
    have hden : x.2.2.2.2.2.2.2.den ≤ inputMetric x := le_inputMetric x (by rcases x with ⟨_,_,_,_,_,_,_,_⟩; rw [code_commInput]; simp)
    unfold commDataOf; split_ifs with h
    · rcases x with ⟨n, m, k, G, cap, dem, start, eps⟩
      simp only [isValidComm, decide_eq_true_eq] at h
      obtain ⟨_, _, _, hePos, heLe, _, _, _⟩ := h
      obtain ⟨_, he1, _⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
      have hMle : commMaxM cap dem start ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) := by
        unfold commMaxM
        refine max_le (sSup_range_le _ fun e => le_inputMetric _ (by
          rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
          left; left; left; right; right; exact List.mem_map_of_mem (by simp))) (max_le
          (sSup_range_le _ fun p => le_inputMetric _ (by
            rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
            left; left; right; right; rw [List.mem_flatten]
            exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_flatten.mpr
              ⟨_, List.mem_ofFn.mpr ⟨p.2, rfl⟩, by simp⟩)⟩))
          (sSup_range_le _ fun p => le_inputMetric _ (by
            rw [code_commInput]; simp only [List.mem_append, List.mem_cons]
            left; right; right; rw [List.mem_flatten]
            exact ⟨_, List.mem_ofFn.mpr ⟨p.1, rfl⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem (by simp))⟩)))
      dsimp only [mkCommData] at *
      have hMeff1 : 0 < max 1 (commMaxM cap dem start) := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hMeffLe : max 1 (commMaxM cap dem start) ≤ inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2 := by omega
      have hUle : max 1 (commMaxM cap dem start) * eps.den ≤ (inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hMeffLe (by omega)
      have hq : max 1 (commMaxM cap dem start) * eps.den / (eps.num.natAbs * max 1 (commMaxM cap dem start)) ≤
          inputMetric (⟨n, m, k, G, cap, dem, start, eps⟩ : CommInput) + 2 := by
        rw [Nat.mul_comm eps.num.natAbs, Nat.mul_div_mul_left _ _ hMeff1]
        exact (Nat.div_le_self _ _).trans (by omega)
      exact ⟨by omega, by omega, by omega, hUle, hq⟩
    · simp only [KCommodityData.emptyData]
      have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
      exact ⟨by omega, by omega, by omega, h1, by omega⟩
  have hp_le : ∀ x : CommInput, (commDataOf x).pExp ≤ 24 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨_, hm, _, _, hq⟩ := hdims x
    unfold KCommodityData.pExp
    have hcl : Nat.clog 2 ((commDataOf x).m + 2) ≤ (commDataOf x).m + 2 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    calc 4 * ((commDataOf x).U / (commDataOf x).eps + 1) * (Nat.clog 2 ((commDataOf x).m + 2) + 1)
        ≤ 4 * (2 * (inputMetric x + 2)) * (3 * (inputMetric x + 2)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
      _ = 24 * (inputMetric x + 2) ^ 2 := by ring
  have hlog_le : ∀ x : CommInput, logScale (commInputOf x) ≤ 56 * (inputMetric x + 2) ^ 2 := by
    intro x; obtain ⟨hn, hm, hk, hU, _⟩ := hdims x; have hp := hp_le x
    have hN : (commDataOf x).N ≤ 5 * (inputMetric x + 2) ^ 2 := by
      unfold KCommodityData.N
      have hkn : (commDataOf x).k * (commDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
      have hkm : (commDataOf x).k * (commDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
      have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
        have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
        simpa only [pow_one] using this
      omega
    have hR : PublicInput.R (commInputOf x) ≤ 48 * (inputMetric x + 2) ^ 2 := by
      change 2 * max (commDataOf x).N (commDataOf x).pExp ≤ _; omega
    have hcl : Nat.clog 2 (PublicInput.R (commInputOf x)) ≤ PublicInput.R (commInputOf x) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    unfold logScale
    have h1 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hsize_le : ∀ x : CommInput, PublicInput.size (commInputOf x) ≤ 4096 * (inputMetric x + 2) ^ 6 := by
    intro x; obtain ⟨hn, hm, hk, _, _⟩ := hdims x; have hp := hp_le x
    change (((commDataOf x).k + (commDataOf x).k * (commDataOf x).n) +
        (commDataOf x).k * (commDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (commDataOf x).pExp + 4)) +
        (commDataOf x).m * (1 + (Nat.clog 2 (commDataOf x).pExp + 4)) + 1) * (commDataOf x).pExp *
        (Nat.sqrt (1 / 1) + 1) ≤ _
    have hclP : Nat.clog 2 (commDataOf x).pExp ≤ 24 * (inputMetric x + 2) ^ 2 :=
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le).trans hp
    have h1p2 : 1 ≤ (inputMetric x + 2) ^ 2 := Nat.pow_pos (by omega)
    have hkn : (commDataOf x).k * (commDataOf x).n ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hn
    have hkm : (commDataOf x).k * (commDataOf x).m ≤ (inputMetric x + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hm
    have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ 2 by decide)
      simpa only [pow_one] using this
    have hbr : ((commDataOf x).k + (commDataOf x).k * (commDataOf x).n) +
        (commDataOf x).k * (commDataOf x).m * 1 ^ 2 * (1 ^ 2 + (Nat.clog 2 (commDataOf x).pExp + 4)) +
        (commDataOf x).m * (1 + (Nat.clog 2 (commDataOf x).pExp + 4)) + 1 ≤ 80 * (inputMetric x + 2) ^ 4 := by
      have h1 : (commDataOf x).k * (commDataOf x).m * (Nat.clog 2 (commDataOf x).pExp + 5) ≤
          (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul hkm (by omega)
      have h2 : (commDataOf x).m * (Nat.clog 2 (commDataOf x).pExp + 5) ≤
          (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : (inputMetric x + 2) ^ 2 ≤ (inputMetric x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4 : (inputMetric x + 2) ^ 2 * (29 * (inputMetric x + 2) ^ 2) = 29 * (inputMetric x + 2) ^ 4 := by ring
      have hsq1 : (1 : ℕ) ^ 2 = 1 := rfl
      have h11 : 1 + (Nat.clog 2 (commDataOf x).pExp + 4) = Nat.clog 2 (commDataOf x).pExp + 5 := by omega
      rw [hsq1, mul_one, h11]
      omega
    have hsq11 : Nat.sqrt (1 / 1) + 1 = 2 := by decide
    rw [hsq11]
    calc _ ≤ (80 * (inputMetric x + 2) ^ 4) * (24 * (inputMetric x + 2) ^ 2) * 2 :=
          Nat.mul_le_mul_right 2 (Nat.mul_le_mul hbr hp)
      _ = 3840 * (inputMetric x + 2) ^ 6 := by ring
      _ ≤ 4096 * (inputMetric x + 2) ^ 6 := by omega
  let d := 2 * bits.degree + 6
  refine ⟨(8300 * bits.factor + 8) * 56 ^ bits.degree + 66000, d, fun x => ?_⟩
  have h1p : 1 ≤ (inputMetric x + 2) ^ d := Nat.pow_pos (by omega)
  have hpow6 : (inputMetric x + 2) ^ 6 ≤ (inputMetric x + 2) ^ d :=
    Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)
  have hpowL : (logScale (commInputOf x)) ^ bits.degree ≤
      56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by
    calc _ ≤ (56 * (inputMetric x + 2) ^ 2) ^ bits.degree := Nat.pow_le_pow_left (hlog_le x) _
      _ = 56 ^ bits.degree * ((inputMetric x + 2) ^ 2) ^ bits.degree := mul_pow _ _ _
      _ = 56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree) := by rw [← pow_mul]
  have hpowL_d : (logScale (commInputOf x)) ^ bits.degree ≤ 56 ^ bits.degree * (inputMetric x + 2) ^ d :=
    hpowL.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp only [d]; omega)))
  have hbits : commBitsOf bits x ≤ 4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d := by
    unfold commBitsOf; split_ifs
    · unfold Budget.eval
      calc bits.factor * PublicInput.size (commInputOf x) * (logScale (commInputOf x)) ^ bits.degree
          ≤ bits.factor * (4096 * (inputMetric x + 2) ^ 6) *
            (56 ^ bits.degree * (inputMetric x + 2) ^ (2 * bits.degree)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (hsize_le x)) hpowL
        _ = 4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d := by
            dsimp only [d]; rw [pow_add]; ring
    · exact Nat.zero_le _
  have hWle : WPreComm bits x ≤ commBitsOf bits x + 10 +
      65536 * (inputMetric x + 2) ^ 6 + 4 * (logScale (commInputOf x)) ^ bits.degree + 4 * bits.factor + 64 := by
    unfold WPreComm; omega
  have h56 : 1 ≤ 56 ^ bits.degree := Nat.pow_pos (by decide)
  have h4f : 4 * bits.factor ≤ 4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) := by
    have h1 := (Nat.le_mul_of_pos_right (4 * bits.factor) h56).trans (Nat.le_mul_of_pos_right _ h1p)
    have h2 : 4 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d =
        4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) := by ring
    omega
  have h4L : 4 * (logScale (commInputOf x)) ^ bits.degree ≤ 4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) :=
    Nat.mul_le_mul_left 4 hpowL_d
  have h65 : 65536 * (inputMetric x + 2) ^ 6 ≤ 65536 * (inputMetric x + 2) ^ d := Nat.mul_le_mul_left 65536 hpow6
  have h74 : 74 ≤ 74 * (inputMetric x + 2) ^ d := Nat.le_mul_of_pos_right _ h1p
  have hdist : ((8300 * bits.factor + 8) * 56 ^ bits.degree + 66000) * (inputMetric x + 2) ^ d =
      2 * (4096 * bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      104 * (bits.factor * 56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      4 * (56 ^ bits.degree * (inputMetric x + 2) ^ d) +
      65536 * (inputMetric x + 2) ^ d + 74 * (inputMetric x + 2) ^ d + 390 * (inputMetric x + 2) ^ d := by ring
  omega

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PreComm
