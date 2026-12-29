import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Codec

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codec for Exact Integral Minimum-Cost Flow

LLM-generated; not checked by a human.

Implements `preProg A b C_tape d_tape : Prog`, mapping `PubInput` to
`(tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x))`
in `O(n + m + log(n + m + U))` steps and polynomial word cap `WPre A b C_tape d_tape x`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.PreCodec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
open Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Codec

/-! ## 1. Variable layout and `AlgoIR` pre-program -/

private abbrev vN        : Var := 0
private abbrev vM        : Var := 1
private abbrev vVCnt     : Var := 2
private abbrev vECnt     : Var := 3
private abbrev vEpLen    : Var := 4
private abbrev vEpLen2   : Var := 5
private abbrev vEpArr    : Var := 6
private abbrev vCapLen   : Var := 7
private abbrev vCapArr   : Var := 8
private abbrev vCostLen  : Var := 9
private abbrev vCostLen2 : Var := 10
private abbrev vCostArr  : Var := 11
private abbrev vDemLen   : Var := 12
private abbrev vDemLen2  : Var := 13
private abbrev vDemArr   : Var := 14
private abbrev vIdx      : Var := 15
private abbrev vTmp      : Var := 16
private abbrev vTmp2     : Var := 17
private abbrev vMaxCap   : Var := 18
private abbrev vMaxCost  : Var := 19
private abbrev vMaxDem   : Var := 20
private abbrev vMaxFeas  : Var := 21
private abbrev vU        : Var := 22
private abbrev vMStar    : Var := 23
private abbrev vMbig     : Var := 24
private abbrev vCstar    : Var := 25
private abbrev vQp       : Var := 26
private abbrev vQf       : Var := 27
private abbrev vUsub     : Var := 28
private abbrev vSubR     : Var := 29
private abbrev vCur      : Var := 30
private abbrev vArg      : Var := 31
private abbrev vLgN      : Var := 32
private abbrev vClM      : Var := 33
private abbrev vClC      : Var := 34
private abbrev vLbl      : Var := 35
private abbrev vPow      : Var := 36
private abbrev vMfT      : Var := 37
private abbrev vClR      : Var := 38
private abbrev vSubT     : Var := 39
private abbrev vRoundB   : Var := 40
private abbrev vPow2B    : Var := 41
private abbrev vBoostT   : Var := 42
private abbrev vR        : Var := 43

private def readInputStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vM)
      (.seq (.readIn vVCnt)
        (.seq (skipN vVCnt vIdx vTmp)
          (.seq (.readIn vECnt)
            (.seq (skipN vECnt vIdx vTmp)
              (.seq (.readIn vEpLen)
                (.seq (.setVar vEpLen2 (.bin .add (.var vEpLen) (.var vEpLen)))
                  (.seq (readArray vEpArr vEpLen2 vIdx vTmp)
                    (.seq (.readIn vCapLen)
                      (.seq (readArray vCapArr vCapLen vIdx vTmp)
                        (.seq (.readIn vCostLen)
                          (.seq (.setVar vCostLen2 (.bin .add (.var vCostLen) (.var vCostLen)))
                            (.seq (readArray vCostArr vCostLen2 vIdx vTmp)
                              (.seq (.readIn vDemLen)
                                (.seq (.setVar vDemLen2 (.bin .add (.var vDemLen) (.var vDemLen)))
                                  (readArray vDemArr vDemLen2 vIdx vTmp))))))))))))))))

private def maxCapLoop : Stmt :=
  .seq (.setVar vMaxCap (.lit 0))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .less (.var vIdx) (.var vM))
        (.seq (.load vTmp (.var vCapArr) (.var vIdx))
          (.seq (.ifThenElse (.bin .less (.var vMaxCap) (.var vTmp))
              (.setVar vMaxCap (.var vTmp)) .skip)
            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))

private def maxCostLoop : Stmt :=
  .seq (.setVar vMaxCost (.lit 0))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .less (.var vIdx) (.var vM))
        (.seq (.setVar vArg (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
          (.seq (.load vTmp (.var vCostArr) (.var vArg))
            (.seq (.ifThenElse (.bin .less (.var vMaxCost) (.var vTmp))
                (.setVar vMaxCost (.var vTmp)) .skip)
              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))

private def maxDemLoop : Stmt :=
  .seq (.setVar vMaxDem (.lit 0))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .less (.var vIdx) (.var vN))
        (.seq (.setVar vArg (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
          (.seq (.load vTmp (.var vDemArr) (.var vArg))
            (.seq (.ifThenElse (.bin .less (.var vMaxDem) (.var vTmp))
                (.setVar vMaxDem (.var vTmp)) .skip)
              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))

private def computeMaxLoops : Stmt :=
  .seq maxCapLoop (.seq maxCostLoop maxDemLoop)

private def computeMfParamsStmt (A b : ℕ) : Stmt :=
  .seq (.ifThenElse (.bin .less (.var vMaxCap) (.var vMaxDem))
      (.setVar vMaxFeas (.var vMaxDem)) (.setVar vMaxFeas (.var vMaxCap)))
    (.seq (.ifThenElse (.bin .less (.var vMaxFeas) (.var vMaxCost))
        (.setVar vU (.var vMaxCost)) (.setVar vU (.var vMaxFeas)))
      (.seq (.ifThenElse (.bin .less (.var vU) (.lit 1)) (.setVar vU (.lit 1)) .skip)
        (.seq (.setVar vMStar (.bin .add (.var vM) (.bin .mul (.lit 2) (.var vN))))
          (.seq (.setVar vArg (.bin .add (.var vN) (.lit 2)))
            (.seq (computeLog2 vArg vLgN vCur)
              (.seq (.setVar vArg (.bin .add (.bin .mul (.lit 3) (.var vMStar)) (.lit 4)))
                (.seq (computeClog2' vArg vClM vCur vTmp)
                  (.seq (.setVar vArg (.bin .add (.var vMaxFeas) (.lit 3)))
                    (.seq (computeClog2' vArg vClC vCur vTmp)
                      (.seq (.setVar vLbl (.bin .add (.bin .add (.lit 4) (.bin .mul (.lit 3) (.var vClM))) (.var vClC)))
                        (.seq (.setVar vArg (.bin .add (.var vLgN) (.lit 1)))
                          (.seq (.ifThenElse (.bin .less (.var vLbl) (.var vArg))
                              (.setVar vLbl (.var vArg)) .skip)
                            (.seq (.setVar vArg (.bin .add (.var vLbl) (.lit 1)))
                              (.seq (computePowConst vArg vPow b)
                                (.setVar vMfT (.bin .mul (.bin .add (.var vMStar) (.lit 1))
                                  (.bin .mul (.lit A) (.var vPow))))))))))))))))))

private def computeSubParamsStmt (C_tape d_tape : ℕ) : Stmt :=
  .seq (.setVar vMbig (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 2) (.var vM)) (.var vU)) (.var vU)) (.lit 2)))
    (.seq (.setVar vCstar (.bin .add (.bin .mul (.bin .add (.bin .add (.bin .mul (.lit 2) (.var vM)) (.var vN)) (.lit 2)) (.var vU)) (.lit 2)))
      (.seq (.setVar vQp (.bin .mul (.lit 64) (.bin .add (.bin .add (.bin .mul (.var vN) (.var vU)) (.bin .mul (.bin .mul (.lit 2) (.var vMStar)) (.var vCstar))) (.lit 1))))
        (.seq (.setVar vQf (.bin .mul (.bin .mul (.lit 4) (.bin .add (.var vM) (.lit 2))) (.bin .add (.var vMStar) (.lit 1))))
          (.seq (.setVar vUsub (.bin .mul (.bin .mul (.var vQp) (.var vQf))
              (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 3) (.var vMStar)) (.var vMbig)) (.var vCstar)) (.lit 16))))
            (.seq (.setVar vSubR (.bin .mul (.lit 2) (.bin .add (.bin .add (.bin .add (.lit 2) (.bin .add (.var vN) (.lit 1))) (.var vMStar)) (.var vUsub))))
              (.seq (computeClog2' vSubR vClR vCur vTmp)
                (.seq (.setVar vArg (.bin .add (.var vClR) (.lit 1)))
                  (.seq (computePowConst vArg vPow d_tape)
                    (.seq (.setVar vArg (.bin .add (.bin .add (.bin .mul (.lit 27) (.var vN)) (.bin .mul (.lit 12) (.var vM))) (.lit 6)))
                      (.setVar vSubT (.bin .mul (.bin .mul (.lit C_tape) (.var vArg)) (.var vPow))))))))))))

private def computeBoostParamsStmt : Stmt :=
  .seq (.setVar vArg (.bin .mul (.bin .mul (.lit 64) (.bin .add (.bin .add (.var vM) (.var vN)) (.lit 1))) (.bin .add (.var vMbig) (.lit 1))))
    (.seq (computeClog2' vArg vRoundB vCur vTmp)
      (.seq (.setVar vPow2B (.lit 1))
        (.seq (.setVar vIdx (.lit 0))
          (.seq (.whileLoop (.bin .less (.var vIdx) (.var vRoundB))
              (.seq (.setVar vPow2B (.bin .add (.var vPow2B) (.var vPow2B)))
                (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))
            (.seq (.setVar vArg (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 4) (.var vM)) (.var vU)) (.var vU)) (.lit 4)))
              (.seq (computeLog2 vArg vBoostT vCur)
                (.seq (.setVar vBoostT (.bin .add (.bin .mul (.lit 2) (.var vBoostT)) (.lit 4)))
                  (.setVar vR (.bin .add (.var vMfT) (.bin .mul (.var vBoostT) (.var vSubT)))))))))))

private def computeParamsStmt (A b C_tape d_tape : ℕ) : Stmt :=
  .seq (computeMfParamsStmt A b) (.seq (computeSubParamsStmt C_tape d_tape) computeBoostParamsStmt)

private def emitEdgesLoop : Stmt :=
  .seq (.setVar vIdx (.lit 0))
    (.whileLoop (.bin .less (.var vIdx) (.var vM))
      (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
        (.seq (.load vTmp (.var vEpArr) (.var vArg))
          (.seq (.writeOut (.var vTmp))
            (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
              (.seq (.load vTmp (.var vEpArr) (.var vArg))
                (.seq (.writeOut (.var vTmp))
                  (.seq (.load vTmp (.var vCapArr) (.var vIdx))
                    (.seq (.writeOut (.var vTmp))
                      (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
                        (.seq (.load vTmp (.var vCostArr) (.var vArg))
                          (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
                            (.seq (.load vTmp2 (.var vCostArr) (.var vArg))
                              (.seq (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
                                  (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
                                  (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
                                (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))))))

private def emitDemsLoop : Stmt :=
  .seq (.setVar vIdx (.lit 0))
    (.whileLoop (.bin .less (.var vIdx) (.var vN))
      (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
        (.seq (.load vTmp (.var vDemArr) (.var vArg))
          (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
            (.seq (.load vTmp2 (.var vDemArr) (.var vArg))
              (.seq (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
                  (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
                  (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
                (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))

private def emitValidStmt : Stmt :=
  .seq (.writeOut (.var vR))
    (.seq (.writeOut (.lit 2))
      (.seq (.writeOut (.lit 1))
        (.seq (.writeOut (.var vM))
          (.seq (.writeOut (.var vN))
            (.seq (.writeOut (.var vM))
              (.seq (.writeOut (.var vU))
                (.seq (.writeOut (.var vRoundB))
                  (.seq (.writeOut (.var vPow2B))
                    (.seq (.writeOut (.var vBoostT))
                      (.seq (.writeOut (.var vMfT))
                        (.seq (.writeOut (.var vSubT))
                          (.seq (.writeOut (.var vM))
                            (.seq emitEdgesLoop
                              (.seq (.writeOut (.var vN))
                                emitDemsLoop))))))))))))))

private def emitInvalidStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 2))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.seq (.writeOut (.lit 0))
              (.seq (.writeOut (.lit 1))
                (.seq (.writeOut (.lit 0))
                  (.seq (.writeOut (.lit 1))
                    (.seq (.writeOut (.lit 0))
                      (.seq (.writeOut (.lit 0))
                        (.seq (.writeOut (.lit 0))
                          (.seq (.writeOut (.lit 0))
                            (.writeOut (.lit 0))))))))))))))

/-- Linear-time `AlgoIR` pre-codec for exact integral min-cost flow. -/
def preProg (A b C_tape d_tape : ℕ) : Prog where
  procs := []
  mainLocals := 44
  main :=
    .seq readInputStmt
      (.ifThenElse (.bin .and (.bin .eq (.var vVCnt) (.var vN)) (.bin .eq (.var vECnt) (.var vM)))
        (.seq computeMaxLoops (.seq (computeParamsStmt A b C_tape d_tape) emitValidStmt))
        emitInvalidStmt)

theorem preProg_wf (A b C_tape d_tape : ℕ) : (preProg A b C_tape d_tape).wf := by
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · have h1 : readInputStmt.maxVar ≤ 44 := by decide
    have h2 : computeMaxLoops.maxVar ≤ 44 := by decide
    have h3 : emitValidStmt.maxVar ≤ 44 := by decide
    have h4 : emitInvalidStmt.maxVar ≤ 44 := by decide
    have hpow : ∀ e : ℕ, (computePowConst vArg vPow e).maxVar ≤ 44 := fun e => by
      induction e with
      | zero => decide
      | succ e ih =>
        change max (computePowConst vArg vPow e).maxVar (max (vPow + 1) (max (vPow + 1) (vArg + 1))) ≤ 44
        exact max_le ih (by decide)
    have hlg1 : (computeLog2 vArg vLgN vCur).maxVar ≤ 44 := by decide
    have hcl1 : (computeClog2' vArg vClM vCur vTmp).maxVar ≤ 44 := by decide
    have hcl2 : (computeClog2' vArg vClC vCur vTmp).maxVar ≤ 44 := by decide
    have hcl3 : (computeClog2' vSubR vClR vCur vTmp).maxVar ≤ 44 := by decide
    have h5a : (computeMfParamsStmt A b).maxVar ≤ 44 := by
      have hp := hpow b
      dsimp only [computeMfParamsStmt]; simp only [Stmt.maxVar, Expr.maxVar, max_le_iff]
      repeat' (first | apply And.intro | exact hp | exact hlg1 | exact hcl1 | exact hcl2 | decide)
    have h5b : (computeSubParamsStmt C_tape d_tape).maxVar ≤ 44 := by
      have hp := hpow d_tape
      dsimp only [computeSubParamsStmt]; simp only [Stmt.maxVar, Expr.maxVar, max_le_iff]
      repeat' (first | apply And.intro | exact hp | exact hcl3 | decide)
    have h5c : computeBoostParamsStmt.maxVar ≤ 44 := by decide
    have h5 : (computeParamsStmt A b C_tape d_tape).maxVar ≤ 44 :=
      max_le h5a (max_le h5b h5c)
    change max readInputStmt.maxVar (max _ (max (max computeMaxLoops.maxVar (max (computeParamsStmt A b C_tape d_tape).maxVar emitValidStmt.maxVar)) emitInvalidStmt.maxVar)) ≤ 44
    exact max_le h1 (max_le (by decide) (max_le (max_le h2 (max_le h5 h3)) h4))
  · have hwf1 : readInputStmt.wfCalls [] := by
      simp [readInputStmt, skipN_wf, readArray_wf, Stmt.wfCalls]
    have hwf2 : computeMaxLoops.wfCalls [] := by
      simp [computeMaxLoops, maxCapLoop, maxCostLoop, maxDemLoop, Stmt.wfCalls]
    have hwf3 : emitValidStmt.wfCalls [] := by
      simp [emitValidStmt, emitEdgesLoop, emitDemsLoop, Stmt.wfCalls]
    have hwf4 : emitInvalidStmt.wfCalls [] := by
      simp [emitInvalidStmt, Stmt.wfCalls]
    have hwf5a : (computeMfParamsStmt A b).wfCalls [] :=
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial,
        computeLog2_wf, trivial, computeClog2'_wf, trivial, computeClog2'_wf, trivial,
        trivial, ⟨trivial, trivial⟩, trivial, computePowConst_wf b, trivial⟩
    have hwf5b : (computeSubParamsStmt C_tape d_tape).wfCalls [] :=
      ⟨trivial, trivial, trivial, trivial, trivial, trivial, computeClog2'_wf, trivial,
        computePowConst_wf d_tape, trivial, trivial⟩
    have hwf5c : computeBoostParamsStmt.wfCalls [] :=
      ⟨trivial, computeClog2'_wf, trivial, trivial, ⟨trivial, trivial⟩, trivial,
        computeLog2_wf, trivial, trivial⟩
    exact ⟨hwf1, ⟨⟨hwf2, ⟨hwf5a, hwf5b, hwf5c⟩, hwf3⟩, hwf4⟩⟩

/-! ## 2. Polynomial word cap `WPre` -/

/-- Uniform polynomial word cap covering every intermediate value in `preProg`. -/
noncomputable def WPre (A b C_tape d_tape : ℕ) (x : PubInput) : ℕ :=
  let B := inputMetric x + 2
  1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) *
    B ^ (max 14 (max b d_tape + 6))

private theorem nat_log2_le_self (k : ℕ) : Nat.log 2 k ≤ k := Nat.log_le_self 2 k

private theorem nat_clog2_le (k : ℕ) : Nat.clog 2 k ≤ Nat.log 2 k + 1 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by decide) k).le

private theorem pow_le_pow_max {B e1 e2 : ℕ} (hB : 1 ≤ B) (h : e1 ≤ e2) : B ^ e1 ≤ B ^ e2 :=
  Nat.pow_le_pow_right hB h

private theorem input_values_le_B (x : PubInput) :
    let ⟨n, m, G, cap, cost, dem⟩ := x
    let B := inputMetric x + 2
    n ≤ B ∧ m ≤ B ∧
    (∀ e : G.edgeSet, cap e ≤ B ∧ (cost e).natAbs ≤ B) ∧
    (∀ v : Fin n, (dem v).natAbs ≤ B) := by
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  dsimp only
  have hcode := code_pubInput ⟨n, m, G, cap, cost, dem⟩
  dsimp only at hcode
  have hmem : ∀ w, w ∈ Code.encode (Value := ℕ) (⟨n, m, G, cap, cost, dem⟩ : PubInput) →
      w ≤ inputMetric (⟨n, m, G, cap, cost, dem⟩ : PubInput) := fun w hw => le_inputMetric _ hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hmem n (hcode ▸ by simp); omega
  · have := hmem m (hcode ▸ by simp); omega
  · intro e
    have he_sort : e ∈ (Set.finite_univ.toFinset : Finset G.edgeSet).sort := by
      simp [Finset.mem_sort]
    constructor
    · have hc : cap e ∈ (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap :=
        List.mem_map.mpr ⟨e, he_sort, rfl⟩
      have := hmem (cap e) (hcode ▸ by simp [hc]); omega
    · have hc : (cost e).natAbs ∈ ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
          fun e' => [if cost e' < 0 then 1 else 0, (cost e').natAbs]).flatten :=
        List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨e, he_sort, rfl⟩, by simp⟩
      have := hmem (cost e).natAbs (hcode ▸ by simp [hc]); omega
  · intro v
    have hv : (dem v).natAbs ∈ (List.ofFn fun u : Fin n =>
        [if dem u < 0 then 1 else 0, (dem u).natAbs]).flatten :=
      List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨v, rfl⟩, by simp⟩
    have := hmem (dem v).natAbs (hcode ▸ by simp [hv]); omega

private theorem param_bounds_WPre (A b C_tape d_tape : ℕ) (x : PubInput)
    (hV : x.2.2.1.vertexSet = Set.univ) (hE : x.2.2.1.edgeSet = Set.univ) :
    let d := mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE
    let B := inputMetric x + 2
    let W := WPre A b C_tape d_tape x
    let mStar := d.m + 2 * d.n
    let maxFeas := max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs)
    let lbl := max (Nat.log 2 (d.n + 2) + 1)
      (4 + 3 * Nat.clog 2 (3 * mStar + 4) + Nat.clog 2 (maxFeas + 3))
    d.n ≤ B ∧ d.m ≤ B ∧ d.U ≤ B ∧ maxFeas ≤ B ∧
    mStar ≤ 3 * B ∧
    d.Mbig ≤ 4 * B ^ 3 ∧
    d.Cstar ≤ 5 * B ^ 2 ∧
    d.Qp ≤ 2048 * B ^ 3 ∧
    d.Qf ≤ 32 * B ^ 2 ∧
    d.Usub ≤ 14000000 * B ^ 11 ∧
    subRBound d.n d.m d.U ≤ 30000000 * B ^ 11 ∧
    lbl + 1 ≤ 20 * B ∧
    Nat.clog 2 (subRBound d.n d.m d.U) + 1 ≤ 50 * B ∧
    2 ^ d.roundBits ≤ 2048 * B ^ 4 ∧
    d.boostRounds ≤ 12 * B ∧
    mfTapeFor A b d + d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U +
      subRBound d.n d.m d.U + 2 ^ d.roundBits + 100 < W := by
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  set d := mkExactMCData G cap cost dem hE
  set B := inputMetric (⟨n, m, G, cap, cost, dem⟩ : PubInput) + 2
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hnB, hmB, hcap_cost, hdemB⟩ := input_values_le_B ⟨n, m, G, cap, cost, dem⟩
  have hd_n : d.n = n := rfl
  have hd_m : d.m = m := rfl
  have hcap_sup : Finset.univ.sup d.cap ≤ B :=
    Finset.sup_le fun e _ => (hcap_cost ⟨e, hE ▸ Set.mem_univ e⟩).1
  have hcost_sup : (Finset.univ.sup fun e => (d.cost e).natAbs) ≤ B :=
    Finset.sup_le fun e _ => (hcap_cost ⟨e, hE ▸ Set.mem_univ e⟩).2
  have hdem_sup : (Finset.univ.sup fun v => (d.dem v).natAbs) ≤ B :=
    Finset.sup_le fun v _ => hdemB v
  have hmaxFeas : max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) ≤ B :=
    max_le hcap_sup hdem_sup
  have hU_le : d.U ≤ B := by
    unfold ExactMCData.U; exact max_le hB1 (max_le hcap_sup (max_le hcost_sup hdem_sup))
  have hmStar : d.m + 2 * d.n ≤ 3 * B := by omega
  have hMbig : d.Mbig ≤ 4 * B ^ 3 := by
    unfold ExactMCData.Mbig
    have h1 : d.m * d.U * d.U ≤ B ^ 3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hmB hU_le) hU_le
      rwa [show B * B * B = B ^ 3 by ring] at this
    have h2m : 2 * d.m * d.U ^ 2 = 2 * (d.m * d.U * d.U) := by ring
    have h3 : 2 ≤ 2 * B ^ 3 := by have : 1 ≤ B ^ 3 := Nat.pow_pos hB1; omega
    rw [h2m]; omega
  have hCstar : d.Cstar ≤ 5 * B ^ 2 := by
    unfold ExactMCData.Cstar
    have h1 : (2 * d.m + d.n + 2) * d.U ≤ (4 * B) * B :=
      Nat.mul_le_mul (by omega) hU_le
    have h2 : 4 * B * B = 4 * B ^ 2 := by ring
    have h3 : 2 ≤ B ^ 2 := by nlinarith only [hB2]
    omega
  have hQp : d.Qp ≤ 2048 * B ^ 3 := by
    unfold ExactMCData.Qp ExactMCData.mStar
    have h1 : d.n * d.U ≤ B ^ 2 := by
      have := Nat.mul_le_mul hnB hU_le; rwa [sq]
    have hB2_3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_max hB1 (by decide)
    have h2 : 2 * (d.m + 2 * d.n) * d.Cstar ≤ 2 * (3 * B) * (5 * B ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hmStar) hCstar
    have h3 : 2 * (3 * B) * (5 * B ^ 2) = 30 * B ^ 3 := by ring
    have h4 : 1 ≤ B ^ 3 := Nat.pow_pos hB1
    omega
  have hQf : d.Qf ≤ 32 * B ^ 2 := by
    unfold ExactMCData.Qf ExactMCData.mStar
    have h1 : (d.m + 2) * (d.m + 2 * d.n + 1) ≤ (2 * B) * (4 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 4 * ((2 * B) * (4 * B)) = 32 * B ^ 2 := by ring
    have h3 : 4 * (d.m + 2) * (d.m + 2 * d.n + 1) = 4 * ((d.m + 2) * (d.m + 2 * d.n + 1)) := by ring
    have := Nat.mul_le_mul_left 4 h1
    omega
  have hUsub : d.Usub ≤ 14000000 * B ^ 11 := by
    unfold ExactMCData.Usub ExactMCData.mStar
    have h1 : 3 * (d.m + 2 * d.n) * d.Mbig * d.Cstar ≤
        3 * (3 * B) * (4 * B ^ 3) * (5 * B ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hmStar) hMbig) hCstar
    have h2 : 3 * (3 * B) * (4 * B ^ 3) * (5 * B ^ 2) = 180 * B ^ 6 := by ring
    have h3 : 16 ≤ 20 * B ^ 6 := by have : 1 ≤ B ^ 6 := Nat.pow_pos hB1; omega
    have hmid : 3 * (d.m + 2 * d.n) * d.Mbig * d.Cstar + 16 ≤ 200 * B ^ 6 := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul hQp hQf) hmid
    have hrhs : 2048 * B ^ 3 * (32 * B ^ 2) * (200 * B ^ 6) = 13107200 * B ^ 11 := by ring
    have hB11 := Nat.pow_pos hB1 (n := 11)
    omega
  have hsubR : subRBound d.n d.m d.U ≤ 30000000 * B ^ 11 := by
    have heq : subRBound d.n d.m d.U = 2 * (2 + (d.n + 1) + (d.m + 2 * d.n) + d.Usub) := by
      unfold subRBound ExactMCData.Usub ExactMCData.Qp ExactMCData.Qf ExactMCData.Mbig
        ExactMCData.Cstar ExactMCData.mStar
      simp only [sq, mul_assoc]
    rw [heq]
    have hB11 : B ≤ B ^ 11 := by simpa only [pow_one] using pow_le_pow_max hB1 (by decide : 1 ≤ 11)
    omega
  have hlogB_le : Nat.log 2 B + 1 ≤ B := by
    have h2 : Nat.log 2 B < B := Nat.log_lt_self 2 (by omega)
    omega
  have hlbl : max (Nat.log 2 (d.n + 2) + 1)
      (4 + 3 * Nat.clog 2 (3 * (d.m + 2 * d.n) + 4) +
        Nat.clog 2 (max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) + 3)) + 1 ≤
      20 * B := by
    have h1 : Nat.log 2 (d.n + 2) ≤ Nat.log 2 (2 * B) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (2 * B) = Nat.log 2 B + 1 := by
      rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
    have h3 : Nat.clog 2 (3 * (d.m + 2 * d.n) + 4) ≤ Nat.log 2 (16 * B) + 1 :=
      (nat_clog2_le _).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have h4 : Nat.log 2 (16 * B) ≤ Nat.log 2 B + 4 := by
      have : 16 * B < 2 ^ (Nat.log 2 B + 5) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
        rw [show Nat.log 2 B + 5 = (Nat.log 2 B + 1) + 4 by omega, pow_add]; omega
      have := Nat.log_lt_of_lt_pow (by omega : 16 * B ≠ 0) this; omega
    have h5 : Nat.clog 2 (max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) + 3) ≤
        Nat.log 2 (4 * B) + 1 :=
      (nat_clog2_le _).trans (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
    have h6 : Nat.log 2 (4 * B) ≤ Nat.log 2 B + 2 := by
      have : 4 * B < 2 ^ (Nat.log 2 B + 3) := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
        rw [show Nat.log 2 B + 3 = (Nat.log 2 B + 1) + 2 by omega, pow_add]; omega
      have := Nat.log_lt_of_lt_pow (by omega : 4 * B ≠ 0) this; omega
    omega
  have hclR : Nat.clog 2 (subRBound d.n d.m d.U) + 1 ≤ 50 * B := by
    have h1 : subRBound d.n d.m d.U < 2 ^ (25 + 11 * (Nat.log 2 B + 1)) := by
      have hB_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hpow11 : B ^ 11 < (2 ^ (Nat.log 2 B + 1)) ^ 11 :=
        Nat.pow_lt_pow_left hB_lt (by decide)
      rw [← pow_mul] at hpow11
      have h30 : 30000000 < 2 ^ 25 := by decide
      calc subRBound d.n d.m d.U ≤ 30000000 * B ^ 11 := hsubR
        _ < 2 ^ 25 * 2 ^ ((Nat.log 2 B + 1) * 11) :=
            Nat.mul_lt_mul_of_lt_of_lt h30 hpow11
        _ = 2 ^ (25 + 11 * (Nat.log 2 B + 1)) := by rw [← pow_add, mul_comm 11]
    have h2 : Nat.clog 2 (subRBound d.n d.m d.U) ≤ 25 + 11 * (Nat.log 2 B + 1) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h1.le
    omega
  have hpow2B : 2 ^ d.roundBits ≤ 2048 * B ^ 4 := by
    unfold ExactMCData.roundBits
    have hMbig1 : d.Mbig + 1 ≤ 3 * B ^ 3 := by
      unfold ExactMCData.Mbig
      have h1 : d.m * d.U ^ 2 ≤ B ^ 3 := by
        have := Nat.mul_le_mul hmB (Nat.pow_le_pow_left hU_le 2)
        rwa [show B * B ^ 2 = B ^ 3 by ring] at this
      have h2m : 2 * d.m * d.U ^ 2 = 2 * (d.m * d.U ^ 2) := by ring
      have hB3 : 8 ≤ B ^ 3 := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ B ^ 3 := Nat.pow_le_pow_left hB2 3
      rw [h2m]; omega
    have harg : 64 * (d.m + d.n + 1) * (d.Mbig + 1) ≤ 1024 * B ^ 4 := by
      have h3 : (d.m + d.n + 1) * (d.Mbig + 1) ≤ (3 * B) * (3 * B ^ 3) :=
        Nat.mul_le_mul (by omega) hMbig1
      have h4 : 64 * ((3 * B) * (3 * B ^ 3)) = 576 * B ^ 4 := by ring
      have h5 : 64 * (d.m + d.n + 1) * (d.Mbig + 1) = 64 * ((d.m + d.n + 1) * (d.Mbig + 1)) := by ring
      have := Nat.mul_le_mul_left 64 h3
      omega
    have hlt : 2 ^ Nat.clog 2 (64 * (d.m + d.n + 1) * (d.Mbig + 1)) <
        2 * (64 * (d.m + d.n + 1) * (d.Mbig + 1)) := by
      set k := 64 * (d.m + d.n + 1) * (d.Mbig + 1)
      have hk1 : 1 < k := by
        dsimp only [k]
        have hpos1 : 1 ≤ d.m + d.n + 1 := Nat.succ_pos _
        have hpos2 : 1 ≤ d.Mbig + 1 := Nat.succ_pos _
        have : 64 * 1 * 1 ≤ 64 * (d.m + d.n + 1) * (d.Mbig + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 64 hpos1) hpos2
        omega
      have hcpos : 1 ≤ Nat.clog 2 k := by
        by_contra h0
        have hc0 : Nat.clog 2 k = 0 := by omega
        have := Nat.le_pow_clog (by decide : 1 < 2) k
        rw [hc0] at this; omega
      have hpred : 2 ^ (Nat.clog 2 k - 1) < k := by
        by_contra hge
        push Not at hge
        have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      rw [show Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 by omega, pow_succ]
      omega
    omega
  have hboost : d.boostRounds ≤ 12 * B := by
    unfold ExactMCData.boostRounds
    have harg : 4 * d.m * d.U ^ 2 + 4 ≤ 8 * B ^ 3 := by
      have h1 : d.m * d.U ^ 2 ≤ B ^ 3 := by
        have := Nat.mul_le_mul hmB (Nat.pow_le_pow_left hU_le 2)
        rwa [show B * B ^ 2 = B ^ 3 by ring] at this
      have h4m : 4 * d.m * d.U ^ 2 = 4 * (d.m * d.U ^ 2) := by ring
      have hB3 : 1 ≤ B ^ 3 := Nat.pow_pos hB1
      rw [h4m]; omega
    have hlt : 4 * d.m * d.U ^ 2 + 4 < 2 ^ (3 + 3 * (Nat.log 2 B + 1)) := by
      have hB_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hpow3 : B ^ 3 < (2 ^ (Nat.log 2 B + 1)) ^ 3 := Nat.pow_lt_pow_left hB_lt (by decide)
      rw [← pow_mul] at hpow3
      calc 4 * d.m * d.U ^ 2 + 4 ≤ 8 * B ^ 3 := harg
        _ < 2 ^ 3 * 2 ^ ((Nat.log 2 B + 1) * 3) :=
            Nat.mul_lt_mul_of_pos_left hpow3 (by decide)
        _ = 2 ^ (3 + 3 * (Nat.log 2 B + 1)) := by rw [← pow_add, mul_comm 3]
    have hlog := Nat.log_lt_of_lt_pow (by omega : 4 * d.m * d.U ^ 2 + 4 ≠ 0) hlt
    omega
  refine ⟨hnB, hmB, hU_le, hmaxFeas, hmStar, hMbig, hCstar, hQp, hQf, hUsub, hsubR,
    hlbl, hclR, hpow2B, hboost, ?_⟩
  set E := max 14 (max b d_tape + 6)
  have hmf : mfTapeFor A b d ≤ 4 * A * 20 ^ b * B ^ (b + 1) := by
    rw [mfTapeFor_eq]
    have hpow := Nat.pow_le_pow_left hlbl b
    rw [mul_pow] at hpow
    have h1 := Nat.mul_le_mul (show d.m + 2 * d.n + 1 ≤ 4 * B by omega)
      (Nat.mul_le_mul_left A hpow)
    calc (d.m + 2 * d.n + 1) * (A * _ ^ b)
        ≤ 4 * B * (A * (20 ^ b * B ^ b)) := h1
      _ = 4 * A * 20 ^ b * (B ^ b * B) := by ring
      _ = 4 * A * 20 ^ b * B ^ (b + 1) := by rw [pow_succ]
  have hsub : d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U ≤
      600 * C_tape * 50 ^ d_tape * B ^ (d_tape + 2) := by
    unfold subTapeFor
    rw [subSizeBound_eq]
    have hpow := Nat.pow_le_pow_left hclR d_tape
    rw [mul_pow] at hpow
    have hsz : 27 * d.n + 12 * d.m + 6 ≤ 42 * B := by omega
    have h1 : subTapeFor C_tape d_tape d.n d.m d.U ≤ 42 * C_tape * 50 ^ d_tape * B ^ (d_tape + 1) := by
      unfold subTapeFor; rw [subSizeBound_eq]
      calc C_tape * (27 * d.n + 12 * d.m + 6) * (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape
          ≤ C_tape * (42 * B) * (50 ^ d_tape * B ^ d_tape) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C_tape hsz) hpow
        _ = 42 * C_tape * 50 ^ d_tape * (B ^ d_tape * B) := by ring
        _ = 42 * C_tape * 50 ^ d_tape * B ^ (d_tape + 1) := by rw [pow_succ]
    have h2 := Nat.mul_le_mul hboost h1
    calc d.boostRounds * (C_tape * (27 * d.n + 12 * d.m + 6) * (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape)
        ≤ (12 * B) * (42 * C_tape * 50 ^ d_tape * B ^ (d_tape + 1)) := by
            exact Nat.mul_le_mul hboost (by simpa [subTapeFor, subSizeBound_eq] using h1)
      _ = 504 * C_tape * 50 ^ d_tape * (B ^ (d_tape + 1) * B) := by ring
      _ = 504 * C_tape * 50 ^ d_tape * B ^ (d_tape + 2) := by rw [← pow_succ]
      _ ≤ 600 * C_tape * 50 ^ d_tape * B ^ (d_tape + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hBE1 : B ^ (b + 1) ≤ B ^ E := pow_le_pow_max hB1 (by dsimp only [E]; omega)
  have hBE2 : B ^ (d_tape + 2) ≤ B ^ E := pow_le_pow_max hB1 (by dsimp only [E]; omega)
  have hBE3 : B ^ 11 ≤ B ^ E := pow_le_pow_max hB1 (by dsimp only [E]; omega)
  have hBE4 : B ^ 4 ≤ B ^ E := pow_le_pow_max hB1 (by dsimp only [E]; omega)
  have hBE0 : 1 ≤ B ^ E := Nat.pow_pos hB1
  have hmfE : mfTapeFor A b d ≤ 4 * (A + 1) * 20 ^ b * B ^ E :=
    hmf.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.le_succ A))) hBE1)
  have hsubE : d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U ≤
      600 * (C_tape + 1) * 50 ^ d_tape * B ^ E :=
    hsub.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 600 (Nat.le_succ C_tape))) hBE2)
  have hsubRE : subRBound d.n d.m d.U ≤ 30000000 * B ^ E :=
    hsubR.trans (Nat.mul_le_mul_left _ hBE3)
  have hpow2E : 2 ^ d.roundBits ≤ 2048 * B ^ E :=
    hpow2B.trans (Nat.mul_le_mul_left _ hBE4)
  have hW_eq : WPre A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ =
      1000000000 * B ^ E + 1000 * ((A + 1) * 20 ^ b) * B ^ E +
        1000 * ((C_tape + 1) * 50 ^ d_tape) * B ^ E := by
    unfold WPre; dsimp only [B, E]; ring
  rw [hW_eq]
  have hmfE' : 4 * (A + 1) * 20 ^ b * B ^ E ≤ 1000 * ((A + 1) * 20 ^ b) * B ^ E := by
    have : 4 * (A + 1) * 20 ^ b = 4 * ((A + 1) * 20 ^ b) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hsubE' : 600 * (C_tape + 1) * 50 ^ d_tape * B ^ E ≤ 1000 * ((C_tape + 1) * 50 ^ d_tape) * B ^ E := by
    have : 600 * (C_tape + 1) * 50 ^ d_tape = 600 * ((C_tape + 1) * 50 ^ d_tape) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

theorem WPre_poly (A b C_tape d_tape : ℕ) :
    ∃ C d : ℕ, ∀ x : PubInput,
      WPre A b C_tape d_tape x + tapeLenOf A b C_tape d_tape x ≤
        C * (inputMetric x + 2) ^ d := by
  refine ⟨2000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape),
    max 14 (max b d_tape + 6), fun x => ?_⟩
  have ht_le : tapeLenOf A b C_tape d_tape x ≤ WPre A b C_tape d_tape x := by
    unfold tapeLenOf
    split_ifs with h
    · have hb := (param_bounds_WPre A b C_tape d_tape x h.1 h.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      unfold totalTapeFor
      exact Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hb)))
    · exact Nat.zero_le _
  have h2 : 2000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) *
      (inputMetric x + 2) ^ max 14 (max b d_tape + 6) =
      2 * WPre A b C_tape d_tape x := by unfold WPre; ring
  rw [h2]; omega

/-! ## 3. Exact execution proofs for `preProg` -/

private theorem sort_edgeSet_eq_finRange {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (hE : G.edgeSet = Set.univ) :
    (Set.finite_univ.toFinset : Finset G.edgeSet).sort =
      (List.finRange m).map fun e => (⟨e, hE ▸ Set.mem_univ e⟩ : G.edgeSet) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Finset.pairwise_sort _ _
  · exact (List.pairwise_lt_finRange m).map _ fun _ _ h => le_of_lt h
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_finRange m).map fun _ _ h => congrArg Subtype.val h)).mpr fun e => ?_
    simp only [Finset.mem_sort, Set.Finite.mem_toFinset, Set.mem_univ, List.mem_map,
      List.mem_finRange, true_and, true_iff]
    exact ⟨e.1, Subtype.ext rfl⟩

private theorem flatPairs_len {α : Type*} (f : α → ℕ × ℕ) (l : List α) :
    (l.map fun a => [(f a).1, (f a).2]).flatten.length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem flatPairs_get {α : Type*} (f : α → ℕ × ℕ) (l : List α) (i : ℕ) (hi : i < l.length) :
    ((l.map fun a => [(f a).1, (f a).2]).flatten)[2 * i]'(by rw [flatPairs_len]; omega) = (f (l[i]'hi)).1 ∧
    ((l.map fun a => [(f a).1, (f a).2]).flatten)[2 * i + 1]'(by rw [flatPairs_len]; omega) = (f (l[i]'hi)).2 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ j =>
      have h := ih j (by simpa using hi)
      constructor
      · simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using h.1
      · simpa [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h.2

private theorem readInputStmt_exec (x : PubInput) {W : ℕ}
    (hW : 4 * inputMetric x + 32 < W) :
    let ⟨n, m, G, cap, cost, dem⟩ := x
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
    let demFlat := (List.ofFn fun v : Fin n =>
      [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
    ∃ env k,
      Exec [] W readInputStmt
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨env, [epFlat.toArray, capList.toArray, costFlat.toArray, demFlat.toArray], [], []⟩ k ∧
      k ≤ 10 * (Code.encode (Value := ℕ) x).length + 50 ∧
      env vN = n ∧ env vM = m ∧
      env vVCnt = G.vertexSet.toFinite.toFinset.card ∧
      env vECnt = G.edgeSet.toFinite.toFinset.card ∧
      env vEpArr = 0 ∧ env vCapArr = 1 ∧ env vCostArr = 2 ∧ env vDemArr = 3 := by
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  set x : PubInput := ⟨n, m, G, cap, cost, dem⟩
  set vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  set eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  set epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  set capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  set costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
  set demFlat := (List.ofFn fun v : Fin n =>
    [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
  set eCard := G.edgeSet.toFinite.toFinset.card
  have hcode : Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (eCard :: costFlat) ++ (n :: demFlat) :=
    code_pubInput x
  have hlen_le : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_lt : ∀ w ∈ Code.encode (Value := ℕ) x, w < W := fun w hw =>
    lt_of_le_of_lt (le_inputMetric x hw) (by omega)
  have h1W : 1 < W := by omega
  have hvCard : vList.length = G.vertexSet.toFinite.toFinset.card := by simp [vList, Finset.length_sort]
  have heCard : eList.length = eCard := by simp [eList, eCard, Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
    rw [Finset.length_sort]
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    omega
  have hepLen : epFlat.length = 2 * eCard := by
    dsimp only [epFlat]; rw [flatPairs_len (fun e => ((G.endpoints e).1.val, (G.endpoints e).2.val)), hcardSub]
  have hcapLen : capList.length = eCard := by simp [capList, hcardSub]
  have hcostLen : costFlat.length = 2 * eCard := by
    dsimp only [costFlat]
    rw [flatPairs_len (fun e => (if cost e < 0 then 1 else 0, (cost e).natAbs)), hcardSub]
  have hdemLen : demFlat.length = 2 * n := by
    dsimp only [demFlat]
    have : (List.ofFn fun v : Fin n => [if dem v < 0 then 1 else 0, (dem v).natAbs]) =
        (List.finRange n).map fun v => [if dem v < 0 then 1 else 0, (dem v).natAbs] := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [this, flatPairs_len (fun v => (if dem v < 0 then 1 else 0, (dem v).natAbs))]; simp
  have hlen_tot : (Code.encode (Value := ℕ) x).length =
      vList.length + eList.length + epFlat.length + capList.length + costFlat.length + demFlat.length + 8 := by
    rw [hcode]; simp; omega
  have hmem : ∀ w, w ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (eCard :: costFlat) ++ (n :: demFlat) → w < W :=
    fun w hw => hval_lt w (hcode ▸ hw)
  have hvW : ∀ w ∈ vList, w < W := fun w hw => hmem w (by simp [hw])
  have heW : ∀ w ∈ eList, w < W := fun w hw => hmem w (by simp [hw])
  have hepW : ∀ w ∈ epFlat, w < W := fun w hw => hmem w (by simp [hw])
  have hcapW : ∀ w ∈ capList, w < W := fun w hw => hmem w (by simp [hw])
  have hcostW : ∀ w ∈ costFlat, w < W := fun w hw => hmem w (by simp [hw])
  have hdemW : ∀ w ∈ demFlat, w < W := fun w hw => hmem w (by simp [hw])
  -- Chain the reads cleanly
  let r_dem := n :: demFlat
  let r_cost := (eCard :: costFlat) ++ r_dem
  let r_cap := (eCard :: capList) ++ r_cost
  let r_ep := (eCard :: epFlat) ++ r_cap
  let r_e := (eList.length :: eList) ++ r_ep
  let r_v := (vList.length :: vList) ++ r_e
  have hcode' : Code.encode (Value := ℕ) x = n :: m :: r_v := by
    rw [hcode]; simp [r_v, r_e, r_ep, r_cap, r_cost, r_dem, List.append_assoc]
  let env1 := Env.empty.set vN n
  let env2 := env1.set vM m
  let env3 := env2.set vVCnt vList.length
  have h1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
      ⟨env1, [], m :: r_v, []⟩ 1 := .readIn _ (by rw [hcode']) (hmem n (by simp))
  have h2 : Exec [] W (.readIn vM) ⟨env1, [], m :: r_v, []⟩
      ⟨env2, [], r_v, []⟩ 1 := .readIn _ rfl (hmem m (by simp))
  have h3 : Exec [] W (.readIn vVCnt) ⟨env2, [], r_v, []⟩
      ⟨env3, [], vList ++ r_e, []⟩ 1 := .readIn _ rfl (hmem vList.length (by simp))
  obtain ⟨env4, k4, h4, hk4, hp4⟩ := skipN_exec (procs := []) (W := W)
    (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (xs := vList) (rest := r_e) (st := ⟨env3, [], vList ++ r_e, []⟩)
    h1W (by simp [env3]) (by omega) rfl hvW
  let env5 := env4.set vECnt eList.length
  have h5 : Exec [] W (.readIn vECnt) ⟨env4, [], r_e, []⟩
      ⟨env5, [], eList ++ r_ep, []⟩ 1 := .readIn _ rfl (hmem eList.length (by simp))
  obtain ⟨env6, k6, h6, hk6, hp6⟩ := skipN_exec (procs := []) (W := W)
    (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (xs := eList) (rest := r_ep) (st := ⟨env5, [], eList ++ r_ep, []⟩)
    h1W (by simp [env5]) (by omega) rfl heW
  let env7 := env6.set vEpLen eCard
  let env8 := env7.set vEpLen2 (eCard + eCard)
  have h7 : Exec [] W (.readIn vEpLen) ⟨env6, [], r_ep, []⟩
      ⟨env7, [], epFlat ++ r_cap, []⟩ 1 := .readIn _ rfl (hmem eCard (by simp))
  have h8 : Exec [] W (.setVar vEpLen2 (.bin .add (.var vEpLen) (.var vEpLen)))
      ⟨env7, [], epFlat ++ r_cap, []⟩ ⟨env8, [], epFlat ++ r_cap, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, env7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨env9, k9, h9, hk9, hEpA9, hp9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vEpArr) (lenV := vEpLen2) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := r_cap) (st := ⟨env8, [], epFlat ++ r_cap, []⟩)
    h1W (by simp [env8, hepLen]; omega) (by omega) (by simp; omega) rfl hepW
  simp only [List.nil_append] at h9
  let env10 := env9.set vCapLen eCard
  have h10 : Exec [] W (.readIn vCapLen) ⟨env9, [epFlat.toArray], r_cap, []⟩
      ⟨env10, [epFlat.toArray], capList ++ r_cost, []⟩ 1 := .readIn _ rfl (hmem eCard (by simp))
  obtain ⟨env11, k11, h11, hk11, hCapA11, hp11⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vCapArr) (lenV := vCapLen) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := capList) (rest := r_cost) (st := ⟨env10, [epFlat.toArray], capList ++ r_cost, []⟩)
    h1W (by simp [env10, hcapLen]) (by omega) (by simp; omega) rfl hcapW
  let env12 := env11.set vCostLen eCard
  let env13 := env12.set vCostLen2 (eCard + eCard)
  have h12 : Exec [] W (.readIn vCostLen) ⟨env11, [epFlat.toArray, capList.toArray], r_cost, []⟩
      ⟨env12, [epFlat.toArray, capList.toArray], costFlat ++ r_dem, []⟩ 1 :=
    .readIn _ rfl (hmem eCard (by simp))
  have h13 : Exec [] W (.setVar vCostLen2 (.bin .add (.var vCostLen) (.var vCostLen)))
      ⟨env12, [epFlat.toArray, capList.toArray], costFlat ++ r_dem, []⟩
      ⟨env13, [epFlat.toArray, capList.toArray], costFlat ++ r_dem, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, env12, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨env14, k14, h14, hk14, hCostA14, hp14⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vCostArr) (lenV := vCostLen2) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := costFlat) (rest := r_dem) (st := ⟨env13, [epFlat.toArray, capList.toArray], costFlat ++ r_dem, []⟩)
    h1W (by simp [env13, hcostLen]; omega) (by omega) (by simp; omega) rfl hcostW
  let env15 := env14.set vDemLen n
  let env16 := env15.set vDemLen2 (n + n)
  have h15 : Exec [] W (.readIn vDemLen) ⟨env14, [epFlat.toArray, capList.toArray, costFlat.toArray], r_dem, []⟩
      ⟨env15, [epFlat.toArray, capList.toArray, costFlat.toArray], demFlat ++ [], []⟩ 1 :=
    .readIn _ (by simp [r_dem]) (hmem n (by simp))
  have h16 : Exec [] W (.setVar vDemLen2 (.bin .add (.var vDemLen) (.var vDemLen)))
      ⟨env15, [epFlat.toArray, capList.toArray, costFlat.toArray], demFlat ++ [], []⟩
      ⟨env16, [epFlat.toArray, capList.toArray, costFlat.toArray], demFlat ++ [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, env15, show n < W by omega, show n + n < W by omega])
  obtain ⟨env17, k17, h17, hk17, hDemA17, hp17⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vDemArr) (lenV := vDemLen2) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := demFlat) (rest := []) (st := ⟨env16, [epFlat.toArray, capList.toArray, costFlat.toArray], demFlat ++ [], []⟩)
    h1W (by simp [env16, hdemLen]; omega) (by omega) (by simp; omega) rfl hdemW
  refine ⟨env17, _, .seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 (.seq h9
    (.seq h10 (.seq h11 (.seq h12 (.seq h13 (.seq h14 (.seq h15 (.seq h16 h17))))))))))))))),
    by change _ ≤ 10 * (Code.encode (Value := ℕ) x).length + 50; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp17 vN (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vN (by decide) (by decide) (by decide)]; simp [env13, env12]
    rw [hp11 vN (by decide) (by decide) (by decide)]; simp [env10]
    rw [hp9 vN (by decide) (by decide) (by decide)]; simp [env8, env7]
    rw [hp6 vN (by decide) (by decide)]; simp [env5]
    rw [hp4 vN (by decide) (by decide)]; simp [env3, env2, env1]
  · rw [hp17 vM (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vM (by decide) (by decide) (by decide)]; simp [env13, env12]
    rw [hp11 vM (by decide) (by decide) (by decide)]; simp [env10]
    rw [hp9 vM (by decide) (by decide) (by decide)]; simp [env8, env7]
    rw [hp6 vM (by decide) (by decide)]; simp [env5]
    rw [hp4 vM (by decide) (by decide)]; simp [env3, env2]
  · rw [hp17 vVCnt (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vVCnt (by decide) (by decide) (by decide)]; simp [env13, env12]
    rw [hp11 vVCnt (by decide) (by decide) (by decide)]; simp [env10]
    rw [hp9 vVCnt (by decide) (by decide) (by decide)]; simp [env8, env7]
    rw [hp6 vVCnt (by decide) (by decide)]; simp [env5]
    rw [hp4 vVCnt (by decide) (by decide)]; simp [env3, hvCard]
  · rw [hp17 vECnt (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vECnt (by decide) (by decide) (by decide)]; simp [env13, env12]
    rw [hp11 vECnt (by decide) (by decide) (by decide)]; simp [env10]
    rw [hp9 vECnt (by decide) (by decide) (by decide)]; simp [env8, env7]
    rw [hp6 vECnt (by decide) (by decide)]; simp [env5, heCard, eCard]
  · rw [hp17 vEpArr (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vEpArr (by decide) (by decide) (by decide)]; simp [env13, env12]
    rw [hp11 vEpArr (by decide) (by decide) (by decide)]; simp [env10, hEpA9]
  · rw [hp17 vCapArr (by decide) (by decide) (by decide)]; simp [env16, env15]
    rw [hp14 vCapArr (by decide) (by decide) (by decide)]; simp [env13, env12, hCapA11]
  · rw [hp17 vCostArr (by decide) (by decide) (by decide)]; simp [env16, env15, hCostA14]
  · simpa using hDemA17

private theorem finset_sup_filter_succ {k : ℕ} (f : Fin k → ℕ) (i : ℕ) (hi : i < k) :
    (Finset.univ.filter fun j : Fin k => j.val < i + 1).sup f =
      max ((Finset.univ.filter fun j : Fin k => j.val < i).sup f) (f ⟨i, hi⟩) := by
  have heq : (Finset.univ.filter fun j : Fin k => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin k => j.val < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [heq, Finset.sup_insert, max_comm]

private theorem finset_sup_filter_all {k : ℕ} (f : Fin k → ℕ) :
    (Finset.univ.filter fun j : Fin k => j.val < k).sup f = Finset.univ.sup f := by
  congr 1; ext j; simp [j.isLt]

private theorem computeMaxLoops_exec {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ)
    {W : ℕ} {env : Env} {epA : Array ℕ}
    (hW : 2 * (n + m) + 10 < W)
    (hvals_cap : ∀ e : Fin m, cap ⟨e, hE ▸ Set.mem_univ e⟩ < W)
    (hvals_cost : ∀ e : Fin m, (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs < W)
    (hvals_dem : ∀ v : Fin n, (dem v).natAbs < W)
    (hN : env vN = n) (hM : env vM = m)
    (hCapA : env vCapArr = 1) (hCostA : env vCostArr = 2) (hDemA : env vDemArr = 3) :
    let d := mkExactMCData G cap cost dem hE
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
    let demFlat := (List.ofFn fun v : Fin n =>
      [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
    let hp : FullHeap := [epA, capList.toArray, costFlat.toArray, demFlat.toArray]
    ∃ env' k,
      Exec [] W computeMaxLoops ⟨env, hp, [], []⟩ ⟨env', hp, [], []⟩ k ∧
      k ≤ 11 * (m + n) + 15 ∧
      env' vMaxCap = Finset.univ.sup d.cap ∧
      env' vMaxCost = Finset.univ.sup (fun e => (d.cost e).natAbs) ∧
      env' vMaxDem = Finset.univ.sup (fun v => (d.dem v).natAbs) ∧
      (∀ z, z ≠ vMaxCap → z ≠ vMaxCost → z ≠ vMaxDem → z ≠ vIdx → z ≠ vTmp → z ≠ vArg → env' z = env z) := by
  set d := mkExactMCData G cap cost dem hE
  set capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  set costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
  set demFlat := (List.ofFn fun v : Fin n =>
    [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
  set hp : FullHeap := [epA, capList.toArray, costFlat.toArray, demFlat.toArray]
  have h1W : 1 < W := by omega
  have hsort := sort_edgeSet_eq_finRange hE
  have hcap_len : capList.length = m := by simp [capList, hsort]
  have hcap_get : ∀ i (hi : i < m), capList[i]'(by omega) = d.cap ⟨i, hi⟩ := by
    intro i hi; simp [capList, hsort, d, mkExactMCData]
  have hcost_len : costFlat.length = 2 * m := by
    have heq : costFlat = ((List.finRange m).map fun e : Fin m =>
        [if cost ⟨e, hE ▸ Set.mem_univ e⟩ < 0 then 1 else 0,
          (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs]).flatten := by
      dsimp only [costFlat]; rw [hsort, List.map_map]; rfl
    rw [heq, flatPairs_len (fun e : Fin m => (if cost ⟨e, hE ▸ Set.mem_univ e⟩ < 0 then 1 else 0,
      (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs))]; simp
  have hcost_get : ∀ i (hi : i < m), costFlat[2 * i + 1]'(by omega) = (d.cost ⟨i, hi⟩).natAbs := by
    intro i hi
    have hf := flatPairs_get (fun e : Fin m => (if cost ⟨e, hE ▸ Set.mem_univ e⟩ < 0 then 1 else 0,
      (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs)) (List.finRange m) i (by simp [hi])
    have heq : costFlat = ((List.finRange m).map fun e : Fin m =>
        [if cost ⟨e, hE ▸ Set.mem_univ e⟩ < 0 then 1 else 0,
          (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs]).flatten := by
      dsimp only [costFlat]; rw [hsort, List.map_map]; rfl
    have := hf.2; simpa [heq, d, mkExactMCData] using this
  have hdem_eq : demFlat = ((List.finRange n).map fun v : Fin n =>
      [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten := by
    dsimp only [demFlat]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
  have hdem_len : demFlat.length = 2 * n := by
    rw [hdem_eq, flatPairs_len (fun v : Fin n => (if dem v < 0 then 1 else 0, (dem v).natAbs))]; simp
  have hdem_get : ∀ i (hi : i < n), demFlat[2 * i + 1]'(by omega) = (d.dem ⟨i, hi⟩).natAbs := by
    intro i hi
    have hf := flatPairs_get (fun v : Fin n => (if dem v < 0 then 1 else 0, (dem v).natAbs))
      (List.finRange n) i (by simp [hi])
    have := hf.2; simpa [hdem_eq, d, mkExactMCData] using this
  -- Loop 1: vMaxCap
  have hL1 : ∀ (i : ℕ) (ev : Env),
      i ≤ m → ev vM = m → ev vCapArr = 1 → ev vIdx = i →
      ev vMaxCap = (Finset.univ.filter fun e : Fin m => e.val < i).sup d.cap →
      ev vMaxCap < W →
      ∃ ev' k,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.load vTmp (.var vCapArr) (.var vIdx))
            (.seq (.ifThenElse (.bin .less (.var vMaxCap) (.var vTmp))
                (.setVar vMaxCap (.var vTmp)) .skip)
              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))
          ⟨ev, hp, [], []⟩ ⟨ev', hp, [], []⟩ k ∧
        k = 5 * (m - i) + 1 ∧
        ev' vMaxCap = Finset.univ.sup d.cap ∧
        (∀ z, z ≠ vMaxCap → z ≠ vIdx → z ≠ vTmp → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev hi hMe _ hie hmc _
      have hi' : i = m := by omega
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', show m < W by omega, h1W]),
        by simp, by rw [hmc, hi']; exact finset_sup_filter_all (k := m) d.cap, fun _ _ _ _ => rfl⟩
    | succ r ih =>
      intro ev hi hMe hCA hie hmc hmcW
      have hi_lt : i < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, show m < W by omega, h1W, hi_lt]
      have hcv : d.cap ⟨i, hi_lt⟩ < W := hvals_cap ⟨i, hi_lt⟩
      let ev1 := ev.set vTmp (d.cap ⟨i, hi_lt⟩)
      have hld : Exec [] W (.load vTmp (.var vCapArr) (.var vIdx))
          ⟨ev, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCapArr)
          (idxE := .var vIdx) (b := 1) (idx := i) (a := capList.toArray)
          ⟨ev, hp, [], []⟩ (by simp [evalExpr, hCA, h1W]) (by simp [evalExpr, hie, show i < W by omega])
          (by simp [hp]) (by simpa [hcap_len] using hi_lt)
          (by change capList[i]'(by omega) < W; rw [hcap_get i hi_lt]; exact hcv)
        have hg : capList.toArray[i]'(by simpa [hcap_len] using hi_lt) = d.cap ⟨i, hi_lt⟩ := by
          change capList[i]'(by omega) = _; exact hcap_get i hi_lt
        simpa [ev1, hg] using h
      let nextM := max (ev vMaxCap) (d.cap ⟨i, hi_lt⟩)
      let ev2 := if ev vMaxCap < d.cap ⟨i, hi_lt⟩ then ev1.set vMaxCap (d.cap ⟨i, hi_lt⟩) else ev1
      have hif : Exec [] W (.ifThenElse (.bin .less (.var vMaxCap) (.var vTmp))
          (.setVar vMaxCap (.var vTmp)) .skip) ⟨ev1, hp, [], []⟩ ⟨ev2, hp, [], []⟩ 2 := by
        by_cases hlt : ev vMaxCap < d.cap ⟨i, hi_lt⟩
        · simp only [ev2, if_pos hlt]
          exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, ev1, hmcW, hcv, h1W, hlt])
            (by decide) (.setVar _ (by simp [evalExpr, ev1, hcv]))
        · simp only [ev2, if_neg hlt]
          exact .ifFalse (by simp [evalExpr, evalBinOp, ev1, hmcW, hcv, h1W, hlt]) (.skip _)
      have hev2_mc : ev2 vMaxCap = nextM := by
        dsimp only [ev2, nextM]
        by_cases hlt : ev vMaxCap < d.cap ⟨i, hi_lt⟩
        · rw [if_pos hlt]; simp [Nat.max_eq_right (le_of_lt hlt)]
        · rw [if_neg hlt]; simp [ev1, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
      have hev2_ne : ∀ z, z ≠ vMaxCap → z ≠ vTmp → ev2 z = ev z := by
        intro z hz1 hz2; dsimp only [ev2]; split_ifs <;> simp [ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      let ev3 := ev2.set vIdx (i + 1)
      have hinc : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨ev2, hp, [], []⟩ ⟨ev3, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hev2_ne vIdx (by decide) (by decide), hie,
          show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hmOut, hpres⟩ := ih (i + 1) (by omega) ev3 (by omega)
        (by simp [ev3, hev2_ne vM (by decide) (by decide), hMe])
        (by simp [ev3, hev2_ne vCapArr (by decide) (by decide), hCA])
        (by simp [ev3])
        (by dsimp only [ev3]; rw [Env.set_ne _ _ (by decide : vMaxCap ≠ vIdx), hev2_mc]; dsimp only [nextM]; rw [hmc]; exact (finset_sup_filter_succ (k := m) d.cap i hi_lt).symm)
        (by dsimp only [ev3]; rw [Env.set_ne _ _ (by decide : vMaxCap ≠ vIdx), hev2_mc]; exact max_lt hmcW hcv)
      refine ⟨ev', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hld (.seq hif hinc)) hrec,
        by omega, hmOut, fun z hz1 hz2 hz3 => ?_⟩
      rw [hpres z hz1 hz2 hz3]; dsimp only [ev3]; rw [Env.set_ne _ _ hz2, hev2_ne z hz1 hz3]
  -- Loop 2 & Loop 3 share a generic odd-indexed array max-scan
  have hPairMaxLoop : ∀ (maxV arrV limV : Var) (arrB lim : ℕ) (f : Fin lim → ℕ) (flat : List ℕ),
      maxV ≠ limV → maxV ≠ arrV → maxV ≠ vIdx → maxV ≠ vTmp → maxV ≠ vArg →
      limV ≠ vIdx → limV ≠ vTmp → limV ≠ vArg →
      arrV ≠ vIdx → arrV ≠ vTmp → arrV ≠ vArg →
      hp[arrB]? = some flat.toArray → arrB < W →
      (hflen : flat.length = 2 * lim) →
      (∀ i (hi : i < lim), flat[2 * i + 1]'(by rw [hflen]; omega) = f ⟨i, hi⟩) →
      (∀ i : Fin lim, f i < W) →
      2 * lim + 2 < W →
      ∀ (ev : Env), ev limV = lim → ev arrV = arrB →
      ∃ ev' k,
        Exec [] W (.seq (.setVar maxV (.lit 0))
          (.seq (.setVar vIdx (.lit 0))
            (.whileLoop (.bin .less (.var vIdx) (.var limV))
              (.seq (.setVar vArg (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
                (.seq (.load vTmp (.var arrV) (.var vArg))
                  (.seq (.ifThenElse (.bin .less (.var maxV) (.var vTmp))
                      (.setVar maxV (.var vTmp)) .skip)
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
          ⟨ev, hp, [], []⟩ ⟨ev', hp, [], []⟩ k ∧
        k = 6 * lim + 3 ∧
        ev' maxV = Finset.univ.sup f ∧
        (∀ z, z ≠ maxV → z ≠ vIdx → z ≠ vTmp → z ≠ vArg → ev' z = ev z) := by
    intro maxV arrV limV arrB lim f flat h_ml h_ma h_mi h_mt h_mg h_li h_lt h_lg h_ai h_at h_ag
      hbp harrB hflen hfget hfW hlimW ev hlimE harrE
    have hlp : ∀ (i : ℕ) (e : Env),
        i ≤ lim → e limV = lim → e arrV = arrB → e vIdx = i →
        e maxV = (Finset.univ.filter fun j : Fin lim => j.val < i).sup f →
        e maxV < W →
        ∃ e' k,
          Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var limV))
            (.seq (.setVar vArg (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
              (.seq (.load vTmp (.var arrV) (.var vArg))
                (.seq (.ifThenElse (.bin .less (.var maxV) (.var vTmp))
                    (.setVar maxV (.var vTmp)) .skip)
                  (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))
            ⟨e, hp, [], []⟩ ⟨e', hp, [], []⟩ k ∧
          k = 6 * (lim - i) + 1 ∧
          e' maxV = Finset.univ.sup f ∧
          (∀ z, z ≠ maxV → z ≠ vIdx → z ≠ vTmp → z ≠ vArg → e' z = e z) := by
      intro i
      induction hrem : lim - i generalizing i with
      | zero =>
        intro e hi hle _ hie hme _
        have hi' : i = lim := by omega
        refine ⟨e, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hle, hi', show lim < W by omega, h1W]),
          by simp, by rw [hme, hi', finset_sup_filter_all], fun _ _ _ _ _ => rfl⟩
      | succ r ih =>
        intro e hi hle hae hie hme hmeW
        have hi_lt : i < lim := by omega
        have hcond : evalExpr W e (.bin .less (.var vIdx) (.var limV)) = some 1 := by
          simp [evalExpr, evalBinOp, hie, hle, show i < W by omega, show lim < W by omega, h1W, hi_lt]
        have hfv : f ⟨i, hi_lt⟩ < W := hfW ⟨i, hi_lt⟩
        let e1 := e.set vArg (i + i + 1)
        let e2 := e1.set vTmp (f ⟨i, hi_lt⟩)
        have hs1 : Exec [] W (.setVar vArg (.bin .add (.bin .add (.var vIdx) (.var vIdx)) (.lit 1)))
            ⟨e, hp, [], []⟩ ⟨e1, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega,
            h1W, show i + i + 1 < W by omega])
        have hs2 : Exec [] W (.load vTmp (.var arrV) (.var vArg))
            ⟨e1, hp, [], []⟩ ⟨e2, hp, [], []⟩ 1 := by
          have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var arrV)
            (idxE := .var vArg) (b := arrB) (idx := 2 * i + 1) (a := flat.toArray)
            ⟨e1, hp, [], []⟩ (by simp [evalExpr, e1, Env.set_ne _ _ h_ag, hae, harrB])
            (by simp [evalExpr, e1, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
            hbp (by simpa [hflen] using show 2 * i + 1 < 2 * lim by omega)
            (by change flat[2 * i + 1]'(by omega) < W; rw [hfget i hi_lt]; exact hfv)
          have hg : flat.toArray[2 * i + 1]'(by simpa [hflen] using show 2 * i + 1 < 2 * lim by omega) =
              f ⟨i, hi_lt⟩ := by change flat[2 * i + 1]'(by omega) = _; exact hfget i hi_lt
          simpa [e2, hg] using h
        let e3 := if e maxV < f ⟨i, hi_lt⟩ then e2.set maxV (f ⟨i, hi_lt⟩) else e2
        have he2_m : e2 maxV = e maxV := by
          simp [e2, e1, Env.set_ne _ _ h_mt, Env.set_ne _ _ h_mg]
        have hs3 : Exec [] W (.ifThenElse (.bin .less (.var maxV) (.var vTmp))
            (.setVar maxV (.var vTmp)) .skip) ⟨e2, hp, [], []⟩ ⟨e3, hp, [], []⟩ 2 := by
          by_cases hlt : e maxV < f ⟨i, hi_lt⟩
          · simp only [e3, if_pos hlt]
            exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, he2_m, e2, hmeW, hfv, h1W, hlt])
              (by decide) (.setVar _ (by simp [evalExpr, e2, hfv]))
          · simp only [e3, if_neg hlt]
            exact .ifFalse (by simp [evalExpr, evalBinOp, he2_m, e2, hmeW, hfv, h1W, hlt]) (.skip _)
        have he3_m : e3 maxV = max (e maxV) (f ⟨i, hi_lt⟩) := by
          dsimp only [e3]; split_ifs with hlt
          · simp [Nat.max_eq_right (le_of_lt hlt)]
          · rw [he2_m]; exact (Nat.max_eq_left (Nat.le_of_not_lt hlt)).symm
        have he3_ne : ∀ z, z ≠ maxV → z ≠ vTmp → z ≠ vArg → e3 z = e z := by
          intro z hz1 hz2 hz3; dsimp only [e3]
          split_ifs <;> simp [e2, e1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
        let e4 := e3.set vIdx (i + 1)
        have hs4 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨e3, hp, [], []⟩ ⟨e4, hp, [], []⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, he3_ne vIdx h_mi.symm (by decide) (by decide), hie,
            show i < W by omega, h1W, show i + 1 < W by omega])
        obtain ⟨e', k', hrec, hk', hmOut, hpres⟩ := ih (i + 1) (by omega) e4 (by omega)
          (by simp [e4, Env.set_ne _ _ h_li, he3_ne limV h_ml.symm h_lt h_lg, hle])
          (by simp [e4, Env.set_ne _ _ h_ai, he3_ne arrV h_ma.symm h_at h_ag, hae])
          (by simp [e4])
          (by dsimp only [e4]; rw [Env.set_ne _ _ h_mi, he3_m, finset_sup_filter_succ f i hi_lt, hme])
          (by dsimp only [e4]; rw [Env.set_ne _ _ h_mi, he3_m]; exact max_lt hmeW hfv)
        refine ⟨e', 1 + (1 + (1 + (2 + 1))) + k', .whileTrue hcond (by decide) (.seq hs1 (.seq hs2 (.seq hs3 hs4))) hrec,
          by omega, hmOut, fun z hz1 hz2 hz3 hz4 => ?_⟩
        rw [hpres z hz1 hz2 hz3 hz4]; dsimp only [e4]; rw [Env.set_ne _ _ hz2, he3_ne z hz1 hz3 hz4]
    have h0 : Exec [] W (.setVar maxV (.lit 0)) ⟨ev, hp, [], []⟩ ⟨ev.set maxV 0, hp, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    have h1 : Exec [] W (.setVar vIdx (.lit 0)) ⟨ev.set maxV 0, hp, [], []⟩
        ⟨(ev.set maxV 0).set vIdx 0, hp, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨e', k', hrec, hk', hmOut, hpres⟩ := hlp 0 ((ev.set maxV 0).set vIdx 0) (Nat.zero_le _)
      (by simp [Env.set_ne _ _ h_li, Env.set_ne _ _ h_ml.symm, hlimE])
      (by simp [Env.set_ne _ _ h_ai, Env.set_ne _ _ h_ma.symm, harrE]) (by simp)
      (by simp [Env.set_ne _ _ h_mi]) (by simp [Env.set_ne _ _ h_mi]; omega)
    refine ⟨e', 1 + (1 + k'), .seq h0 (.seq h1 hrec), by omega, hmOut, fun z hz1 hz2 hz3 hz4 => ?_⟩
    rw [hpres z hz1 hz2 hz3 hz4]; simp [Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  -- Chain Loop 1, Loop 2, Loop 3
  have h1a : Exec [] W (.setVar vMaxCap (.lit 0)) ⟨env, hp, [], []⟩ ⟨env.set vMaxCap 0, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have h1b : Exec [] W (.setVar vIdx (.lit 0)) ⟨env.set vMaxCap 0, hp, [], []⟩
      ⟨(env.set vMaxCap 0).set vIdx 0, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨e1, k1, hL1e, hk1, hmc1, hp1⟩ := hL1 0 ((env.set vMaxCap 0).set vIdx 0) (Nat.zero_le _)
    (by simp [hM]) (by simp [hCapA]) (by simp) (by simp) (by simp; omega)
  obtain ⟨e2, k2, hL2e, hk2, hmc2, hp2⟩ := hPairMaxLoop vMaxCost vCostArr vM 2 m
    (fun e => (d.cost e).natAbs) costFlat
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [hp]) (by omega) hcost_len hcost_get hvals_cost (by omega) e1
    (by rw [hp1 vM (by decide) (by decide) (by decide)]; simp [hM])
    (by rw [hp1 vCostArr (by decide) (by decide) (by decide)]; simp [hCostA])
  obtain ⟨e3, k3, hL3e, hk3, hmc3, hp3⟩ := hPairMaxLoop vMaxDem vDemArr vN 3 n
    (fun v => (d.dem v).natAbs) demFlat
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [hp]) (by omega) hdem_len hdem_get hvals_dem (by omega) e2
    (by rw [hp2 vN (by decide) (by decide) (by decide) (by decide), hp1 vN (by decide) (by decide) (by decide)]; simp [hN])
    (by rw [hp2 vDemArr (by decide) (by decide) (by decide) (by decide), hp1 vDemArr (by decide) (by decide) (by decide)]; simp [hDemA])
  simp only [Nat.sub_zero] at hk1
  refine ⟨e3, (1 + (1 + k1)) + (k2 + k3), .seq (.seq h1a (.seq h1b hL1e)) (.seq hL2e hL3e),
    by omega, ?_, ?_, hmc3, fun z h1' h2' h3' h4' h5' h6' => ?_⟩
  · rw [hp3 vMaxCap (by decide) (by decide) (by decide) (by decide),
        hp2 vMaxCap (by decide) (by decide) (by decide) (by decide), hmc1]
  · rw [hp3 vMaxCost (by decide) (by decide) (by decide) (by decide)]; exact hmc2
  · rw [hp3 z h3' h4' h5' h6', hp2 z h2' h4' h5' h6', hp1 z h1' h4' h5']
    simp [Env.set_ne _ _ h1', Env.set_ne _ _ h4']

set_option maxHeartbeats 800000 in
-- Multi-step arithmetic parameter computation proof
private theorem computeParamsStmt_exec (A b C_tape d_tape : ℕ) (x : PubInput)
    (hV : x.2.2.1.vertexSet = Set.univ) (hE : x.2.2.1.edgeSet = Set.univ)
    {W : ℕ} {env : Env} {hp : FullHeap}
    (hW : WPre A b C_tape d_tape x ≤ W)
    (hN : env vN = x.1) (hM : env vM = x.2.1)
    (hMC : env vMaxCap = Finset.univ.sup (mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE).cap)
    (hMK : env vMaxCost = Finset.univ.sup (fun e => ((mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE).cost e).natAbs))
    (hMD : env vMaxDem = Finset.univ.sup (fun v => ((mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE).dem v).natAbs)) :
    let d := mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE
    ∃ env' k,
      Exec [] W (computeParamsStmt A b C_tape d_tape) ⟨env, hp, [], []⟩ ⟨env', hp, [], []⟩ k ∧
      k ≤ (200 + 2 * b + 2 * d_tape) * (Nat.log 2 (inputMetric x + 2) + 1) + 200 ∧
      env' vU = d.U ∧
      env' vRoundB = d.roundBits ∧
      env' vPow2B = 2 ^ d.roundBits ∧
      env' vBoostT = d.boostRounds ∧
      env' vMfT = mfTapeFor A b d ∧
      env' vSubT = subTapeFor C_tape d_tape d.n d.m d.U ∧
      env' vR = totalTapeFor A b C_tape d_tape d ∧
      (∀ z, z = vN ∨ z = vM ∨ z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr → env' z = env z) := by
  set d := mkExactMCData x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 hE
  set B := inputMetric x + 2
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hnB, hmB, hU_B, hmaxFeasB, hmStarB, hMbigB, hCstarB, hQpB, hQfB, hUsubB, hsubRB,
    hlblB, hclRB, hpow2B, hboostB, hallW⟩ := param_bounds_WPre A b C_tape d_tape x hV hE
  change d.n ≤ B at hnB; change d.m ≤ B at hmB; change d.U ≤ B at hU_B
  change max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) ≤ B at hmaxFeasB
  change d.m + 2 * d.n ≤ 3 * B at hmStarB
  change d.Mbig ≤ 4 * B ^ 3 at hMbigB; change d.Cstar ≤ 5 * B ^ 2 at hCstarB
  change d.Qp ≤ 2048 * B ^ 3 at hQpB; change d.Qf ≤ 32 * B ^ 2 at hQfB
  change d.Usub ≤ 14000000 * B ^ 11 at hUsubB
  change subRBound d.n d.m d.U ≤ 30000000 * B ^ 11 at hsubRB
  change max (Nat.log 2 (d.n + 2) + 1) (4 + 3 * Nat.clog 2 (3 * (d.m + 2 * d.n) + 4) +
    Nat.clog 2 (max (Finset.univ.sup d.cap) (Finset.univ.sup fun v => (d.dem v).natAbs) + 3)) + 1 ≤ 20 * B at hlblB
  change Nat.clog 2 (subRBound d.n d.m d.U) + 1 ≤ 50 * B at hclRB
  change 2 ^ d.roundBits ≤ 2048 * B ^ 4 at hpow2B; change d.boostRounds ≤ 12 * B at hboostB
  have hallW' : mfTapeFor A b d + d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U +
      subRBound d.n d.m d.U + 2 ^ d.roundBits + 100 < W := lt_of_lt_of_le hallW hW
  have hW_big : 1000000000 * B ^ 14 ≤ W := by
    have hE14 : B ^ 14 ≤ B ^ max 14 (max b d_tape + 6) := pow_le_pow_max hB1 (le_max_left _ _)
    have h1 : 1000000000 * B ^ 14 ≤ WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]
      have hmul : 1000000000 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by omega
      exact Nat.mul_le_mul hmul hE14
    exact h1.trans hW
  have hB_pow : ∀ k, k ≤ 14 → B ^ k ≤ B ^ 14 := fun k hk => pow_le_pow_max hB1 hk
  have hB_le14 : B ≤ B ^ 14 := by simpa only [pow_one] using hB_pow 1 (by decide)
  have hB14 : B ^ 14 ≥ 1 := Nat.pow_pos hB1
  have h2W : 2 < W := by omega
  have h1W : 1 < W := by omega
  have hn_eq : d.n = x.1 := rfl
  have hm_eq : d.m = x.2.1 := rfl
  set maxCap := Finset.univ.sup d.cap
  set maxCost := Finset.univ.sup fun e => (d.cost e).natAbs
  set maxDem := Finset.univ.sup fun v => (d.dem v).natAbs
  change env vMaxCap = maxCap at hMC
  change env vMaxCost = maxCost at hMK
  change env vMaxDem = maxDem at hMD
  set maxFeas := max maxCap maxDem
  set mStar := d.m + 2 * d.n
  set lbl := max (Nat.log 2 (d.n + 2) + 1) (4 + 3 * Nat.clog 2 (3 * mStar + 4) + Nat.clog 2 (maxFeas + 3))
  have hmaxCapW : maxCap < W := by have : maxCap ≤ B := (le_max_left _ _).trans hmaxFeasB; omega
  have hmaxDemW : maxDem < W := by have : maxDem ≤ B := (le_max_right _ _).trans hmaxFeasB; omega
  have hmaxCostW : maxCost < W := by
    have : maxCost ≤ d.U := by unfold ExactMCData.U; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hmaxFeasW : maxFeas < W := max_lt hmaxCapW hmaxDemW
  have hU_eq : d.U = max 1 (max maxFeas maxCost) := by
    unfold ExactMCData.U; dsimp only [maxFeas, maxCap, maxCost, maxDem]; omega
  have hUW : d.U < W := by omega
  have hnW : d.n < W := by omega
  have hmW : d.m < W := by omega
  have hmStarW : mStar < W := by omega
  have hlblW : lbl + 2 < W := by omega
  -- Part A: computeMfParamsStmt
  let e1 := env.set vMaxFeas maxFeas
  have ha1 : Exec [] W (.ifThenElse (.bin .less (.var vMaxCap) (.var vMaxDem))
      (.setVar vMaxFeas (.var vMaxDem)) (.setVar vMaxFeas (.var vMaxCap)))
      ⟨env, hp, [], []⟩ ⟨e1, hp, [], []⟩ 2 := by
    by_cases hlt : maxCap < maxDem
    · have heq : e1 = env.set vMaxFeas maxDem := by simp [e1, maxFeas, Nat.max_eq_right (le_of_lt hlt)]
      rw [heq]
      exact .ifTrue (v := 1)
        (by simp [evalExpr, evalBinOp, hMC, hMD, hmaxCapW, hmaxDemW, h1W, hlt]) (by decide)
        (.setVar _ (by simp [evalExpr, hMD, hmaxDemW]))
    · have heq : e1 = env.set vMaxFeas maxCap := by simp [e1, maxFeas, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
      rw [heq]
      exact .ifFalse
        (by simp [evalExpr, evalBinOp, hMC, hMD, hmaxCapW, hmaxDemW, h1W, hlt])
        (.setVar _ (by simp [evalExpr, hMC, hmaxCapW]))
  let e2 := e1.set vU (max maxFeas maxCost)
  have ha2 : Exec [] W (.ifThenElse (.bin .less (.var vMaxFeas) (.var vMaxCost))
      (.setVar vU (.var vMaxCost)) (.setVar vU (.var vMaxFeas)))
      ⟨e1, hp, [], []⟩ ⟨e2, hp, [], []⟩ 2 := by
    by_cases hlt : maxFeas < maxCost
    · have heq : e2 = e1.set vU maxCost := by simp [e2, Nat.max_eq_right (le_of_lt hlt)]
      rw [heq]
      exact .ifTrue (v := 1)
        (by simp [evalExpr, evalBinOp, e1, hMK, hmaxFeasW, hmaxCostW, h1W, hlt]) (by decide)
        (.setVar _ (by simp [evalExpr, e1, hMK, hmaxCostW]))
    · have heq : e2 = e1.set vU maxFeas := by simp [e2, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
      rw [heq]
      exact .ifFalse
        (by simp [evalExpr, evalBinOp, e1, hMK, hmaxFeasW, hmaxCostW, h1W, hlt])
        (.setVar _ (by simp [evalExpr, e1, hmaxFeasW]))
  let e3 := if max maxFeas maxCost < 1 then e2.set vU 1 else e2
  have ha3 : Exec [] W (.ifThenElse (.bin .less (.var vU) (.lit 1)) (.setVar vU (.lit 1)) .skip)
      ⟨e2, hp, [], []⟩ ⟨e3, hp, [], []⟩ 2 := by
    have he2_U : e2 vU = max maxFeas maxCost := rfl
    have hmaxW : max maxFeas maxCost < W := max_lt hmaxFeasW hmaxCostW
    by_cases hlt : max maxFeas maxCost < 1
    · simp only [e3, if_pos hlt]
      exact .ifTrue (v := 1)
        (by simp only [evalExpr, evalBinOp, he2_U, hmaxW, h1W, ↓reduceIte, Bind.bind, Option.bind, if_pos hlt])
        (by decide) (.setVar _ (by simp [evalExpr, h1W]))
    · simp only [e3, if_neg hlt]
      exact .ifFalse
        (by simp only [evalExpr, evalBinOp, he2_U, hmaxW, h1W, ↓reduceIte, Bind.bind, Option.bind, if_neg hlt])
        (.skip _)
  have he3_U : e3 vU = d.U := by
    rw [hU_eq]; dsimp only [e3]; split_ifs with hlt <;> simp [e2] <;> omega
  have he3_ne : ∀ z, z ≠ vMaxFeas → z ≠ vU → e3 z = env z := by
    intro z h1 h2; dsimp only [e3]; split_ifs <;> simp [e2, e1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]
  have he3_mf : e3 vMaxFeas = maxFeas := by dsimp only [e3]; split_ifs <;> simp [e2, e1]
  let e4 := e3.set vMStar mStar
  have ha4 : Exec [] W (.setVar vMStar (.bin .add (.var vM) (.bin .mul (.lit 2) (.var vN))))
      ⟨e3, hp, [], []⟩ ⟨e4, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, he3_ne vM (by decide) (by decide),
      he3_ne vN (by decide) (by decide), hN, hM, ← hn_eq, ← hm_eq, hnW, hmW, h2W,
      show 2 * d.n < W by omega, show d.m + 2 * d.n < W by omega, mStar])
  let e5 := e4.set vArg (d.n + 2)
  have ha5 : Exec [] W (.setVar vArg (.bin .add (.var vN) (.lit 2))) ⟨e4, hp, [], []⟩ ⟨e5, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e4, he3_ne vN (by decide) (by decide), hN, ← hn_eq,
      hnW, h2W, show d.n + 2 < W by omega])
  obtain ⟨e6, k6, ha6, hk6, hlgN6, hp6⟩ := computeLog2_exec (procs := []) (W := W)
    (xV := vArg) (resV := vLgN) (curV := vCur) (by decide) (x := d.n + 2)
    (st := ⟨e5, hp, [], []⟩) h2W (by simp [e5]) (by omega)
    (by have := nat_log2_le_self (d.n + 2); omega)
  let e7 := e6.set vArg (3 * mStar + 4)
  have ha7 : Exec [] W (.setVar vArg (.bin .add (.bin .mul (.lit 3) (.var vMStar)) (.lit 4)))
      ⟨e6, hp, [], []⟩ ⟨e7, hp, [], []⟩ 1 := by
    have hmS6 : e6 vMStar = mStar := by rw [hp6 vMStar (by decide) (by decide)]; simp [e5, e4]
    exact .setVar _ (by simp [evalExpr, evalBinOp, hmS6, hmStarW, show 3 < W by omega,
      show 4 < W by omega, show 3 * mStar < W by omega, show 3 * mStar + 4 < W by omega])
  obtain ⟨e8, k8, ha8, hk8, hclM8, hp8⟩ := computeClog2'_exec (procs := []) (W := W)
    (xV := vArg) (resV := vClM) (curV := vCur) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (x := 3 * mStar + 4) (st := ⟨e7, hp, [], []⟩) h2W (by simp [e7]) (by omega)
    (by have := nat_clog2_le (3 * mStar + 4); have := nat_log2_le_self (3 * mStar + 4); omega)
  let e9 := e8.set vArg (maxFeas + 3)
  have ha9 : Exec [] W (.setVar vArg (.bin .add (.var vMaxFeas) (.lit 3))) ⟨e8, hp, [], []⟩ ⟨e9, hp, [], []⟩ 1 := by
    have hmf8 : e8 vMaxFeas = maxFeas := by
      rw [hp8 vMaxFeas (by decide) (by decide) (by decide)]; simp [e7]
      rw [hp6 vMaxFeas (by decide) (by decide)]; simp [e5, e4, he3_mf]
    exact .setVar _ (by simp [evalExpr, evalBinOp, hmf8, hmaxFeasW, show 3 < W by omega,
      show maxFeas + 3 < W by omega])
  obtain ⟨e10, k10, ha10, hk10, hclC10, hp10⟩ := computeClog2'_exec (procs := []) (W := W)
    (xV := vArg) (resV := vClC) (curV := vCur) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (x := maxFeas + 3) (st := ⟨e9, hp, [], []⟩) h2W (by simp [e9]) (by omega)
    (by have := nat_clog2_le (maxFeas + 3); have := nat_log2_le_self (maxFeas + 3); omega)
  let inBits := 4 + 3 * Nat.clog 2 (3 * mStar + 4) + Nat.clog 2 (maxFeas + 3)
  let e11 := e10.set vLbl inBits
  have ha11 : Exec [] W (.setVar vLbl (.bin .add (.bin .add (.lit 4) (.bin .mul (.lit 3) (.var vClM))) (.var vClC)))
      ⟨e10, hp, [], []⟩ ⟨e11, hp, [], []⟩ 1 := by
    have hcm10 : e10 vClM = Nat.clog 2 (3 * mStar + 4) := by
      rw [hp10 vClM (by decide) (by decide) (by decide)]; simp [e9, hclM8]
    exact .setVar _ (by simp [evalExpr, evalBinOp, hcm10, hclC10, show 4 < W by omega,
      show 3 < W by omega, show Nat.clog 2 (3 * mStar + 4) < W by omega,
      show 3 * Nat.clog 2 (3 * mStar + 4) < W by omega,
      show 4 + 3 * Nat.clog 2 (3 * mStar + 4) < W by omega,
      show Nat.clog 2 (maxFeas + 3) < W by omega,
      show inBits < W by dsimp only [inBits]; omega, inBits])
  let e12 := e11.set vArg (Nat.log 2 (d.n + 2) + 1)
  have ha12 : Exec [] W (.setVar vArg (.bin .add (.var vLgN) (.lit 1))) ⟨e11, hp, [], []⟩ ⟨e12, hp, [], []⟩ 1 := by
    have hlg11 : e11 vLgN = Nat.log 2 (d.n + 2) := by
      simp [e11]; rw [hp10 vLgN (by decide) (by decide) (by decide)]; simp [e9]
      rw [hp8 vLgN (by decide) (by decide) (by decide)]; simp [e7, hlgN6]
    exact .setVar _ (by simp [evalExpr, evalBinOp, hlg11, show Nat.log 2 (d.n + 2) < W by omega,
      h1W, show Nat.log 2 (d.n + 2) + 1 < W by omega])
  let e13 := if inBits < Nat.log 2 (d.n + 2) + 1 then e12.set vLbl (Nat.log 2 (d.n + 2) + 1) else e12
  have ha13 : Exec [] W (.ifThenElse (.bin .less (.var vLbl) (.var vArg)) (.setVar vLbl (.var vArg)) .skip)
      ⟨e12, hp, [], []⟩ ⟨e13, hp, [], []⟩ 2 := by
    have hinW : inBits < W := by dsimp only [inBits]; omega
    have hlgW : Nat.log 2 (d.n + 2) + 1 < W := by omega
    have he12_lbl : e12 vLbl = inBits := by simp [e12, e11]
    have he12_arg : e12 vArg = Nat.log 2 (d.n + 2) + 1 := rfl
    by_cases hlt : inBits < Nat.log 2 (d.n + 2) + 1
    · simp only [e13, if_pos hlt]
      exact .ifTrue (v := 1)
        (by simp only [evalExpr, evalBinOp, he12_lbl, he12_arg, hinW, hlgW, h1W, ↓reduceIte, Bind.bind, Option.bind, if_pos hlt])
        (by decide) (.setVar _ (by simp [evalExpr, he12_arg, hlgW]))
    · simp only [e13, if_neg hlt]
      exact .ifFalse
        (by simp only [evalExpr, evalBinOp, he12_lbl, he12_arg, hinW, hlgW, h1W, ↓reduceIte, Bind.bind, Option.bind, if_neg hlt])
        (.skip _)
  have he13_lbl : e13 vLbl = lbl := by
    dsimp only [e13, lbl, inBits]; split_ifs with hlt <;> simp [e12, e11] <;> omega
  let e14 := e13.set vArg (lbl + 1)
  have ha14 : Exec [] W (.setVar vArg (.bin .add (.var vLbl) (.lit 1))) ⟨e13, hp, [], []⟩ ⟨e14, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, he13_lbl, show lbl < W by omega, h1W, show lbl + 1 < W by omega])
  have hpowF_W : (lbl + 1) ^ b < W := by
    have h1 : (lbl + 1) ^ b ≤ (20 * B) ^ b := Nat.pow_le_pow_left hlblB b
    rw [mul_pow] at h1
    have h2 : B ^ b ≤ B ^ max 14 (max b d_tape + 6) := pow_le_pow_max hB1 (by omega)
    have h3 : 20 ^ b * B ^ b ≤ WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]
      have hc : 20 ^ b ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by
        have : 1 * 20 ^ b ≤ (A + 1) * 20 ^ b := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        omega
      exact Nat.mul_le_mul hc h2
    have h4 : (lbl + 1) ^ b < 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) *
        B ^ max 14 (max b d_tape + 6) := by
      have hpos : 1 ≤ B ^ max 14 (max b d_tape + 6) := Nat.pow_pos hB1
      have hc : 20 ^ b + 1 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by
        have : 1 * 20 ^ b ≤ (A + 1) * 20 ^ b := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        omega
      have hlt : 20 ^ b * B ^ max 14 (max b d_tape + 6) <
          (20 ^ b + 1) * B ^ max 14 (max b d_tape + 6) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_left _ h2))
        (lt_of_lt_of_le hlt (Nat.mul_le_mul_right _ hc))
    exact lt_of_lt_of_le h4 (by simpa [WPre, B] using hW)
  obtain ⟨e15, k15, ha15, hk15, hpow15, hp15⟩ := computePowConst_exec (procs := []) (W := W)
    (baseV := vArg) (resV := vPow) (by decide) b (b := lbl + 1) (st := ⟨e14, hp, [], []⟩)
    h1W (by simp [e14]) (by omega) hpowF_W
  have hmf_eq : mfTapeFor A b d = (mStar + 1) * (A * (lbl + 1) ^ b) := mfTapeFor_eq A b d
  have hmf_W : mfTapeFor A b d < W :=
    lt_of_le_of_lt (Nat.le_add_right _ _)
      (lt_of_le_of_lt (Nat.le_add_right _ _)
        (lt_of_le_of_lt (Nat.le_add_right _ _)
          (lt_of_le_of_lt (Nat.le_add_right _ _) hallW')))
  have hApow_W : A * (lbl + 1) ^ b < W := by
    have : A * (lbl + 1) ^ b ≤ (mStar + 1) * (A * (lbl + 1) ^ b) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [← hmf_eq] at this; exact lt_of_le_of_lt this hmf_W
  have hAW : A < W := by
    have h1 : A + 1 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by
      have h20 : 1 ≤ 20 ^ b := Nat.one_le_pow b 20 (by decide)
      have hmul : A + 1 ≤ (A + 1) * 20 ^ b := Nat.le_mul_of_pos_right _ h20
      omega
    have h2 : A + 1 ≤ WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
    omega
  have he15_pres : ∀ z, z = vN ∨ z = vM ∨ z = vU ∨ z = vMStar ∨ z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr →
      e15 z = e4 z := by
    intro z hz
    have hne : z ≠ vPow ∧ z ≠ vArg ∧ z ≠ vLbl ∧ z ≠ vClC ∧ z ≠ vClM ∧ z ≠ vLgN ∧ z ≠ vCur ∧ z ≠ vTmp := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hp15 z hne.1]; simp only [e14, Env.set_ne _ _ hne.2.1]
    have he13z : e13 z = e12 z := by dsimp only [e13]; split_ifs <;> simp [Env.set_ne _ _ hne.2.2.1]
    rw [he13z]; simp only [e12, Env.set_ne _ _ hne.2.1, e11, Env.set_ne _ _ hne.2.2.1]
    rw [hp10 z hne.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2]; simp only [e9, Env.set_ne _ _ hne.2.1]
    rw [hp8 z hne.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2]; simp only [e7, Env.set_ne _ _ hne.2.1]
    rw [hp6 z hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1]; simp only [e5, Env.set_ne _ _ hne.2.1]
  let e16 := e15.set vMfT (mfTapeFor A b d)
  have ha16 : Exec [] W (.setVar vMfT (.bin .mul (.bin .add (.var vMStar) (.lit 1)) (.bin .mul (.lit A) (.var vPow))))
      ⟨e15, hp, [], []⟩ ⟨e16, hp, [], []⟩ 1 := by
    have hmS15 : e15 vMStar = mStar := by rw [he15_pres vMStar (by simp)]; simp [e4]
    exact .setVar _ (by simp [evalExpr, evalBinOp, hmS15, hpow15, hmStarW, h1W,
      show mStar + 1 < W by omega, hAW, hpowF_W, hApow_W, ← hmf_eq, hmf_W])
  have hPartA : Exec [] W (computeMfParamsStmt A b) ⟨env, hp, [], []⟩ ⟨e16, hp, [], []⟩
      (2 + (2 + (2 + (1 + (1 + (k6 + (1 + (k8 + (1 + (k10 + (1 + (1 + (2 + (1 + (k15 + 1))))))))))))))) :=
    .seq ha1 (.seq ha2 (.seq ha3 (.seq ha4 (.seq ha5 (.seq ha6 (.seq ha7 (.seq ha8
      (.seq ha9 (.seq ha10 (.seq ha11 (.seq ha12 (.seq ha13 (.seq ha14 (.seq ha15 ha16))))))))))))))
  -- Part B: computeSubParamsStmt
  have he16_N : e16 vN = d.n := by simp [e16]; rw [he15_pres vN (by simp)]; simp [e4, he3_ne vN (by decide) (by decide), hN, hn_eq]
  have he16_M : e16 vM = d.m := by simp [e16]; rw [he15_pres vM (by simp)]; simp [e4, he3_ne vM (by decide) (by decide), hM, hm_eq]
  have he16_U : e16 vU = d.U := by simp [e16]; rw [he15_pres vU (by simp)]; simp [e4, he3_U]
  have he16_mS : e16 vMStar = mStar := by simp [e16]; rw [he15_pres vMStar (by simp)]; simp [e4]
  have hMbigW : d.Mbig < W := by have := hB_pow 3 (by decide); omega
  have hCstarW : d.Cstar < W := by have := hB_pow 2 (by decide); omega
  have hQpW : d.Qp < W := by have := hB_pow 3 (by decide); omega
  have hQfW : d.Qf < W := by have := hB_pow 2 (by decide); omega
  have hUsubW : d.Usub < W := by have := hB_pow 11 (by decide); omega
  have hsubRW : subRBound d.n d.m d.U < W :=
    lt_of_le_of_lt (Nat.le_add_left _ _)
      (lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hallW'))
  let e17 := e16.set vMbig d.Mbig
  have hb1 : Exec [] W (.setVar vMbig (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 2) (.var vM)) (.var vU)) (.var vU)) (.lit 2)))
      ⟨e16, hp, [], []⟩ ⟨e17, hp, [], []⟩ 1 := by
    have hmul_eq : 2 * d.m * d.U * d.U + 2 = d.Mbig := by unfold ExactMCData.Mbig; ring
    have h2mW : 2 * d.m < W := by omega
    have h2mU2W : 2 * d.m * d.U * d.U < W := by rw [← hmul_eq] at hMbigW; omega
    have h2mUW : 2 * d.m * d.U < W := by
      have hle : 2 * d.m * d.U ≤ 2 * d.m * d.U * d.U := Nat.le_mul_of_pos_right _ d.U_pos
      exact lt_of_le_of_lt hle h2mU2W
    exact .setVar _ (by simp [evalExpr, evalBinOp, he16_M, he16_U, h2W, hmW, hUW, h2mW, h2mUW,
      h2mU2W, hmul_eq, hMbigW])
  let e18 := e17.set vCstar d.Cstar
  have hb2 : Exec [] W (.setVar vCstar (.bin .add (.bin .mul (.bin .add (.bin .add (.bin .mul (.lit 2) (.var vM)) (.var vN)) (.lit 2)) (.var vU)) (.lit 2)))
      ⟨e17, hp, [], []⟩ ⟨e18, hp, [], []⟩ 1 := by
    have heq : (2 * d.m + d.n + 2) * d.U + 2 = d.Cstar := rfl
    exact .setVar _ (by simp [evalExpr, evalBinOp, e17, he16_M, he16_N, he16_U, h2W, hmW, hnW, hUW,
      show 2 * d.m < W by omega, show 2 * d.m + d.n < W by omega, show 2 * d.m + d.n + 2 < W by omega,
      show (2 * d.m + d.n + 2) * d.U < W by omega, heq, hCstarW])
  let e19 := e18.set vQp d.Qp
  have hb3 : Exec [] W (.setVar vQp (.bin .mul (.lit 64) (.bin .add (.bin .add (.bin .mul (.var vN) (.var vU)) (.bin .mul (.bin .mul (.lit 2) (.var vMStar)) (.var vCstar))) (.lit 1))))
      ⟨e18, hp, [], []⟩ ⟨e19, hp, [], []⟩ 1 := by
    have heq : 64 * (d.n * d.U + 2 * mStar * d.Cstar + 1) = d.Qp := rfl
    have h64W : 64 < W := by omega
    have h2mSC : 2 * mStar * d.Cstar < W := by
      have : 2 * mStar * d.Cstar ≤ d.Qp := by rw [← heq]; omega
      omega
    have hnUW : d.n * d.U < W := by
      have : d.n * d.U ≤ d.Qp := by rw [← heq]; omega
      omega
    exact .setVar _ (by simp [evalExpr, evalBinOp, e18, e17, he16_N, he16_U, he16_mS, h64W, h2W, h1W,
      hnW, hUW, hmStarW, hCstarW, hnUW, show 2 * mStar < W by omega, h2mSC,
      show d.n * d.U + 2 * mStar * d.Cstar < W by omega,
      show d.n * d.U + 2 * mStar * d.Cstar + 1 < W by omega, heq, hQpW])
  let e20 := e19.set vQf d.Qf
  have hb4 : Exec [] W (.setVar vQf (.bin .mul (.bin .mul (.lit 4) (.bin .add (.var vM) (.lit 2))) (.bin .add (.var vMStar) (.lit 1))))
      ⟨e19, hp, [], []⟩ ⟨e20, hp, [], []⟩ 1 := by
    have heq : 4 * (d.m + 2) * (mStar + 1) = d.Qf := rfl
    exact .setVar _ (by simp [evalExpr, evalBinOp, e19, e18, e17, he16_M, he16_mS, show 4 < W by omega,
      h2W, h1W, hmW, hmStarW, show d.m + 2 < W by omega, show 4 * (d.m + 2) < W by omega,
      show mStar + 1 < W by omega, heq, hQfW])
  let e21 := e20.set vUsub d.Usub
  have hb5 : Exec [] W (.setVar vUsub (.bin .mul (.bin .mul (.var vQp) (.var vQf))
      (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 3) (.var vMStar)) (.var vMbig)) (.var vCstar)) (.lit 16))))
      ⟨e20, hp, [], []⟩ ⟨e21, hp, [], []⟩ 1 := by
    have heq : d.Qp * d.Qf * (3 * mStar * d.Mbig * d.Cstar + 16) = d.Usub := rfl
    have hQpQf_pos : 1 ≤ d.Qp * d.Qf :=
      Nat.mul_pos (by unfold ExactMCData.Qp; exact Nat.mul_pos (by decide) (Nat.succ_pos _))
        (by unfold ExactMCData.Qf; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
    have hQpQf_W : d.Qp * d.Qf < W := by
      have hle : d.Qp * d.Qf ≤ d.Usub := by rw [← heq]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact lt_of_le_of_lt hle hUsubW
    have hmid_W : 3 * mStar * d.Mbig * d.Cstar + 16 < W := by
      have hle : 3 * mStar * d.Mbig * d.Cstar + 16 ≤ d.Usub := by rw [← heq]; exact Nat.le_mul_of_pos_left _ hQpQf_pos
      exact lt_of_le_of_lt hle hUsubW
    have h3mSMCs_W : 3 * mStar * d.Mbig * d.Cstar < W :=
      lt_of_le_of_lt (Nat.le_add_right _ 16) hmid_W
    have h3mSM_W : 3 * mStar * d.Mbig < W := by
      have hCs1 : 1 ≤ d.Cstar := by unfold ExactMCData.Cstar; exact Nat.le_add_left _ _
      have : 3 * mStar * d.Mbig ≤ 3 * mStar * d.Mbig * d.Cstar := Nat.le_mul_of_pos_right _ hCs1
      exact lt_of_le_of_lt this h3mSMCs_W
    exact .setVar _ (by simp [evalExpr, evalBinOp, e20, e19, e18, e17, he16_mS, hQpW, hQfW, hQpQf_W,
      show 3 < W by omega, show 16 < W by omega, hmStarW, hMbigW, hCstarW, show 3 * mStar < W by omega,
      h3mSM_W, h3mSMCs_W, hmid_W, heq, hUsubW])
  let e22 := e21.set vSubR (subRBound d.n d.m d.U)
  have hb6 : Exec [] W (.setVar vSubR (.bin .mul (.lit 2) (.bin .add (.bin .add (.bin .add (.lit 2) (.bin .add (.var vN) (.lit 1))) (.var vMStar)) (.var vUsub))))
      ⟨e21, hp, [], []⟩ ⟨e22, hp, [], []⟩ 1 := by
    have heq : 2 * (2 + (d.n + 1) + mStar + d.Usub) = subRBound d.n d.m d.U := by
      unfold subRBound ExactMCData.Usub ExactMCData.Qp ExactMCData.Qf ExactMCData.Mbig
        ExactMCData.Cstar ExactMCData.mStar; dsimp only [mStar]; simp only [sq, mul_assoc]
    exact .setVar _ (by simp [evalExpr, evalBinOp, e21, e20, e19, e18, e17, he16_N, he16_mS, h2W, h1W,
      hnW, hmStarW, hUsubW, show d.n + 1 < W by omega, show 2 + (d.n + 1) < W by omega,
      show 2 + (d.n + 1) + mStar < W by omega, show 2 + (d.n + 1) + mStar + d.Usub < W by omega,
      heq, hsubRW])
  obtain ⟨e23, k23, hb7, hk23, hclR23, hp23⟩ := computeClog2'_exec (procs := []) (W := W)
    (xV := vSubR) (resV := vClR) (curV := vCur) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (x := subRBound d.n d.m d.U) (st := ⟨e22, hp, [], []⟩) h2W (by simp [e22]) hsubRW
    (by have := hB_pow 1 (by decide); rw [pow_one] at this; omega)
  let e24 := e23.set vArg (Nat.clog 2 (subRBound d.n d.m d.U) + 1)
  have hb8 : Exec [] W (.setVar vArg (.bin .add (.var vClR) (.lit 1))) ⟨e23, hp, [], []⟩ ⟨e24, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, hclR23, h1W, show Nat.clog 2 (subRBound d.n d.m d.U) < W by
      have := hB_pow 1 (by decide); rw [pow_one] at this; omega,
      show Nat.clog 2 (subRBound d.n d.m d.U) + 1 < W by
      have := hB_pow 1 (by decide); rw [pow_one] at this; omega])
  have hpowR_W : (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape < W := by
    have h1 : (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape ≤ (50 * B) ^ d_tape :=
      Nat.pow_le_pow_left hclRB d_tape
    rw [mul_pow] at h1
    have h2 : B ^ d_tape ≤ B ^ max 14 (max b d_tape + 6) := pow_le_pow_max hB1 (by omega)
    have hlt : 50 ^ d_tape * B ^ max 14 (max b d_tape + 6) < WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]
      have hpos : 1 ≤ B ^ max 14 (max b d_tape + 6) := Nat.pow_pos hB1
      have hc : 50 ^ d_tape + 1 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by
        have : 1 * 50 ^ d_tape ≤ (C_tape + 1) * 50 ^ d_tape := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        omega
      have hlt1 : 50 ^ d_tape * B ^ max 14 (max b d_tape + 6) <
          (50 ^ d_tape + 1) * B ^ max 14 (max b d_tape + 6) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_right _ hc)
    exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_left _ h2)) (lt_of_lt_of_le hlt hW)
  obtain ⟨e25, k25, hb9, hk25, hpow25, hp25⟩ := computePowConst_exec (procs := []) (W := W)
    (baseV := vArg) (resV := vPow) (by decide) d_tape
    (b := Nat.clog 2 (subRBound d.n d.m d.U) + 1) (st := ⟨e24, hp, [], []⟩)
    h1W (by simp [e24])
    (by have := hB_pow 1 (by decide); rw [pow_one] at this; omega) hpowR_W
  have he25_pres : ∀ z, z = vN ∨ z = vM ∨ z = vU ∨ z = vMbig ∨ z = vMfT ∨ z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr →
      e25 z = e22 z := by
    intro z hz
    have hne : z ≠ vPow ∧ z ≠ vArg ∧ z ≠ vClR ∧ z ≠ vCur ∧ z ≠ vTmp := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hp25 z hne.1]; simp only [e24, Env.set_ne _ _ hne.2.1]
    rw [hp23 z hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2]
  have he25_N : e25 vN = d.n := by rw [he25_pres vN (by simp)]; simp [e22, e21, e20, e19, e18, e17, he16_N]
  have he25_M : e25 vM = d.m := by rw [he25_pres vM (by simp)]; simp [e22, e21, e20, e19, e18, e17, he16_M]
  let e26 := e25.set vArg (27 * d.n + 12 * d.m + 6)
  have hb10 : Exec [] W (.setVar vArg (.bin .add (.bin .add (.bin .mul (.lit 27) (.var vN)) (.bin .mul (.lit 12) (.var vM))) (.lit 6)))
      ⟨e25, hp, [], []⟩ ⟨e26, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, he25_N, he25_M, hnW, hmW,
      show 27 < W by omega, show 12 < W by omega, show 6 < W by omega,
      show 27 * d.n < W by have := hB_pow 1 (by decide); rw [pow_one] at this; omega,
      show 12 * d.m < W by have := hB_pow 1 (by decide); rw [pow_one] at this; omega,
      show 27 * d.n + 12 * d.m < W by have := hB_pow 1 (by decide); rw [pow_one] at this; omega,
      show 27 * d.n + 12 * d.m + 6 < W by have := hB_pow 1 (by decide); rw [pow_one] at this; omega])
  have hsubT_eq : subTapeFor C_tape d_tape d.n d.m d.U =
      C_tape * (27 * d.n + 12 * d.m + 6) * (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape := by
    unfold subTapeFor; rw [subSizeBound_eq]
  have hsubT_W : subTapeFor C_tape d_tape d.n d.m d.U < W := by
    have hb1 : 1 ≤ d.boostRounds := by unfold ExactMCData.boostRounds; omega
    have hle : subTapeFor C_tape d_tape d.n d.m d.U ≤ d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U :=
      Nat.le_mul_of_pos_left _ hb1
    exact lt_of_le_of_lt (hle.trans (Nat.le_add_left _ _))
      (lt_of_le_of_lt (Nat.le_add_right _ _)
        (lt_of_le_of_lt (Nat.le_add_right _ _)
          (lt_of_le_of_lt (Nat.le_add_right _ _) hallW')))
  have hCT_W : C_tape < W := by
    have h1 : C_tape + 1 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by
      have h50 : 1 ≤ 50 ^ d_tape := Nat.one_le_pow d_tape 50 (by decide)
      have hmul : C_tape + 1 ≤ (C_tape + 1) * 50 ^ d_tape := Nat.le_mul_of_pos_right _ h50
      omega
    have h2 : C_tape + 1 ≤ WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]; exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hB1))
    omega
  have hCTsz_W : C_tape * (27 * d.n + 12 * d.m + 6) < W := by
    have hpow1 : 1 ≤ (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have : C_tape * (27 * d.n + 12 * d.m + 6) ≤ subTapeFor C_tape d_tape d.n d.m d.U := by
      rw [hsubT_eq]; exact Nat.le_mul_of_pos_right _ hpow1
    omega
  let e27 := e26.set vSubT (subTapeFor C_tape d_tape d.n d.m d.U)
  have hb11 : Exec [] W (.setVar vSubT (.bin .mul (.bin .mul (.lit C_tape) (.var vArg)) (.var vPow)))
      ⟨e26, hp, [], []⟩ ⟨e27, hp, [], []⟩ 1 := by
    have hpow26 : e26 vPow = (Nat.clog 2 (subRBound d.n d.m d.U) + 1) ^ d_tape := by simp [e26, hpow25]
    have harg26 : e26 vArg = 27 * d.n + 12 * d.m + 6 := rfl
    exact .setVar _ (by simp [evalExpr, evalBinOp, harg26, hpow26, hCT_W, hCTsz_W, hpowR_W,
      show 27 * d.n + 12 * d.m + 6 < W by have := hB_pow 1 (by decide); rw [pow_one] at this; omega,
      ← hsubT_eq, hsubT_W])
  have hPartB : Exec [] W (computeSubParamsStmt C_tape d_tape) ⟨e16, hp, [], []⟩ ⟨e27, hp, [], []⟩
      (1 + (1 + (1 + (1 + (1 + (1 + (k23 + (1 + (k25 + (1 + 1)))))))))) :=
    .seq hb1 (.seq hb2 (.seq hb3 (.seq hb4 (.seq hb5 (.seq hb6 (.seq hb7 (.seq hb8 (.seq hb9 (.seq hb10 hb11)))))))))
  -- Part C: computeBoostParamsStmt
  have he27_N : e27 vN = d.n := by simp [e27, e26, he25_N]
  have he27_M : e27 vM = d.m := by simp [e27, e26, he25_M]
  have he27_U : e27 vU = d.U := by simp [e27, e26]; rw [he25_pres vU (by simp)]; simp [e22, e21, e20, e19, e18, e17, he16_U]
  have he27_Mbig : e27 vMbig = d.Mbig := by simp [e27, e26]; rw [he25_pres vMbig (by simp)]; simp [e22, e21, e20, e19, e18, e17]
  have he27_mfT : e27 vMfT = mfTapeFor A b d := by simp [e27, e26]; rw [he25_pres vMfT (by simp)]; simp [e22, e21, e20, e19, e18, e17, e16]
  have hrbArg_W : 64 * (d.m + d.n + 1) * (d.Mbig + 1) < W := by
    have h1 : 64 * (d.m + d.n + 1) * (d.Mbig + 1) ≤ 2 ^ d.roundBits := ExactMCData.two_pow_roundBits_ge d
    omega
  let e28 := e27.set vArg (64 * (d.m + d.n + 1) * (d.Mbig + 1))
  have hc1 : Exec [] W (.setVar vArg (.bin .mul (.bin .mul (.lit 64) (.bin .add (.bin .add (.var vM) (.var vN)) (.lit 1))) (.bin .add (.var vMbig) (.lit 1))))
      ⟨e27, hp, [], []⟩ ⟨e28, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, he27_M, he27_N, he27_Mbig, hmW, hnW, hMbigW, h1W,
      show 64 < W by omega, show d.m + d.n < W by omega, show d.m + d.n + 1 < W by omega,
      show 64 * (d.m + d.n + 1) < W by linarith only [hnB, hmB, hB_le14, hW_big, hB14],
      show d.Mbig + 1 < W by have := hB_pow 3 (by decide); omega, hrbArg_W])
  have hrb_le_2p : d.roundBits < 2 ^ d.roundBits := Nat.lt_two_pow_self
  obtain ⟨e29, k29, hc2, hk29, hrb29, hp29⟩ := computeClog2'_exec (procs := []) (W := W)
    (xV := vArg) (resV := vRoundB) (curV := vCur) (tmpV := vTmp) (by decide) (by decide) (by decide)
    (x := 64 * (d.m + d.n + 1) * (d.Mbig + 1)) (st := ⟨e28, hp, [], []⟩) h2W (by simp [e28]) hrbArg_W
    (by change d.roundBits + 2 < W; omega)
  change e29 vRoundB = d.roundBits at hrb29
  -- Doubling loop computing `2 ^ d.roundBits`
  let e30 := e29.set vPow2B 1
  let e31 := e30.set vIdx 0
  have hc3 : Exec [] W (.setVar vPow2B (.lit 1)) ⟨e29, hp, [], []⟩ ⟨e30, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, h1W])
  have hc4 : Exec [] W (.setVar vIdx (.lit 0)) ⟨e30, hp, [], []⟩ ⟨e31, hp, [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hPowLoop : ∀ (i : ℕ) (ev : Env),
      i ≤ d.roundBits → ev vRoundB = d.roundBits → ev vIdx = i → ev vPow2B = 2 ^ i →
      ∃ ev' k',
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vRoundB))
          (.seq (.setVar vPow2B (.bin .add (.var vPow2B) (.var vPow2B)))
            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))
          ⟨ev, hp, [], []⟩ ⟨ev', hp, [], []⟩ k' ∧
        k' = 3 * (d.roundBits - i) + 1 ∧
        ev' vPow2B = 2 ^ d.roundBits ∧
        (∀ z, z ≠ vPow2B → z ≠ vIdx → ev' z = ev z) := by
    intro i
    induction hrem : d.roundBits - i generalizing i with
    | zero =>
      intro ev hi hrb' hie hp2
      have hi' : i = d.roundBits := by omega
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hrb', hi', show d.roundBits < W by omega, h1W]),
        by simp, by rw [hp2, hi'], fun _ _ _ => rfl⟩
    | succ r ih =>
      intro ev hi hrb' hie hp2
      have hi_lt : i < d.roundBits := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vRoundB)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hrb', show i < W by omega, show d.roundBits < W by omega, h1W, hi_lt]
      have h2i_W : 2 ^ i < W := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (le_of_lt hi_lt)) (by omega)
      have h2i1_W : 2 ^ i + 2 ^ i < W := by
        have : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
        rw [this]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hi_lt) (by omega)
      let ev1 := ev.set vPow2B (2 ^ i + 2 ^ i)
      let ev2 := ev1.set vIdx (i + 1)
      have hs1 : Exec [] W (.setVar vPow2B (.bin .add (.var vPow2B) (.var vPow2B)))
          ⟨ev, hp, [], []⟩ ⟨ev1, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hp2, h2i_W, h2i1_W])
      have hs2 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨ev1, hp, [], []⟩ ⟨ev2, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, ev1, hie, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hp2', hpres⟩ := ih (i + 1) (by omega) ev2 (by omega)
        (by simp [ev2, ev1, hrb']) (by simp [ev2])
        (by simp only [ev2, Env.set_ne _ _ (by decide : vPow2B ≠ vIdx), ev1, Env.set_self, pow_succ]; omega)
      refine ⟨ev', 1 + (1 + 1) + k', .whileTrue hcond (by decide) (.seq hs1 hs2) hrec,
        by omega, hp2', fun z hz1 hz2 => ?_⟩
      rw [hpres z hz1 hz2]; simp [ev2, ev1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  obtain ⟨e32, k32, hc5, hk32, hp2_32, hp32⟩ := hPowLoop 0 e31 (Nat.zero_le _)
    (by simp [e31, e30, hrb29]) (by simp [e31]) (by simp [e31, e30])
  have he32_pres : ∀ z, z = vN ∨ z = vM ∨ z = vU ∨ z = vRoundB ∨ z = vMfT ∨ z = vSubT ∨
      z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr → e32 z = e29 z := by
    intro z hz
    have hne : z ≠ vPow2B ∧ z ≠ vIdx := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hp32 z hne.1 hne.2]; simp [e31, e30, Env.set_ne _ _ hne.1, Env.set_ne _ _ hne.2]
  have he32_M : e32 vM = d.m := by rw [he32_pres vM (by simp), hp29 vM (by decide) (by decide) (by decide)]; simp [e28, he27_M]
  have he32_U : e32 vU = d.U := by rw [he32_pres vU (by simp), hp29 vU (by decide) (by decide) (by decide)]; simp [e28, he27_U]
  have h4mU2_W : 4 * d.m * d.U * d.U + 4 < W := by
    have : 4 * d.m * d.U * d.U + 4 = 2 * d.Mbig := by unfold ExactMCData.Mbig; ring
    have := hB_pow 3 (by decide)
    omega
  let e33 := e32.set vArg (4 * d.m * d.U ^ 2 + 4)
  have hc6 : Exec [] W (.setVar vArg (.bin .add (.bin .mul (.bin .mul (.bin .mul (.lit 4) (.var vM)) (.var vU)) (.var vU)) (.lit 4)))
      ⟨e32, hp, [], []⟩ ⟨e33, hp, [], []⟩ 1 := by
    have heq : 4 * d.m * d.U * d.U + 4 = 4 * d.m * d.U ^ 2 + 4 := by ring
    have h4mU2_W' : 4 * d.m * d.U * d.U < W := by omega
    have h4mUW : 4 * d.m * d.U < W := by
      have : 4 * d.m * d.U ≤ 4 * d.m * d.U * d.U := Nat.le_mul_of_pos_right _ d.U_pos
      exact lt_of_le_of_lt this h4mU2_W'
    have h4mU2_sq : 4 * d.m * d.U ^ 2 + 4 < W := heq ▸ h4mU2_W
    exact .setVar _ (by simp [evalExpr, evalBinOp, he32_M, he32_U, show 4 < W by omega, hmW, hUW,
      show 4 * d.m < W by omega, h4mUW, h4mU2_W', h4mU2_W, heq, h4mU2_sq])
  obtain ⟨e34, k34, hc7, hk34, hbt34, hp34⟩ := computeLog2_exec (procs := []) (W := W)
    (xV := vArg) (resV := vBoostT) (curV := vCur) (by decide) (x := 4 * d.m * d.U ^ 2 + 4)
    (st := ⟨e33, hp, [], []⟩) h2W (by simp [e33]) (by rw [show 4 * d.m * d.U ^ 2 + 4 = 4 * d.m * d.U * d.U + 4 by ring]; exact h4mU2_W)
    (by have : Nat.log 2 (4 * d.m * d.U ^ 2 + 4) ≤ d.boostRounds := by unfold ExactMCData.boostRounds; omega
        omega)
  let e35 := e34.set vBoostT d.boostRounds
  have hc8 : Exec [] W (.setVar vBoostT (.bin .add (.bin .mul (.lit 2) (.var vBoostT)) (.lit 4)))
      ⟨e34, hp, [], []⟩ ⟨e35, hp, [], []⟩ 1 := by
    have heq : 2 * Nat.log 2 (4 * d.m * d.U ^ 2 + 4) + 4 = d.boostRounds := rfl
    have hbtW : d.boostRounds < W := by omega
    exact .setVar _ (by simp [evalExpr, evalBinOp, hbt34, h2W, show 4 < W by omega,
      show Nat.log 2 (4 * d.m * d.U ^ 2 + 4) < W by omega,
      show 2 * Nat.log 2 (4 * d.m * d.U ^ 2 + 4) < W by omega, heq, hbtW])
  have he35_mfT : e35 vMfT = mfTapeFor A b d := by
    simp [e35]; rw [hp34 vMfT (by decide) (by decide)]; simp [e33]
    rw [he32_pres vMfT (by simp), hp29 vMfT (by decide) (by decide) (by decide)]; simp [e28, he27_mfT]
  have he35_subT : e35 vSubT = subTapeFor C_tape d_tape d.n d.m d.U := by
    simp [e35]; rw [hp34 vSubT (by decide) (by decide)]; simp [e33]
    rw [he32_pres vSubT (by simp), hp29 vSubT (by decide) (by decide) (by decide)]; simp [e28, e27]
  let e36 := e35.set vR (totalTapeFor A b C_tape d_tape d)
  have hc9 : Exec [] W (.setVar vR (.bin .add (.var vMfT) (.bin .mul (.var vBoostT) (.var vSubT))))
      ⟨e35, hp, [], []⟩ ⟨e36, hp, [], []⟩ 1 := by
    have he35_bt : e35 vBoostT = d.boostRounds := rfl
    have htotW : totalTapeFor A b C_tape d_tape d < W := by unfold totalTapeFor; omega
    exact .setVar _ (by simp [evalExpr, evalBinOp, he35_mfT, he35_subT, he35_bt, hmf_W,
      show d.boostRounds < W by omega, hsubT_W,
      show d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U < W by omega,
      ← show totalTapeFor A b C_tape d_tape d = mfTapeFor A b d + d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U from rfl,
      htotW])
  have hPartC : Exec [] W computeBoostParamsStmt ⟨e27, hp, [], []⟩ ⟨e36, hp, [], []⟩
      (1 + (k29 + (1 + (1 + (k32 + (1 + (k34 + (1 + 1)))))))) :=
    .seq hc1 (.seq hc2 (.seq hc3 (.seq hc4 (.seq hc5 (.seq hc6 (.seq hc7 (.seq hc8 hc9)))))))
  -- Step-count bound in terms of `Nat.log 2 B + 1`
  have hlogB1 : 1 ≤ Nat.log 2 B + 1 := Nat.succ_pos _
  have hlg_n2 : Nat.log 2 (d.n + 2) ≤ Nat.log 2 B + 1 := by
    have : d.n + 2 ≤ 2 * B := by omega
    calc Nat.log 2 (d.n + 2) ≤ Nat.log 2 (2 * B) := Nat.log_mono_right this
      _ = Nat.log 2 B + 1 := by rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hcl_mS : Nat.clog 2 (3 * mStar + 4) ≤ Nat.log 2 B + 5 := by
    have h1 : 3 * mStar + 4 ≤ 16 * B := by omega
    have h2 : 16 * B < 2 ^ (Nat.log 2 B + 5) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      rw [show Nat.log 2 B + 5 = (Nat.log 2 B + 1) + 4 by omega, pow_add]; omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h1.trans h2.le)
  have hcl_f : Nat.clog 2 (maxFeas + 3) ≤ Nat.log 2 B + 3 := by
    have h1 : maxFeas + 3 ≤ 4 * B := by omega
    have h2 : 4 * B < 2 ^ (Nat.log 2 B + 3) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      rw [show Nat.log 2 B + 3 = (Nat.log 2 B + 1) + 2 by omega, pow_add]; omega
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h1.trans h2.le)
  have hcl_R : Nat.clog 2 (subRBound d.n d.m d.U) ≤ 11 * (Nat.log 2 B + 1) + 25 := by
    have h1 : subRBound d.n d.m d.U < 2 ^ (25 + 11 * (Nat.log 2 B + 1)) := by
      have hB_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hpow11 : B ^ 11 < (2 ^ (Nat.log 2 B + 1)) ^ 11 := Nat.pow_lt_pow_left hB_lt (by decide)
      rw [← pow_mul] at hpow11
      calc subRBound d.n d.m d.U ≤ 30000000 * B ^ 11 := hsubRB
        _ < 2 ^ 25 * 2 ^ ((Nat.log 2 B + 1) * 11) := Nat.mul_lt_mul_of_lt_of_lt (by decide) hpow11
        _ = 2 ^ (25 + 11 * (Nat.log 2 B + 1)) := by rw [← pow_add, mul_comm 11]
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h1.le; omega
  have hcl_rb : d.roundBits ≤ 4 * (Nat.log 2 B + 1) + 11 := by
    have h1 : 2 ^ d.roundBits ≤ 2048 * B ^ 4 := hpow2B
    have hlt : 2048 * B ^ 4 < 2 ^ (11 + 4 * (Nat.log 2 B + 1)) := by
      have hB_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hpow4 : B ^ 4 < (2 ^ (Nat.log 2 B + 1)) ^ 4 := Nat.pow_lt_pow_left hB_lt (by decide)
      rw [← pow_mul] at hpow4
      calc 2048 * B ^ 4 = 2 ^ 11 * B ^ 4 := by ring
        _ < 2 ^ 11 * 2 ^ ((Nat.log 2 B + 1) * 4) := Nat.mul_lt_mul_of_pos_left hpow4 (by decide)
        _ = 2 ^ (11 + 4 * (Nat.log 2 B + 1)) := by rw [← pow_add, mul_comm 4]
    have hlt2 : 2 ^ d.roundBits < 2 ^ (11 + 4 * (Nat.log 2 B + 1)) := lt_of_le_of_lt h1 hlt
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2; omega
  have hlg_bt : Nat.log 2 (4 * d.m * d.U ^ 2 + 4) ≤ 3 * (Nat.log 2 B + 1) + 3 := by
    have harg : 4 * d.m * d.U ^ 2 + 4 ≤ 8 * B ^ 3 := by
      have h1 : d.m * d.U ^ 2 ≤ B ^ 3 := by
        have := Nat.mul_le_mul hmB (Nat.pow_le_pow_left hU_B 2); rwa [show B * B ^ 2 = B ^ 3 by ring] at this
      have h4m : 4 * d.m * d.U ^ 2 = 4 * (d.m * d.U ^ 2) := by ring
      have hB3 : 1 ≤ B ^ 3 := Nat.pow_pos hB1
      rw [h4m]; omega
    have hlt : 4 * d.m * d.U ^ 2 + 4 < 2 ^ (3 + 3 * (Nat.log 2 B + 1)) := by
      have hB_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
      have hpow3 : B ^ 3 < (2 ^ (Nat.log 2 B + 1)) ^ 3 := Nat.pow_lt_pow_left hB_lt (by decide)
      rw [← pow_mul] at hpow3
      calc 4 * d.m * d.U ^ 2 + 4 ≤ 8 * B ^ 3 := harg
        _ < 2 ^ 3 * 2 ^ ((Nat.log 2 B + 1) * 3) := Nat.mul_lt_mul_of_pos_left hpow3 (by decide)
        _ = 2 ^ (3 + 3 * (Nat.log 2 B + 1)) := by rw [← pow_add, mul_comm 3]
    have := Nat.log_lt_of_lt_pow (by omega : 4 * d.m * d.U ^ 2 + 4 ≠ 0) hlt; omega
  have hbd_le : b + d_tape ≤ (2 * b + 2 * d_tape) * (Nat.log 2 B + 1) :=
    (by omega : b + d_tape ≤ 2 * b + 2 * d_tape).trans (Nat.le_mul_of_pos_right _ hlogB1)
  have hmul_dist : (200 + 2 * b + 2 * d_tape) * (Nat.log 2 B + 1) =
      200 * (Nat.log 2 B + 1) + (2 * b + 2 * d_tape) * (Nat.log 2 B + 1) := by ring
  refine ⟨e36, _, .seq hPartA (.seq hPartB hPartC), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.sub_zero] at hk32
    change k29 ≤ 3 * d.roundBits + 6 at hk29
    change _ ≤ (200 + 2 * b + 2 * d_tape) * (Nat.log 2 B + 1) + 200
    rw [hmul_dist]; omega
  · simp [e36, e35]; rw [hp34 vU (by decide) (by decide)]; simp [e33, he32_U]
  · simp [e36, e35]; rw [hp34 vRoundB (by decide) (by decide)]; simp [e33]
    rw [he32_pres vRoundB (by simp), hrb29]
  · simp [e36, e35]; rw [hp34 vPow2B (by decide) (by decide)]; simp [e33, hp2_32]
  · simp [e36, e35]
  · simp [e36, he35_mfT]
  · simp [e36, he35_subT]
  · simp [e36]
  · intro z hz
    have hne : z ≠ vR ∧ z ≠ vBoostT ∧ z ≠ vArg ∧ z ≠ vCur ∧ z ≠ vRoundB ∧ z ≠ vTmp ∧
        z ≠ vSubT ∧ z ≠ vSubR ∧ z ≠ vUsub ∧ z ≠ vQf ∧ z ≠ vQp ∧ z ≠ vCstar ∧ z ≠ vMbig ∧
        z ≠ vMfT ∧ z ≠ vMStar ∧ z ≠ vMaxFeas ∧ z ≠ vU := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hz1 : z = vN ∨ z = vM ∨ z = vU ∨ z = vRoundB ∨ z = vMfT ∨ z = vSubT ∨
        z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hz2 : z = vN ∨ z = vM ∨ z = vU ∨ z = vMbig ∨ z = vMfT ∨ z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hz3 : z = vN ∨ z = vM ∨ z = vU ∨ z = vMStar ∨ z = vEpArr ∨ z = vCapArr ∨ z = vCostArr ∨ z = vDemArr := by
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [e36, Env.set_ne _ _ hne.1, e35, Env.set_ne _ _ hne.2.1]
    rw [hp34 z hne.2.1 hne.2.2.2.1]; simp only [e33, Env.set_ne _ _ hne.2.2.1]
    rw [he32_pres z hz1, hp29 z hne.2.2.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1]
    simp only [e28, Env.set_ne _ _ hne.2.2.1, e27, Env.set_ne _ _ hne.2.2.2.2.2.2.1,
      e26, Env.set_ne _ _ hne.2.2.1]
    rw [he25_pres z hz2]
    simp only [e22, Env.set_ne _ _ hne.2.2.2.2.2.2.2.1, e21, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.1,
      e20, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.1, e19, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.2.1,
      e18, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.2.2.1, e17, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e16, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [he15_pres z hz3]
    simp only [e4, Env.set_ne _ _ hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact he3_ne z hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 800000 in
-- Multi-loop emission proof for `emitValidStmt`
private theorem emitValidStmt_exec (A b C_tape d_tape : ℕ)
    {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ)
    {W : ℕ} {env : Env}
    (hW : WPre A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ ≤ W)
    (hN : env vN = n) (hM : env vM = m)
    (hEpA : env vEpArr = 0) (hCapA : env vCapArr = 1)
    (hCostA : env vCostArr = 2) (hDemA : env vDemArr = 3)
    (hU : env vU = (mkExactMCData G cap cost dem hE).U)
    (hRB : env vRoundB = (mkExactMCData G cap cost dem hE).roundBits)
    (hP2 : env vPow2B = 2 ^ (mkExactMCData G cap cost dem hE).roundBits)
    (hBT : env vBoostT = (mkExactMCData G cap cost dem hE).boostRounds)
    (hMf : env vMfT = mfTapeFor A b (mkExactMCData G cap cost dem hE))
    (hSub : env vSubT = subTapeFor C_tape d_tape n m (mkExactMCData G cap cost dem hE).U)
    (hR : env vR = totalTapeFor A b C_tape d_tape (mkExactMCData G cap cost dem hE)) :
    let x : PubInput := ⟨n, m, G, cap, cost, dem⟩
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
    let demFlat := (List.ofFn fun v : Fin n =>
      [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
    let hp : FullHeap := [epFlat.toArray, capList.toArray, costFlat.toArray, demFlat.toArray]
    ∃ env' k,
      Exec [] W emitValidStmt ⟨env, hp, [], []⟩
        ⟨env', hp, [], Code.encode (Value := ℕ)
          (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x))⟩ k ∧
      k ≤ 20 * (n + m + 1) := by
  set x : PubInput := ⟨n, m, G, cap, cost, dem⟩
  set d := mkExactMCData G cap cost dem hE
  set B := inputMetric x + 2
  have hB1 : 1 ≤ B := by omega
  obtain ⟨hnB, hmB, hU_B, _, _, _, _, _, _, _, _, _, _, hpow2B, hboostB, hallW⟩ :=
    param_bounds_WPre A b C_tape d_tape x hV hE
  change n ≤ B at hnB; change m ≤ B at hmB; change d.U ≤ B at hU_B
  change 2 ^ d.roundBits ≤ 2048 * B ^ 4 at hpow2B; change d.boostRounds ≤ 12 * B at hboostB
  have hallW' : mfTapeFor A b d + d.boostRounds * subTapeFor C_tape d_tape d.n d.m d.U +
      subRBound d.n d.m d.U + 2 ^ d.roundBits + 100 < W := lt_of_lt_of_le hallW hW
  have hW_big : 1000000000 * B ^ 14 ≤ W := by
    have hE14 : B ^ 14 ≤ B ^ max 14 (max b d_tape + 6) := pow_le_pow_max hB1 (le_max_left _ _)
    have h1 : 1000000000 * B ^ 14 ≤ WPre A b C_tape d_tape x := by
      unfold WPre; dsimp only [B]
      exact Nat.mul_le_mul (by omega) hE14
    exact h1.trans hW
  have hB_le : B ≤ B ^ 14 := by simpa only [pow_one] using pow_le_pow_max hB1 (by decide : 1 ≤ 14)
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have hRW : totalTapeFor A b C_tape d_tape d < W := by unfold totalTapeFor; omega
  have hmfW : mfTapeFor A b d < W := by omega
  have hsubW : subTapeFor C_tape d_tape n m d.U < W := by
    have hb1 : 1 ≤ d.boostRounds := by unfold ExactMCData.boostRounds; omega
    have hle : subTapeFor C_tape d_tape n m d.U ≤ d.boostRounds * subTapeFor C_tape d_tape n m d.U :=
      Nat.le_mul_of_pos_left _ hb1
    exact lt_of_le_of_lt (hle.trans (Nat.le_add_left _ _))
      (lt_of_le_of_lt (Nat.le_add_right _ _)
        (lt_of_le_of_lt (Nat.le_add_right _ _)
          (lt_of_le_of_lt (Nat.le_add_right _ _) hallW')))
  have hrbW : d.roundBits < W := lt_of_lt_of_le Nat.lt_two_pow_self (by omega)
  have hp2W : 2 ^ d.roundBits < W := by omega
  have hbtW : d.boostRounds < W := by omega
  have hUW : d.U < W := by omega
  have hnW : n < W := by omega
  have hmW : m < W := by omega
  set epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  set capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  set costFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten
  set demFlat := (List.ofFn fun v : Fin n =>
    [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten
  set hp : FullHeap := [epFlat.toArray, capList.toArray, costFlat.toArray, demFlat.toArray]
  have hsort := sort_edgeSet_eq_finRange hE
  have hep_eq : epFlat = ((List.finRange m).map fun e : Fin m =>
      [(d.tail e).val, (d.head e).val]).flatten := by
    dsimp only [epFlat]; rw [hsort, List.map_map]; rfl
  have hep_len : epFlat.length = 2 * m := by
    rw [hep_eq, flatPairs_len (fun e : Fin m => ((d.tail e).val, (d.head e).val))]; simp
  have hep_get : ∀ i (hi : i < m),
      epFlat[2 * i]'(by omega) = (d.tail ⟨i, hi⟩).val ∧
      epFlat[2 * i + 1]'(by omega) = (d.head ⟨i, hi⟩).val := by
    intro i hi
    have h := flatPairs_get (fun e : Fin m => ((d.tail e).val, (d.head e).val)) (List.finRange m) i (by simp [hi])
    dsimp only at h; simp only [List.getElem_finRange] at h
    exact ⟨by simp only [hep_eq]; exact h.1, by simp only [hep_eq]; exact h.2⟩
  have hcap_len : capList.length = m := by simp [capList, hsort]
  have hcap_get : ∀ i (hi : i < m), capList[i]'(by omega) = d.cap ⟨i, hi⟩ := by
    intro i hi; simp [capList, hsort, d, mkExactMCData]
  have hcost_eq : costFlat = ((List.finRange m).map fun e : Fin m =>
      [if d.cost e < 0 then 1 else 0, (d.cost e).natAbs]).flatten := by
    dsimp only [costFlat]; rw [hsort, List.map_map]; rfl
  have hcost_len : costFlat.length = 2 * m := by
    rw [hcost_eq, flatPairs_len (fun e : Fin m => (if d.cost e < 0 then 1 else 0, (d.cost e).natAbs))]; simp
  have hcost_get : ∀ i (hi : i < m),
      costFlat[2 * i]'(by omega) = (if d.cost ⟨i, hi⟩ < 0 then 1 else 0) ∧
      costFlat[2 * i + 1]'(by omega) = (d.cost ⟨i, hi⟩).natAbs := by
    intro i hi
    have h := flatPairs_get (fun e : Fin m => (if d.cost e < 0 then 1 else 0, (d.cost e).natAbs))
      (List.finRange m) i (by simp [hi])
    dsimp only at h; simp only [List.getElem_finRange] at h
    exact ⟨by simp only [hcost_eq]; exact h.1, by simp only [hcost_eq]; exact h.2⟩
  have hdem_eq : demFlat = ((List.finRange n).map fun v : Fin n =>
      [if d.dem v < 0 then 1 else 0, (d.dem v).natAbs]).flatten := by
    dsimp only [demFlat]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [d, mkExactMCData]
  have hdem_len : demFlat.length = 2 * n := by
    rw [hdem_eq, flatPairs_len (fun v : Fin n => (if d.dem v < 0 then 1 else 0, (d.dem v).natAbs))]; simp
  have hdem_get : ∀ i (hi : i < n),
      demFlat[2 * i]'(by omega) = (if d.dem ⟨i, hi⟩ < 0 then 1 else 0) ∧
      demFlat[2 * i + 1]'(by omega) = (d.dem ⟨i, hi⟩).natAbs := by
    intro i hi
    have h := flatPairs_get (fun v : Fin n => (if d.dem v < 0 then 1 else 0, (d.dem v).natAbs))
      (List.finRange n) i (by simp [hi])
    dsimp only at h; simp only [List.getElem_finRange] at h
    exact ⟨by simp only [hdem_eq]; exact h.1, by simp only [hdem_eq]; exact h.2⟩
  have hparts_eq : ∀ z : ℤ,
      (if (if z < 0 then 1 else 0) = 0 then [z.natAbs, 0] else [0, z.natAbs]) =
        [(Engine.FixedGrid.integerParts z).1, (Engine.FixedGrid.integerParts z).2] := by
    intro z; unfold Engine.FixedGrid.integerParts
    by_cases hlt : z < 0
    · rw [if_pos hlt, if_neg (by decide), if_neg (by omega)]; simp; omega
    · rw [if_neg hlt, if_pos rfl, if_pos (by omega)]; simp; omega
  -- Header writes (13 writes)
  let hdr : List ℕ := [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits,
    2 ^ d.roundBits, d.boostRounds, mfTapeFor A b d, subTapeFor C_tape d_tape n m d.U, m]
  -- Emit edges loop
  let edgeWords (i : ℕ) (hi : i < m) : List ℕ :=
    [(d.tail ⟨i, hi⟩).val, (d.head ⟨i, hi⟩).val, d.cap ⟨i, hi⟩,
      (Engine.FixedGrid.integerParts (d.cost ⟨i, hi⟩)).1,
      (Engine.FixedGrid.integerParts (d.cost ⟨i, hi⟩)).2]
  let edgeFn : Fin m → List ℕ := fun e =>
    [(d.tail e).val, (d.head e).val, d.cap e,
      (Engine.FixedGrid.integerParts (d.cost e)).1,
      (Engine.FixedGrid.integerParts (d.cost e)).2]
  have hEdges : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ m → ev vM = m → ev vEpArr = 0 → ev vCapArr = 1 → ev vCostArr = 2 → ev vIdx = i →
      ∃ ev' k',
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
            (.seq (.load vTmp (.var vEpArr) (.var vArg))
              (.seq (.writeOut (.var vTmp))
                (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
                  (.seq (.load vTmp (.var vEpArr) (.var vArg))
                    (.seq (.writeOut (.var vTmp))
                      (.seq (.load vTmp (.var vCapArr) (.var vIdx))
                        (.seq (.writeOut (.var vTmp))
                          (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
                            (.seq (.load vTmp (.var vCostArr) (.var vArg))
                              (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
                                (.seq (.load vTmp2 (.var vCostArr) (.var vArg))
                                  (.seq (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
                                      (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
                                      (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
                                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))))))
          ⟨ev, hp, [], out⟩
          ⟨ev', hp, [], out ++ ((List.finRange m).drop i).flatMap edgeFn⟩ k' ∧
        k' = 17 * (m - i) + 1 ∧
        (∀ z, z ≠ vIdx → z ≠ vArg → z ≠ vTmp → z ≠ vTmp2 → ev' z = ev z) := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro ev out hi hMe _ _ _ hie
      have hi' : i = m := by omega
      have hd : (List.finRange m).drop i = [] :=
        List.drop_eq_nil_iff.mpr (by rw [List.length_finRange]; omega)
      rw [hd]; simp only [List.flatMap_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hMe, hi', hmW, h1W]), by simp, fun _ _ _ _ _ => rfl⟩
    | succ r ih =>
      intro ev out hi hMe hEpE hCapE hCostE hie
      have hi_lt : i < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hMe, show i < W by omega, hmW, h1W, hi_lt]
      have htW : (d.tail ⟨i, hi_lt⟩).val < W := lt_trans (d.tail ⟨i, hi_lt⟩).isLt hnW
      have hhW : (d.head ⟨i, hi_lt⟩).val < W := lt_trans (d.head ⟨i, hi_lt⟩).isLt hnW
      have hcvW : d.cap ⟨i, hi_lt⟩ < W := lt_of_le_of_lt (d.cap_le_U ⟨i, hi_lt⟩) hUW
      set cs := if d.cost ⟨i, hi_lt⟩ < 0 then 1 else 0
      set cm := (d.cost ⟨i, hi_lt⟩).natAbs
      have hcsW : cs < W := by dsimp only [cs]; split_ifs <;> omega
      have hcmW : cm < W := lt_of_le_of_lt (d.cost_abs_le_U ⟨i, hi_lt⟩) hUW
      let e1 := ev.set vArg (i + i)
      let e2 := e1.set vTmp (d.tail ⟨i, hi_lt⟩).val
      let e3 := e2.set vArg (i + i + 1)
      let e4 := e3.set vTmp (d.head ⟨i, hi_lt⟩).val
      let e5 := e4.set vTmp (d.cap ⟨i, hi_lt⟩)
      let e6 := e5.set vArg (i + i)
      let e7 := e6.set vTmp cs
      let e8 := e7.set vArg (i + i + 1)
      let e9 := e8.set vTmp2 cm
      let e10 := e9.set vIdx (i + 1)
      have s1 : Exec [] W (.setVar vArg (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, hp, [], out⟩ ⟨e1, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have s2 : Exec [] W (.load vTmp (.var vEpArr) (.var vArg)) ⟨e1, hp, [], out⟩ ⟨e2, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vEpArr) (idxE := .var vArg)
          (b := 0) (idx := 2 * i) (a := epFlat.toArray) ⟨e1, hp, [], out⟩
          (by simp [evalExpr, e1, hEpE, show 0 < W by omega])
          (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
          (by simp [hp]) (by simpa [hep_len] using show 2 * i < 2 * m by omega)
          (by change epFlat[2 * i]'(by omega) < W; rw [(hep_get i hi_lt).1]; exact htW)
        have hg : epFlat.toArray[2 * i]'(by simpa [hep_len] using show 2 * i < 2 * m by omega) = (d.tail ⟨i, hi_lt⟩).val := by
          change epFlat[2 * i]'(by omega) = _; exact (hep_get i hi_lt).1
        simpa [e2, hg] using h
      have s3 : Exec [] W (.writeOut (.var vTmp)) ⟨e2, hp, [], out⟩ ⟨e2, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e2, htW])
      have s4 : Exec [] W (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
          ⟨e2, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩ ⟨e3, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have s5 : Exec [] W (.load vTmp (.var vEpArr) (.var vArg))
          ⟨e3, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩ ⟨e4, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vEpArr) (idxE := .var vArg)
          (b := 0) (idx := 2 * i + 1) (a := epFlat.toArray) ⟨e3, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩
          (by simp [evalExpr, e3, e2, e1, hEpE, show 0 < W by omega])
          (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
          (by simp [hp]) (by simpa [hep_len] using show 2 * i + 1 < 2 * m by omega)
          (by change epFlat[2 * i + 1]'(by omega) < W; rw [(hep_get i hi_lt).2]; exact hhW)
        have hg : epFlat.toArray[2 * i + 1]'(by simpa [hep_len] using show 2 * i + 1 < 2 * m by omega) = (d.head ⟨i, hi_lt⟩).val := by
          change epFlat[2 * i + 1]'(by omega) = _; exact (hep_get i hi_lt).2
        simpa [e4, hg] using h
      have s6 : Exec [] W (.writeOut (.var vTmp))
          ⟨e4, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val]⟩
          ⟨e4, hp, [], out ++ [(d.tail ⟨i, hi_lt⟩).val] ++ [(d.head ⟨i, hi_lt⟩).val]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e4, hhW])
      let out2 := out ++ [(d.tail ⟨i, hi_lt⟩).val] ++ [(d.head ⟨i, hi_lt⟩).val]
      have s7 : Exec [] W (.load vTmp (.var vCapArr) (.var vIdx)) ⟨e4, hp, [], out2⟩ ⟨e5, hp, [], out2⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCapArr) (idxE := .var vIdx)
          (b := 1) (idx := i) (a := capList.toArray) ⟨e4, hp, [], out2⟩
          (by simp [evalExpr, e4, e3, e2, e1, hCapE, h1W])
          (by simp [evalExpr, e4, e3, e2, e1, hie, show i < W by omega])
          (by simp [hp]) (by simpa [hcap_len] using hi_lt)
          (by change capList[i]'(by omega) < W; rw [hcap_get i hi_lt]; exact hcvW)
        have hg : capList.toArray[i]'(by simpa [hcap_len] using hi_lt) = d.cap ⟨i, hi_lt⟩ := by
          change capList[i]'(by omega) = _; exact hcap_get i hi_lt
        simpa [e5, hg] using h
      have s8 : Exec [] W (.writeOut (.var vTmp)) ⟨e5, hp, [], out2⟩ ⟨e5, hp, [], out2 ++ [d.cap ⟨i, hi_lt⟩]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e5, hcvW])
      let out3 := out2 ++ [d.cap ⟨i, hi_lt⟩]
      have s9 : Exec [] W (.setVar vArg (.bin .add (.var vIdx) (.var vIdx))) ⟨e5, hp, [], out3⟩ ⟨e6, hp, [], out3⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1, hie, show i < W by omega, show i + i < W by omega])
      have s10 : Exec [] W (.load vTmp (.var vCostArr) (.var vArg)) ⟨e6, hp, [], out3⟩ ⟨e7, hp, [], out3⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCostArr) (idxE := .var vArg)
          (b := 2) (idx := 2 * i) (a := costFlat.toArray) ⟨e6, hp, [], out3⟩
          (by simp [evalExpr, e6, e5, e4, e3, e2, e1, hCostE, h2W])
          (by simp [evalExpr, e6, show i + i = 2 * i by omega, show 2 * i < W by omega])
          (by simp [hp]) (by simpa [hcost_len] using show 2 * i < 2 * m by omega)
          (by change costFlat[2 * i]'(by omega) < W; rw [(hcost_get i hi_lt).1]; exact hcsW)
        have hg : costFlat.toArray[2 * i]'(by simpa [hcost_len] using show 2 * i < 2 * m by omega) = cs := by
          change costFlat[2 * i]'(by omega) = _; exact (hcost_get i hi_lt).1
        simpa [e7, hg] using h
      have s11 : Exec [] W (.setVar vArg (.bin .add (.var vArg) (.lit 1))) ⟨e7, hp, [], out3⟩ ⟨e8, hp, [], out3⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e7, e6, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have s12 : Exec [] W (.load vTmp2 (.var vCostArr) (.var vArg)) ⟨e8, hp, [], out3⟩ ⟨e9, hp, [], out3⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp2) (blkE := .var vCostArr) (idxE := .var vArg)
          (b := 2) (idx := 2 * i + 1) (a := costFlat.toArray) ⟨e8, hp, [], out3⟩
          (by simp [evalExpr, e8, e7, e6, e5, e4, e3, e2, e1, hCostE, h2W])
          (by simp [evalExpr, e8, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
          (by simp [hp]) (by simpa [hcost_len] using show 2 * i + 1 < 2 * m by omega)
          (by change costFlat[2 * i + 1]'(by omega) < W; rw [(hcost_get i hi_lt).2]; exact hcmW)
        have hg : costFlat.toArray[2 * i + 1]'(by simpa [hcost_len] using show 2 * i + 1 < 2 * m by omega) = cm := by
          change costFlat[2 * i + 1]'(by omega) = _; exact (hcost_get i hi_lt).2
        simpa [e9, hg] using h
      let cpOut := [(Engine.FixedGrid.integerParts (d.cost ⟨i, hi_lt⟩)).1,
        (Engine.FixedGrid.integerParts (d.cost ⟨i, hi_lt⟩)).2]
      have s13 : Exec [] W (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
          (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
          (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
          ⟨e9, hp, [], out3⟩ ⟨e9, hp, [], out3 ++ cpOut⟩ 3 := by
        have hcp := hparts_eq (d.cost ⟨i, hi_lt⟩)
        by_cases hcs0 : cs = 0
        · have heq : [cm, 0] = cpOut := by simpa [cs, cm, cpOut, hcs0] using hcp
          rw [← heq, show out3 ++ [cm, 0] = out3 ++ [cm] ++ [0] by simp]
          exact .ifTrue (v := 1)
            (by simp [evalExpr, evalBinOp, e9, e8, e7, hcs0, show 0 < W by omega, h1W]) (by decide)
            (.seq (.writeOut _ (by simp [evalExpr, e9, hcmW]))
              (.writeOut _ (by simp [evalExpr, show 0 < W by omega])))
        · have heq : [0, cm] = cpOut := by simpa [cs, cm, cpOut, hcs0] using hcp
          rw [← heq, show out3 ++ [0, cm] = out3 ++ [0] ++ [cm] by simp]
          exact .ifFalse
            (by simp [evalExpr, evalBinOp, e9, e8, e7, hcs0, hcsW, show 0 < W by omega, h1W])
            (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
              (.writeOut _ (by simp [evalExpr, e9, hcmW])))
      have s14 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨e9, hp, [], out3 ++ cpOut⟩ ⟨e10, hp, [], out3 ++ cpOut⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e9, e8, e7, e6, e5, e4, e3, e2, e1, hie,
          show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) e10 (out3 ++ cpOut) (by omega)
        (by simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hMe])
        (by simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hEpE])
        (by simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hCapE])
        (by simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hCostE]) (by simp [e10])
      have hdrop : (List.finRange m).drop i = ⟨i, hi_lt⟩ :: (List.finRange m).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
      have houtEq : out3 ++ cpOut ++ ((List.finRange m).drop (i + 1)).flatMap edgeFn =
          out ++ ((List.finRange m).drop i).flatMap edgeFn := by
        rw [hdrop, List.flatMap_cons]; simp [out3, out2, cpOut, edgeFn, List.append_assoc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [houtEq] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide)
        (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8
          (.seq s9 (.seq s10 (.seq s11 (.seq s12 (.seq s13 s14))))))))))))) hrec,
        by omega, fun z h1' h2' h3' h4' => ?_⟩
      rw [hpres z h1' h2' h3' h4']
      simp [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
        Env.set_ne _ _ h3', Env.set_ne _ _ h4']
  -- Emit demands loop
  let demFn : Fin n → List ℕ := fun v =>
    [(Engine.FixedGrid.integerParts (d.dem v)).1,
     (Engine.FixedGrid.integerParts (d.dem v)).2]
  have hDems : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ n → ev vN = n → ev vDemArr = 3 → ev vIdx = i →
      ∃ ev' k',
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vN))
          (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
            (.seq (.load vTmp (.var vDemArr) (.var vArg))
              (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
                (.seq (.load vTmp2 (.var vDemArr) (.var vArg))
                  (.seq (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
                      (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
                      (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))
          ⟨ev, hp, [], out⟩
          ⟨ev', hp, [], out ++ ((List.finRange n).drop i).flatMap demFn⟩ k' ∧
        k' = 9 * (n - i) + 1 := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro ev out hi hNe _ hie
      have hi' : i = n := by omega
      have hd : (List.finRange n).drop i = [] :=
        List.drop_eq_nil_iff.mpr (by rw [List.length_finRange]; omega)
      rw [hd]; simp only [List.flatMap_nil, List.append_nil]
      exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', hnW, h1W]), by simp⟩
    | succ r ih =>
      intro ev out hi hNe hDemE hie
      have hi_lt : i < n := by omega
      have hcond : evalExpr W ev (.bin .less (.var vIdx) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, hnW, h1W, hi_lt]
      set ds := if d.dem ⟨i, hi_lt⟩ < 0 then 1 else 0
      set dm := (d.dem ⟨i, hi_lt⟩).natAbs
      have hdsW : ds < W := by dsimp only [ds]; split_ifs <;> omega
      have hdmW : dm < W := lt_of_le_of_lt (d.dem_abs_le_U ⟨i, hi_lt⟩) hUW
      let e1 := ev.set vArg (i + i)
      let e2 := e1.set vTmp ds
      let e3 := e2.set vArg (i + i + 1)
      let e4 := e3.set vTmp2 dm
      let e5 := e4.set vIdx (i + 1)
      have s1 : Exec [] W (.setVar vArg (.bin .add (.var vIdx) (.var vIdx))) ⟨ev, hp, [], out⟩ ⟨e1, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have s2 : Exec [] W (.load vTmp (.var vDemArr) (.var vArg)) ⟨e1, hp, [], out⟩ ⟨e2, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vDemArr) (idxE := .var vArg)
          (b := 3) (idx := 2 * i) (a := demFlat.toArray) ⟨e1, hp, [], out⟩
          (by simp [evalExpr, e1, hDemE, show 3 < W by omega])
          (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
          (by simp [hp]) (by simpa [hdem_len] using show 2 * i < 2 * n by omega)
          (by change demFlat[2 * i]'(by omega) < W; rw [(hdem_get i hi_lt).1]; exact hdsW)
        have hg : demFlat.toArray[2 * i]'(by simpa [hdem_len] using show 2 * i < 2 * n by omega) = ds := by
          change demFlat[2 * i]'(by omega) = _; exact (hdem_get i hi_lt).1
        simpa [e2, hg] using h
      have s3 : Exec [] W (.setVar vArg (.bin .add (.var vArg) (.lit 1))) ⟨e2, hp, [], out⟩ ⟨e3, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, show i + i < W by omega, h1W, show i + i + 1 < W by omega])
      have s4 : Exec [] W (.load vTmp2 (.var vDemArr) (.var vArg)) ⟨e3, hp, [], out⟩ ⟨e4, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp2) (blkE := .var vDemArr) (idxE := .var vArg)
          (b := 3) (idx := 2 * i + 1) (a := demFlat.toArray) ⟨e3, hp, [], out⟩
          (by simp [evalExpr, e3, e2, e1, hDemE, show 3 < W by omega])
          (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
          (by simp [hp]) (by simpa [hdem_len] using show 2 * i + 1 < 2 * n by omega)
          (by change demFlat[2 * i + 1]'(by omega) < W; rw [(hdem_get i hi_lt).2]; exact hdmW)
        have hg : demFlat.toArray[2 * i + 1]'(by simpa [hdem_len] using show 2 * i + 1 < 2 * n by omega) = dm := by
          change demFlat[2 * i + 1]'(by omega) = _; exact (hdem_get i hi_lt).2
        simpa [e4, hg] using h
      let dpOut := [(Engine.FixedGrid.integerParts (d.dem ⟨i, hi_lt⟩)).1,
        (Engine.FixedGrid.integerParts (d.dem ⟨i, hi_lt⟩)).2]
      have s5 : Exec [] W (.ifThenElse (.bin .eq (.var vTmp) (.lit 0))
          (.seq (.writeOut (.var vTmp2)) (.writeOut (.lit 0)))
          (.seq (.writeOut (.lit 0)) (.writeOut (.var vTmp2))))
          ⟨e4, hp, [], out⟩ ⟨e4, hp, [], out ++ dpOut⟩ 3 := by
        have hdp := hparts_eq (d.dem ⟨i, hi_lt⟩)
        by_cases hds0 : ds = 0
        · have heq : [dm, 0] = dpOut := by simpa [ds, dm, dpOut, hds0] using hdp
          rw [← heq, show out ++ [dm, 0] = out ++ [dm] ++ [0] by simp]
          exact .ifTrue (v := 1)
            (by simp [evalExpr, evalBinOp, e4, e3, e2, hds0, show 0 < W by omega, h1W]) (by decide)
            (.seq (.writeOut _ (by simp [evalExpr, e4, hdmW]))
              (.writeOut _ (by simp [evalExpr, show 0 < W by omega])))
        · have heq : [0, dm] = dpOut := by simpa [ds, dm, dpOut, hds0] using hdp
          rw [← heq, show out ++ [0, dm] = out ++ [0] ++ [dm] by simp]
          exact .ifFalse
            (by simp [evalExpr, evalBinOp, e4, e3, e2, hds0, hdsW, show 0 < W by omega, h1W])
            (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
              (.writeOut _ (by simp [evalExpr, e4, hdmW])))
      have s6 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨e4, hp, [], out ++ dpOut⟩ ⟨e5, hp, [], out ++ dpOut⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hie,
          show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) e5 (out ++ dpOut) (by omega)
        (by simp [e5, e4, e3, e2, e1, hNe]) (by simp [e5, e4, e3, e2, e1, hDemE]) (by simp [e5])
      have hdrop : (List.finRange n).drop i = ⟨i, hi_lt⟩ :: (List.finRange n).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi_lt])]; simp
      have houtEq : out ++ dpOut ++ ((List.finRange n).drop (i + 1)).flatMap demFn =
          out ++ ((List.finRange n).drop i).flatMap demFn := by
        rw [hdrop, List.flatMap_cons]; simp [dpOut, demFn, List.append_assoc]; exact ⟨rfl, rfl⟩
      rw [houtEq] at hrec
      exact ⟨ev', _, .whileTrue hcond (by decide) (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 s6))))) hrec, by omega⟩
  -- Chain header + edges + n + demands
  have hi0 : Exec [] W (.setVar vIdx (.lit 0)) ⟨env, hp, [], hdr⟩ ⟨env.set vIdx 0, hp, [], hdr⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨evE, kE, hEd, hkE, hpE⟩ := hEdges 0 (env.set vIdx 0) hdr (Nat.zero_le _)
    (by simp [hM]) (by simp [hEpA]) (by simp [hCapA]) (by simp [hCostA]) (by simp)
  have hwn : Exec [] W (.writeOut (.var vN))
      ⟨evE, hp, [], hdr ++ ((List.finRange m).drop 0).flatMap edgeFn⟩
      ⟨evE, hp, [], hdr ++ ((List.finRange m).drop 0).flatMap edgeFn ++ [n]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hpE vN (by decide) (by decide) (by decide) (by decide), hN, hnW])
  have hi0' : Exec [] W (.setVar vIdx (.lit 0))
      ⟨evE, hp, [], hdr ++ ((List.finRange m).drop 0).flatMap edgeFn ++ [n]⟩
      ⟨evE.set vIdx 0, hp, [], hdr ++ ((List.finRange m).drop 0).flatMap edgeFn ++ [n]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨evD, kD, hDm, hkD⟩ := hDems 0 (evE.set vIdx 0)
    (hdr ++ ((List.finRange m).drop 0).flatMap edgeFn ++ [n]) (Nat.zero_le _)
    (by simp [hpE vN (by decide) (by decide) (by decide) (by decide), hN])
    (by simp [hpE vDemArr (by decide) (by decide) (by decide) (by decide), hDemA]) (by simp)
  have hout_final :
      hdr ++ ((List.finRange m).drop 0).flatMap edgeFn ++
        [n] ++ ((List.finRange n).drop 0).flatMap demFn =
      Code.encode (Value := ℕ)
        (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x)) := by
    have hval : isValidInput x = true := by simp [isValidInput, x, hV, hE]
    have ht_eq : tapeLenOf A b C_tape d_tape x = totalTapeFor A b C_tape d_tape d := by
      unfold tapeLenOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
    have hm_eq : metaOf x = [1, m] := by unfold metaOf; rw [if_pos hval]
    have hi_eq : innerDataOf A b C_tape d_tape x =
        exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U) := by
      unfold innerDataOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
    change _ = Code.encode (Value := ℕ) (tapeLenOf A b C_tape d_tape x) ++
      (Code.encode (Value := ℕ) (metaOf x) ++ Code.encode (Value := ℕ) (innerDataOf A b C_tape d_tape x))
    rw [ht_eq, hm_eq, hi_eq, code_list_nat, code_exactData]
    simp only [List.drop_zero, exactDataOf, edN, edM, edU, edRoundBits, edPow2B, edBoostT,
      edMfTapeLen, edSubTapeLen, edEdges, edDems, List.length_ofFn, hdr, Code.encode]
    have hfm1 : (List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val), (d.cap e, (Engine.FixedGrid.integerParts (d.cost e)).1,
          (Engine.FixedGrid.integerParts (d.cost e)).2))).flatMap
        (fun e => [e.1.1, e.1.2, e.2.1, e.2.2.1, e.2.2.2]) =
        (List.finRange m).flatMap edgeFn := by
      rw [List.ofFn_eq_map, List.flatMap_map]; rfl
    have hfm2 : (List.ofFn fun v : Fin d.n => Engine.FixedGrid.integerParts (d.dem v)).flatMap
        (fun p => [p.1, p.2]) =
        (List.finRange n).flatMap demFn := by
      rw [List.ofFn_eq_map, List.flatMap_map]; rfl
    rw [hfm1, hfm2]; simp [d, mkExactMCData, List.append_assoc]
  rw [hout_final] at hDm
  have hTail : Exec [] W (.seq emitEdgesLoop (.seq (.writeOut (.var vN)) emitDemsLoop))
      ⟨env, hp, [], hdr⟩
      ⟨evD, hp, [], Code.encode (Value := ℕ)
        (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x))⟩
      ((1 + kE) + (1 + (1 + kD))) :=
    .seq (.seq hi0 hEd) (.seq hwn (.seq hi0' hDm))
  have w13 : Exec [] W (.writeOut (.var vM)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds, mfTapeFor A b d, subTapeFor C_tape d_tape n m d.U]⟩ ⟨env, hp, [], hdr⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, hmW])
  have w12 : Exec [] W (.writeOut (.var vSubT)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds, mfTapeFor A b d]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds, mfTapeFor A b d, subTapeFor C_tape d_tape n m d.U]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hSub, hsubW])
  have w11 : Exec [] W (.writeOut (.var vMfT)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds, mfTapeFor A b d]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hMf, hmfW])
  have w10 : Exec [] W (.writeOut (.var vBoostT)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits, d.boostRounds]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hBT, hbtW])
  have w9 : Exec [] W (.writeOut (.var vPow2B)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits, 2 ^ d.roundBits]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hP2, hp2W])
  have w8 : Exec [] W (.writeOut (.var vRoundB)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U, d.roundBits]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hRB, hrbW])
  have w7 : Exec [] W (.writeOut (.var vU)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m, d.U]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hU, hUW])
  have w6 : Exec [] W (.writeOut (.var vM)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n, m]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, hmW])
  have w5 : Exec [] W (.writeOut (.var vN)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m, n]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hN, hnW])
  have w4 : Exec [] W (.writeOut (.var vM)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1, m]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hM, hmW])
  have w3 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2, 1]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, h1W])
  have w2 : Exec [] W (.writeOut (.lit 2)) ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d]⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d, 2]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, h2W])
  have w1 : Exec [] W (.writeOut (.var vR)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [totalTapeFor A b C_tape d_tape d]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hR, hRW])
  refine ⟨evD, _,
    .seq w1 (.seq w2 (.seq w3 (.seq w4 (.seq w5 (.seq w6 (.seq w7 (.seq w8
      (.seq w9 (.seq w10 (.seq w11 (.seq w12 (.seq w13 hTail)))))))))))),
    by simp only [Nat.sub_zero] at hkE hkD; linarith only [hkE, hkD]⟩

/-- End-to-end execution theorem for `preProg A b C_tape d_tape` on every `PubInput`. -/
theorem preProg_exec (A b C_tape d_tape : ℕ) (x : PubInput) {W : ℕ}
    (hW : WPre A b C_tape d_tape x ≤ W) :
    ∃ st k,
      Exec (preProg A b C_tape d_tape).procs W (preProg A b C_tape d_tape).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ (600 + 4 * b + 4 * d_tape) * ((Code.encode (Value := ℕ) x).length +
        (if isValidInput x then TDMachine.logInputSize x else 0) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ)
        (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x)) := by
  have hB1 : 1 ≤ inputMetric x + 2 := by omega
  have hW_big : 1000000000 * (inputMetric x + 2) ^ 14 ≤ W := by
    have hE14 : (inputMetric x + 2) ^ 14 ≤ (inputMetric x + 2) ^ max 14 (max b d_tape + 6) :=
      pow_le_pow_max hB1 (le_max_left _ _)
    have h1 : 1000000000 * (inputMetric x + 2) ^ 14 ≤ WPre A b C_tape d_tape x := by
      unfold WPre; exact Nat.mul_le_mul (by omega) hE14
    exact h1.trans hW
  have hB_le : inputMetric x + 2 ≤ (inputMetric x + 2) ^ 14 := by
    simpa only [pow_one] using pow_le_pow_max hB1 (by decide : 1 ≤ 14)
  have h4W : 4 * inputMetric x + 32 < W := by omega
  obtain ⟨env1, k1, hR1, hk1, hN1, hM1, hVC1, hEC1, hEp1, hCap1, hCost1, hDem1⟩ :=
    readInputStmt_exec x h4W
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  dsimp only at hR1 hN1 hM1 hVC1 hEC1 hEp1 hCap1 hCost1 hDem1 ⊢
  set x : PubInput := ⟨n, m, G, cap, cost, dem⟩
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have hnB : n ≤ inputMetric x + 2 := (input_values_le_B x).1
  have hmB : m ≤ inputMetric x + 2 := (input_values_le_B x).2.1
  have hvCard_le : G.vertexSet.toFinite.toFinset.card ≤ n := by
    have := Finset.card_le_univ G.vertexSet.toFinite.toFinset; simpa [Fintype.card_fin] using this
  have heCard_le : G.edgeSet.toFinite.toFinset.card ≤ m := by
    have := Finset.card_le_univ G.edgeSet.toFinite.toFinset; simpa [Fintype.card_fin] using this
  by_cases hval : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ
  · obtain ⟨hV, hE⟩ := hval
    have hvEq : G.vertexSet.toFinite.toFinset.card = n := (code_set_fin_eq_univ_iff _).mp hV
    have heEq : G.edgeSet.toFinite.toFinset.card = m := (code_set_fin_eq_univ_iff _).mp hE
    have hcond : evalExpr W env1 (.bin .and (.bin .eq (.var vVCnt) (.var vN)) (.bin .eq (.var vECnt) (.var vM))) = some 1 := by
      simp [evalExpr, evalBinOp, hVC1, hN1, hEC1, hM1, hvEq, heEq, show n < W by omega,
        show m < W by omega, h1W]
    have hcap_vals : ∀ e : Fin m, cap ⟨e, hE ▸ Set.mem_univ e⟩ < W := fun e => by
      have := ((input_values_le_B x).2.2.1 ⟨e, hE ▸ Set.mem_univ e⟩).1; omega
    have hcost_vals : ∀ e : Fin m, (cost ⟨e, hE ▸ Set.mem_univ e⟩).natAbs < W := fun e => by
      have := ((input_values_le_B x).2.2.1 ⟨e, hE ▸ Set.mem_univ e⟩).2; omega
    have hdem_vals : ∀ v : Fin n, (dem v).natAbs < W := fun v => by
      have := (input_values_le_B x).2.2.2 v; omega
    obtain ⟨env2, k2, hMax, hk2, hMC2, hMK2, hMD2, hp2⟩ :=
      computeMaxLoops_exec cap cost dem hE (by omega) hcap_vals hcost_vals hdem_vals
        hN1 hM1 hCap1 hCost1 hDem1
    obtain ⟨env3, k3, hPar, hk3, hU3, hRB3, hP23, hBT3, hMf3, hSub3, hR3, hp3⟩ :=
      computeParamsStmt_exec A b C_tape d_tape x hV hE hW
        (by rw [hp2 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hN1)
        (by rw [hp2 vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM1)
        hMC2 hMK2 hMD2
    obtain ⟨env4, k4, hEm, hk4⟩ :=
      emitValidStmt_exec A b C_tape d_tape cap cost dem hV hE hW
        (by rw [hp3 vN (by simp), hp2 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hN1)
        (by rw [hp3 vM (by simp), hp2 vM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hM1)
        (by rw [hp3 vEpArr (by simp), hp2 vEpArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hEp1)
        (by rw [hp3 vCapArr (by simp), hp2 vCapArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCap1)
        (by rw [hp3 vCostArr (by simp), hp2 vCostArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hCost1)
        (by rw [hp3 vDemArr (by simp), hp2 vDemArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hDem1)
        hU3 hRB3 hP23 hBT3 hMf3 hSub3 hR3
    have hlen_ge : n + m ≤ (Code.encode (Value := ℕ) x).length := by
      have hcode := code_pubInput x
      dsimp only [x] at hcode
      rw [hcode]
      have hvL : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length = n := by simp [Finset.length_sort, hvEq]
      have heL : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length = m := by simp [Finset.length_sort, heEq]
      simp only [List.length_append, List.length_cons, List.length_nil, hvL, heL]; omega
    have hvalB : isValidInput x = true := by simp [isValidInput, x, hV, hE]
    have hmet_pos : 2 ≤ inputMetric x := by
      have hlen1 : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
      have hcode := code_pubInput x
      dsimp only [x] at hcode
      rw [hcode] at hlen1
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen1; omega
    have hlog_le : Nat.log 2 (inputMetric x + 2) + 1 ≤ TDMachine.logInputSize x + 1 := by
      change Nat.log 2 (inputMetric x + 2) + 1 ≤ (Nat.log 2 (inputMetric x) + 1) + 1
      have h1 : inputMetric x + 2 ≤ 2 * inputMetric x := by omega
      have h2 : Nat.log 2 (inputMetric x + 2) ≤ Nat.log 2 (2 * inputMetric x) := Nat.log_mono_right h1
      have h3 : Nat.log 2 (2 * inputMetric x) = Nat.log 2 (inputMetric x) + 1 := by
        rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
      omega
    refine ⟨_, _, .seq hR1 (.ifTrue hcond (by decide) (.seq hMax (.seq hPar hEm))), ?_, rfl, rfl⟩
    rw [if_pos hvalB]
    set S := (Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1
    have h1 : (200 + 2 * b + 2 * d_tape) * (Nat.log 2 (inputMetric x + 2) + 1) ≤
        (200 + 2 * b + 2 * d_tape) * S :=
      Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
    have h2 : (200 + 2 * b + 2 * d_tape) * S + 400 * S =
        (600 + 4 * b + 4 * d_tape) * S - (2 * b + 2 * d_tape) * S := by
      have : (600 + 4 * b + 4 * d_tape) * S =
          (200 + 2 * b + 2 * d_tape) * S + 400 * S + (2 * b + 2 * d_tape) * S := by ring
      omega
    have h3 : (200 + 2 * b + 2 * d_tape) * S + 400 * S ≤ (600 + 4 * b + 4 * d_tape) * S := by
      have : (600 + 4 * b + 4 * d_tape) * S =
          (200 + 2 * b + 2 * d_tape) * S + 400 * S + (2 * b + 2 * d_tape) * S := by ring
      omega
    have h4 : 10 * (Code.encode (Value := ℕ) x).length + 50 + (11 * (m + n) + 15) + 200 + 20 * (n + m + 1) + 5 ≤
        400 * S := by dsimp only [S]; omega
    omega
  · -- Invalid input (`¬ (G.vertexSet = univ ∧ G.edgeSet = univ)`)
    have hneq : G.vertexSet.toFinite.toFinset.card ≠ n ∨ G.edgeSet.toFinite.toFinset.card ≠ m := by
      by_contra h; push Not at h
      exact hval ⟨(code_set_fin_eq_univ_iff _).mpr h.1, (code_set_fin_eq_univ_iff _).mpr h.2⟩
    have hcond : evalExpr W env1 (.bin .and (.bin .eq (.var vVCnt) (.var vN)) (.bin .eq (.var vECnt) (.var vM))) = some 0 := by
      simp only [evalExpr, evalBinOp, hVC1, hN1, hEC1, hM1,
        show G.vertexSet.toFinite.toFinset.card < W by omega,
        show n < W by omega, show G.edgeSet.toFinite.toFinset.card < W by omega,
        show m < W by omega, h1W, ↓reduceIte, Option.bind_some]
      rcases hneq with hne | hne
      · simp [hne, show 0 < W by omega, h1W]
      · by_cases h1 : G.vertexSet.toFinite.toFinset.card = n <;> simp [h1, hne, show 0 < W by omega, h1W]
    have hinv : ∀ hp : FullHeap, Exec [] W emitInvalidStmt
        ⟨env1, hp, [], []⟩
        ⟨env1, hp, [], [0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]⟩ 14 := fun hp =>
      .seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, h2W]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, h1W]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, h1W]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
        (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))))))))))))))
    have hout : [0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] =
        Code.encode (Value := ℕ)
          (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x)) := by
      have hvf : isValidInput x = false := by simp [isValidInput, x, hval]
      have ht0 : tapeLenOf A b C_tape d_tape x = 0 := by unfold tapeLenOf; dsimp only [x]; rw [dif_neg hval]
      have hm0 : metaOf x = [0, 0] := by unfold metaOf; rw [if_neg (by simp [hvf])]
      have hi0 : innerDataOf A b C_tape d_tape x = dummyExactData := by
        unfold innerDataOf; dsimp only [x]; rw [dif_neg hval]
      change _ = Code.encode (Value := ℕ) (tapeLenOf A b C_tape d_tape x) ++
        (Code.encode (Value := ℕ) (metaOf x) ++ Code.encode (Value := ℕ) (innerDataOf A b C_tape d_tape x))
      rw [ht0, hm0, hi0, code_list_nat, code_exactData]
      rfl
    have hinv' : ∀ hp : FullHeap, Exec [] W emitInvalidStmt
        ⟨env1, hp, [], []⟩
        ⟨env1, hp, [], Code.encode (Value := ℕ)
          (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x))⟩ 14 := by
      intro hp; rw [← hout]; exact hinv hp
    refine ⟨_, _, .seq hR1 (.ifFalse hcond (hinv' _)), ?_, rfl, rfl⟩
    have : (Code.encode (Value := ℕ) x).length + 1 ≤
        (Code.encode (Value := ℕ) x).length +
          (if isValidInput x then TDMachine.logInputSize x else 0) + 1 := by omega
    have hmul : 600 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (600 + 4 * b + 4 * d_tape) * ((Code.encode (Value := ℕ) x).length +
          (if isValidInput x then TDMachine.logInputSize x else 0) + 1) :=
      Nat.mul_le_mul (by omega) this
    omega

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.PreCodec
