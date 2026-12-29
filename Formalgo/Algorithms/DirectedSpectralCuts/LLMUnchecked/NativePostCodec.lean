import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec

set_option linter.all false

/-! # Scaling post-codec for native `DirectedSpectralCuts` optimization

LLM-generated; not checked by a human.

Reads metadata `[0, 0]` (invalid) or `[1, n, S] ++ padWord U` (valid) followed by
`PaddedInnerOut.mk (flag, D, flows, prices)`, scales the single objective estimate `γ` by `U / S`
(reducing via Euclidean GCD), and emits the embedding matrix `f₀` unchanged.
-/


namespace Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePostCodec

open Formalgo Formalgo.Lib.IR MachineKit.Portable
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Codec

private theorem nat_log2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha' : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
      have hb' : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
      have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' ha' hb'
          _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hne : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hlt := (Nat.log_lt_iff_lt_pow (by decide) hne).mpr hmul
      omega

/-- Semantic post-processor for native spectral optimization outputs, scaling `γ` by `U / S`. -/
def postNativeOptOut : List ℕ × PaddedInnerOut → PubOptOutput
  | (1 :: n :: S :: U :: _, ⟨(_, D, flows, prices)⟩) =>
      let k := (flows.getD 1 (0, 0)).1
      let dSafe : ℕ := if D = 0 then 1 else D
      let sSafe : ℕ := if S = 0 then 1 else S
      if 2 ≤ flows.length ∧ 1 ≤ k ∧ prices.length = n * k then
        let gH := flows.getD 0 (0, 0)
        let γ : ℚ := (((gH.1 * U : ℕ) : ℤ) - ((gH.2 * U : ℕ) : ℤ)) / ((dSafe * sSafe : ℕ) : ℤ)
        let mkQ (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) - (p.2 : ℤ)) / (dSafe : ℤ)
        ⟨n, k, γ, fun v j => mkQ (prices.getD (v.val * k + j.val) (0, 0))⟩
      else ⟨0, 0, 0, fun v _ => Fin.elim0 v⟩
  | _ => ⟨0, 0, 0, fun v _ => Fin.elim0 v⟩

private abbrev pMdLen : Var := 0
private abbrev pValid : Var := 1
private abbrev pN     : Var := 2
private abbrev pFlag  : Var := 3
private abbrev pD     : Var := 4
private abbrev pFLen  : Var := 5
private abbrev pFArr  : Var := 6
private abbrev pPLen  : Var := 7
private abbrev pPArr  : Var := 8
private abbrev pK     : Var := 9
private abbrev pDSafe : Var := 10
private abbrev pGH1   : Var := 11
private abbrev pGH2   : Var := 12
private abbrev pI     : Var := 13
private abbrev pJ     : Var := 14
private abbrev pPos   : Var := 15
private abbrev pTmp   : Var := 16
private abbrev pA     : Var := 17
private abbrev pB     : Var := 18
private abbrev pS     : Var := 19
private abbrev pM     : Var := 20
private abbrev pG     : Var := 21
private abbrev pGB    : Var := 22
private abbrev pR     : Var := 23
private abbrev pScS   : Var := 24
private abbrev pScU   : Var := 25
private abbrev pSSafe : Var := 26
private abbrev pDGam  : Var := 27

def postNativeOptProg : Prog where
  procs := []
  mainLocals := 28
  main :=
    .seq
      (.seq
        (.seq (.readIn pMdLen)
          (.seq (.readIn pValid)
            (.seq (.readIn pN)
              (.ifThenElse (.bin .eq (.var pValid) (.lit 1))
                (.seq (.readIn pScS)
                  (.seq (.readIn pScU)
                    (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 4)))
                      (skipN pTmp pI pM))))
                (.seq (.setVar pScS (.lit 1))
                  (.seq (.setVar pScU (.lit 1))
                    (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 2)))
                      (skipN pTmp pI pM))))))))
        (.seq (readPad pFlag pS pTmp)
          (.seq (readPad pD pS pTmp)
            (.seq (readPad pFLen pS pTmp)
              (.seq (.setVar pPos (.bin .add (.var pFLen) (.var pFLen)))
                (.seq (readPadArray pFArr pPos pI pM pS pTmp)
                  (.seq (readPad pPLen pS pTmp)
                    (.seq (.setVar pPos (.bin .add (.var pPLen) (.var pPLen)))
                      (readPadArray pPArr pPos pI pM pS pTmp)))))))))
      (.ifThenElse (.bin .and (.bin .eq (.var pValid) (.lit 1)) (.bin .le (.lit 2) (.var pFLen)))
        (.seq (.load pK (.var pFArr) (.lit 2))
          (.ifThenElse (.bin .and (.bin .le (.lit 1) (.var pK))
              (.bin .eq (.var pPLen) (.bin .mul (.var pN) (.var pK))))
            (.seq (.ifThenElse (.bin .eq (.var pD) (.lit 0))
                (.setVar pDSafe (.lit 1))
                (.setVar pDSafe (.var pD)))
              (.seq (.ifThenElse (.bin .eq (.var pScS) (.lit 0))
                  (.setVar pSSafe (.lit 1))
                  (.setVar pSSafe (.var pScS)))
                (.seq (.setVar pDGam (.bin .mul (.var pDSafe) (.var pSSafe)))
                  (.seq (.load pGH1 (.var pFArr) (.lit 0))
                    (.seq (.load pGH2 (.var pFArr) (.lit 1))
                      (.seq (.setVar pGH1 (.bin .mul (.var pGH1) (.var pScU)))
                        (.seq (.setVar pGH2 (.bin .mul (.var pGH2) (.var pScU)))
                          (.seq (.writeOut (.var pN))
                            (.seq (.writeOut (.var pK))
                              (.seq (writeRatOfParts pGH1 pGH2 pDGam pS pM pG pGB pR)
                                (.seq (.writeOut (.var pN))
                                  (.seq (.setVar pI (.lit 0))
                                    (.whileLoop (.bin .less (.var pI) (.var pN))
                                      (.seq (.writeOut (.var pK))
                                        (.seq (.setVar pJ (.lit 0))
                                          (.seq (.whileLoop (.bin .less (.var pJ) (.var pK))
                                            (.seq (.setVar pPos (.bin .mul (.lit 2)
                                                (.bin .add (.bin .mul (.var pI) (.var pK)) (.var pJ))))
                                              (.seq (.load pA (.var pPArr) (.var pPos))
                                                (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                                                  (.seq (.load pB (.var pPArr) (.var pPos))
                                                    (.seq (writeRatOfParts pA pB pDSafe pS pM pG pGB pR)
                                                      (.setVar pJ (.bin .add (.var pJ) (.lit 1)))))))))
                                            (.setVar pI (.bin .add (.var pI) (.lit 1)))))))))))))))))))
            writeZeroOptStmt))
        writeZeroOptStmt)

theorem postNativeOptProg_wf : postNativeOptProg.wf := by
  refine ⟨by decide, ?_, by simp [postNativeOptProg]⟩
  simp [postNativeOptProg, skipN_wf, readPad_wf, readPadArray_wf, writeRatOfParts_wf,
    writeZeroOptStmt, Stmt.wfCalls]

set_option maxHeartbeats 1600000 in
theorem postNativeOptProg_exec {W : ℕ} (md : List ℕ) (out : InnerOut)
    (hmd : md = [0, 0] ∨ ∃ n S U, md = [1, n, S] ++ padWord U)
    (hW : (inputMetric (md, out) + 2) ^ 2 + 20 < W) :
    ∃ st steps,
      Exec postNativeOptProg.procs W postNativeOptProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (md, PaddedInnerOut.mk out), []⟩ st steps ∧
      steps ≤ 160 * ((Code.encode (Value := ℕ) (md, PaddedInnerOut.mk out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postNativeOptOut (md, PaddedInnerOut.mk out)) := by
  rcases out with ⟨flag, D, flows, prices⟩
  let fFlat := (flows.map fun p => [p.1, p.2]).flatten
  let pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length flows
  have hpLen : pFlat.length = 2 * prices.length := flat_pairs_length prices
  have hcz : Code.encode (Value := ℕ) (md, (flag, D, flows, prices)) =
      md.length :: md ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (flag, D, flows, prices) = _
    rw [code_list_nat, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hczP : Code.encode (Value := ℕ) (md, PaddedInnerOut.mk (flag, D, flows, prices)) =
      md.length :: md ++ padWord flag ++ padWord D ++ padWord flows.length ++
        padStream fFlat ++ padWord prices.length ++ padStream pFlat := by
    change Code.encode (Value := ℕ) md ++ Code.encode (Value := ℕ) (PaddedInnerOut.mk (flag, D, flows, prices)) = _
    rw [code_list_nat, code_paddedInnerOut, code_innerOut]
    simp only [padStream_append, padStream_cons, padStream_nil, List.append_nil, List.append_assoc,
      fFlat, pFlat, List.cons_append, List.nil_append]
  let lenP := (Code.encode (Value := ℕ) (md, PaddedInnerOut.mk (flag, D, flows, prices))).length
  have hlenP : lenP =
      md.length + 1 + (Nat.log 2 flag + 1) + (Nat.log 2 D + 1) + (Nat.log 2 flows.length + 1) +
        (padStream fFlat).length + (Nat.log 2 prices.length + 1) + (padStream pFlat).length := by
    dsimp only [lenP]; rw [hczP]; simp [List.length_append, padWord_length]; omega
  have hlen_z : (Code.encode (Value := ℕ) (md, (flag, D, flows, prices))).length =
      md.length + 5 + 2 * flows.length + 2 * prices.length := by
    rw [hcz]; simp [hfLen, hpLen]; omega
  have hmet_len := length_le_inputMetric (md, (flag, D, flows, prices))
  have hW_lin : 2 * inputMetric (md, (flag, D, flows, prices)) + 20 < W := by
    have : (inputMetric (md, (flag, D, flows, prices)) + 2) ^ 2 =
        inputMetric (md, (flag, D, flows, prices)) * inputMetric (md, (flag, D, flows, prices)) +
        4 * inputMetric (md, (flag, D, flows, prices)) + 4 := by ring
    omega
  have hmem : ∀ w, w ∈ md.length :: md ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat →
      w ≤ inputMetric (md, (flag, D, flows, prices)) :=
    fun w hw => le_inputMetric _ (hcz ▸ hw)
  have h1W : 1 < W := by omega
  have h2W : 2 < W := by omega
  have h4W : 4 < W := by omega
  have hfl_le := hmem flag (by simp); have hD_le := hmem D (by simp)
  let r3 := padWord flag ++ (padWord D ++ (padWord flows.length ++
      (padStream fFlat ++ (padWord prices.length ++ padStream pFlat))))
  let r4 := padWord D ++ (padWord flows.length ++
      (padStream fFlat ++ (padWord prices.length ++ padStream pFlat)))
  let r5 := padWord flows.length ++ (padStream fFlat ++ (padWord prices.length ++ padStream pFlat))
  let r6 := padStream fFlat ++ (padWord prices.length ++ padStream pFlat)
  let r7 := padWord prices.length ++ padStream pFlat
  -- Extract metadata fields `(v, n, S, U)` from `md`
  let v : ℕ := match md with | v :: _ => v | _ => 0
  let n : ℕ := match md with | _ :: n :: _ => n | _ => 0
  let S : ℕ := match md with | 1 :: _ :: S :: _ => S | _ => 1
  let U : ℕ := match md with | 1 :: _ :: _ :: U :: _ => U | _ => 1
  have hMdParse : ∃ e3 k3,
      Exec [] W
        (.seq (.readIn pMdLen)
          (.seq (.readIn pValid)
            (.seq (.readIn pN)
              (.ifThenElse (.bin .eq (.var pValid) (.lit 1))
                (.seq (.readIn pScS)
                  (.seq (.readIn pScU)
                    (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 4)))
                      (skipN pTmp pI pM))))
                (.seq (.setVar pScS (.lit 1))
                  (.seq (.setVar pScU (.lit 1))
                    (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 2)))
                      (skipN pTmp pI pM))))))))
        ⟨Env.empty, [], Code.encode (Value := ℕ) (md, PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
        ⟨e3, [], r3, []⟩ k3 ∧
      k3 ≤ 4 * md.length + 12 ∧
      e3 pValid = v ∧ e3 pN = n ∧ e3 pScS = S ∧ e3 pScU = U ∧
      n ≤ inputMetric (md, (flag, D, flows, prices)) ∧
      S ≤ inputMetric (md, (flag, D, flows, prices)) + 1 ∧
      U ≤ inputMetric (md, (flag, D, flows, prices)) + 1 := by
    rcases hmd with rfl | ⟨n0, S0, U0, rfl⟩
    · have hv_eq : v = 0 := rfl; have hn_eq : n = 0 := rfl
      have hS_eq : S = 1 := rfl; have hU_eq : U = 1 := rfl
      let e1 := Env.empty.set pMdLen 2; let e2 := e1.set pValid 0; let e3a := e2.set pN 0
      have s1 : Exec [] W (.readIn pMdLen)
          ⟨Env.empty, [], Code.encode (Value := ℕ) ([0, 0], PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
          ⟨e1, [], 0 :: 0 :: r3, []⟩ 1 :=
        .readIn _ (by rw [hczP]; simp [r3, List.append_assoc]) (by omega)
      have s2 : Exec [] W (.readIn pValid) ⟨e1, [], 0 :: 0 :: r3, []⟩ ⟨e2, [], 0 :: r3, []⟩ 1 :=
        .readIn _ rfl (by omega)
      have s3 : Exec [] W (.readIn pN) ⟨e2, [], 0 :: r3, []⟩ ⟨e3a, [], r3, []⟩ 1 :=
        .readIn _ rfl (by omega)
      let e3b := e3a.set pScS 1; let e3c := e3b.set pScU 1; let e3d := e3c.set pTmp 0
      have s4 : Exec [] W (.setVar pScS (.lit 1)) ⟨e3a, [], r3, []⟩ ⟨e3b, [], r3, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, h1W])
      have s5 : Exec [] W (.setVar pScU (.lit 1)) ⟨e3b, [], r3, []⟩ ⟨e3c, [], r3, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, h1W])
      have s6 : Exec [] W (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 2)))
          ⟨e3c, [], r3, []⟩ ⟨e3d, [], r3, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e3c, e3b, e3a, e2, e1, h2W, show 0 < W by omega])
      obtain ⟨e3e, ksk, ssk, hksk, hpsk⟩ := skipN_exec (procs := []) (W := W)
        (cntV := pTmp) (idxV := pI) (tmpV := pM) (by decide) (by decide) (by decide)
        (xs := []) (rest := r3) (st := ⟨e3d, [], r3, []⟩) h1W (by simp [e3d]) (by omega) rfl (by simp)
      have hc : evalExpr W e3a (.bin .eq (.var pValid) (.lit 1)) = some 0 := by
        simp [evalExpr, evalBinOp, e3a, e2, show 0 < W by omega, h1W]
      refine ⟨e3e, _,
        .seq s1 (.seq s2 (.seq s3 (.ifFalse hc (.seq s4 (.seq s5 (.seq s6 ssk)))))),
        by simp at hksk ⊢; omega, ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, e3a, e2, hv_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, e3a, hn_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, hS_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, hU_eq]
    · have hv_eq : v = 1 := rfl; have hn_eq : n = n0 := rfl
      have hS_eq : S = S0 := rfl; have hU_eq : U = U0 := rfl
      have hmd_eq : [1, n0, S0] ++ padWord U0 = 1 :: n0 :: S0 :: U0 :: List.replicate (Nat.log 2 U0) 0 := rfl
      have hmd_len : ([1, n0, S0] ++ padWord U0).length = 4 + Nat.log 2 U0 := by
        rw [hmd_eq]; simp; omega
      have hn0_le : n0 ≤ inputMetric ([1, n0, S0] ++ padWord U0, (flag, D, flows, prices)) :=
        hmem n0 (by simp [hmd_eq])
      have hS0_le : S0 ≤ inputMetric ([1, n0, S0] ++ padWord U0, (flag, D, flows, prices)) :=
        hmem S0 (by simp [hmd_eq])
      have hU0_le : U0 ≤ inputMetric ([1, n0, S0] ++ padWord U0, (flag, D, flows, prices)) :=
        hmem U0 (by simp [hmd_eq])
      let zs := List.replicate (Nat.log 2 U0) 0
      let e1 := Env.empty.set pMdLen (4 + Nat.log 2 U0)
      let e2 := e1.set pValid 1; let e3a := e2.set pN n0
      have s1 : Exec [] W (.readIn pMdLen)
          ⟨Env.empty, [], Code.encode (Value := ℕ) ([1, n0, S0] ++ padWord U0, PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
          ⟨e1, [], 1 :: n0 :: S0 :: U0 :: (zs ++ r3), []⟩ 1 :=
        .readIn _ (by rw [hczP, hmd_len, hmd_eq]; simp [zs, r3, List.append_assoc]) (by omega)
      have s2 : Exec [] W (.readIn pValid) ⟨e1, [], 1 :: n0 :: S0 :: U0 :: (zs ++ r3), []⟩
          ⟨e2, [], n0 :: S0 :: U0 :: (zs ++ r3), []⟩ 1 := .readIn _ rfl h1W
      have s3 : Exec [] W (.readIn pN) ⟨e2, [], n0 :: S0 :: U0 :: (zs ++ r3), []⟩
          ⟨e3a, [], S0 :: U0 :: (zs ++ r3), []⟩ 1 := .readIn _ rfl (by omega)
      let e3b := e3a.set pScS S0; let e3c := e3b.set pScU U0; let e3d := e3c.set pTmp (Nat.log 2 U0)
      have s4 : Exec [] W (.readIn pScS) ⟨e3a, [], S0 :: U0 :: (zs ++ r3), []⟩
          ⟨e3b, [], U0 :: (zs ++ r3), []⟩ 1 := .readIn _ rfl (by omega)
      have s5 : Exec [] W (.readIn pScU) ⟨e3b, [], U0 :: (zs ++ r3), []⟩
          ⟨e3c, [], zs ++ r3, []⟩ 1 := .readIn _ rfl (by omega)
      have s6 : Exec [] W (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 4)))
          ⟨e3c, [], zs ++ r3, []⟩ ⟨e3d, [], zs ++ r3, []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e3c, e3b, e3a, e2, e1, h4W,
          show 4 + Nat.log 2 U0 < W by omega, show Nat.log 2 U0 < W by omega,
          show 4 + Nat.log 2 U0 - 4 = Nat.log 2 U0 by omega])
      obtain ⟨e3e, ksk, ssk, hksk, hpsk⟩ := skipN_exec (procs := []) (W := W)
        (cntV := pTmp) (idxV := pI) (tmpV := pM) (by decide) (by decide) (by decide)
        (xs := zs) (rest := r3) (st := ⟨e3d, [], zs ++ r3, []⟩) h1W
        (by simp [e3d, zs]) (by simp [zs]; omega) rfl (fun w hw => by simp [zs] at hw; omega)
      have hc : evalExpr W e3a (.bin .eq (.var pValid) (.lit 1)) = some 1 := by
        simp [evalExpr, evalBinOp, e3a, e2, h1W]
      refine ⟨e3e, _,
        .seq s1 (.seq s2 (.seq s3 (.ifTrue (v := 1) hc (by decide) (.seq s4 (.seq s5 (.seq s6 ssk)))))),
        by simp [zs, hmd_len] at hksk ⊢; omega, ?_, ?_, ?_, ?_, hn0_le, by omega, by omega⟩
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, e3a, e2, hv_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, e3a, hn_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, e3b, hS_eq]
      · rw [hpsk _ (by decide) (by decide)]; simp [e3d, e3c, hU_eq]
  obtain ⟨e3, k3, sMd, hk3, h3_V, h3_N, h3_S, h3_U, hn_le, hS_le, hU_le⟩ := hMdParse
  obtain ⟨e4, k4, s4, hk4, _, hp4⟩ := readPad_exec (procs := []) (W := W)
    (dst := pFlag) (curV := pS) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (v := flag) (rest := r4) (st := ⟨e3, [], r3, []⟩) h2W rfl (by omega)
  obtain ⟨e5, k5, s5, hk5, h5_D, hp5⟩ := readPad_exec (procs := []) (W := W)
    (dst := pD) (curV := pS) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (v := D) (rest := r5) (st := ⟨e4, [], r4, []⟩) h2W rfl (by omega)
  obtain ⟨e6, k6, s6, hk6, h6_FL, hp6⟩ := readPad_exec (procs := []) (W := W)
    (dst := pFLen) (curV := pS) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (v := flows.length) (rest := r6) (st := ⟨e5, [], r5, []⟩) h2W rfl (by omega)
  let e7 := e6.set pPos (flows.length + flows.length)
  have s7 : Exec [] W (.setVar pPos (.bin .add (.var pFLen) (.var pFLen))) ⟨e6, [], r6, []⟩ ⟨e7, [], r6, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, h6_FL, show flows.length < W by omega,
      show flows.length + flows.length < W by omega])
  obtain ⟨e8, k8, s8, hk8, hFA8, hp8⟩ := readPadArray_exec (procs := []) (W := W)
    (arrV := pFArr) (lenV := pPos) (idxV := pI) (valV := pM) (curV := pS) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := fFlat) (rest := r7) (st := ⟨e7, [], r6, []⟩) h2W (by simp [e7, hfLen]; omega)
    (by omega) (by change 0 < W; omega) rfl (fun w hw => by have := hmem w (by simp [hw]); omega)
  obtain ⟨e9, k9, s9, hk9, h9_PL, hp9⟩ := readPad_exec (procs := []) (W := W)
    (dst := pPLen) (curV := pS) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (v := prices.length) (rest := padStream pFlat) (st := ⟨e8, [fFlat.toArray], r7, []⟩) h2W rfl (by omega)
  let e10 := e9.set pPos (prices.length + prices.length)
  have s10 : Exec [] W (.setVar pPos (.bin .add (.var pPLen) (.var pPLen)))
      ⟨e9, [fFlat.toArray], padStream pFlat, []⟩ ⟨e10, [fFlat.toArray], padStream pFlat, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, h9_PL, show prices.length < W by omega,
      show prices.length + prices.length < W by omega])
  obtain ⟨e11, k11, s11, hk11, hPA11, hp11⟩ := readPadArray_exec (procs := []) (W := W)
    (arrV := pPArr) (lenV := pPos) (idxV := pI) (valV := pM) (curV := pS) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := pFlat) (rest := []) (st := ⟨e10, [fFlat.toArray], padStream pFlat, []⟩) h2W
    (by simp [e10, hpLen]; omega) (by omega) (by change 1 < W; omega) (by simp)
    (fun w hw => by have := hmem w (by simp [hw]); omega)
  have hpres_e3 : ∀ z, z ≠ pFlag → z ≠ pD → z ≠ pFLen → z ≠ pPos → z ≠ pFArr →
      z ≠ pPLen → z ≠ pPArr → z ≠ pI → z ≠ pM → z ≠ pS → z ≠ pTmp → e11 z = e3 z := by
    intro z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    rw [hp11 z h7 h8 h9 h10 h11]; dsimp only
    simp only [e10, Env.set_ne _ _ h4]
    rw [hp9 z h6 h10 h11]; dsimp only
    rw [hp8 z h5 h8 h9 h10 h11]; dsimp only
    simp only [e7, Env.set_ne _ _ h4]
    rw [hp6 z h3 h10 h11]; dsimp only
    rw [hp5 z h2 h10 h11]; dsimp only
    exact hp4 z h1 h10 h11
  have h11_V : e11 pValid = v := (hpres_e3 pValid (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_V
  have h11_N : e11 pN = n := (hpres_e3 pN (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_N
  have h11_ScS : e11 pScS = S := (hpres_e3 pScS (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_S
  have h11_ScU : e11 pScU = U := (hpres_e3 pScU (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3_U
  have h11_D : e11 pD = D := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : pD ≠ pPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e7, Env.set_ne _ _ (by decide : pD ≠ pPos)]
    rw [hp6 _ (by decide) (by decide) (by decide)]; dsimp only; exact h5_D
  have h11_FL : e11 pFLen = flows.length := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : pFLen ≠ pPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only
    rw [hp8 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e7, Env.set_ne _ _ (by decide : pFLen ≠ pPos)]; exact h6_FL
  have h11_FA : e11 pFArr = 0 := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : pFArr ≠ pPos)]
    rw [hp9 _ (by decide) (by decide) (by decide)]; dsimp only; exact hFA8
  have h11_PL : e11 pPLen = prices.length := by
    rw [hp11 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only
    simp only [e10, Env.set_ne _ _ (by decide : pPLen ≠ pPos)]; exact h9_PL
  let hp := [fFlat.toArray, pFlat.toArray]
  have hPre : Exec [] W
      (.seq
        (.seq (.readIn pMdLen) (.seq (.readIn pValid) (.seq (.readIn pN)
          (.ifThenElse (.bin .eq (.var pValid) (.lit 1))
              (.seq (.readIn pScS) (.seq (.readIn pScU)
                (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 4))) (skipN pTmp pI pM))))
              (.seq (.setVar pScS (.lit 1)) (.seq (.setVar pScU (.lit 1))
                (.seq (.setVar pTmp (.bin .sub (.var pMdLen) (.lit 2))) (skipN pTmp pI pM))))))))
        (.seq (readPad pFlag pS pTmp) (.seq (readPad pD pS pTmp) (.seq (readPad pFLen pS pTmp)
          (.seq (.setVar pPos (.bin .add (.var pFLen) (.var pFLen)))
            (.seq (readPadArray pFArr pPos pI pM pS pTmp) (.seq (readPad pPLen pS pTmp)
              (.seq (.setVar pPos (.bin .add (.var pPLen) (.var pPLen)))
                (readPadArray pPArr pPos pI pM pS pTmp)))))))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) (md, PaddedInnerOut.mk (flag, D, flows, prices)), []⟩
      ⟨e11, hp, [], []⟩
      (k3 + (k4 + (k5 + (k6 + (1 + (k8 + (k9 + (1 + k11)))))))) :=
    .seq sMd (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq s10 s11)))))))
  have hZero6 : ∀ ev, Exec [] W writeZeroOptStmt
      ⟨ev, hp, [], []⟩ ⟨ev, hp, [], [0, 0, 0, 0, 1, 0]⟩ 6 := fun ev =>
    .seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
      (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
        (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
          (.seq (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))
            (.seq (.writeOut _ (by simp [evalExpr, h1W]))
              (.writeOut _ (by simp [evalExpr, show 0 < W by omega]))))))
  have hZeroEnc : [0, 0, 0, 0, 1, 0] =
      Code.encode (Value := ℕ) (⟨0, 0, (0 : ℚ), fun v _ => Fin.elim0 v⟩ : PubOptOutput) := by
    rw [code_pubOptOutput, code_rat]; simp
  by_cases hvf : v = 1 ∧ 2 ≤ flows.length
  · rcases hvf with ⟨hv1, hfl2⟩
    have hmd_valid : md = [1, n, S] ++ padWord U := by
      rcases hmd with rfl | ⟨n0, S0, U0, rfl⟩
      · simp [v] at hv1
      · rfl
    have hlogU_le_md : Nat.log 2 U + 4 = md.length := by
      rw [hmd_valid]; simp [padWord_length]; try omega
    have hc1 : evalExpr W e11 (.bin .and (.bin .eq (.var pValid) (.lit 1)) (.bin .le (.lit 2) (.var pFLen))) = some 1 := by
      simp [evalExpr, evalBinOp, h11_V, hv1, h11_FL, hfl2, h1W, h2W, show flows.length < W by omega]
    have hg1 := flat_pairs_getElem flows 1 (by omega)
    let k := (flows.getD 1 (0, 0)).1
    have hk_eq : k = (flows[1]'(by omega)).1 := by
      simp [k, List.getD, show 1 < flows.length by omega]
    have hk_le : k ≤ inputMetric (md, (flag, D, flows, prices)) := by
      rw [hk_eq]
      have hm1 : (flows[1]'(by omega)).1 ∈ fFlat := by
        dsimp only [fFlat]; rw [← hg1.1]; exact List.getElem_mem _
      exact hmem (flows[1]'(by omega)).1 (by simp [hm1])
    have hnkW : n * k < W := by
      have : n * k ≤ (inputMetric (md, (flag, D, flows, prices)) + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    let e12 := e11.set pK k
    have h2_eq : fFlat[2]'(by rw [hfLen]; omega) = k := by
      have h := hg1.1; simpa [fFlat, hk_eq] using h
    have lK : Exec [] W (.load pK (.var pFArr) (.lit 2)) ⟨e11, hp, [], []⟩ ⟨e12, hp, [], []⟩ 1 := by
      have h := Exec.load (procs := []) (W := W) (dst := pK) (blkE := .var pFArr) (idxE := .lit 2)
        (b := 0) (idx := 2) (a := fFlat.toArray) ⟨e11, hp, [], []⟩
        (by simp [evalExpr, h11_FA, show 0 < W by omega]) (by simp [evalExpr, h2W])
        (by simp [hp]) (by simpa [hfLen] using show 2 < 2 * flows.length by omega)
        (by change fFlat[2]'(by rw [hfLen]; omega) < W; rw [h2_eq]; omega)
      have hget : fFlat.toArray[2]'(by simpa [hfLen] using show 2 < 2 * flows.length by omega) = k := h2_eq
      simpa [e12, hget] using h
    by_cases hkpl : 1 ≤ k ∧ prices.length = n * k
    · rcases hkpl with ⟨hk1, hplen⟩
      have hc2 : evalExpr W e12 (.bin .and (.bin .le (.lit 1) (.var pK))
          (.bin .eq (.var pPLen) (.bin .mul (.var pN) (.var pK)))) = some 1 := by
        simp [evalExpr, evalBinOp, e12, h11_PL, h11_N, hk1, hplen, h1W, hnkW,
          show k < W by omega, show n < W by omega]
      let dSafe : ℕ := if D = 0 then 1 else D
      let sSafe : ℕ := if S = 0 then 1 else S
      have hdSafe_pos : 0 < dSafe := by dsimp only [dSafe]; split_ifs <;> omega
      have hsSafe_pos : 0 < sSafe := by dsimp only [sSafe]; split_ifs <;> omega
      have hdSafe_le : dSafe ≤ inputMetric (md, (flag, D, flows, prices)) + 1 := by
        dsimp only [dSafe]; split_ifs <;> omega
      have hsSafe_le : sSafe ≤ inputMetric (md, (flag, D, flows, prices)) + 1 := by
        dsimp only [sSafe]; split_ifs <;> omega
      have hdSafe_W : dSafe < W := by omega
      have hsSafe_W : sSafe < W := by omega
      have hdGam_pos : 0 < dSafe * sSafe := Nat.mul_pos hdSafe_pos hsSafe_pos
      have hdGam_W : dSafe * sSafe < W := by
        have : dSafe * sSafe ≤ (inputMetric (md, (flag, D, flows, prices)) + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      let e12d := e12.set pDSafe dSafe
      let e12s := e12d.set pSSafe sSafe
      let e12g := e12s.set pDGam (dSafe * sSafe)
      have sDS : Exec [] W (.ifThenElse (.bin .eq (.var pD) (.lit 0))
          (.setVar pDSafe (.lit 1)) (.setVar pDSafe (.var pD)))
          ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 2 := by
        by_cases hD0 : D = 0
        · have hs : Exec [] W (.setVar pDSafe (.lit 1)) ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 1 := by
            have h := Exec.setVar (procs := []) (W := W) (x := pDSafe) (e := .lit 1) (v := 1)
              ⟨e12, hp, [], []⟩ (by simp [evalExpr, h1W])
            simpa [e12d, dSafe, hD0] using h
          exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e12, h11_D, hD0, show 0 < W by omega, h1W]) (by decide) hs
        · have hs : Exec [] W (.setVar pDSafe (.var pD)) ⟨e12, hp, [], []⟩ ⟨e12d, hp, [], []⟩ 1 := by
            have h := Exec.setVar (procs := []) (W := W) (x := pDSafe) (e := .var pD) (v := D)
              ⟨e12, hp, [], []⟩ (by simp [evalExpr, e12, h11_D, show D < W by omega])
            simpa [e12d, dSafe, hD0] using h
          exact .ifFalse (by simp [evalExpr, evalBinOp, e12, h11_D, hD0, show D < W by omega, show 0 < W by omega, h1W]) hs
      have sSS : Exec [] W (.ifThenElse (.bin .eq (.var pScS) (.lit 0))
          (.setVar pSSafe (.lit 1)) (.setVar pSSafe (.var pScS)))
          ⟨e12d, hp, [], []⟩ ⟨e12s, hp, [], []⟩ 2 := by
        by_cases hS0 : S = 0
        · have hs : Exec [] W (.setVar pSSafe (.lit 1)) ⟨e12d, hp, [], []⟩ ⟨e12s, hp, [], []⟩ 1 := by
            have h := Exec.setVar (procs := []) (W := W) (x := pSSafe) (e := .lit 1) (v := 1)
              ⟨e12d, hp, [], []⟩ (by simp [evalExpr, h1W])
            simpa [e12s, sSafe, hS0] using h
          exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e12d, e12, h11_ScS, hS0, show 0 < W by omega, h1W]) (by decide) hs
        · have hs : Exec [] W (.setVar pSSafe (.var pScS)) ⟨e12d, hp, [], []⟩ ⟨e12s, hp, [], []⟩ 1 := by
            have h := Exec.setVar (procs := []) (W := W) (x := pSSafe) (e := .var pScS) (v := S)
              ⟨e12d, hp, [], []⟩ (by simp [evalExpr, e12d, e12, h11_ScS, show S < W by omega])
            simpa [e12s, sSafe, hS0] using h
          exact .ifFalse (by simp [evalExpr, evalBinOp, e12d, e12, h11_ScS, hS0, show S < W by omega, show 0 < W by omega, h1W]) hs
      have sDG : Exec [] W (.setVar pDGam (.bin .mul (.var pDSafe) (.var pSSafe)))
          ⟨e12s, hp, [], []⟩ ⟨e12g, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e12s, e12d, hdSafe_W, hsSafe_W, hdGam_W])
      have hg0 := flat_pairs_getElem flows 0 (by omega)
      let gH := flows.getD 0 (0, 0)
      have hgH_eq : gH = flows[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have hg1_le : gH.1 ≤ inputMetric (md, (flag, D, flows, prices)) := by
        rw [hgH_eq]
        have hm1 : (flows[0]'(by omega)).1 ∈ fFlat := by
          dsimp only [fFlat]; rw [← hg0.1]; exact List.getElem_mem _
        exact hmem (flows[0]'(by omega)).1 (by simp [hm1])
      have hg2_le : gH.2 ≤ inputMetric (md, (flag, D, flows, prices)) := by
        rw [hgH_eq]
        have hm2 : (flows[0]'(by omega)).2 ∈ fFlat := by
          dsimp only [fFlat]; rw [← hg0.2]; exact List.getElem_mem _
        exact hmem (flows[0]'(by omega)).2 (by simp [hm2])
      have hg1U_W : gH.1 * U < W := by
        have : gH.1 * U ≤ (inputMetric (md, (flag, D, flows, prices)) + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      have hg2U_W : gH.2 * U < W := by
        have : gH.2 * U ≤ (inputMetric (md, (flag, D, flows, prices)) + 2) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        omega
      let e13 := e12g.set pGH1 gH.1; let e14 := e13.set pGH2 gH.2
      let e14a := e14.set pGH1 (gH.1 * U); let e14b := e14a.set pGH2 (gH.2 * U)
      have lG1 : Exec [] W (.load pGH1 (.var pFArr) (.lit 0)) ⟨e12g, hp, [], []⟩ ⟨e13, hp, [], []⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pGH1) (blkE := .var pFArr) (idxE := .lit 0)
          (b := 0) (idx := 0) (a := fFlat.toArray) ⟨e12g, hp, [], []⟩
          (by simp [evalExpr, e12g, e12s, e12d, e12, h11_FA, show 0 < W by omega]) (by simp [evalExpr, show 0 < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 0 < 2 * flows.length by omega)
          (by change fFlat[2 * 0]'(by omega) < W; dsimp only [fFlat]; rw [hg0.1, ← hgH_eq]; omega)
        have hget : fFlat.toArray[0]'(by simpa [hfLen] using show 0 < 2 * flows.length by omega) = gH.1 := by
          change fFlat[2 * 0]'(by omega) = gH.1; dsimp only [fFlat]; rw [hg0.1, hgH_eq]
        simpa [e13, hget] using h
      have lG2 : Exec [] W (.load pGH2 (.var pFArr) (.lit 1)) ⟨e13, hp, [], []⟩ ⟨e14, hp, [], []⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pGH2) (blkE := .var pFArr) (idxE := .lit 1)
          (b := 0) (idx := 1) (a := fFlat.toArray) ⟨e13, hp, [], []⟩
          (by simp [evalExpr, e13, e12g, e12s, e12d, e12, h11_FA, show 0 < W by omega]) (by simp [evalExpr, h1W])
          (by simp [hp]) (by simpa [hfLen] using show 1 < 2 * flows.length by omega)
          (by change fFlat[2 * 0 + 1]'(by omega) < W; dsimp only [fFlat]; rw [hg0.2, ← hgH_eq]; omega)
        have hget : fFlat.toArray[1]'(by simpa [hfLen] using show 1 < 2 * flows.length by omega) = gH.2 := by
          change fFlat[2 * 0 + 1]'(by omega) = gH.2; dsimp only [fFlat]; rw [hg0.2, hgH_eq]
        simpa [e14, hget] using h
      have sM1 : Exec [] W (.setVar pGH1 (.bin .mul (.var pGH1) (.var pScU)))
          ⟨e14, hp, [], []⟩ ⟨e14a, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e14, e13, e12g, e12s, e12d, e12, h11_ScU,
          show gH.1 < W by omega, show U < W by omega, hg1U_W])
      have sM2 : Exec [] W (.setVar pGH2 (.bin .mul (.var pGH2) (.var pScU)))
          ⟨e14a, hp, [], []⟩ ⟨e14b, hp, [], []⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e14a, e14, e13, e12g, e12s, e12d, e12, h11_ScU,
          show gH.2 < W by omega, show U < W by omega, hg2U_W])
      let γQ : ℚ := (((gH.1 * U : ℕ) : ℤ) - ((gH.2 * U : ℕ) : ℤ)) / ((dSafe * sSafe : ℕ) : ℤ)
      let mkQ (p : ℕ × ℕ) : ℚ := ((p.1 : ℤ) - (p.2 : ℤ)) / (dSafe : ℤ)
      have w1 : Exec [] W (.writeOut (.var pN)) ⟨e14b, hp, [], []⟩ ⟨e14b, hp, [], [n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e14b, e14a, e14, e13, e12g, e12s, e12d, e12, h11_N, show n < W by omega])
      have w2 : Exec [] W (.writeOut (.var pK)) ⟨e14b, hp, [], [n]⟩ ⟨e14b, hp, [], [n, k]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e14b, e14a, e14, e13, e12g, e12s, e12d, e12, show k < W by omega])
      obtain ⟨e14r, kGH, wGH, hkGH, hpGH⟩ := writeRatOfParts_exec_left (procs := []) (W := W)
        (posV := pGH1) (negV := pGH2) (dV := pDGam) (sV := pS) (mV := pM) (gV := pG) (bV := pGB) (rV := pR)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (pos := gH.1 * U) (neg := gH.2 * U) (D := dSafe * sSafe) (st := ⟨e14b, hp, [], [n, k]⟩)
        h1W hdGam_pos (by simp [e14b, e14a]) (by simp [e14b]) (by simp [e14b, e14a, e14, e13, e12g])
        hg1U_W hg2U_W hdGam_W
      have hkGH' : kGH ≤ 16 * (Nat.log 2 gH.1 + Nat.log 2 gH.2 + 2 * Nat.log 2 U + 2) + 81 := by
        have h1 := nat_log2_mul_le gH.1 U
        have h2 := nat_log2_mul_le gH.2 U
        omega
      let pref := [n, k] ++ Code.encode (Value := ℕ) γQ ++ [n]
      have w6 : Exec [] W (.writeOut (.var pN))
          ⟨e14r, hp, [], [n, k] ++ Code.encode (Value := ℕ) γQ⟩ ⟨e14r, hp, [], pref⟩ 1 :=
        .writeOut _ (by
          have hN : e14r pN = n := by
            rw [hpGH _ (by decide) (by decide) (by decide) (by decide) (by decide)]
            simp [e14b, e14a, e14, e13, e12g, e12s, e12d, e12, h11_N]
          simp [evalExpr, hN, show n < W by omega, pref, γQ])
      let e15 := e14r.set pI 0
      have sI0 : Exec [] W (.setVar pI (.lit 0)) ⟨e14r, hp, [], pref⟩ ⟨e15, hp, [], pref⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hgH_pad : Nat.log 2 gH.1 + Nat.log 2 gH.2 + 2 ≤ (padStream fFlat).length := by
        cases hfl : flows with
        | nil => simp [hfl] at hfl2
        | cons p0 tl =>
          have hg0' : gH = p0 := by simp [gH, hfl]
          have := padStream_flat_pairs_cons p0 tl
          dsimp only [fFlat]; rw [hfl, this, hg0']; omega
      let matRows := List.ofFn fun v : Fin n =>
        k :: (List.ofFn fun j : Fin k =>
          Code.encode (Value := ℕ) (mkQ (prices.getD (v.val * k + j.val) (0, 0)))).flatten
      have hOuter : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
          i ≤ n → ev pN = n → ev pK = k → ev pPArr = 1 → ev pDSafe = dSafe → ev pI = i →
          ∃ ev' steps,
            Exec [] W (.whileLoop (.bin .less (.var pI) (.var pN))
              (.seq (.writeOut (.var pK))
                (.seq (.setVar pJ (.lit 0))
                  (.seq (.whileLoop (.bin .less (.var pJ) (.var pK))
                    (.seq (.setVar pPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var pI) (.var pK)) (.var pJ))))
                      (.seq (.load pA (.var pPArr) (.var pPos))
                        (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                          (.seq (.load pB (.var pPArr) (.var pPos))
                            (.seq (writeRatOfParts pA pB pDSafe pS pM pG pGB pR)
                              (.setVar pJ (.bin .add (.var pJ) (.lit 1)))))))))
                    (.setVar pI (.bin .add (.var pI) (.lit 1)))))))
              ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (matRows.drop i).flatten⟩ steps ∧
            steps ≤ 44 * (padStream (((prices.drop (i * k)).map fun q => [q.1, q.2]).flatten)).length +
              5 * (n - i) + 1 := by
        intro i
        induction hrem : n - i generalizing i with
        | zero =>
          intro ev out hi hNe _ _ _ hie; have hi' : i = n := by omega
          have hd : matRows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [matRows, hi'])
          rw [hd, List.flatten_nil, List.append_nil]
          exact ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hie, hNe, hi', show n < W by omega, h1W]), by omega⟩
        | succ d ih =>
          intro ev out hi hNe hKe hPAe hDSe hie; have hi_lt : i < n := by omega
          have hc : evalExpr W ev (.bin .less (.var pI) (.var pN)) = some 1 := by
            simp [evalExpr, evalBinOp, hie, hNe, show i < W by omega, show n < W by omega, h1W, hi_lt]
          have wK : Exec [] W (.writeOut (.var pK)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [k]⟩ 1 :=
            .writeOut _ (by simp [evalExpr, hKe, show k < W by omega])
          have sJ : Exec [] W (.setVar pJ (.lit 0)) ⟨ev, hp, [], out ++ [k]⟩ ⟨ev.set pJ 0, hp, [], out ++ [k]⟩ 1 :=
            .setVar _ (by simp [evalExpr, show 0 < W by omega])
          let row := List.ofFn fun j : Fin k => Code.encode (Value := ℕ) (mkQ (prices.getD (i * k + j.val) (0, 0)))
          have hInner : ∀ (j : ℕ) (ev0 : Env) (out0 : List ℕ),
              j ≤ k → ev0 pK = k → ev0 pI = i → ev0 pPArr = 1 → ev0 pDSafe = dSafe → ev0 pJ = j →
              ∃ ev' steps,
                Exec [] W (.whileLoop (.bin .less (.var pJ) (.var pK))
                  (.seq (.setVar pPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var pI) (.var pK)) (.var pJ))))
                    (.seq (.load pA (.var pPArr) (.var pPos))
                      (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                        (.seq (.load pB (.var pPArr) (.var pPos))
                          (.seq (writeRatOfParts pA pB pDSafe pS pM pG pGB pR)
                            (.setVar pJ (.bin .add (.var pJ) (.lit 1)))))))))
                  ⟨ev0, hp, [], out0⟩ ⟨ev', hp, [], out0 ++ (row.drop j).flatten⟩ steps ∧
                steps ≤ 44 * (padStream ((((prices.drop (i * k + j)).take (k - j)).map fun q => [q.1, q.2]).flatten)).length + 1 ∧
                (∀ z, z ≠ pJ → z ≠ pPos → z ≠ pA → z ≠ pB → z ≠ pS → z ≠ pM → z ≠ pG → z ≠ pGB → z ≠ pR → ev' z = ev0 z) := by
            intro j
            induction hremJ : k - j generalizing j with
            | zero =>
              intro ev0 out0 hj hK0 _ _ _ hJ0; have hj' : j = k := by omega
              have hd : row.drop j = [] := List.drop_eq_nil_iff.mpr (by simp [row, hj'])
              rw [hd, List.flatten_nil, List.append_nil]
              exact ⟨ev0, 1, .whileFalse (by simp [evalExpr, evalBinOp, hJ0, hK0, hj', show k < W by omega, h1W]),
                by omega, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
            | succ dj ihj =>
              intro ev0 out0 hj hK0 hI0 hPA0 hDS0 hJ0; have hj_lt : j < k := by omega
              have hcj : evalExpr W ev0 (.bin .less (.var pJ) (.var pK)) = some 1 := by
                simp [evalExpr, evalBinOp, hJ0, hK0, show j < W by omega, show k < W by omega, h1W, hj_lt]
              have hidx_lt : i * k + j < prices.length := by
                rw [hplen]
                have hmul : (i + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi_lt
                rw [Nat.add_mul, Nat.one_mul] at hmul; omega
              have hgp := flat_pairs_getElem prices (i * k + j) hidx_lt
              let p := prices.getD (i * k + j) (0, 0)
              have hp_eq : p = prices[i * k + j]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
              have haW : p.1 < W := by
                rw [hp_eq]
                have hm1 : (prices[i * k + j]'hidx_lt).1 ∈ pFlat := by
                  dsimp only [pFlat]; rw [← hgp.1]; exact List.getElem_mem _
                have := hmem (prices[i * k + j]'hidx_lt).1 (by simp [hm1]); omega
              have hbW : p.2 < W := by
                rw [hp_eq]
                have hm2 : (prices[i * k + j]'hidx_lt).2 ∈ pFlat := by
                  dsimp only [pFlat]; rw [← hgp.2]; exact List.getElem_mem _
                have := hmem (prices[i * k + j]'hidx_lt).2 (by simp [hm2]); omega
              let b1 := ev0.set pPos (2 * (i * k + j)); let b2 := b1.set pA p.1
              let b3 := b2.set pPos (2 * (i * k + j) + 1); let b4 := b3.set pB p.2
              have t1 : Exec [] W (.setVar pPos (.bin .mul (.lit 2) (.bin .add (.bin .mul (.var pI) (.var pK)) (.var pJ))))
                  ⟨ev0, hp, [], out0⟩ ⟨b1, hp, [], out0⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, hI0, hK0, hJ0, h2W, show i < W by omega,
                  show k < W by omega, show j < W by omega, show i * k < W by omega,
                  show i * k + j < W by omega, show 2 * (i * k + j) < W by omega])
              have t2 : Exec [] W (.load pA (.var pPArr) (.var pPos)) ⟨b1, hp, [], out0⟩ ⟨b2, hp, [], out0⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := pA) (blkE := .var pPArr) (idxE := .var pPos)
                  (b := 1) (idx := 2 * (i * k + j)) (a := pFlat.toArray) ⟨b1, hp, [], out0⟩
                  (by simp [evalExpr, b1, hPA0, h1W]) (by simp [evalExpr, b1, show 2 * (i * k + j) < W by omega])
                  (by simp [hp]) (by simpa [hpLen] using show 2 * (i * k + j) < 2 * prices.length by omega)
                  (by change pFlat[2 * (i * k + j)]'(by omega) < W; dsimp only [pFlat]; rw [hgp.1, ← hp_eq]; exact haW)
                have hget : pFlat.toArray[2 * (i * k + j)]'(by simpa [hpLen] using show 2 * (i * k + j) < 2 * prices.length by omega) = p.1 := by
                  change pFlat[2 * (i * k + j)]'(by omega) = p.1; dsimp only [pFlat]; rw [hgp.1, hp_eq]
                simpa [b2, hget] using h
              have t3 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨b2, hp, [], out0⟩ ⟨b3, hp, [], out0⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, show 2 * (i * k + j) < W by omega, h1W, show 2 * (i * k + j) + 1 < W by omega])
              have t4 : Exec [] W (.load pB (.var pPArr) (.var pPos)) ⟨b3, hp, [], out0⟩ ⟨b4, hp, [], out0⟩ 1 := by
                have h := Exec.load (procs := []) (W := W) (dst := pB) (blkE := .var pPArr) (idxE := .var pPos)
                  (b := 1) (idx := 2 * (i * k + j) + 1) (a := pFlat.toArray) ⟨b3, hp, [], out0⟩
                  (by simp [evalExpr, b3, b2, b1, hPA0, h1W]) (by simp [evalExpr, b3, show 2 * (i * k + j) + 1 < W by omega])
                  (by simp [hp]) (by simpa [hpLen] using show 2 * (i * k + j) + 1 < 2 * prices.length by omega)
                  (by change pFlat[2 * (i * k + j) + 1]'(by omega) < W; dsimp only [pFlat]; rw [hgp.2, ← hp_eq]; exact hbW)
                have hget : pFlat.toArray[2 * (i * k + j) + 1]'(by simpa [hpLen] using show 2 * (i * k + j) + 1 < 2 * prices.length by omega) = p.2 := by
                  change pFlat[2 * (i * k + j) + 1]'(by omega) = p.2; dsimp only [pFlat]; rw [hgp.2, hp_eq]
                simpa [b4, hget] using h
              obtain ⟨b4r, kr, t5, hkr, hp5r⟩ := writeRatOfParts_exec_left (procs := []) (W := W)
                (posV := pA) (negV := pB) (dV := pDSafe) (sV := pS) (mV := pM) (gV := pG) (bV := pGB) (rV := pR)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (pos := p.1) (neg := p.2) (D := dSafe) (st := ⟨b4, hp, [], out0⟩)
                h1W hdSafe_pos (by simp [b4, b3, b2]) (by simp [b4]) (by simp [b4, b3, b2, b1, hDS0])
                haW hbW hdSafe_W
              let b5 := b4r.set pJ (j + 1)
              have hb4r_J : b4r pJ = j := by
                rw [hp5r _ (by decide) (by decide) (by decide) (by decide) (by decide)]
                simp [b4, b3, b2, b1, hJ0]
              have t7 : Exec [] W (.setVar pJ (.bin .add (.var pJ) (.lit 1)))
                  ⟨b4r, hp, [], out0 ++ Code.encode (Value := ℕ) (mkQ p)⟩
                  ⟨b5, hp, [], out0 ++ Code.encode (Value := ℕ) (mkQ p)⟩ 1 :=
                .setVar _ (by simp [evalExpr, evalBinOp, hb4r_J, show j < W by omega, h1W, show j + 1 < W by omega])
              obtain ⟨ev', k', hrec, hk', hpres'⟩ := ihj (j + 1) (by omega) b5 (out0 ++ Code.encode (Value := ℕ) (mkQ p)) (by omega)
                (by simp [b5, hp5r pK (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hK0])
                (by simp [b5, hp5r pI (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hI0])
                (by simp [b5, hp5r pPArr (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hPA0])
                (by simp [b5, hp5r pDSafe (by decide) (by decide) (by decide) (by decide) (by decide), b4, b3, b2, b1, hDS0])
                (by simp [b5])
              have hout : out0 ++ Code.encode (Value := ℕ) (mkQ p) ++ (row.drop (j + 1)).flatten = out0 ++ (row.drop j).flatten := by
                have hdr := List.drop_eq_getElem_cons (l := row) (i := j) (by simp [row]; omega)
                rw [hdr, List.flatten_cons]; simp [row, p, List.append_assoc]
              rw [hout] at hrec
              have hslice : (prices.drop (i * k + j)).take (k - j) =
                  p :: (prices.drop (i * k + (j + 1))).take (k - (j + 1)) := by
                rw [List.drop_eq_getElem_cons hidx_lt, show k - j = (k - (j + 1)) + 1 by omega,
                  List.take_succ_cons, hp_eq, show i * k + j + 1 = i * k + (j + 1) by omega]
              have hslice_len := padStream_flat_pairs_cons p ((prices.drop (i * k + (j + 1))).take (k - (j + 1)))
              rw [← hslice, show k - j = dj + 1 from hremJ, show k - (j + 1) = dj by omega] at hslice_len
              refine ⟨ev', _, .whileTrue hcj (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 t7))))) hrec,
                by omega, fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' => by
                  rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8' h9']
                  simp only [b5, Env.set_ne _ _ h1']
                  rw [hp5r z h5' h6' h7' h8' h9']
                  simp [b4, b3, b2, b1, Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4']⟩
          obtain ⟨ev1, kIn, hIn, hkIn, hpresIn⟩ := hInner 0 (ev.set pJ 0) (out ++ [k]) (Nat.zero_le _)
            (by simp [Env.set_ne _ _ (by decide : pK ≠ pJ), hKe])
            (by simp [Env.set_ne _ _ (by decide : pI ≠ pJ), hie])
            (by simp [Env.set_ne _ _ (by decide : pPArr ≠ pJ), hPAe])
            (by simp [Env.set_ne _ _ (by decide : pDSafe ≠ pJ), hDSe]) (by simp)
          simp only [List.drop_zero, Nat.add_zero, Nat.sub_zero] at hIn hkIn
          have hev1_I : ev1 pI = i := by
            rw [hpresIn pI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              Env.set_ne _ _ (by decide : pI ≠ pJ)]
            exact hie
          let ev2 := ev1.set pI (i + 1)
          have sInc : Exec [] W (.setVar pI (.bin .add (.var pI) (.lit 1)))
              ⟨ev1, hp, [], out ++ [k] ++ row.flatten⟩ ⟨ev2, hp, [], out ++ [k] ++ row.flatten⟩ 1 :=
            .setVar _ (by simp [evalExpr, evalBinOp, hev1_I, show i < W by omega, h1W, show i + 1 < W by omega])
          obtain ⟨ev', kRec, hRec, hkRec⟩ := ih (i + 1) (by omega) ev2 (out ++ [k] ++ row.flatten) (by omega)
            (by simp [ev2, hpresIn pN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hNe])
            (by simp [ev2, hpresIn pK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hKe])
            (by simp [ev2, hpresIn pPArr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPAe])
            (by simp [ev2, hpresIn pDSafe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hDSe])
            (by simp [ev2])
          have hout : out ++ [k] ++ row.flatten ++ (matRows.drop (i + 1)).flatten = out ++ (matRows.drop i).flatten := by
            have hdr := List.drop_eq_getElem_cons (l := matRows) (i := i) (by simp [matRows]; omega)
            rw [hdr, List.flatten_cons]; simp [matRows, row, List.append_assoc]
          rw [hout] at hRec
          have hsplit : prices.drop (i * k) =
              (prices.drop (i * k)).take k ++ prices.drop ((i + 1) * k) := by
            rw [show (i + 1) * k = i * k + k by ring, ← List.drop_drop, List.take_append_drop]
          have hsplit_len := padStream_flat_pairs_append ((prices.drop (i * k)).take k) (prices.drop ((i + 1) * k))
          rw [← hsplit] at hsplit_len
          exact ⟨ev', _, .whileTrue hc (by decide) (.seq wK (.seq sJ (.seq hIn sInc))) hRec, by omega⟩
      obtain ⟨eEnd, kOut, hOut, hkOut⟩ := hOuter 0 e15 pref (Nat.zero_le _)
        (by simp [e15, hpGH pN (by decide) (by decide) (by decide) (by decide) (by decide), e14b, e14a, e14, e13, e12g, e12s, e12d, e12, h11_N])
        (by simp [e15, hpGH pK (by decide) (by decide) (by decide) (by decide) (by decide), e14b, e14a, e14, e13, e12g, e12s, e12d, e12])
        (by simp [e15, hpGH pPArr (by decide) (by decide) (by decide) (by decide) (by decide), e14b, e14a, e14, e13, e12g, e12s, e12d, e12, hPA11])
        (by simp [e15, hpGH pDSafe (by decide) (by decide) (by decide) (by decide) (by decide), e14b, e14a, e14, e13, e12g, e12s, e12d])
        (by simp [e15])
      simp only [List.drop_zero, Nat.zero_mul, Nat.sub_zero] at hOut hkOut
      change kOut ≤ 44 * (padStream pFlat).length + 5 * n + 1 at hkOut
      have hout : pref ++ matRows.flatten =
          Code.encode (Value := ℕ) (postNativeOptOut (md, PaddedInnerOut.mk (flag, D, flows, prices))) := by
        rw [hmd_valid]
        simp only [padWord, List.cons_append, List.nil_append, postNativeOptOut, k, dSafe, sSafe,
          hfl2, hk1, hplen, and_self, ↓reduceIte, code_pubOptOutput]
        simp [pref, matRows, mkQ, γQ, gH, k, dSafe, sSafe, List.append_assoc]
      rw [hout] at hOut
      have hn_le_pPad : n ≤ (padStream pFlat).length := by
        have h1 : n ≤ n * k := Nat.le_mul_of_pos_right n hk1
        have h2 := padStream_length_ge pFlat
        omega
      refine ⟨_, _, .seq hPre (.ifTrue hc1 (by decide) (.seq lK (.ifTrue hc2 (by decide)
        (.seq sDS (.seq sSS (.seq sDG (.seq lG1 (.seq lG2 (.seq sM1 (.seq sM2
          (.seq w1 (.seq w2 (.seq wGH (.seq w6 (.seq sI0 hOut))))))))))))))),
        by omega, rfl, rfl⟩
    · have hc2 : evalExpr W e12 (.bin .and (.bin .le (.lit 1) (.var pK))
          (.bin .eq (.var pPLen) (.bin .mul (.var pN) (.var pK)))) = some 0 := by
        simp only [evalExpr, evalBinOp, e12, h11_PL, h11_N, h1W, hnkW, show k < W by omega,
          show n < W by omega, show prices.length < W by omega, ↓reduceIte, Option.bind_some,
          Env.set_self, Env.set_ne _ _ (by decide : pPLen ≠ pK), Env.set_ne _ _ (by decide : pN ≠ pK)]
        by_cases h1 : 1 ≤ k
        · have h2 : prices.length ≠ n * k := fun h2 => hkpl ⟨h1, h2⟩; simp [hnkW, h1, h2, show 0 < W by omega, h1W]
        · simp [hnkW, h1, show 0 < W by omega, h1W]
      have hout : [0, 0, 0, 0, 1, 0] =
          Code.encode (Value := ℕ) (postNativeOptOut (md, PaddedInnerOut.mk (flag, D, flows, prices))) := by
        rw [hmd_valid]
        simp only [padWord, List.cons_append, List.nil_append, postNativeOptOut, k, hfl2, true_and, hkpl, ↓reduceIte]
        exact hZeroEnc
      refine ⟨_, _, .seq hPre (.ifTrue hc1 (by decide) (.seq lK (.ifFalse hc2 (hZero6 e12)))),
        by omega, rfl, hout⟩
  · have hc1 : evalExpr W e11 (.bin .and (.bin .eq (.var pValid) (.lit 1)) (.bin .le (.lit 2) (.var pFLen))) = some 0 := by
      simp only [evalExpr, evalBinOp, h11_V, h11_FL, h1W, h2W, show flows.length < W by omega,
        ↓reduceIte, Option.bind_some]
      have hv_lt : v < W := by rcases hmd with rfl | ⟨_, _, _, rfl⟩ <;> simp [v] <;> omega
      simp only [hv_lt, ↓reduceIte]
      by_cases h1 : v = 1
      · have h2 : ¬ 2 ≤ flows.length := fun h2 => hvf ⟨h1, h2⟩; simp [h1, h2, show 0 < W by omega, h1W]
      · simp [h1, show 0 < W by omega, h1W]
    have hout : [0, 0, 0, 0, 1, 0] =
        Code.encode (Value := ℕ) (postNativeOptOut (md, PaddedInnerOut.mk (flag, D, flows, prices))) := by
      rcases hmd with rfl | ⟨n0, S0, U0, rfl⟩
      · simp only [postNativeOptOut]; exact hZeroEnc
      · have hne : ¬ 2 ≤ flows.length := fun h => hvf ⟨rfl, h⟩
        simp only [padWord, List.cons_append, List.nil_append, postNativeOptOut, hne, false_and, ↓reduceIte]
        exact hZeroEnc
    refine ⟨_, _, .seq hPre (.ifFalse hc1 (hZero6 e11)), by omega, rfl, hout⟩

end Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.NativePostCodec
