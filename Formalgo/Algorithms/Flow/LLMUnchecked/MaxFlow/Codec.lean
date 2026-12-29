import Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
import Formalgo.Data.MultiDigraph

set_option linter.all false

/-! # Linear-time `AlgoIR` pre- and post-codecs for `MaxFlow`

LLM-generated; not checked by a human.

Bridges the clean public `MultiDigraph` input/output encoding of
`Formalgo.Algorithms.MaxFlow.Statement` to the internal `BlockFlow.MaxFlow.Public.Setup.region`
input `Check.Graph` (`ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)`) and output `ℕ × ℕ × List ℕ × List ℕ`.
-/


namespace Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow.Codec

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers

/-- Public input type matching `Formalgo.Algorithms.MaxFlow.Input`. -/
abbrev PubInput := Σ n m, Σ G : MultiDigraph (Fin n) (Fin m), (G.edgeSet → ℕ) × ℕ × ℕ

/-- Public output type matching `Formalgo.Algorithms.Flow.maximumFlow`. -/
abbrev PubOutput := Σ m, Fin m → ℕ

/-- Internal solver graph type matching `BlockFlow.MaxFlow.Check.Graph`. -/
abbrev InnerGraph := ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)

/-- Internal solver output type matching `BlockFlow.MaxFlow.Output`. -/
abbrev InnerOut := ℕ × ℕ × List ℕ × List ℕ

/-- Validity test checked in linear time by `preProg`. -/
noncomputable def isValidInput (x : PubInput) : Bool :=
  open Classical in
  decide (x.2.2.1.vertexSet = Set.univ ∧ x.2.2.1.edgeSet = Set.univ ∧
    x.2.2.2.2.1 < x.1 ∧ x.2.2.2.2.2 < x.1 ∧ x.2.2.2.2.1 ≠ x.2.2.2.2.2)

/-- Maximum edge capacity (0 when `m = 0` or invalid). -/
noncomputable def capMaxOf (x : PubInput) : ℕ :=
  open Classical in
  if hE : x.2.2.1.edgeSet = Set.univ then
    (List.ofFn fun i : Fin x.2.1 => x.2.2.2.1 ⟨i, hE ▸ Set.mem_univ i⟩).foldl max 0
  else 0

/-- Packed bit parameter matching `BlockFlow.MaxFlow.Pack.labelBits`. -/
noncomputable def labelBitsOf (x : PubInput) : ℕ :=
  let n := x.1
  let m := x.2.1
  let capMax := capMaxOf x
  let inBits := 4 + 3 * Nat.clog 2 (3 * m + 4) + Nat.clog 2 (capMax + 3)
  max (Nat.log 2 n + 1) inBits

/-- Exact tape length `(m + 1) * (A * (labelBits + 1) ^ b)` on valid inputs with `m ≠ 0`, `0` otherwise. -/
noncomputable def tapeLenOf (A b : ℕ) (x : PubInput) : ℕ :=
  if isValidInput x then
    if x.2.1 = 0 then 0 else (x.2.1 + 1) * (A * (labelBitsOf x + 1) ^ b)
  else 0

/-- Metadata list `[1, n, m] ++ replicate n 0` on valid inputs with `m ≠ 0` (pre-zeroed mark array
for `postProg`), `[2, n, s]` on valid inputs with `m = 0`, or `[0, 0, 0]` on invalid inputs. -/
noncomputable def metaOf (x : PubInput) : List ℕ :=
  if isValidInput x then
    if x.2.1 = 0 then [2, x.1, x.2.2.2.2.1] else [1, x.1, x.2.1] ++ List.replicate x.1 0
  else [0, 0, 0]

/-- Internal `Check.Graph` constructed from `x` (or dummy `(2, 0, 1, [])` when invalid or `m = 0`). -/
noncomputable def innerGraphOf (x : PubInput) : InnerGraph :=
  open Classical in
  if h : x.2.2.1.vertexSet = Set.univ ∧ x.2.2.1.edgeSet = Set.univ ∧
      x.2.2.2.2.1 < x.1 ∧ x.2.2.2.2.2 < x.1 ∧ x.2.2.2.2.1 ≠ x.2.2.2.2.2 ∧ x.2.1 ≠ 0 then
    (x.1, x.2.2.2.2.1, x.2.2.2.2.2, List.ofFn fun i : Fin x.2.1 =>
      let e : x.2.2.1.edgeSet := ⟨i, h.2.1 ▸ Set.mem_univ i⟩
      let p := x.2.2.1.endpoints e
      (p.1.val, p.2.val, x.2.2.2.1 e))
  else (2, 0, 1, [])

/-- Exact `Code.encode (Value := ℕ)` of `InnerGraph`. -/
theorem code_innerGraph (g : InnerGraph) :
    Code.encode (Value := ℕ) g =
      [g.1, g.2.1, g.2.2.1, g.2.2.2.length] ++
        g.2.2.2.flatMap (fun e => [e.1, e.2.1, e.2.2]) := by
  change ([g.1] ++ ([g.2.1] ++ ([g.2.2.1] ++
    ([g.2.2.2.length] ++ g.2.2.2.flatMap (fun e => [e.1] ++ ([e.2.1] ++ [e.2.2])))))) = _
  simp

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- Exact `Code.encode (Value := ℕ)` of `PubInput` (works for EVERY `x`, valid or invalid!). -/
theorem code_pubInput (x : PubInput) :
    let ⟨n, m, G, cap, s, t⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (G.edgeSet.toFinite.toFinset.card :: epFlat) ++
      (G.edgeSet.toFinite.toFinset.card :: capList) ++ [s, t] := by
  classical
  rcases x with ⟨n, m, G, cap, s, t⟩
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  dsimp only
  change [n] ++ ([m] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ ([s] ++ [t])))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin]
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
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight fun e => by simp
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
    congr 1
    apply List.map_congr_left
    intro e _
    simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card ::
        (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]
    simp
  rw [hcardV, hcardE, hep, hcap]
  simp [List.append_assoc]

/-! ## 1. `preProg`: `PubInput → (tapeLenOf A b x, (metaOf x, innerGraphOf x))` -/

-- Variable layout for `preProg`
private abbrev vN      : Var := 0
private abbrev vM      : Var := 1
private abbrev vVCnt   : Var := 2
private abbrev vECnt   : Var := 3
private abbrev vEpLen  : Var := 4
private abbrev vEpLen2 : Var := 5
private abbrev vEpArr  : Var := 6
private abbrev vCapLen : Var := 7
private abbrev vCapArr : Var := 8
private abbrev vS      : Var := 9
private abbrev vT      : Var := 10
private abbrev vIdx    : Var := 11
private abbrev vTmp    : Var := 12
private abbrev vValid  : Var := 13
private abbrev vCapMax : Var := 14
private abbrev vLgN    : Var := 15
private abbrev vClM    : Var := 16
private abbrev vClC    : Var := 17
private abbrev vLbl    : Var := 18
private abbrev vPow    : Var := 19
private abbrev vR      : Var := 20
private abbrev vCur    : Var := 21
private abbrev vArg    : Var := 22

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
                      (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))))))

private def computeCapMaxLoop : Stmt :=
  .seq (.setVar vCapMax (.lit 0))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .less (.var vIdx) (.var vM))
        (.seq (.load vTmp (.var vCapArr) (.var vIdx))
          (.seq (.ifThenElse (.bin .less (.var vCapMax) (.var vTmp))
            (.setVar vCapMax (.var vTmp)) .skip)
            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))

private def writeZerosLoop : Stmt :=
  .seq (.setVar vIdx (.lit 0))
    (.whileLoop (.bin .less (.var vIdx) (.var vN))
      (.seq (.writeOut (.lit 0))
        (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))

private def validBranchZeroStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.bin .add (.var vN) (.lit 3)))
      (.seq (.writeOut (.lit 1))
        (.seq (.writeOut (.var vN))
          (.seq (.writeOut (.var vM))
            (.seq writeZerosLoop
              (.seq (.writeOut (.var vN))
                (.seq (.writeOut (.var vS))
                  (.seq (.writeOut (.var vT))
                    (.seq (.writeOut (.var vM))
                      emitEdgesLoop)))))))))

private def validBranchStmt (A b : ℕ) : Stmt :=
  if A = 0 then validBranchZeroStmt else
  .seq computeCapMaxLoop
    (.seq (computeLog2 vN vLgN vCur)
      (.seq (.setVar vArg (.bin .add (.bin .mul (.lit 3) (.var vM)) (.lit 4)))
        (.seq (computeClog2' vArg vClM vCur vTmp)
          (.seq (.setVar vArg (.bin .add (.var vCapMax) (.lit 3)))
            (.seq (computeClog2' vArg vClC vCur vTmp)
              (.seq (.setVar vLbl (.bin .add (.bin .add (.lit 4) (.bin .mul (.lit 3) (.var vClM))) (.var vClC)))
                (.seq (.setVar vArg (.bin .add (.var vLgN) (.lit 1)))
                  (.seq (.ifThenElse (.bin .less (.var vLbl) (.var vArg))
                    (.setVar vLbl (.var vArg)) .skip)
                    (.seq (.setVar vArg (.bin .add (.var vLbl) (.lit 1)))
                      (.seq (computePowConst vArg vPow b)
                        (.seq (.setVar vR (.bin .mul (.bin .add (.var vM) (.lit 1))
                          (.bin .mul (.lit A) (.var vPow))))
                          (.seq (.writeOut (.var vR))
                            (.seq (.writeOut (.bin .add (.var vN) (.lit 3)))
                              (.seq (.writeOut (.lit 1))
                                (.seq (.writeOut (.var vN))
                                  (.seq (.writeOut (.var vM))
                                    (.seq writeZerosLoop
                                      (.seq (.writeOut (.var vN))
                                        (.seq (.writeOut (.var vS))
                                          (.seq (.writeOut (.var vT))
                                            (.seq (.writeOut (.var vM))
                                              emitEdgesLoop)))))))))))))))))))))

private def validEmptyBranchStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 3))
      (.seq (.writeOut (.lit 2))
        (.seq (.writeOut (.var vN))
          (.seq (.writeOut (.var vS))
            (.seq (.writeOut (.lit 2))
              (.seq (.writeOut (.lit 0))
                (.seq (.writeOut (.lit 1))
                  (.writeOut (.lit 0)))))))))

private def invalidBranchStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 3))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.seq (.writeOut (.lit 2))
              (.seq (.writeOut (.lit 0))
                (.seq (.writeOut (.lit 1))
                  (.writeOut (.lit 0)))))))))

private def preMain (A b : ℕ) : Stmt :=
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
                        (.seq (.readIn vS)
                          (.seq (.readIn vT)
                            (.seq (.setVar vValid
                              (.bin .and (.bin .eq (.var vVCnt) (.var vN))
                                (.bin .and (.bin .eq (.var vECnt) (.var vM))
                                  (.bin .and (.bin .less (.var vS) (.var vN))
                                    (.bin .and (.bin .less (.var vT) (.var vN))
                                      (.bin .ne (.var vS) (.var vT)))))))
                              (.ifThenElse (.var vValid)
                                (.ifThenElse (.bin .eq (.var vM) (.lit 0))
                                  validEmptyBranchStmt
                                  (validBranchStmt A b))
                                invalidBranchStmt))))))))))))))

/-- Pre-codec program translating `PubInput` into `(tapeLenOf A b x, (metaOf x, innerGraphOf x))`. -/
def preProg (A b : ℕ) : Prog where
  procs := []
  mainLocals := 24
  main := preMain A b

theorem preProg_wf (A b : ℕ) : (preProg A b).wf := by
  refine ⟨?_, ?_, by simp [preProg]⟩
  · -- `maxVar ≤ 24`
    have hpow : (computePowConst vArg vPow b).maxVar ≤ 24 := by
      induction b with
      | zero => decide
      | succ e ih =>
        change max (computePowConst vArg vPow e).maxVar (max (vPow + 1) (max (vPow + 1) (vArg + 1))) ≤ 24
        exact max_le ih (by decide)
    have h1 : validBranchZeroStmt.maxVar ≤ 24 := by decide
    have h2 : invalidBranchStmt.maxVar ≤ 24 := by decide
    have h2e : validEmptyBranchStmt.maxVar ≤ 24 := by decide
    have h3 : computeCapMaxLoop.maxVar ≤ 24 := by decide
    have h4 : writeZerosLoop.maxVar ≤ 24 := by decide
    have h5 : emitEdgesLoop.maxVar ≤ 24 := by decide
    have h6 : (computeLog2 vN vLgN vCur).maxVar ≤ 24 := by decide
    have h7 : (computeClog2' vArg vClM vCur vTmp).maxVar ≤ 24 := by decide
    have h8 : (computeClog2' vArg vClC vCur vTmp).maxVar ≤ 24 := by decide
    have h9 : (skipN vVCnt vIdx vTmp).maxVar ≤ 24 := by decide
    have h10 : (skipN vECnt vIdx vTmp).maxVar ≤ 24 := by decide
    have h11 : (readArray vEpArr vEpLen2 vIdx vTmp).maxVar ≤ 24 := by decide
    have h12 : (readArray vCapArr vCapLen vIdx vTmp).maxVar ≤ 24 := by decide
    have hvb : (validBranchStmt A b).maxVar ≤ 24 := by
      unfold validBranchStmt
      split_ifs
      · exact h1
      · simp only [Stmt.maxVar, Expr.maxVar]
        repeat (first | refine max_le ?_ ?_ | exact hpow | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | decide)
    change (preMain A b).maxVar ≤ 24
    unfold preMain
    simp only [Stmt.maxVar, Expr.maxVar]
    repeat (first | refine max_le ?_ ?_ | exact hvb | exact h2 | exact h2e | exact h9 | exact h10 | exact h11 | exact h12 | decide)
  · unfold preProg preMain validBranchStmt
    split_ifs
    · simp [validBranchZeroStmt, validEmptyBranchStmt, invalidBranchStmt, writeZerosLoop, emitEdgesLoop, skipN_wf,
        readArray_wf, Stmt.wfCalls]
    · simp [validEmptyBranchStmt, invalidBranchStmt, computeCapMaxLoop, writeZerosLoop, emitEdgesLoop, skipN_wf,
        readArray_wf, computeLog2_wf, computeClog2'_wf, computePowConst_wf, Stmt.wfCalls]

private theorem writeZerosLoop_exec {W n : ℕ} {st : State}
    (hW : 1 < W) (hn : st.env vN = n) (hnW : n + 1 < W) :
    ∃ env' k,
      Exec [] W writeZerosLoop st
        ⟨env', st.heap, st.inStream, st.outStream ++ List.replicate n 0⟩ k ∧
      k = 3 * n + 2 ∧
      (∀ z, z ≠ vIdx → env' z = st.env z) := by
  have hloop : ∀ (i : ℕ) (env : Env) (out : List ℕ),
      i ≤ n → env vN = n → env vIdx = i →
      ∃ env' k,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vN))
          (.seq (.writeOut (.lit 0))
            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env', st.heap, st.inStream, out ++ List.replicate (n - i) 0⟩ k ∧
        k = 3 * (n - i) + 1 ∧
        (∀ z, z ≠ vIdx → env' z = env z) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro env out hi hne hie
      have hi' : i = n := by omega
      simp only [List.replicate_zero, List.append_nil]
      refine ⟨env, 1, .whileFalse ?_, by simp, fun _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hne, hie, hi', show n < W by omega, hW]
    | succ d ih =>
      intro env out hi hne hie
      have hi_lt : i < n := by omega
      have hcond : evalExpr W env (.bin .less (.var vIdx) (.var vN)) = some 1 := by
        simp [evalExpr, evalBinOp, hne, hie, show i < W by omega, show n < W by omega, hW, hi_lt]
      let e1 := env.set vIdx (i + 1)
      have hw : Exec [] W (.writeOut (.lit 0))
          ⟨env, st.heap, st.inStream, out⟩ ⟨env, st.heap, st.inStream, out ++ [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hi_s : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨env, st.heap, st.inStream, out ++ [0]⟩ ⟨e1, st.heap, st.inStream, out ++ [0]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, hW, show i + 1 < W by omega])
      obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) e1 (out ++ [0]) (by omega)
        (by simp [e1, Env.set_ne _ _ (by decide : vN ≠ vIdx), hne]) (by simp [e1])
      have hout : out ++ [0] ++ List.replicate d 0 = out ++ List.replicate (d + 1) 0 := by
        rw [List.replicate_succ, List.append_assoc]; rfl
      rw [hout] at hrec
      refine ⟨env', 1 + (1 + 1) + k', .whileTrue hcond (by decide) (.seq hw hi_s) hrec, by omega,
        fun z hz => by rw [hpres z hz]; simp [e1, Env.set_ne _ _ hz]⟩
  have h0 : Exec [] W (.setVar vIdx (.lit 0)) st
      ⟨st.env.set vIdx 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hpres⟩ := hloop 0 (st.env.set vIdx 0) st.outStream (Nat.zero_le _)
    (by simp [Env.set_ne _ _ (by decide : vN ≠ vIdx), hn]) (by simp)
  simp only [Nat.sub_zero] at hlp hk'
  exact ⟨env', 1 + k', .seq h0 hlp, by omega, fun z hz => by rw [hpres z hz]; simp [Env.set_ne _ _ hz]⟩

/-- Foldl max helper over `capArr`. -/
private theorem computeCapMaxLoop_exec {W : ℕ} {caps : List ℕ} {bCap : ℕ} {st : State}
    (hW : 1 < W) (hm : st.env vM = caps.length) (hca : st.env vCapArr = bCap)
    (hb : st.heap[bCap]? = some caps.toArray) (hbW : bCap < W)
    (hmW : caps.length + 1 < W) (hvals : ∀ v ∈ caps, v < W) :
    ∃ env' k,
      Exec [] W computeCapMaxLoop st ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k = 5 * caps.length + 3 ∧
      env' vCapMax = caps.foldl max 0 ∧
      (∀ z, z ≠ vCapMax → z ≠ vIdx → z ≠ vTmp → env' z = st.env z) := by
  have hloop : ∀ (i acc : ℕ) (env : Env),
      i ≤ caps.length → acc = (caps.take i).foldl max 0 → acc < W →
      env vM = caps.length → env vCapArr = bCap → env vCapMax = acc → env vIdx = i →
      ∃ env' k,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.load vTmp (.var vCapArr) (.var vIdx))
            (.seq (.ifThenElse (.bin .less (.var vCapMax) (.var vTmp))
              (.setVar vCapMax (.var vTmp)) .skip)
              (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
        k = 5 * (caps.length - i) + 1 ∧
        env' vCapMax = caps.foldl max 0 ∧
        (∀ z, z ≠ vCapMax → z ≠ vIdx → z ≠ vTmp → env' z = env z) := by
    intro i
    induction hrem : caps.length - i generalizing i with
    | zero =>
      intro acc env hi hacc _ hme _ hcm hie
      have hi' : i = caps.length := by omega
      have htk : caps.take i = caps := by rw [hi', List.take_length]
      refine ⟨env, 1, .whileFalse ?_, by simp, by rw [hcm, hacc, htk], fun _ _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hme, hie, hi', show caps.length < W by omega, hW]
    | succ d ih =>
      intro acc env hi hacc haccW hme hcae hcm hie
      have hi_lt : i < caps.length := by omega
      have hcond : evalExpr W env (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hme, hie, show i < W by omega,
          show caps.length < W by omega, hW, hi_lt]
      have hvW : caps[i]'hi_lt < W := hvals _ (List.getElem_mem hi_lt)
      let env1 := env.set vTmp (caps[i]'hi_lt)
      have hload : Exec [] W (.load vTmp (.var vCapArr) (.var vIdx))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCapArr)
          (idxE := .var vIdx) (b := bCap) (idx := i) (a := caps.toArray)
          ⟨env, st.heap, st.inStream, st.outStream⟩
          (by simp [evalExpr, hcae, hbW]) (by simp [evalExpr, hie, show i < W by omega])
          hb (by simpa using hi_lt) (by simpa using hvW)
        simpa [env1] using h
      have htk : caps.take (i + 1) = caps.take i ++ [caps[i]'hi_lt] :=
        List.take_succ_eq_append_getElem hi_lt
      by_cases hlt : acc < caps[i]'hi_lt
      · let env2 := env1.set vCapMax (caps[i]'hi_lt)
        let env3 := env2.set vIdx (i + 1)
        have hif : Exec [] W (.ifThenElse (.bin .less (.var vCapMax) (.var vTmp))
            (.setVar vCapMax (.var vTmp)) .skip)
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env2, st.heap, st.inStream, st.outStream⟩ 2 := by
          refine .ifTrue (v := 1) ?_ (by decide) (.setVar _ ?_)
          · simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ (by decide : vCapMax ≠ vTmp),
              hcm, haccW, hvW, hW, hlt]
          · simp [evalExpr, env1, hvW]
        have hinc : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨env2, st.heap, st.inStream, st.outStream⟩
            ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env2, env1, Env.set_ne _ _ (by decide : vIdx ≠ vCapMax),
            Env.set_ne _ _ (by decide : vIdx ≠ vTmp), hie,
            show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hres', hpres⟩ := ih (i + 1) (by omega) (caps[i]'hi_lt) env3
          (by omega)
          (by rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]; omega)
          hvW
          (by simp [env3, env2, env1, Env.set_ne _ _ (by decide : vM ≠ vIdx),
            Env.set_ne _ _ (by decide : vM ≠ vCapMax), Env.set_ne _ _ (by decide : vM ≠ vTmp), hme])
          (by simp [env3, env2, env1, Env.set_ne _ _ (by decide : vCapArr ≠ vIdx),
            Env.set_ne _ _ (by decide : vCapArr ≠ vCapMax), Env.set_ne _ _ (by decide : vCapArr ≠ vTmp), hcae])
          (by simp [env3, env2, Env.set_ne _ _ (by decide : vCapMax ≠ vIdx)])
          (by simp [env3])
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, hres', fun z hz1 hz2 hz3 => ?_⟩
        rw [hpres z hz1 hz2 hz3]
        simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
      · let env3 := env1.set vIdx (i + 1)
        have hif : Exec [] W (.ifThenElse (.bin .less (.var vCapMax) (.var vTmp))
            (.setVar vCapMax (.var vTmp)) .skip)
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env1, st.heap, st.inStream, st.outStream⟩ 2 := by
          refine .ifFalse ?_ (.skip _)
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ (by decide : vCapMax ≠ vTmp),
            hcm, haccW, hvW, hW, hlt]
        have hinc : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ (by decide : vIdx ≠ vTmp), hie,
            show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hres', hpres⟩ := ih (i + 1) (by omega) acc env3
          (by omega)
          (by rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hacc]; omega)
          haccW
          (by simp [env3, env1, Env.set_ne _ _ (by decide : vM ≠ vIdx),
            Env.set_ne _ _ (by decide : vM ≠ vTmp), hme])
          (by simp [env3, env1, Env.set_ne _ _ (by decide : vCapArr ≠ vIdx),
            Env.set_ne _ _ (by decide : vCapArr ≠ vTmp), hcae])
          (by simp [env3, env1, Env.set_ne _ _ (by decide : vCapMax ≠ vIdx),
            Env.set_ne _ _ (by decide : vCapMax ≠ vTmp), hcm])
          (by simp [env3])
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, hres', fun z hz1 hz2 hz3 => ?_⟩
        rw [hpres z hz1 hz2 hz3]
        simp [env3, env1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
  have hs1 : Exec [] W (.setVar vCapMax (.lit 0)) st
      ⟨st.env.set vCapMax 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hs2 : Exec [] W (.setVar vIdx (.lit 0))
      ⟨st.env.set vCapMax 0, st.heap, st.inStream, st.outStream⟩
      ⟨(st.env.set vCapMax 0).set vIdx 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hres', hpres⟩ := hloop 0 0 ((st.env.set vCapMax 0).set vIdx 0)
    (Nat.zero_le _) (by simp) (by omega)
    (by simp [Env.set_ne _ _ (by decide : vM ≠ vIdx), Env.set_ne _ _ (by decide : vM ≠ vCapMax), hm])
    (by simp [Env.set_ne _ _ (by decide : vCapArr ≠ vIdx), Env.set_ne _ _ (by decide : vCapArr ≠ vCapMax), hca])
    (by simp [Env.set_ne _ _ (by decide : vCapMax ≠ vIdx)]) (by simp)
  refine ⟨env', 1 + (1 + k'), .seq hs1 (.seq hs2 hlp), by omega, hres', fun z hz1 hz2 hz3 => ?_⟩
  rw [hpres z hz1 hz2 hz3]
  simp [Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]

private theorem emitEdgesLoop_exec {W : ℕ} {m bEp bCap : ℕ} {eps caps : List ℕ}
    {edges : List (ℕ × ℕ × ℕ)} {st : State}
    (hW : 1 < W) (hm : st.env vM = m)
    (hep : st.env vEpArr = bEp) (hca : st.env vCapArr = bCap)
    (hbEp : st.heap[bEp]? = some eps.toArray) (hbCap : st.heap[bCap]? = some caps.toArray)
    (hbEpW : bEp < W) (hbCapW : bCap < W)
    (hmW : 2 * m + 2 < W)
    (hlenE : edges.length = m) (hlenEp : eps.length = 2 * m) (hlenCap : caps.length = m)
    (hvalsEp : ∀ v ∈ eps, v < W) (hvalsCap : ∀ v ∈ caps, v < W)
    (hmatch : ∀ i (hi : i < m),
      edges[i]'(by omega) = (eps[2 * i]'(by omega), eps[2 * i + 1]'(by omega), caps[i]'(by omega))) :
    ∃ env' k,
      Exec [] W emitEdgesLoop st
        ⟨env', st.heap, st.inStream,
          st.outStream ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2])⟩ k ∧
      k = 10 * m + 2 := by
  have hloop : ∀ (i : ℕ) (env : Env) (out : List ℕ),
      i ≤ m → env vM = m → env vEpArr = bEp → env vCapArr = bCap → env vIdx = i →
      ∃ env' k,
        Exec [] W (.whileLoop (.bin .less (.var vIdx) (.var vM))
          (.seq (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
            (.seq (.load vTmp (.var vEpArr) (.var vArg))
              (.seq (.writeOut (.var vTmp))
                (.seq (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
                  (.seq (.load vTmp (.var vEpArr) (.var vArg))
                    (.seq (.writeOut (.var vTmp))
                      (.seq (.load vTmp (.var vCapArr) (.var vIdx))
                        (.seq (.writeOut (.var vTmp))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))))))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env', st.heap, st.inStream,
            out ++ (edges.drop i).flatMap (fun e => [e.1, e.2.1, e.2.2])⟩ k ∧
        k = 10 * (m - i) + 1 := by
    intro i
    induction hrem : m - i generalizing i with
    | zero =>
      intro env out hi hme _ _ hie
      have hi' : i = m := by omega
      have hd : edges.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hd, List.flatMap_nil, List.append_nil]
      refine ⟨env, 1, .whileFalse ?_, by simp⟩
      simp [evalExpr, evalBinOp, hme, hie, hi', show m < W by omega, hW]
    | succ d ih =>
      intro env out hi hme hepe hcae hie
      have hi_lt : i < m := by omega
      have hcond : evalExpr W env (.bin .less (.var vIdx) (.var vM)) = some 1 := by
        simp [evalExpr, evalBinOp, hme, hie, show i < W by omega, show m < W by omega, hW, hi_lt]
      have hv1W : eps[2 * i]'(by omega) < W := hvalsEp _ (List.getElem_mem (by omega))
      have hv2W : eps[2 * i + 1]'(by omega) < W := hvalsEp _ (List.getElem_mem (by omega))
      have hv3W : caps[i]'(by omega) < W := hvalsCap _ (List.getElem_mem (by omega))
      let e1 := env.set vArg (i + i)
      let e2 := e1.set vTmp (eps[2 * i]'(by omega))
      let e3 := e2.set vArg (i + i + 1)
      let e4 := e3.set vTmp (eps[2 * i + 1]'(by omega))
      let e5 := e4.set vTmp (caps[i]'(by omega))
      let e6 := e5.set vIdx (i + 1)
      have s1 : Exec [] W (.setVar vArg (.bin .add (.var vIdx) (.var vIdx)))
          ⟨env, st.heap, st.inStream, out⟩ ⟨e1, st.heap, st.inStream, out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hie, show i < W by omega, show i + i < W by omega])
      have s2 : Exec [] W (.load vTmp (.var vEpArr) (.var vArg))
          ⟨e1, st.heap, st.inStream, out⟩ ⟨e2, st.heap, st.inStream, out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vEpArr)
          (idxE := .var vArg) (b := bEp) (idx := 2 * i) (a := eps.toArray)
          ⟨e1, st.heap, st.inStream, out⟩
          (by simp [evalExpr, e1, Env.set_ne _ _ (by decide : vEpArr ≠ vArg), hepe, hbEpW])
          (by simp [evalExpr, e1, show i + i = 2 * i by omega, show 2 * i < W by omega])
          hbEp (by simpa [hlenEp] using show 2 * i < 2 * m by omega) (by simpa using hv1W)
        simpa [e2] using h
      have s3 : Exec [] W (.writeOut (.var vTmp))
          ⟨e2, st.heap, st.inStream, out⟩
          ⟨e2, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e2, hv1W])
      have s4 : Exec [] W (.setVar vArg (.bin .add (.var vArg) (.lit 1)))
          ⟨e2, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩
          ⟨e3, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e2, e1, Env.set_ne _ _ (by decide : vArg ≠ vTmp),
          show i + i < W by omega, hW, show i + i + 1 < W by omega])
      have s5 : Exec [] W (.load vTmp (.var vEpArr) (.var vArg))
          ⟨e3, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩
          ⟨e4, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vEpArr)
          (idxE := .var vArg) (b := bEp) (idx := 2 * i + 1) (a := eps.toArray)
          ⟨e3, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩
          (by simp [evalExpr, e3, e2, e1, Env.set_ne _ _ (by decide : vEpArr ≠ vArg),
            Env.set_ne _ _ (by decide : vEpArr ≠ vTmp), hepe, hbEpW])
          (by simp [evalExpr, e3, show i + i + 1 = 2 * i + 1 by omega, show 2 * i + 1 < W by omega])
          hbEp (by simpa [hlenEp] using show 2 * i + 1 < 2 * m by omega) (by simpa using hv2W)
        simpa [e4] using h
      have s6 : Exec [] W (.writeOut (.var vTmp))
          ⟨e4, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)]⟩
          ⟨e4, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e4, hv2W])
      have s7 : Exec [] W (.load vTmp (.var vCapArr) (.var vIdx))
          ⟨e4, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)]⟩
          ⟨e5, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)]⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vTmp) (blkE := .var vCapArr)
          (idxE := .var vIdx) (b := bCap) (idx := i) (a := caps.toArray)
          ⟨e4, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)]⟩
          (by simp [evalExpr, e4, e3, e2, e1, Env.set_ne _ _ (by decide : vCapArr ≠ vTmp),
            Env.set_ne _ _ (by decide : vCapArr ≠ vArg), hcae, hbCapW])
          (by simp [evalExpr, e4, e3, e2, e1, Env.set_ne _ _ (by decide : vIdx ≠ vTmp),
            Env.set_ne _ _ (by decide : vIdx ≠ vArg), hie, show i < W by omega])
          hbCap (by simpa [hlenCap] using hi_lt) (by simpa using hv3W)
        simpa [e5] using h
      have s8 : Exec [] W (.writeOut (.var vTmp))
          ⟨e5, st.heap, st.inStream, out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)]⟩
          ⟨e5, st.heap, st.inStream,
            out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)] ++ [caps[i]'(by omega)]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, e5, hv3W])
      have s9 : Exec [] W (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))
          ⟨e5, st.heap, st.inStream,
            out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)] ++ [caps[i]'(by omega)]⟩
          ⟨e6, st.heap, st.inStream,
            out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)] ++ [caps[i]'(by omega)]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1,
          Env.set_ne _ _ (by decide : vIdx ≠ vTmp), Env.set_ne _ _ (by decide : vIdx ≠ vArg),
          hie, show i < W by omega, hW, show i + 1 < W by omega])
      obtain ⟨env', k', hrec, hk'⟩ := ih (i + 1) (by omega) e6
        (out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)] ++ [caps[i]'(by omega)])
        (by omega)
        (by simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ (by decide : vM ≠ vIdx),
          Env.set_ne _ _ (by decide : vM ≠ vTmp), Env.set_ne _ _ (by decide : vM ≠ vArg), hme])
        (by simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ (by decide : vEpArr ≠ vIdx),
          Env.set_ne _ _ (by decide : vEpArr ≠ vTmp), Env.set_ne _ _ (by decide : vEpArr ≠ vArg), hepe])
        (by simp [e6, e5, e4, e3, e2, e1, Env.set_ne _ _ (by decide : vCapArr ≠ vIdx),
          Env.set_ne _ _ (by decide : vCapArr ≠ vTmp), Env.set_ne _ _ (by decide : vCapArr ≠ vArg), hcae])
        (by simp [e6])
      have hout : out ++ [eps[2 * i]'(by omega)] ++ [eps[2 * i + 1]'(by omega)] ++ [caps[i]'(by omega)] ++
          (edges.drop (i + 1)).flatMap (fun e => [e.1, e.2.1, e.2.2]) =
          out ++ (edges.drop i).flatMap (fun e => [e.1, e.2.1, e.2.2]) := by
        have hde : edges.drop i = edges[i]'(by omega) :: edges.drop (i + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hde, hmatch i hi_lt]
        simp [List.append_assoc]
      rw [hout] at hrec
      refine ⟨env', 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) + k',
        .whileTrue hcond (by decide)
          (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 s9)))))))) hrec,
        by omega⟩
  have h0 : Exec [] W (.setVar vIdx (.lit 0)) st
      ⟨st.env.set vIdx 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk'⟩ := hloop 0 (st.env.set vIdx 0) st.outStream
    (Nat.zero_le _)
    (by simp [Env.set_ne _ _ (by decide : vM ≠ vIdx), hm])
    (by simp [Env.set_ne _ _ (by decide : vEpArr ≠ vIdx), hep])
    (by simp [Env.set_ne _ _ (by decide : vCapArr ≠ vIdx), hca]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at hlp hk'
  exact ⟨env', 1 + k', .seq h0 hlp, by omega⟩

/-- Ambient word cap for `preProg A b` on input `x`. -/
noncomputable def WPre (A b : ℕ) (x : PubInput) : ℕ :=
  max (tapeLenOf A b x + 10) (4 * inputMetric x + 4 * (labelBitsOf x + 1) ^ b + 4 * A + 32)

theorem WPre_poly (A b : ℕ) :
    ∃ C d : ℕ, ∀ x : PubInput, WPre A b x + tapeLenOf A b x ≤ C * (inputMetric x + 2) ^ d := by
  have hm_le : ∀ x : PubInput, x.2.1 ≤ inputMetric x := fun ⟨n, m, G, cap, s, t⟩ =>
    le_inputMetric (⟨n, m, G, cap, s, t⟩ : PubInput) (by rw [code_pubInput]; simp)
  have hn_le : ∀ x : PubInput, x.1 ≤ inputMetric x := fun ⟨n, m, G, cap, s, t⟩ =>
    le_inputMetric (⟨n, m, G, cap, s, t⟩ : PubInput) (by rw [code_pubInput]; simp)
  have hcm_le : ∀ x : PubInput, capMaxOf x ≤ inputMetric x := by
    intro x
    unfold capMaxOf
    split_ifs with hE
    · suffices ∀ (l : List ℕ) (acc : ℕ), acc ≤ inputMetric x → (∀ v ∈ l, v ≤ inputMetric x) →
          l.foldl max acc ≤ inputMetric x from this _ 0 (Nat.zero_le _) (fun v hv => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        apply le_inputMetric x
        rcases x with ⟨n, m, G, cap, s, t⟩
        dsimp only at hE ⊢
        rw [code_pubInput]
        have hmem : cap ⟨i, hE ▸ Set.mem_univ i⟩ ∈
            (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap :=
          List.mem_map_of_mem (by simp [Finset.mem_sort])
        simp [hmem])
      intro l acc hacc hl
      induction l generalizing acc with
      | nil => exact hacc
      | cons a t ih =>
        simp only [List.foldl_cons]
        exact ih (max acc a) (max_le hacc (hl a List.mem_cons_self))
          (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    · exact Nat.zero_le _
  have hlbl_le : ∀ x : PubInput, labelBitsOf x + 1 ≤ 20 * (inputMetric x + 2) := by
    intro x
    have h1 : Nat.log 2 x.1 ≤ x.1 := Nat.log_le_self 2 x.1
    have h2 : Nat.clog 2 (3 * x.2.1 + 4) ≤ 3 * x.2.1 + 4 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have h3 : Nat.clog 2 (capMaxOf x + 3) ≤ capMaxOf x + 3 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    have hn := hn_le x; have hm := hm_le x; have hc := hcm_le x
    dsimp only [labelBitsOf]
    omega
  refine ⟨(6 * A + 10) * 20 ^ b + 50, b + 2, fun x => ?_⟩
  have hm := hm_le x
  have hl := hlbl_le x
  have hpow : (labelBitsOf x + 1) ^ b ≤ 20 ^ b * (inputMetric x + 2) ^ b := by
    calc (labelBitsOf x + 1) ^ b ≤ (20 * (inputMetric x + 2)) ^ b := Nat.pow_le_pow_left hl b
      _ = 20 ^ b * (inputMetric x + 2) ^ b := Nat.mul_pow _ _ _
  have hpow1 : (inputMetric x + 2) ^ b ≤ (inputMetric x + 2) ^ (b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hlin : inputMetric x + 2 ≤ (inputMetric x + 2) ^ (b + 2) := by
    have := Nat.pow_le_pow_right (show 0 < inputMetric x + 2 by omega) (show 1 ≤ b + 2 by omega)
    simpa only [pow_one] using this
  have h1p : 1 ≤ (inputMetric x + 2) ^ (b + 2) := Nat.pow_pos (by omega)
  have htape : tapeLenOf A b x ≤ (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) := by
    unfold tapeLenOf
    split_ifs
    · exact Nat.zero_le _
    · calc (x.2.1 + 1) * (A * (labelBitsOf x + 1) ^ b)
          ≤ (inputMetric x + 2) * (A * (20 ^ b * (inputMetric x + 2) ^ b)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left A hpow)
        _ = (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 1) := by rw [pow_succ]; ring
        _ ≤ (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Nat.zero_le _
  have h1 : 4 * (labelBitsOf x + 1) ^ b ≤ (4 * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) :=
    calc 4 * (labelBitsOf x + 1) ^ b
        ≤ 4 * (20 ^ b * (inputMetric x + 2) ^ b) := Nat.mul_le_mul_left 4 hpow
      _ = (4 * 20 ^ b) * (inputMetric x + 2) ^ b := by ring
      _ ≤ (4 * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) := Nat.mul_le_mul_left _ hpow1
  have h20 : 1 ≤ 20 ^ b := Nat.pow_pos (by decide)
  have hA20 : 4 * A ≤ 4 * A * 20 ^ b := Nat.le_mul_of_pos_right _ h20
  have h2 : 4 * inputMetric x + 4 * A + 42 ≤
      (4 * A * 20 ^ b + 46) * (inputMetric x + 2) ^ (b + 2) := by
    have h4A : 4 * A * 20 ^ b + 42 ≤ (4 * A * 20 ^ b + 42) * (inputMetric x + 2) ^ (b + 2) :=
      Nat.le_mul_of_pos_right _ h1p
    have h4m : 4 * inputMetric x ≤ 4 * (inputMetric x + 2) ^ (b + 2) := by omega
    have hdist : (4 * A * 20 ^ b + 46) * (inputMetric x + 2) ^ (b + 2) =
        (4 * A * 20 ^ b + 42) * (inputMetric x + 2) ^ (b + 2) +
        4 * (inputMetric x + 2) ^ (b + 2) := by ring
    omega
  have hWle : WPre A b x ≤ (tapeLenOf A b x + 10) +
      (4 * inputMetric x + 4 * (labelBitsOf x + 1) ^ b + 4 * A + 32) := by
    unfold WPre; omega
  have hdist : ((6 * A + 10) * 20 ^ b + 50) * (inputMetric x + 2) ^ (b + 2) =
      (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
      (4 * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
      (4 * A * 20 ^ b + 46) * (inputMetric x + 2) ^ (b + 2) +
      ((A + 6) * 20 ^ b + 4) * (inputMetric x + 2) ^ (b + 2) := by ring
  have hdist2 : ((6 * A + 10) * 20 ^ b + 50) * (inputMetric x + 2) ^ (b + 2) =
      (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
      (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
      (4 * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
      (4 * A * 20 ^ b + 46) * (inputMetric x + 2) ^ (b + 2) +
      (6 * 20 ^ b + 4) * (inputMetric x + 2) ^ (b + 2) := by ring
  calc WPre A b x + tapeLenOf A b x
      ≤ (tapeLenOf A b x + 10) + (4 * inputMetric x + 4 * (labelBitsOf x + 1) ^ b + 4 * A + 32) +
        tapeLenOf A b x := by omega
    _ = tapeLenOf A b x + tapeLenOf A b x + 4 * (labelBitsOf x + 1) ^ b + (4 * inputMetric x + 4 * A + 42) := by omega
    _ ≤ (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
        (A * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
        (4 * 20 ^ b) * (inputMetric x + 2) ^ (b + 2) +
        (4 * A * 20 ^ b + 46) * (inputMetric x + 2) ^ (b + 2) := by gcongr
    _ ≤ ((6 * A + 10) * 20 ^ b + 50) * (inputMetric x + 2) ^ (b + 2) := by rw [hdist2]; omega

private theorem preProg_step_bound (a c e f z en vl el ec len : ℕ)
    (h1 : a = 1 + 3 * vl + 1) (h2 : c = 1 + 3 * el + 1) (h3 : e = 10 * ec + 3)
    (h4 : f = 5 * ec + 3) (h5 : z = 3 * vl + 2) (h6 : en = 10 * ec + 2)
    (h7 : len = vl + el + 3 * ec + 8) :
    1 + (1 + (1 + (a + (1 + (c + (1 + (1 + (e + (1 + (f + (1 + (1 + (1 +
      ((1 + (1 + (1 + (1 + (1 + (z + (1 + (1 + (1 + (1 + en))))))))) + 1) + 1)))))))))))))) ≤
    40 * (len + 1) := by omega

private theorem preProg_step_bound_pos (a c e f kA kB kC kD kF z en vl el ec len lgN clM clC b logI : ℕ)
    (h1 : a = 1 + 3 * vl + 1) (h2 : c = 1 + 3 * el + 1) (h3 : e = 10 * ec + 3)
    (h4 : f = 5 * ec + 3) (hA : kA = 5 * ec + 3) (hB : kB = 2 + 3 * lgN + 1)
    (hC : kC ≤ 3 * clM + 6) (hD : kD ≤ 3 * clC + 6) (hF : kF = b + 1)
    (h5 : z = 3 * vl + 2) (h6 : en = 10 * ec + 2)
    (h7 : len = vl + el + 3 * ec + 8)
    (hlg : lgN ≤ logI) (hclM : clM ≤ ec + 3) (hclC : clC ≤ logI + 2) :
    1 + (1 + (1 + (a + (1 + (c + (1 + (1 + (e + (1 + (f + (1 + (1 + (1 +
      (((kA + (kB + (1 + (kC + (1 + (kD + (1 + (1 + (2 + (1 + (kF + (1 + (1 + (1 + (1 + (1 + (1 + (z + (1 + (1 + (1 + (1 + en))))))))))))))))))))) + 1) + 1))))))))))))))) ≤
    40 * (len + logI + 1) + 10 * b * (len + logI + 1) := by
  have h10b : 2 * b ≤ 10 * b * (len + logI + 1) := by
    have hpos : 1 ≤ len + logI + 1 := by omega
    calc 2 * b = 2 * b * 1 := by ring
      _ ≤ 10 * b * (len + logI + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right b (by decide)) hpos
  omega

set_option maxHeartbeats 800000 in
-- Large multi-stage execution proof of `preProg A b`.
/-- Exact linear-time execution of `preProg A b` on EVERY `x : PubInput`. -/
theorem preProg_exec (A b : ℕ) (x : PubInput) :
    ∃ st k,
      Exec (preProg A b).procs (WPre A b x) (preProg A b).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length +
        (if tapeLenOf A b x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (tapeLenOf A b x, (metaOf x, innerGraphOf x)) := by
  classical
  rcases x with ⟨n, m, G, cap, s, t⟩
  letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
  set x : PubInput := ⟨n, m, G, cap, s, t⟩
  set W := WPre A b x
  have hW_ge_met : 4 * inputMetric x + 4 * (labelBitsOf x + 1) ^ b + 4 * A + 32 ≤ W :=
    le_max_right _ _
  have hW_ge_tape : tapeLenOf A b x + 10 ≤ W := le_max_left _ _
  have hW_gt : 2 < W := by omega
  have hmet_len : (Code.encode (Value := ℕ) x).length ≤ inputMetric x := length_le_inputMetric x
  have hval_lt : ∀ v ∈ Code.encode (Value := ℕ) x, v < W := fun v hv =>
    lt_of_le_of_lt (le_inputMetric x hv) (by omega)
  let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
  let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
  let eCard := G.edgeSet.toFinite.toFinset.card
  let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
    let p := G.endpoints e; [p.1.val, p.2.val]).flatten
  let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
  have hcode : Code.encode (Value := ℕ) x =
      [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t] := code_pubInput x
  have hepFlat_len : epFlat.length = 2 * eCard := by
    have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length = eCard := by
      rw [Finset.length_sort]
      have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
      rw [h1, Finset.card_univ]
      have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
      have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
        apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
      omega
    dsimp only [epFlat]
    rw [List.length_flatten, List.map_map]
    have hconst : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
        (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
        List.replicate eCard 2 := by
      have hfn : (List.length ∘ fun e : G.edgeSet => let p := G.endpoints e; [p.1.val, p.2.val]) =
          fun _ => 2 := funext fun _ => rfl
      rw [hfn, List.map_const', hcardSub]
    rw [hconst, List.sum_replicate, smul_eq_mul]; omega
  have hcapList_len : capList.length = eCard := by
    dsimp only [capList]; rw [List.length_map, Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  have hlen_x : (Code.encode (Value := ℕ) x).length = vList.length + eList.length + 3 * eCard + 8 := by
    rw [hcode]; simp [hepFlat_len, hcapList_len]; omega
  have hmem : ∀ w, w ∈ [n, m] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t] → w < W := fun w hw =>
    hval_lt w (hcode ▸ hw)
  have hnW : n < W := hmem n (by simp)
  have hmW : m < W := hmem m (by simp)
  have hvCntW : vList.length + 1 < W := by omega
  have heCntW : eList.length + 1 < W := by omega
  have heCardW : 2 * eCard + 2 < W := by omega
  have hsW : s < W := hmem s (by simp)
  have htW : t < W := hmem t (by simp)
  -- Step 1: parse the entire input stream into variables & heap arrays `epArr` (block 0) and `capArr` (block 1)
  let r1 := m :: (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t]
  let r2 := (vList.length :: vList) ++ (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t]
  let r3 := vList ++ ((eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t])
  let r4 := (eList.length :: eList) ++ (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t]
  let r5 := eList ++ ((eCard :: epFlat) ++ (eCard :: capList) ++ [s, t])
  let r6 := (eCard :: epFlat) ++ (eCard :: capList) ++ [s, t]
  let r7 := epFlat ++ ((eCard :: capList) ++ [s, t])
  let r8 := (eCard :: capList) ++ [s, t]
  let r9 := capList ++ [s, t]
  let env1 := Env.empty.set vN n
  let env2 := env1.set vM m
  let env3 := env2.set vVCnt vList.length
  have hst1 : Exec [] W (.readIn vN) ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
      ⟨env1, [], r1, []⟩ 1 := by
    have heq : Code.encode (Value := ℕ) x = n :: r1 := by rw [hcode]; simp [r1]
    exact .readIn _ heq hnW
  have hst2 : Exec [] W (.readIn vM) ⟨env1, [], r1, []⟩ ⟨env2, [], r2, []⟩ 1 :=
    .readIn _ rfl hmW
  have hst3 : Exec [] W (.readIn vVCnt) ⟨env2, [], r2, []⟩ ⟨env3, [], r3, []⟩ 1 :=
    .readIn _ (by simp [r2, r3]) (by omega)
  obtain ⟨env4, k4, hst4, hk4, hpres4⟩ := skipN_exec (procs := []) (W := W)
    (cntV := vVCnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := vList) (rest := r4)
    (st := ⟨env3, [], r3, []⟩) (by omega) (by simp [env3]) hvCntW rfl
    (fun w hw => hmem w (by simp [hw]))
  let env5 := env4.set vECnt eList.length
  have hst5 : Exec [] W (.readIn vECnt) ⟨env4, [], r4, []⟩ ⟨env5, [], r5, []⟩ 1 :=
    .readIn _ (by simp [r4, r5]) (by omega)
  obtain ⟨env6, k6, hst6, hk6, hpres6⟩ := skipN_exec (procs := []) (W := W)
    (cntV := vECnt) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (xs := eList) (rest := r6)
    (st := ⟨env5, [], r5, []⟩) (by omega) (by simp [env5]) heCntW rfl
    (fun w hw => hmem w (by simp [hw]))
  let env7 := env6.set vEpLen eCard
  let env8 := env7.set vEpLen2 (eCard + eCard)
  have hst7 : Exec [] W (.readIn vEpLen) ⟨env6, [], r6, []⟩ ⟨env7, [], r7, []⟩ 1 :=
    .readIn _ (by simp [r6, r7]) (by omega)
  have hst8 : Exec [] W (.setVar vEpLen2 (.bin .add (.var vEpLen) (.var vEpLen)))
      ⟨env7, [], r7, []⟩ ⟨env8, [], r7, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, env7, show eCard < W by omega, show eCard + eCard < W by omega])
  obtain ⟨env9, k9, hst9, hk9, hepArr9, hpres9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vEpArr) (lenV := vEpLen2) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := epFlat) (rest := r8) (st := ⟨env8, [], r7, []⟩) (by omega)
    (by simp [env8, hepFlat_len]; omega) (by omega) (by simp; omega) rfl
    (fun w hw => hmem w (by simp [hw]))
  let env10 := env9.set vCapLen eCard
  have hst10 : Exec [] W (.readIn vCapLen) ⟨env9, [epFlat.toArray], r8, []⟩
      ⟨env10, [epFlat.toArray], r9, []⟩ 1 :=
    .readIn _ (by simp [r8, r9]) (by omega)
  obtain ⟨env11, k11, hst11, hk11, hcapArr11, hpres11⟩ := readArray_exec (procs := []) (W := W)
    (arrV := vCapArr) (lenV := vCapLen) (idxV := vIdx) (tmpV := vTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := capList) (rest := [s, t]) (st := ⟨env10, [epFlat.toArray], r9, []⟩) (by omega)
    (by simp [env10, hcapList_len]) (by omega) (by simp; omega) rfl
    (fun w hw => hmem w (by simp [hw]))
  let heap2 := [epFlat.toArray, capList.toArray]
  let env12 := env11.set vS s
  let env13 := env12.set vT t
  have hst12 : Exec [] W (.readIn vS) ⟨env11, heap2, [s, t], []⟩ ⟨env12, heap2, [t], []⟩ 1 :=
    .readIn _ rfl hsW
  have hst13 : Exec [] W (.readIn vT) ⟨env12, heap2, [t], []⟩ ⟨env13, heap2, [], []⟩ 1 :=
    .readIn _ rfl htW
  -- Recover all stored variables in `env13`
  have h_n13 : env13 vN = n := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vN ≠ vT), Env.set_ne _ _ (by decide : vN ≠ vS)]
    rw [hpres11 _ (by decide) (by decide) (by decide)]
    simp only [env10, Env.set_ne _ _ (by decide : vN ≠ vCapLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [env8, env7, Env.set_ne _ _ (by decide : vN ≠ vEpLen2), Env.set_ne _ _ (by decide : vN ≠ vEpLen)]
    rw [hpres6 _ (by decide) (by decide)]
    simp only [env5, Env.set_ne _ _ (by decide : vN ≠ vECnt)]
    rw [hpres4 _ (by decide) (by decide)]
    simp [env3, env2, env1]
  have h_m13 : env13 vM = m := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vM ≠ vT), Env.set_ne _ _ (by decide : vM ≠ vS)]
    rw [hpres11 _ (by decide) (by decide) (by decide)]
    simp only [env10, Env.set_ne _ _ (by decide : vM ≠ vCapLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [env8, env7, Env.set_ne _ _ (by decide : vM ≠ vEpLen2), Env.set_ne _ _ (by decide : vM ≠ vEpLen)]
    rw [hpres6 _ (by decide) (by decide)]
    simp only [env5, Env.set_ne _ _ (by decide : vM ≠ vECnt)]
    rw [hpres4 _ (by decide) (by decide)]
    simp [env3, env2]
  have h_vc13 : env13 vVCnt = vList.length := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vVCnt ≠ vT), Env.set_ne _ _ (by decide : vVCnt ≠ vS)]
    rw [hpres11 _ (by decide) (by decide) (by decide)]
    simp only [env10, Env.set_ne _ _ (by decide : vVCnt ≠ vCapLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [env8, env7, Env.set_ne _ _ (by decide : vVCnt ≠ vEpLen2), Env.set_ne _ _ (by decide : vVCnt ≠ vEpLen)]
    rw [hpres6 _ (by decide) (by decide)]
    simp only [env5, Env.set_ne _ _ (by decide : vVCnt ≠ vECnt)]
    rw [hpres4 _ (by decide) (by decide)]
    simp [env3]
  have h_ec13 : env13 vECnt = eList.length := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vECnt ≠ vT), Env.set_ne _ _ (by decide : vECnt ≠ vS)]
    rw [hpres11 _ (by decide) (by decide) (by decide)]
    simp only [env10, Env.set_ne _ _ (by decide : vECnt ≠ vCapLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [env8, env7, Env.set_ne _ _ (by decide : vECnt ≠ vEpLen2), Env.set_ne _ _ (by decide : vECnt ≠ vEpLen)]
    rw [hpres6 _ (by decide) (by decide)]
    simp [env5]
  have h_ep13 : env13 vEpArr = 0 := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vEpArr ≠ vT), Env.set_ne _ _ (by decide : vEpArr ≠ vS)]
    rw [hpres11 _ (by decide) (by decide) (by decide)]
    simp only [env10, Env.set_ne _ _ (by decide : vEpArr ≠ vCapLen)]
    simpa using hepArr9
  have h_cap13 : env13 vCapArr = 1 := by
    simp only [env13, env12, Env.set_ne _ _ (by decide : vCapArr ≠ vT), Env.set_ne _ _ (by decide : vCapArr ≠ vS)]
    simpa using hcapArr11
  have h_s13 : env13 vS = s := by simp [env13, env12, Env.set_ne _ _ (by decide : vS ≠ vT)]
  have h_t13 : env13 vT = t := by simp [env13]
  have hvalid_iff : (vList.length = n ∧ eList.length = m ∧ s < n ∧ t < n ∧ s ≠ t) ↔
      isValidInput x = true := by
    have hv_iff : vList.length = n ↔ G.vertexSet = Set.univ := by
      rw [code_set_fin_eq_univ_iff]; simp [vList, Finset.length_sort]
    have he_iff : eList.length = m ↔ G.edgeSet = Set.univ := by
      rw [code_set_fin_eq_univ_iff]; simp [eList, Finset.length_sort]
    simp [isValidInput, x, hv_iff, he_iff]
  let vFlag : ℕ := if isValidInput x then 1 else 0
  let env14 := env13.set vValid vFlag
  have hst14 : Exec [] W (.setVar vValid
      (.bin .and (.bin .eq (.var vVCnt) (.var vN))
        (.bin .and (.bin .eq (.var vECnt) (.var vM))
          (.bin .and (.bin .less (.var vS) (.var vN))
            (.bin .and (.bin .less (.var vT) (.var vN))
              (.bin .ne (.var vS) (.var vT)))))))
      ⟨env13, heap2, [], []⟩ ⟨env14, heap2, [], []⟩ 1 := by
    refine .setVar _ ?_
    have hvF : (if vList.length = n ∧ eList.length = m ∧ s < n ∧ t < n ∧ s ≠ t then 1 else 0) = vFlag := by
      dsimp only [vFlag]; by_cases h : isValidInput x = true
      · rw [if_pos (hvalid_iff.mpr h), if_pos h]
      · rw [if_neg (fun hp => h (hvalid_iff.mp hp)), if_neg h]
    simp only [evalExpr, evalBinOp, h_vc13, h_n13, h_ec13, h_m13, h_s13, h_t13,
      show vList.length < W by omega, hnW, show eList.length < W by omega, hmW, hsW, htW,
      show 1 < W by omega, ↓reduceIte, Option.bind_some]
    by_cases h1 : vList.length = n <;> by_cases h2 : eList.length = m <;>
      by_cases h3 : s < n <;> by_cases h4 : t < n <;> by_cases h5 : s ≠ t <;>
      simp [h1, h2, h3, h4, h5, ← hvF]
  have hparse : Exec [] W
      (.seq (.readIn vN) (.seq (.readIn vM) (.seq (.readIn vVCnt) (.seq (skipN vVCnt vIdx vTmp)
        (.seq (.readIn vECnt) (.seq (skipN vECnt vIdx vTmp) (.seq (.readIn vEpLen)
          (.seq (.setVar vEpLen2 (.bin .add (.var vEpLen) (.var vEpLen)))
            (.seq (readArray vEpArr vEpLen2 vIdx vTmp) (.seq (.readIn vCapLen)
              (.seq (readArray vCapArr vCapLen vIdx vTmp) (.seq (.readIn vS)
                (.seq (.readIn vT) (.setVar vValid
                  (.bin .and (.bin .eq (.var vVCnt) (.var vN))
                    (.bin .and (.bin .eq (.var vECnt) (.var vM))
                      (.bin .and (.bin .less (.var vS) (.var vN))
                        (.bin .and (.bin .less (.var vT) (.var vN))
                          (.bin .ne (.var vS) (.var vT))))))))))))))))))))
      ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ ⟨env14, heap2, [], []⟩
      (1 + (1 + (1 + (k4 + (1 + (k6 + (1 + (1 + (k9 + (1 + (k11 + (1 + (1 + 1))))))))))))) :=
    .seq hst1 (.seq hst2 (.seq hst3 (.seq hst4 (.seq hst5 (.seq hst6 (.seq hst7 (.seq hst8
      (.seq hst9 (.seq hst10 (.seq hst11 (.seq hst12 (.seq hst13 hst14))))))))))))
  -- Step 2: execute the valid or invalid branch
  by_cases hval : isValidInput x = true
  · have hcond_val : evalExpr W env14 (.var vValid) = some 1 := by
      simp [evalExpr, env14, vFlag, hval, show 1 < W by omega]
    obtain ⟨hV, hE, hs_lt, ht_lt, hst_ne⟩ :
        G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ s < n ∧ t < n ∧ s ≠ t := by
      simpa [isValidInput, x] using hval
    have heCard_eq : eCard = m := by
      dsimp only [eCard]; rw [← code_set_fin_eq_univ_iff]; exact hE
    have hsortE := code_edgeSet_sort_full hE
    have hcapList_eq : capList = List.ofFn fun i : Fin m => cap ⟨i, hE ▸ Set.mem_univ i⟩ := by
      dsimp only [capList]
      rw [hsortE, List.map_map]
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hepFlat_eq : epFlat = (List.ofFn fun i : Fin m =>
        let p := G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩; [p.1.val, p.2.val]).flatten := by
      dsimp only [epFlat]
      rw [hsortE, List.map_map]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hcapMax_eq : capMaxOf x = capList.foldl max 0 := by
      unfold capMaxOf; dsimp only [x]; rw [dif_pos hE, hcapList_eq]
    have h_m14 : env14 vM = m := by simp [env14, Env.set_ne _ _ (by decide : vM ≠ vValid), h_m13]
    have h_n14 : env14 vN = n := by simp [env14, Env.set_ne _ _ (by decide : vN ≠ vValid), h_n13]
    have h_s14 : env14 vS = s := by simp [env14, Env.set_ne _ _ (by decide : vS ≠ vValid), h_s13]
    have h_t14 : env14 vT = t := by simp [env14, Env.set_ne _ _ (by decide : vT ≠ vValid), h_t13]
    have h_ep14 : env14 vEpArr = 0 := by simp [env14, Env.set_ne _ _ (by decide : vEpArr ≠ vValid), h_ep13]
    have h_cap14 : env14 vCapArr = 1 := by simp [env14, Env.set_ne _ _ (by decide : vCapArr ≠ vValid), h_cap13]
    have hvList_len : vList.length = n := (hvalid_iff.mpr hval).1
    have heList_len : eList.length = m := (hvalid_iff.mpr hval).2.1
    have hn_met : n ≤ inputMetric x := le_inputMetric x (by rw [hcode]; simp)
    let edges : List (ℕ × ℕ × ℕ) := List.ofFn fun i : Fin m =>
      let e : G.edgeSet := ⟨i, hE ▸ Set.mem_univ i⟩
      let p := G.endpoints e
      (p.1.val, p.2.val, cap e)
    have hmatch : ∀ i (hi : i < m),
        edges[i]'(by simp [edges, hi]) =
          (epFlat[2 * i]'(by rw [hepFlat_len, heCard_eq]; omega),
           epFlat[2 * i + 1]'(by rw [hepFlat_len, heCard_eq]; omega),
           capList[i]'(by rw [hcapList_len, heCard_eq]; omega)) := by
      have hflat_len : ∀ (k : ℕ) (f : Fin k → ℕ × ℕ),
          ((List.ofFn fun j : Fin k => [(f j).1, (f j).2]).flatten).length = 2 * k := by
        intro k f
        rw [List.length_flatten, List.map_ofFn]
        have hfn : (List.length ∘ fun j : Fin k => [(f j).1, (f j).2]) = fun _ => 2 := funext fun _ => rfl
        rw [hfn, List.ofFn_const, List.sum_replicate, smul_eq_mul]; omega
      have hflat_get : ∀ (k : ℕ) (f : Fin k → ℕ × ℕ) (i : ℕ) (hi : i < k),
          ((List.ofFn fun j : Fin k => [(f j).1, (f j).2]).flatten)[2 * i]'(by rw [hflat_len]; omega) = (f ⟨i, hi⟩).1 ∧
          ((List.ofFn fun j : Fin k => [(f j).1, (f j).2]).flatten)[2 * i + 1]'(by rw [hflat_len]; omega) = (f ⟨i, hi⟩).2 := by
        intro k
        induction k with
        | zero => intro _ _ hi; omega
        | succ m' ih =>
          intro f i hi
          cases i with
          | zero => simp [List.ofFn_succ]
          | succ i' =>
            simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append]
            have h1 := ih (fun j => f j.succ) i' (by omega)
            have h2i : 2 * (i' + 1) = (2 * i') + 2 := by omega
            have h2i1 : 2 * (i' + 1) + 1 = (2 * i' + 1) + 2 := by omega
            constructor
            · simpa [h2i] using h1.1
            · simpa [h2i1] using h1.2
      intro i hi
      have hfg := hflat_get m (fun j => let p := G.endpoints ⟨j, hE ▸ Set.mem_univ j⟩; (p.1.val, p.2.val)) i hi
      simp only [edges, List.getElem_ofFn, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hepFlat_eq] using hfg.1.symm
      · simpa only [hepFlat_eq] using hfg.2.symm
      · simp [hcapList_eq]
    have hvList_len : vList.length = n := by
      dsimp only [vList]; rw [List.length_map, Finset.length_sort, ← code_set_fin_eq_univ_iff]; exact hV
    have heList_len : eList.length = m := by
      dsimp only [eList]; rw [List.length_map, Finset.length_sort, ← code_set_fin_eq_univ_iff]; exact hE
    by_cases hm0 : m = 0
    · -- Valid input with `m = 0`: emit `[0, 3, 2, n, s, 2, 0, 1, 0]`
      have hcond_m0 : evalExpr W env14 (.bin .eq (.var vM) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, h_m14, hm0, show 0 < W by omega, show 1 < W by omega]
      have hE1 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], []⟩ ⟨env14, heap2, [], [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hE2 : Exec [] W (.writeOut (.lit 3)) ⟨env14, heap2, [], [0]⟩ ⟨env14, heap2, [], [0, 3]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 3 < W by omega])
      have hE3 : Exec [] W (.writeOut (.lit 2)) ⟨env14, heap2, [], [0, 3]⟩ ⟨env14, heap2, [], [0, 3, 2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 2 < W by omega])
      have hE4 : Exec [] W (.writeOut (.var vN)) ⟨env14, heap2, [], [0, 3, 2]⟩ ⟨env14, heap2, [], [0, 3, 2, n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h_n14, hnW])
      have hE5 : Exec [] W (.writeOut (.var vS)) ⟨env14, heap2, [], [0, 3, 2, n]⟩ ⟨env14, heap2, [], [0, 3, 2, n, s]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h_s14, hsW])
      have hE6 : Exec [] W (.writeOut (.lit 2)) ⟨env14, heap2, [], [0, 3, 2, n, s]⟩ ⟨env14, heap2, [], [0, 3, 2, n, s, 2]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 2 < W by omega])
      have hE7 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 2, n, s, 2]⟩ ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hE8 : Exec [] W (.writeOut (.lit 1)) ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0]⟩ ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0, 1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have hE9 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0, 1]⟩ ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0, 1, 0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hbr : Exec [] W validEmptyBranchStmt ⟨env14, heap2, [], []⟩
          ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0, 1, 0]⟩ (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) :=
        .seq hE1 (.seq hE2 (.seq hE3 (.seq hE4 (.seq hE5 (.seq hE6 (.seq hE7 (.seq hE8 hE9)))))))
      have hfull : Exec (preProg A b).procs W (preProg A b).main
          ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
          ⟨env14, heap2, [], [0, 3, 2, n, s, 2, 0, 1, 0]⟩
          (1 + (1 + (1 + (k4 + (1 + (k6 + (1 + (1 + (k9 + (1 + (k11 + (1 + (1 + (1 + ((1 + 9) + 1))))))))))))))) :=
        .seq hst1 (.seq hst2 (.seq hst3 (.seq hst4 (.seq hst5 (.seq hst6 (.seq hst7 (.seq hst8
          (.seq hst9 (.seq hst10 (.seq hst11 (.seq hst12 (.seq hst13 (.seq hst14
            (.ifTrue hcond_val (by decide) (.ifTrue hcond_m0 (by decide) hbr)))))))))))))))
      have ht_eq : tapeLenOf A b x = 0 := by unfold tapeLenOf; rw [if_pos hval, if_pos hm0]
      have hout_eq : [0, 3, 2, n, s, 2, 0, 1, 0] =
          Code.encode (Value := ℕ) (tapeLenOf A b x, (metaOf x, innerGraphOf x)) := by
        have hm_eq : metaOf x = [2, n, s] := by unfold metaOf; rw [if_pos hval, if_pos hm0]
        have hg_eq : innerGraphOf x = (2, 0, 1, []) := by
          unfold innerGraphOf; dsimp only [x]
          rw [dif_neg]; intro h; exact h.2.2.2.2.2 hm0
        change _ = [tapeLenOf A b x] ++ (Code.encode (Value := ℕ) (metaOf x) ++
          Code.encode (Value := ℕ) (innerGraphOf x))
        rw [ht_eq, hm_eq, hg_eq, code_list_nat, code_innerGraph]
        simp
      refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
      rw [ht_eq, if_pos rfl, Nat.add_zero]
      have h40 : 40 * ((Code.encode (Value := ℕ) x).length + 1) ≤
          (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact le_trans (by omega : _ ≤ 40 * ((Code.encode (Value := ℕ) x).length + 1)) h40
    have hcond_mne : evalExpr W env14 (.bin .eq (.var vM) (.lit 0)) = some 0 := by
      simp [evalExpr, evalBinOp, h_m14, hm0, hmW, show 0 < W by omega, show 1 < W by omega]
    by_cases hA0 : A = 0
    · subst hA0
      have htape0 : tapeLenOf 0 b x = 0 := by unfold tapeLenOf; simp
      let hdr1 := [0, n + 3, 1, n, m]
      let hdr := hdr1 ++ List.replicate n 0 ++ [n, s, t, m]
      have hW1 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], []⟩ ⟨env14, heap2, [], [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hW2 : Exec [] W (.writeOut (.bin .add (.var vN) (.lit 3))) ⟨env14, heap2, [], [0]⟩
          ⟨env14, heap2, [], [0, n + 3]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, evalBinOp, h_n14, hnW, show 3 < W by omega, show n + 3 < W by omega])
      have hW3 : Exec [] W (.writeOut (.lit 1)) ⟨env14, heap2, [], [0, n + 3]⟩ ⟨env14, heap2, [], [0, n + 3, 1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have hW4 : Exec [] W (.writeOut (.var vN)) ⟨env14, heap2, [], [0, n + 3, 1]⟩ ⟨env14, heap2, [], [0, n + 3, 1, n]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h_n14, hnW])
      have hW5 : Exec [] W (.writeOut (.var vM)) ⟨env14, heap2, [], [0, n + 3, 1, n]⟩ ⟨env14, heap2, [], hdr1⟩ 1 :=
        .writeOut _ (by simp [evalExpr, h_m14, hmW])
      obtain ⟨eZ, kZ, hZ, hkZ, hpresZ⟩ := writeZerosLoop_exec (W := W) (n := n)
        (st := ⟨env14, heap2, [], hdr1⟩) (by omega) h_n14 (by omega)
      have hW6 : Exec [] W (.writeOut (.var vN)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0⟩
          ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩ 1 :=
        .writeOut _ (by rw [evalExpr]; simp [hpresZ vN (by decide), h_n14, hnW])
      have hW7 : Exec [] W (.writeOut (.var vS)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩
          ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩ 1 := by
        have h : Exec [] W (.writeOut (.var vS)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩
            ⟨eZ, heap2, [], (hdr1 ++ List.replicate n 0 ++ [n]) ++ [s]⟩ 1 :=
          .writeOut _ (by rw [evalExpr]; simp [hpresZ vS (by decide), h_s14, hsW])
        simpa [List.append_assoc] using h
      have hW8 : Exec [] W (.writeOut (.var vT)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩
          ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩ 1 := by
        have h : Exec [] W (.writeOut (.var vT)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩
            ⟨eZ, heap2, [], (hdr1 ++ List.replicate n 0 ++ [n, s]) ++ [t]⟩ 1 :=
          .writeOut _ (by rw [evalExpr]; simp [hpresZ vT (by decide), h_t14, htW])
        simpa [List.append_assoc] using h
      have hW9 : Exec [] W (.writeOut (.var vM)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩
          ⟨eZ, heap2, [], hdr⟩ 1 := by
        have h : Exec [] W (.writeOut (.var vM)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩
            ⟨eZ, heap2, [], (hdr1 ++ List.replicate n 0 ++ [n, s, t]) ++ [m]⟩ 1 :=
          .writeOut _ (by rw [evalExpr]; simp [hpresZ vM (by decide), h_m14, hmW])
        simpa [hdr, List.append_assoc] using h
      obtain ⟨eEnd, kEnd, hEnd, hkEnd⟩ := emitEdgesLoop_exec (W := W) (m := m) (bEp := 0) (bCap := 1)
        (eps := epFlat) (caps := capList) (edges := edges) (st := ⟨eZ, heap2, [], hdr⟩) (by omega)
        (by dsimp only; rw [hpresZ vM (by decide)]; exact h_m14)
        (by dsimp only; rw [hpresZ vEpArr (by decide)]; exact h_ep14)
        (by dsimp only; rw [hpresZ vCapArr (by decide)]; exact h_cap14) (by simp [heap2]) (by simp [heap2]) (by omega) (by omega)
        (by rw [← heCard_eq]; exact heCardW) (by simp [edges])
        (by rw [hepFlat_len, heCard_eq]) (by rw [hcapList_len, heCard_eq])
        (fun w hw => hmem w (by simp [hw])) (fun w hw => hmem w (by simp [hw])) hmatch
      have hbr : Exec [] W (validBranchStmt 0 b) ⟨env14, heap2, [], []⟩
          ⟨eEnd, heap2, [], hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2])⟩
          (1 + (1 + (1 + (1 + (1 + (kZ + (1 + (1 + (1 + (1 + kEnd)))))))))) := by
        unfold validBranchStmt; rw [if_pos rfl]
        exact .seq hW1 (.seq hW2 (.seq hW3 (.seq hW4 (.seq hW5 (.seq hZ (.seq hW6 (.seq hW7
          (.seq hW8 (.seq hW9 hEnd)))))))))
      let kfull := 1 + (1 + (1 + (k4 + (1 + (k6 + (1 + (1 + (k9 + (1 + (k11 + (1 + (1 + (1 +
        ((1 + (1 + (1 + (1 + (1 + (kZ + (1 + (1 + (1 + (1 + kEnd))))))))) + 1) + 1))))))))))))))
      have hfull : Exec (preProg 0 b).procs W (preProg 0 b).main
          ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
          ⟨eEnd, heap2, [], hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2])⟩ kfull :=
        .seq hst1 (.seq hst2 (.seq hst3 (.seq hst4 (.seq hst5 (.seq hst6 (.seq hst7 (.seq hst8
          (.seq hst9 (.seq hst10 (.seq hst11 (.seq hst12 (.seq hst13 (.seq hst14
            (.ifTrue hcond_val (by decide) (.ifFalse hcond_mne hbr)))))))))))))))
      have hout_eq : hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2]) =
          Code.encode (Value := ℕ) (tapeLenOf 0 b x, (metaOf x, innerGraphOf x)) := by
        have hm_eq : metaOf x = [1, n, m] ++ List.replicate n 0 := by unfold metaOf; rw [if_pos hval, if_neg hm0]
        have hg_eq : innerGraphOf x = (n, s, t, edges) := by
          unfold innerGraphOf; dsimp only [x]; rw [dif_pos ⟨hV, hE, hs_lt, ht_lt, hst_ne, hm0⟩]
        change _ = [tapeLenOf 0 b x] ++ (Code.encode (Value := ℕ) (metaOf x) ++
          Code.encode (Value := ℕ) (innerGraphOf x))
        rw [htape0, hm_eq, hg_eq, code_list_nat, code_innerGraph]
        simp [hdr, hdr1, edges, List.append_assoc]
      refine ⟨_, kfull, hfull, ?_, rfl, hout_eq⟩
      have h40 : 40 * ((Code.encode (Value := ℕ) x).length + 1) ≤
          (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length +
            (if tapeLenOf 0 b x = 0 then 0 else TDMachine.logInputSize x) + 1) := by
        rw [htape0, if_pos rfl, Nat.add_zero]
        exact Nat.mul_le_mul_right _ (by omega)
      have hkfull : kfull ≤ 40 * ((Code.encode (Value := ℕ) x).length + 1) := by
        have hk9' : k9 = 10 * eCard + 3 := by rw [hk9, hepFlat_len]; omega
        have hk11' : k11 = 5 * eCard + 3 := by rw [hk11, hcapList_len]; omega
        exact preProg_step_bound k4 k6 k9 k11 kZ kEnd vList.length eList.length eCard
          (Code.encode (Value := ℕ) x).length hk4 hk6 hk9' hk11'
          (by rw [hkZ, hvList_len]) (by rw [hkEnd, ← heCard_eq]) hlen_x
      exact le_trans hkfull h40
    -- `A ≠ 0` case: `tapeLenOf A b x > 0`
    have htape_pos : tapeLenOf A b x ≠ 0 := by
      unfold tapeLenOf; rw [if_pos hval, if_neg hm0]
      have h1 : 1 ≤ m + 1 := Nat.succ_pos m
      have h2 : 1 ≤ A := by omega
      have h3 : 1 ≤ (labelBitsOf x + 1) ^ b := Nat.pow_pos (Nat.succ_pos _)
      have h4 : 1 ≤ A * (labelBitsOf x + 1) ^ b := Nat.mul_pos h2 h3
      have h5 : 1 ≤ (m + 1) * (A * (labelBitsOf x + 1) ^ b) := Nat.mul_pos h1 h4
      exact Nat.ne_of_gt h5
    -- 2a: computeCapMaxLoop
    obtain ⟨eA, kA, hA, hkA, hcmA, hpresA⟩ := computeCapMaxLoop_exec (W := W)
      (caps := capList) (bCap := 1) (st := ⟨env14, heap2, [], []⟩) (by omega)
      (by dsimp only; rw [h_m14, hcapList_len, heCard_eq]) h_cap14 (by simp [heap2]) (by omega)
      (by rw [hcapList_len, heCard_eq]; omega) (fun w hw => hmem w (by simp [hw]))
    have hcm_eq : eA vCapMax = capMaxOf x := hcmA.trans hcapMax_eq.symm
    have hcm_lt : capMaxOf x ≤ inputMetric x := by
      rw [hcapMax_eq]
      suffices ∀ (l : List ℕ) (acc : ℕ), acc ≤ inputMetric x → (∀ w ∈ l, w ≤ inputMetric x) →
          l.foldl max acc ≤ inputMetric x from this capList 0 (Nat.zero_le _)
            (fun w hw => le_inputMetric x (by rw [hcode]; simp [hw]))
      intro l acc hacc hl
      induction l generalizing acc with
      | nil => exact hacc
      | cons a rest ih =>
        simp only [List.foldl_cons]
        exact ih (max acc a) (max_le hacc (hl a List.mem_cons_self))
          (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    -- 2b: computeLog2 vN vLgN vCur
    have hlogN_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    obtain ⟨eB, kB, hB, hkB, hlgB, hpresB⟩ := computeLog2_exec (procs := []) (W := W)
      (xV := vN) (resV := vLgN) (curV := vCur) (by decide) (x := n) (st := ⟨eA, heap2, [], []⟩)
      hW_gt (by dsimp only; rw [hpresA vN (by decide) (by decide) (by decide)]; exact h_n14) hnW (by omega)
    -- 2c: vArg := 3 * m + 4, computeClog2' vArg vClM vCur vTmp
    let eC0 := eB.set vArg (3 * m + 4)
    have h_mB : eB vM = m := by
      rw [hpresB vM (by decide) (by decide)]; dsimp only
      rw [hpresA vM (by decide) (by decide) (by decide)]; exact h_m14
    have hm_met : m ≤ inputMetric x := le_inputMetric x (by rw [hcode]; simp)
    have hC0 : Exec [] W (.setVar vArg (.bin .add (.bin .mul (.lit 3) (.var vM)) (.lit 4)))
        ⟨eB, heap2, [], []⟩ ⟨eC0, heap2, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, h_mB, show 3 < W by omega, hmW,
        show 3 * m < W by omega, show 4 < W by omega, show 3 * m + 4 < W by omega])
    have hclM_le : Nat.clog 2 (3 * m + 4) ≤ 3 * m + 4 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    obtain ⟨eC, kC, hC, hkC, hclMC, hpresC⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vArg) (resV := vClM) (curV := vCur) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := 3 * m + 4) (st := ⟨eC0, heap2, [], []⟩)
      hW_gt (by simp [eC0]) (by omega) (by omega)
    -- 2d: vArg := capMax + 3, computeClog2' vArg vClC vCur vTmp
    have h_cmC : eC vCapMax = capMaxOf x := by
      rw [hpresC vCapMax (by decide) (by decide) (by decide)]; dsimp only
      simp only [eC0, Env.set_ne _ _ (by decide : vCapMax ≠ vArg)]
      rw [hpresB vCapMax (by decide) (by decide)]; exact hcm_eq
    let eD0 := eC.set vArg (capMaxOf x + 3)
    have hD0 : Exec [] W (.setVar vArg (.bin .add (.var vCapMax) (.lit 3)))
        ⟨eC, heap2, [], []⟩ ⟨eD0, heap2, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, h_cmC, show capMaxOf x < W by omega,
        show 3 < W by omega, show capMaxOf x + 3 < W by omega])
    have hclC_le : Nat.clog 2 (capMaxOf x + 3) ≤ capMaxOf x + 3 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
    obtain ⟨eD, kD, hD, hkD, hclCD, hpresD⟩ := computeClog2'_exec (procs := []) (W := W)
      (xV := vArg) (resV := vClC) (curV := vCur) (tmpV := vTmp)
      (by decide) (by decide) (by decide) (x := capMaxOf x + 3) (st := ⟨eD0, heap2, [], []⟩)
      hW_gt (by simp [eD0]) (by omega) (by omega)
    -- 2e: vLbl := max (lgN + 1) (4 + 3 * clM + clC), vPow := (vLbl + 1) ^ b, vR := (m + 1) * (A * vPow)
    let inBits := 4 + 3 * Nat.clog 2 (3 * m + 4) + Nat.clog 2 (capMaxOf x + 3)
    let lbl := labelBitsOf x
    have hlbl_eq : lbl = max (Nat.log 2 n + 1) inBits := rfl
    have h_clMD : eD vClM = Nat.clog 2 (3 * m + 4) := by
      rw [hpresD _ (by decide) (by decide) (by decide)]
      simp only [eD0, Env.set_ne _ _ (by decide : vClM ≠ vArg), hclMC]
    have h_lgND : eD vLgN = Nat.log 2 n := by
      rw [hpresD _ (by decide) (by decide) (by decide)]
      simp only [eD0, Env.set_ne _ _ (by decide : vLgN ≠ vArg)]
      rw [hpresC _ (by decide) (by decide) (by decide)]
      simp only [eC0, Env.set_ne _ _ (by decide : vLgN ≠ vArg), hlgB]
    have hclM_log : Nat.clog 2 (3 * m + 4) ≤ 3 * (m + 1) + 1 := by omega
    have hclC_log : Nat.clog 2 (capMaxOf x + 3) ≤ capMaxOf x + 3 := hclC_le
    have hinBits_lt : inBits < W := by
      have h1 : Nat.clog 2 (3 * m + 4) ≤ Nat.log 2 (3 * m + 4) + 1 := by
        have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 * m + 4)
        exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt this)
      have h2 : Nat.log 2 (3 * m + 4) ≤ 3 * m + 4 := Nat.log_le_self _ _
      have h3 : 4 + 3 * Nat.clog 2 (3 * m + 4) ≤ 4 + 3 * (3 * m + 4) := by omega
      -- Wait: `3 * (3 * m + 4)` could exceed `4 * inputMetric x` if `m = inputMetric x`!
      -- Tighter bound: `Nat.clog 2 (3 * m + 4) ≤ m + 3` for all `m`!
      have htight : Nat.clog 2 (3 * m + 4) ≤ m + 3 := by
        refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
        have hpow_ge : ∀ k : ℕ, 3 * k + 4 ≤ 2 ^ (k + 3) := by
          intro k; induction k with
          | zero => decide
          | succ k ih => rw [pow_succ]; omega
        exact hpow_ge m
      dsimp only [inBits]; omega
    let eE1 := eD.set vLbl inBits
    let eE2 := eE1.set vArg (Nat.log 2 n + 1)
    let eE3 := if inBits < Nat.log 2 n + 1 then eE2.set vLbl (Nat.log 2 n + 1) else eE2
    have h_lbl3 : eE3 vLbl = lbl := by
      rw [hlbl_eq]; dsimp only [eE3]
      split_ifs with h <;> simp [eE2, eE1, Env.set_ne _ _ (by decide : vLbl ≠ vArg)] <;> omega
    have hE1 : Exec [] W (.setVar vLbl (.bin .add (.bin .add (.lit 4) (.bin .mul (.lit 3) (.var vClM))) (.var vClC)))
        ⟨eD, heap2, [], []⟩ ⟨eE1, heap2, [], []⟩ 1 :=
      .setVar _ (by
        have h3cl : 3 * Nat.clog 2 (3 * m + 4) < W := by dsimp only [inBits] at hinBits_lt; omega
        simp [evalExpr, evalBinOp, h_clMD, hclCD, show 4 < W by omega, show 3 < W by omega,
          show Nat.clog 2 (3 * m + 4) < W by omega, h3cl,
          show 4 + 3 * Nat.clog 2 (3 * m + 4) < W by dsimp only [inBits] at hinBits_lt; omega,
          show Nat.clog 2 (capMaxOf x + 3) < W by omega,
          show 4 + 3 * Nat.clog 2 (3 * m + 4) + Nat.clog 2 (capMaxOf x + 3) < W from hinBits_lt, inBits])
    have hE2 : Exec [] W (.setVar vArg (.bin .add (.var vLgN) (.lit 1)))
        ⟨eE1, heap2, [], []⟩ ⟨eE2, heap2, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, eE1, Env.set_ne _ _ (by decide : vLgN ≠ vLbl),
        h_lgND, show Nat.log 2 n < W by omega, show 1 < W by omega, show Nat.log 2 n + 1 < W by omega])
    have hE3 : Exec [] W (.ifThenElse (.bin .less (.var vLbl) (.var vArg)) (.setVar vLbl (.var vArg)) .skip)
        ⟨eE2, heap2, [], []⟩ ⟨eE3, heap2, [], []⟩ 2 := by
      dsimp only [eE3]
      by_cases hlt : inBits < Nat.log 2 n + 1
      · rw [if_pos hlt]
        refine .ifTrue (v := 1) ?_ (by decide) (.setVar _ ?_)
        · simp [evalExpr, evalBinOp, eE2, eE1, Env.set_ne _ _ (by decide : vLbl ≠ vArg),
            hinBits_lt, show Nat.log 2 n + 1 < W by omega, show 1 < W by omega, show inBits ≤ Nat.log 2 n by omega]
        · simp [evalExpr, eE2, show Nat.log 2 n + 1 < W by omega]
      · rw [if_neg hlt]
        refine .ifFalse ?_ (.skip _)
        simp [evalExpr, evalBinOp, eE2, eE1, Env.set_ne _ _ (by decide : vLbl ≠ vArg),
          hinBits_lt, show Nat.log 2 n + 1 < W by omega, show 1 < W by omega, show ¬(inBits ≤ Nat.log 2 n) by omega]
    let eE4 := eE3.set vArg (lbl + 1)
    have hlbl1_lt : lbl + 1 < W := by
      have : lbl ≤ max (Nat.log 2 n + 1) inBits := le_rfl
      omega
    have hE4 : Exec [] W (.setVar vArg (.bin .add (.var vLbl) (.lit 1)))
        ⟨eE3, heap2, [], []⟩ ⟨eE4, heap2, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, h_lbl3, show lbl < W by omega,
        show 1 < W by omega, hlbl1_lt])
    have hpow_lt_W : (lbl + 1) ^ b < W := by dsimp only [lbl]; omega
    obtain ⟨eF, kF, hF, hkF, hpowF, hpresF⟩ := computePowConst_exec (procs := []) (W := W)
      (baseV := vArg) (resV := vPow) (by decide) b (b := lbl + 1)
      (st := ⟨eE4, heap2, [], []⟩) (by omega) (by simp [eE4]) hlbl1_lt hpow_lt_W
    have h_pres_E : ∀ z, z ≠ vLbl → z ≠ vArg → z ≠ vPow → z ≠ vClC → z ≠ vClM → z ≠ vLgN →
        z ≠ vCapMax → z ≠ vCur → z ≠ vIdx → z ≠ vTmp → eF z = env14 z := by
      intro z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [hpresF z h3]; dsimp only
      simp only [eE4, Env.set_ne _ _ h2]
      have hE3z : eE3 z = eE2 z := by dsimp only [eE3]; split_ifs <;> simp [Env.set_ne _ _ h1]
      rw [hE3z]
      simp only [eE2, eE1, Env.set_ne _ _ h2, Env.set_ne _ _ h1]
      rw [hpresD z h4 h8 h10]; dsimp only
      simp only [eD0, Env.set_ne _ _ h2]
      rw [hpresC z h5 h8 h10]; dsimp only
      simp only [eC0, Env.set_ne _ _ h2]
      rw [hpresB z h6 h8]; dsimp only
      exact hpresA z h7 h9 h10
    have h_mF : eF vM = m := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_m14]
    have h_nF : eF vN = n := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_n14]
    have h_sF : eF vS = s := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_s14]
    have h_tF : eF vT = t := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_t14]
    have h_epF : eF vEpArr = 0 := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_ep14]
    have h_capF : eF vCapArr = 1 := by rw [h_pres_E _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h_cap14]
    have hr_eq : tapeLenOf A b x = (m + 1) * (A * (lbl + 1) ^ b) := by
      unfold tapeLenOf; rw [if_pos hval, if_neg hm0]
    have hr_lt : (m + 1) * (A * (lbl + 1) ^ b) < W := by rw [← hr_eq]; omega
    have hApow_lt : A * (lbl + 1) ^ b < W :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hr_lt
    let eG := eF.set vR ((m + 1) * (A * (lbl + 1) ^ b))
    have hG : Exec [] W (.setVar vR (.bin .mul (.bin .add (.var vM) (.lit 1)) (.bin .mul (.lit A) (.var vPow))))
        ⟨eF, heap2, [], []⟩ ⟨eG, heap2, [], []⟩ 1 :=
      .setVar _ (by simp [evalExpr, evalBinOp, h_mF, hpowF, hmW, show 1 < W by omega,
        show m + 1 < W by omega, show A < W by omega, hpow_lt_W, hApow_lt, hr_lt])
    -- 2f: write header `[r, n + 3, 1, n, m] ++ replicate n 0 ++ [n, s, t, m]` + edges
    let hdr1 := [tapeLenOf A b x, n + 3, 1, n, m]
    let hdr := hdr1 ++ List.replicate n 0 ++ [n, s, t, m]
    have hW1 : Exec [] W (.writeOut (.var vR)) ⟨eG, heap2, [], []⟩ ⟨eG, heap2, [], [tapeLenOf A b x]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, eG, hr_eq, hr_lt])
    have hW2 : Exec [] W (.writeOut (.bin .add (.var vN) (.lit 3))) ⟨eG, heap2, [], [tapeLenOf A b x]⟩ ⟨eG, heap2, [], [tapeLenOf A b x, n + 3]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, evalBinOp, eG, Env.set_ne _ _ (by decide : vN ≠ vR), h_nF,
        hnW, show 3 < W by omega, show n + 3 < W by
          have : n ≤ inputMetric x := le_inputMetric x (by rw [hcode]; simp); omega])
    have hW3 : Exec [] W (.writeOut (.lit 1)) ⟨eG, heap2, [], [tapeLenOf A b x, n + 3]⟩ ⟨eG, heap2, [], [tapeLenOf A b x, n + 3, 1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 1 < W by omega])
    have hW4 : Exec [] W (.writeOut (.var vN)) ⟨eG, heap2, [], [tapeLenOf A b x, n + 3, 1]⟩ ⟨eG, heap2, [], [tapeLenOf A b x, n + 3, 1, n]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, eG, Env.set_ne _ _ (by decide : vN ≠ vR), h_nF, hnW])
    have hW5 : Exec [] W (.writeOut (.var vM)) ⟨eG, heap2, [], [tapeLenOf A b x, n + 3, 1, n]⟩ ⟨eG, heap2, [], hdr1⟩ 1 :=
      .writeOut _ (by simp [evalExpr, eG, Env.set_ne _ _ (by decide : vM ≠ vR), h_mF, hmW])
    obtain ⟨eZ, kZ, hZ, hkZ, hpresZ⟩ := writeZerosLoop_exec (W := W) (n := n)
      (st := ⟨eG, heap2, [], hdr1⟩) (by omega)
      (by simp [eG, Env.set_ne _ _ (by decide : vN ≠ vR), h_nF]) (by omega)
    have hW6 : Exec [] W (.writeOut (.var vN)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0⟩
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩ 1 :=
      .writeOut _ (by rw [evalExpr]; simp [hpresZ vN (by decide), eG, Env.set_ne _ _ (by decide : vN ≠ vR), h_nF, hnW])
    have hW7 : Exec [] W (.writeOut (.var vS)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩ 1 := by
      have h := Exec.writeOut (procs := []) (W := W) (valE := .var vS) (v := s)
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n]⟩
        (by rw [evalExpr]; simp [hpresZ vS (by decide), eG, Env.set_ne _ _ (by decide : vS ≠ vR), h_sF, hsW])
      simpa [List.append_assoc] using h
    have hW8 : Exec [] W (.writeOut (.var vT)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩ 1 := by
      have h := Exec.writeOut (procs := []) (W := W) (valE := .var vT) (v := t)
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s]⟩
        (by rw [evalExpr]; simp [hpresZ vT (by decide), eG, Env.set_ne _ _ (by decide : vT ≠ vR), h_tF, htW])
      simpa [List.append_assoc] using h
    have hW9 : Exec [] W (.writeOut (.var vM)) ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩
        ⟨eZ, heap2, [], hdr⟩ 1 := by
      have h := Exec.writeOut (procs := []) (W := W) (valE := .var vM) (v := m)
        ⟨eZ, heap2, [], hdr1 ++ List.replicate n 0 ++ [n, s, t]⟩
        (by rw [evalExpr]; simp [hpresZ vM (by decide), eG, Env.set_ne _ _ (by decide : vM ≠ vR), h_mF, hmW])
      simpa [hdr, List.append_assoc] using h
    obtain ⟨eEnd, kEnd, hEnd, hkEnd⟩ := emitEdgesLoop_exec (W := W) (m := m) (bEp := 0) (bCap := 1)
      (eps := epFlat) (caps := capList) (edges := edges) (st := ⟨eZ, heap2, [], hdr⟩) (by omega)
      (by dsimp only; rw [hpresZ vM (by decide)]; simp [eG, Env.set_ne _ _ (by decide : vM ≠ vR), h_mF])
      (by dsimp only; rw [hpresZ vEpArr (by decide)]; simp [eG, Env.set_ne _ _ (by decide : vEpArr ≠ vR), h_epF])
      (by dsimp only; rw [hpresZ vCapArr (by decide)]; simp [eG, Env.set_ne _ _ (by decide : vCapArr ≠ vR), h_capF])
      (by simp [heap2]) (by simp [heap2]) (by omega) (by omega)
      (by rw [← heCard_eq]; exact heCardW) (by simp [edges])
      (by rw [hepFlat_len, heCard_eq]) (by rw [hcapList_len, heCard_eq])
      (fun w hw => hmem w (by simp [hw])) (fun w hw => hmem w (by simp [hw])) hmatch
    have hbr : Exec [] W (validBranchStmt A b) ⟨env14, heap2, [], []⟩
        ⟨eEnd, heap2, [], hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2])⟩
        (kA + (kB + (1 + (kC + (1 + (kD + (1 + (1 + (2 + (1 + (kF + (1 + (1 + (1 + (1 + (1 + (1 + (kZ + (1 + (1 + (1 + (1 + kEnd)))))))))))))))))))))) := by
      unfold validBranchStmt; rw [if_neg hA0]
      exact .seq hA (.seq hB (.seq hC0 (.seq hC (.seq hD0 (.seq hD (.seq hE1 (.seq hE2 (.seq hE3 (.seq hE4
        (.seq hF (.seq hG (.seq hW1 (.seq hW2 (.seq hW3 (.seq hW4 (.seq hW5 (.seq hZ (.seq hW6
          (.seq hW7 (.seq hW8 (.seq hW9 hEnd)))))))))))))))))))))
    have hfull : Exec (preProg A b).procs W (preProg A b).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨eEnd, heap2, [], hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2])⟩ _ :=
      .seq hst1 (.seq hst2 (.seq hst3 (.seq hst4 (.seq hst5 (.seq hst6 (.seq hst7 (.seq hst8
        (.seq hst9 (.seq hst10 (.seq hst11 (.seq hst12 (.seq hst13 (.seq hst14
          (.ifTrue hcond_val (by decide) (.ifFalse hcond_mne hbr)))))))))))))))
    have hlgN_le_log : Nat.log 2 n ≤ TDMachine.logInputSize x := by
      change Nat.log 2 n ≤ Nat.log 2 (inputMetric x) + 1
      exact (Nat.log_mono_right hn_met).trans (Nat.le_succ _)
    have hclM_le_m : Nat.clog 2 (3 * m + 4) ≤ m + 3 := by
      refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
      have hpow_ge : ∀ k : ℕ, 3 * k + 4 ≤ 2 ^ (k + 3) := by
        intro k; induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      exact hpow_ge m
    have hclC_le_log : Nat.clog 2 (capMaxOf x + 3) ≤ TDMachine.logInputSize x + 2 := by
      change Nat.clog 2 (capMaxOf x + 3) ≤ Nat.log 2 (inputMetric x) + 1 + 2
      refine (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_
      have h1 : inputMetric x < 2 ^ (Nat.log 2 (inputMetric x) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (inputMetric x)
      have h2 : 2 ^ (Nat.log 2 (inputMetric x) + 1 + 2) = 4 * 2 ^ (Nat.log 2 (inputMetric x) + 1) := by
        rw [pow_add]; ring
      have h3 : 1 ≤ 2 ^ (Nat.log 2 (inputMetric x) + 1) := Nat.pow_pos (by decide)
      omega
    have hout_eq : hdr ++ edges.flatMap (fun e => [e.1, e.2.1, e.2.2]) =
        Code.encode (Value := ℕ) (tapeLenOf A b x, (metaOf x, innerGraphOf x)) := by
      have hm_eq : metaOf x = [1, n, m] ++ List.replicate n 0 := by unfold metaOf; rw [if_pos hval, if_neg hm0]
      have hg_eq : innerGraphOf x = (n, s, t, edges) := by
        unfold innerGraphOf; dsimp only [x]; rw [dif_pos ⟨hV, hE, hs_lt, ht_lt, hst_ne, hm0⟩]
      change _ = [tapeLenOf A b x] ++ (Code.encode (Value := ℕ) (metaOf x) ++
        Code.encode (Value := ℕ) (innerGraphOf x))
      rw [hm_eq, hg_eq, code_list_nat, code_innerGraph]
      simp [hdr, hdr1, edges, List.append_assoc]
    refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
    rw [if_neg htape_pos]
    have h40 : (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1) =
        40 * ((Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1) +
        10 * b * ((Code.encode (Value := ℕ) x).length + TDMachine.logInputSize x + 1) := by ring
    rw [h40]
    have hk9' : k9 = 10 * eCard + 3 := by rw [hk9, hepFlat_len]; omega
    have hk11' : k11 = 5 * eCard + 3 := by rw [hk11, hcapList_len]; omega
    exact preProg_step_bound_pos k4 k6 k9 k11 kA kB kC kD kF kZ kEnd
      vList.length eList.length eCard (Code.encode (Value := ℕ) x).length
      (Nat.log 2 n) (Nat.clog 2 (3 * m + 4)) (Nat.clog 2 (capMaxOf x + 3)) b (TDMachine.logInputSize x)
      hk4 hk6 hk9' hk11' (by rw [hkA, hcapList_len]) hkB hkC hkD hkF
      (by rw [hkZ, hvList_len]) (by rw [hkEnd, ← heCard_eq]) hlen_x
      hlgN_le_log (by rw [heCard_eq]; exact hclM_le_m) hclC_le_log
  · -- Invalid input branch
    have hval_false : isValidInput x = false := by cases h : isValidInput x <;> simp_all
    have hcond_inv : evalExpr W env14 (.var vValid) = some 0 := by
      simp [evalExpr, env14, vFlag, hval_false, show 0 < W by omega]
    have hI1 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], []⟩ ⟨env14, heap2, [], [0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hI2 : Exec [] W (.writeOut (.lit 3)) ⟨env14, heap2, [], [0]⟩ ⟨env14, heap2, [], [0, 3]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 3 < W by omega])
    have hI3 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3]⟩ ⟨env14, heap2, [], [0, 3, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hI4 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 0]⟩ ⟨env14, heap2, [], [0, 3, 0, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hI5 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 0, 0]⟩ ⟨env14, heap2, [], [0, 3, 0, 0, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hI6 : Exec [] W (.writeOut (.lit 2)) ⟨env14, heap2, [], [0, 3, 0, 0, 0]⟩ ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 2 < W by omega])
    have hI7 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2]⟩ ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hI8 : Exec [] W (.writeOut (.lit 1)) ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0]⟩ ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0, 1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 1 < W by omega])
    have hI9 : Exec [] W (.writeOut (.lit 0)) ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0, 1]⟩ ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0, 1, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hbr : Exec [] W invalidBranchStmt ⟨env14, heap2, [], []⟩
        ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0, 1, 0]⟩ (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) :=
      .seq hI1 (.seq hI2 (.seq hI3 (.seq hI4 (.seq hI5 (.seq hI6 (.seq hI7 (.seq hI8 hI9)))))))
    have hfull : Exec (preProg A b).procs W (preProg A b).main
        ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩
        ⟨env14, heap2, [], [0, 3, 0, 0, 0, 2, 0, 1, 0]⟩
        (1 + (1 + (1 + (k4 + (1 + (k6 + (1 + (1 + (k9 + (1 + (k11 + (1 + (1 + (1 + (1 + 9))))))))))))))) :=
      .seq hst1 (.seq hst2 (.seq hst3 (.seq hst4 (.seq hst5 (.seq hst6 (.seq hst7 (.seq hst8
        (.seq hst9 (.seq hst10 (.seq hst11 (.seq hst12 (.seq hst13 (.seq hst14
          (.ifFalse hcond_inv hbr))))))))))))))
    have ht_eq : tapeLenOf A b x = 0 := by unfold tapeLenOf; rw [if_neg hval]
    have hout_eq : [0, 3, 0, 0, 0, 2, 0, 1, 0] =
        Code.encode (Value := ℕ) (tapeLenOf A b x, (metaOf x, innerGraphOf x)) := by
      have hm_eq : metaOf x = [0, 0, 0] := by unfold metaOf; rw [if_neg hval]
      have hg_eq : innerGraphOf x = (2, 0, 1, []) := by
        unfold innerGraphOf; dsimp only [x]
        rw [dif_neg]; intro h; apply hval
        simp [isValidInput, x, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]
      change _ = [tapeLenOf A b x] ++ (Code.encode (Value := ℕ) (metaOf x) ++
        Code.encode (Value := ℕ) (innerGraphOf x))
      rw [ht_eq, hm_eq, hg_eq, code_list_nat, code_innerGraph]
      simp
    refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
    rw [ht_eq, if_pos rfl, Nat.add_zero]
    have h40 : 40 * ((Code.encode (Value := ℕ) x).length + 1) ≤
        (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans (by omega : _ ≤ 40 * ((Code.encode (Value := ℕ) x).length + 1)) h40

/-! ## 2. `postProg`: `List ℕ × InnerOut → Option PubOutput` -/

/-- Semantic post-processing map from `(meta, solverOutput)` to `Option PubOutput`. -/
def postOut : List ℕ × InnerOut → Option PubOutput
  | (1 :: _ :: m :: _, (flag, _, flows, _)) =>
      if flag = 1 ∧ flows.length = m then
        some ⟨m, fun i => flows.getD i.val 0⟩
      else none
  | (2 :: _ :: _ :: _, _) =>
      some ⟨0, Fin.elim0⟩
  | _ => some ⟨0, Fin.elim0⟩

theorem code_innerOut (o : InnerOut) :
    Code.encode (Value := ℕ) o =
      [o.1, o.2.1, o.2.2.1.length] ++ o.2.2.1 ++ [o.2.2.2.length] ++ o.2.2.2 := by
  change [o.1] ++ ([o.2.1] ++ (Code.encode (Value := ℕ) o.2.2.1 ++ Code.encode (Value := ℕ) o.2.2.2)) = _
  rw [code_list_nat, code_list_nat]
  simp [List.append_assoc]

theorem code_pubOutput (y : PubOutput) :
    Code.encode (Value := ℕ) y = [y.1, y.1] ++ List.ofFn y.2 := by
  rcases y with ⟨m, f⟩
  change [m] ++ Code.encode (Value := ℕ) f = _
  rw [code_fun_fin_nat]
  simp [List.append_assoc]

-- Variable layout for `postProg`
private abbrev pMdLen  : Var := 0
private abbrev pValid  : Var := 1
private abbrev pN      : Var := 2
private abbrev pM      : Var := 3
private abbrev pMdRest : Var := 4
private abbrev pMarkA  : Var := 5
private abbrev pFlag   : Var := 6
private abbrev pVal    : Var := 7
private abbrev pFLen   : Var := 8
private abbrev pFlowA  : Var := 9
private abbrev pLLen   : Var := 10
private abbrev pLblA   : Var := 11
private abbrev pIdx    : Var := 12
private abbrev pTmp    : Var := 13
private abbrev pCnt    : Var := 14

private def markLabelsLoop : Stmt :=
  .seq (.setVar pIdx (.lit 0))
    (.whileLoop (.bin .less (.var pIdx) (.var pLLen))
      (.seq (.load pTmp (.var pLblA) (.var pIdx))
        (.seq (.ifThenElse (.bin .less (.var pTmp) (.var pN))
          (.store (.var pMarkA) (.var pTmp) (.lit 1)) .skip)
          (.setVar pIdx (.bin .add (.var pIdx) (.lit 1))))))

private def postPrefix : Stmt :=
  .seq (.readIn pMdLen)
    (.seq (.readIn pValid)
      (.seq (.readIn pN)
        (.seq (.readIn pM)
          (.seq (.setVar pMdRest (.bin .sub (.var pMdLen) (.lit 3)))
            (.seq (readArray pMarkA pMdRest pIdx pTmp)
              (.seq (.readIn pFlag)
                (.seq (.readIn pVal)
                  (.seq (.readIn pFLen)
                    (.seq (readArray pFlowA pFLen pIdx pTmp)
                      (.seq (.readIn pLLen)
                        (readArray pLblA pLLen pIdx pTmp)))))))))))

private def postBody : Stmt :=
  .ifThenElse (.bin .eq (.var pValid) (.lit 2))
    (.seq (.writeOut (.lit 1))
      (.seq (.writeOut (.lit 0))
        (.writeOut (.lit 0))))
    (.ifThenElse (.bin .eq (.var pValid) (.lit 1))
      (.ifThenElse (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .eq (.var pFLen) (.var pM)))
        (.seq (.writeOut (.lit 1))
          (.seq (.writeOut (.var pM))
            (.seq (.writeOut (.var pM))
              (writeArray pFlowA pM pIdx pTmp))))
        (.writeOut (.lit 0)))
      (.seq (.writeOut (.lit 1))
        (.seq (.writeOut (.lit 0))
          (.writeOut (.lit 0)))))

private def postMain : Stmt := .seq postPrefix postBody

/-- Post-codec program translating `(metaOf x, innerOut)` into `Option PubOutput`. -/
def postProg : Prog where
  procs := []
  mainLocals := 16
  main := postMain

theorem postProg_wf : postProg.wf := by
  refine ⟨by decide, ?_, by simp [postProg]⟩
  simp [postProg, postMain, postPrefix, postBody, readArray_wf, writeArray_wf, Stmt.wfCalls]

private theorem markLabelsLoop_exec {W n : ℕ} {labels : List ℕ} {flowsArr : Array ℕ}
    {env : Env} {out : List ℕ}
    (hW : 1 < W) (hll : env pLLen = labels.length) (hn : env pN = n)
    (hmA : env pMarkA = 0) (hlA : env pLblA = 2)
    (hllW : labels.length + 1 < W) (hnW : n < W) (h2W : 2 < W)
    (hlVals : ∀ v ∈ labels, v < W) :
      ∃ (markF : Array ℕ) (env' : Env) (k : ℕ),
        Exec [] W markLabelsLoop
          ⟨env, [(List.replicate n 0).toArray, flowsArr, labels.toArray], [], out⟩
          ⟨env', [markF, flowsArr, labels.toArray], [], out⟩ k ∧
        k = 5 * labels.length + 2 ∧
        ∃ hsz : markF.size = n,
        (∀ i (hi : i < n), markF[i]'(hsz.symm ▸ hi) = if i ∈ labels then 1 else 0) ∧
        (∀ z, z ≠ pIdx → z ≠ pTmp → env' z = env z) := by
  have hloop : ∀ (i : ℕ) (mark : Array ℕ) (e : Env),
      i ≤ labels.length → (hms : mark.size = n) →
      (∀ j (hj : j < n), mark[j]'(hms.symm ▸ hj) = if j ∈ labels.take i then 1 else 0) →
      e pLLen = labels.length → e pN = n → e pMarkA = 0 → e pLblA = 2 → e pIdx = i →
      ∃ (markF : Array ℕ) (env' : Env) (k : ℕ),
        Exec [] W (.whileLoop (.bin .less (.var pIdx) (.var pLLen))
          (.seq (.load pTmp (.var pLblA) (.var pIdx))
            (.seq (.ifThenElse (.bin .less (.var pTmp) (.var pN))
              (.store (.var pMarkA) (.var pTmp) (.lit 1)) .skip)
              (.setVar pIdx (.bin .add (.var pIdx) (.lit 1))))))
          ⟨e, [mark, flowsArr, labels.toArray], [], out⟩
          ⟨env', [markF, flowsArr, labels.toArray], [], out⟩ k ∧
        k = 5 * (labels.length - i) + 1 ∧
        ∃ hsz : markF.size = n,
        (∀ j (hj : j < n), markF[j]'(hsz.symm ▸ hj) = if j ∈ labels then 1 else 0) ∧
        (∀ z, z ≠ pIdx → z ≠ pTmp → env' z = e z) := by
    intro i
    induction hrem : labels.length - i generalizing i with
    | zero =>
      intro mark e hi hms hmk hll' _ _ _ hie
      have hi' : i = labels.length := by omega
      have htk : labels.take i = labels := by rw [hi', List.take_length]
      refine ⟨mark, e, 1, .whileFalse ?_, by simp, hms, by simpa [htk] using hmk, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hll', hie, hi', show labels.length < W by omega, hW]
    | succ d ih =>
      intro mark e hi hms hmk hll' hn' hmA' hlA' hie
      have hi_lt : i < labels.length := by omega
      have hcond : evalExpr W e (.bin .less (.var pIdx) (.var pLLen)) = some 1 := by
        simp [evalExpr, evalBinOp, hll', hie, show i < W by omega, show labels.length < W by omega, hW, hi_lt]
      let v := labels[i]'hi_lt
      have hvW : v < W := hlVals v (List.getElem_mem hi_lt)
      let e1 := e.set pTmp v
      have hload : Exec [] W (.load pTmp (.var pLblA) (.var pIdx))
          ⟨e, [mark, flowsArr, labels.toArray], [], out⟩
          ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pTmp) (blkE := .var pLblA)
          (idxE := .var pIdx) (b := 2) (idx := i) (a := labels.toArray)
          ⟨e, [mark, flowsArr, labels.toArray], [], out⟩
          (by simp [evalExpr, hlA', h2W]) (by simp [evalExpr, hie, show i < W by omega])
          (by simp) (by simpa using hi_lt) (by simpa [v] using hvW)
        simpa [e1, v] using h
      have htk : labels.take (i + 1) = labels.take i ++ [v] := List.take_succ_eq_append_getElem hi_lt
      let e2 := e1.set pIdx (i + 1)
      by_cases hvn : v < n
      · let mark1 := mark.set v 1 (by omega)
        have hst : Exec [] W (.ifThenElse (.bin .less (.var pTmp) (.var pN))
            (.store (.var pMarkA) (.var pTmp) (.lit 1)) .skip)
            ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩
            ⟨e1, [mark1, flowsArr, labels.toArray], [], out⟩ 2 := by
          refine .ifTrue (v := 1) ?_ (by decide) ?_
          · simp [evalExpr, evalBinOp, e1, Env.set_ne _ _ (by decide : pN ≠ pTmp), hn', hvW, hnW, hW, hvn]
          · have h := Exec.store (procs := []) (W := W) (blkE := .var pMarkA)
              (idxE := .var pTmp) (valE := .lit 1) (b := 0) (idx := v) (v := 1) (a := mark)
              ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩
              (by simp [evalExpr, e1, Env.set_ne _ _ (by decide : pMarkA ≠ pTmp), hmA', show 0 < W by omega])
              (by simp [evalExpr, e1, hvW]) (by simp [evalExpr, hW])
              (by simp) (by omega)
            simpa [mark1] using h
        have hinc : Exec [] W (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))
            ⟨e1, [mark1, flowsArr, labels.toArray], [], out⟩
            ⟨e2, [mark1, flowsArr, labels.toArray], [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e1, Env.set_ne _ _ (by decide : pIdx ≠ pTmp),
            hie, show i < W by omega, hW, show i + 1 < W by omega])
        have hms1 : mark1.size = n := by simp [mark1, hms]
        have hmk1 : ∀ j (hj : j < n), mark1[j]'(hms1.symm ▸ hj) =
            if j ∈ labels.take (i + 1) then 1 else 0 := by
          intro j hj
          simp only [htk, List.mem_append, List.mem_singleton]
          by_cases hjv : j = v
          · subst hjv; simp [mark1]
          · simp only [mark1, Array.getElem_set, if_neg (Ne.symm hjv), hjv, or_false]
            exact hmk j hj
        obtain ⟨markF, env', k', hrec, hk', hms', hmk', hpres⟩ := ih (i + 1) (by omega) mark1 e2
          (by omega) hms1 hmk1
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pLLen ≠ pIdx), Env.set_ne _ _ (by decide : pLLen ≠ pTmp), hll'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pN ≠ pIdx), Env.set_ne _ _ (by decide : pN ≠ pTmp), hn'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pMarkA ≠ pIdx), Env.set_ne _ _ (by decide : pMarkA ≠ pTmp), hmA'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pLblA ≠ pIdx), Env.set_ne _ _ (by decide : pLblA ≠ pTmp), hlA'])
          (by simp [e2])
        refine ⟨markF, env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hst hinc)) hrec,
          by omega, hms', hmk', fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]; simp [e2, e1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      · have hst : Exec [] W (.ifThenElse (.bin .less (.var pTmp) (.var pN))
            (.store (.var pMarkA) (.var pTmp) (.lit 1)) .skip)
            ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩
            ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩ 2 :=
          .ifFalse (by simp [evalExpr, evalBinOp, e1, Env.set_ne _ _ (by decide : pN ≠ pTmp),
            hn', hvW, hnW, hW, hvn]) (.skip _)
        have hinc : Exec [] W (.setVar pIdx (.bin .add (.var pIdx) (.lit 1)))
            ⟨e1, [mark, flowsArr, labels.toArray], [], out⟩
            ⟨e2, [mark, flowsArr, labels.toArray], [], out⟩ 1 :=
          .setVar _ (by simp [evalExpr, evalBinOp, e1, Env.set_ne _ _ (by decide : pIdx ≠ pTmp),
            hie, show i < W by omega, hW, show i + 1 < W by omega])
        have hmk1 : ∀ j (hj : j < n), mark[j]'(hms.symm ▸ hj) =
            if j ∈ labels.take (i + 1) then 1 else 0 := by
          intro j hj
          simp only [htk, List.mem_append, List.mem_singleton]
          have hjv : j ≠ v := by omega
          simp only [hjv, or_false]
          exact hmk j hj
        obtain ⟨markF, env', k', hrec, hk', hms', hmk', hpres⟩ := ih (i + 1) (by omega) mark e2
          (by omega) hms hmk1
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pLLen ≠ pIdx), Env.set_ne _ _ (by decide : pLLen ≠ pTmp), hll'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pN ≠ pIdx), Env.set_ne _ _ (by decide : pN ≠ pTmp), hn'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pMarkA ≠ pIdx), Env.set_ne _ _ (by decide : pMarkA ≠ pTmp), hmA'])
          (by simp [e2, e1, Env.set_ne _ _ (by decide : pLblA ≠ pIdx), Env.set_ne _ _ (by decide : pLblA ≠ pTmp), hlA'])
          (by simp [e2])
        refine ⟨markF, env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hst hinc)) hrec,
          by omega, hms', hmk', fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]; simp [e2, e1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  have h0 : Exec [] W (.setVar pIdx (.lit 0))
      ⟨env, [(List.replicate n 0).toArray, flowsArr, labels.toArray], [], out⟩
      ⟨env.set pIdx 0, [(List.replicate n 0).toArray, flowsArr, labels.toArray], [], out⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨markF, env', k', hlp, hk', hms', hmk', hpres⟩ := hloop 0 (List.replicate n 0).toArray
    (env.set pIdx 0) (Nat.zero_le _) (by simp) (by intro j hj; simp)
    (by simp [Env.set_ne _ _ (by decide : pLLen ≠ pIdx), hll])
    (by simp [Env.set_ne _ _ (by decide : pN ≠ pIdx), hn])
    (by simp [Env.set_ne _ _ (by decide : pMarkA ≠ pIdx), hmA])
    (by simp [Env.set_ne _ _ (by decide : pLblA ≠ pIdx), hlA]) (by simp)
  exact ⟨markF, env', 1 + k', .seq h0 hlp, by omega, hms', hmk', fun z hz1 hz2 => by
    rw [hpres z hz1 hz2]; simp [Env.set_ne _ _ hz1]⟩

/-- Exact linear-time execution of `postProg` on `(metaOf x, out)` for ANY `x` and ANY `out`. -/
theorem postProg_exec (x : PubInput) (out : InnerOut) {W : ℕ}
    (hW : inputMetric (metaOf x, out) + 10 < W) :
    ∃ st k,
      Exec postProg.procs W postProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (metaOf x, out), []⟩ st k ∧
      k ≤ 25 * ((Code.encode (Value := ℕ) (metaOf x, out)).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postOut (metaOf x, out)) := by
  rcases out with ⟨flag, val, flows, labels⟩
  set z : List ℕ × InnerOut := (metaOf x, (flag, val, flows, labels))
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hval_lt : ∀ v ∈ Code.encode (Value := ℕ) z, v < W := fun v hv =>
    lt_of_le_of_lt (le_inputMetric z hv) (by omega)
  have hW_gt : 3 < W := by omega
  have hcode_z : ∀ (v n m : ℕ) (zs : List ℕ), metaOf x = [v, n, m] ++ zs →
      Code.encode (Value := ℕ) z =
        [zs.length + 3, v, n, m] ++ zs ++ [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels := by
    intro v n m zs hm
    change Code.encode (Value := ℕ) (metaOf x) ++ Code.encode (Value := ℕ) (flag, val, flows, labels) = _
    rw [hm, code_list_nat, code_innerOut]
    simp [List.append_assoc]
  -- Helper: run the common input-reading prefix when `metaOf x = [v, n, m] ++ zs`
  have runPrefix : ∀ (v n m : ℕ) (zs : List ℕ) (hm : metaOf x = [v, n, m] ++ zs),
      ∃ env k,
        Exec [] W postPrefix
          ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
          ⟨env, [zs.toArray, flows.toArray, labels.toArray], [], []⟩ k ∧
        k = 5 * zs.length + 5 * flows.length + 5 * labels.length + 18 ∧
        env pValid = v ∧ env pN = n ∧ env pM = m ∧ env pMarkA = 0 ∧
        env pFlag = flag ∧ env pFLen = flows.length ∧ env pFlowA = 1 ∧
        env pLLen = labels.length ∧ env pLblA = 2 := by
    intro v n m zs hm
    have hcz := hcode_z v n m zs hm
    have hmem : ∀ w, w ∈ [zs.length + 3, v, n, m] ++ zs ++ [flag, val, flows.length] ++ flows ++
        [labels.length] ++ labels → w < W := fun w hw => hval_lt w (hcz ▸ hw)
    have hlen_eq : (Code.encode (Value := ℕ) z).length = zs.length + flows.length + labels.length + 8 := by
      rw [hcz]; simp; omega
    let r1 := v :: n :: m :: zs ++ [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels
    let r2 := n :: m :: zs ++ [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels
    let r3 := m :: zs ++ [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels
    let r4 := zs ++ ([flag, val, flows.length] ++ flows ++ [labels.length] ++ labels)
    let r5 := [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels
    let r6 := [val, flows.length] ++ flows ++ [labels.length] ++ labels
    let r7 := [flows.length] ++ flows ++ [labels.length] ++ labels
    let r8 := flows ++ ([labels.length] ++ labels)
    let r9 := [labels.length] ++ labels
    let e1 := Env.empty.set pMdLen (zs.length + 3)
    let e2 := e1.set pValid v
    let e3 := e2.set pN n
    let e4 := e3.set pM m
    let e5 := e4.set pMdRest zs.length
    have s1 : Exec [] W (.readIn pMdLen) ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩ ⟨e1, [], r1, []⟩ 1 :=
      .readIn _ (by rw [hcz]; simp [r1]) (hmem _ (by simp))
    have s2 : Exec [] W (.readIn pValid) ⟨e1, [], r1, []⟩ ⟨e2, [], r2, []⟩ 1 :=
      .readIn _ rfl (hmem _ (by simp))
    have s3 : Exec [] W (.readIn pN) ⟨e2, [], r2, []⟩ ⟨e3, [], r3, []⟩ 1 :=
      .readIn _ rfl (hmem _ (by simp))
    have s4 : Exec [] W (.readIn pM) ⟨e3, [], r3, []⟩ ⟨e4, [], r4, []⟩ 1 :=
      .readIn _ (by simp [r3, r4, List.append_assoc]) (hmem _ (by simp))
    have s5 : Exec [] W (.setVar pMdRest (.bin .sub (.var pMdLen) (.lit 3)))
        ⟨e4, [], r4, []⟩ ⟨e5, [], r4, []⟩ 1 :=
      .setVar _ (by
        have hz3 : zs.length + 3 < W := hmem _ (by simp)
        simp [evalExpr, evalBinOp, e4, e3, e2, e1, Env.set_ne _ _ (by decide : pMdLen ≠ pM),
          Env.set_ne _ _ (by decide : pMdLen ≠ pN), Env.set_ne _ _ (by decide : pMdLen ≠ pValid),
          hz3, show 3 < W by omega, show zs.length + 3 - 3 = zs.length by omega, show zs.length < W by omega])
    obtain ⟨e6, k6, s6, hk6, hma6, hpres6⟩ := readArray_exec (procs := []) (W := W)
      (arrV := pMarkA) (lenV := pMdRest) (idxV := pIdx) (tmpV := pTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := zs) (rest := r5) (st := ⟨e5, [], r4, []⟩) (by omega) (by simp [e5])
      (by omega) (by change 0 < W; omega) rfl (fun w hw => hmem w (by simp [hw]))
    let e7 := e6.set pFlag flag
    let e8 := e7.set pVal val
    let e9 := e8.set pFLen flows.length
    have s7 : Exec [] W (.readIn pFlag) ⟨e6, [zs.toArray], r5, []⟩ ⟨e7, [zs.toArray], r6, []⟩ 1 :=
      .readIn _ (by simp [r5, r6]) (hmem _ (by simp))
    have s8 : Exec [] W (.readIn pVal) ⟨e7, [zs.toArray], r6, []⟩ ⟨e8, [zs.toArray], r7, []⟩ 1 :=
      .readIn _ (by simp [r6, r7]) (hmem _ (by simp))
    have s9 : Exec [] W (.readIn pFLen) ⟨e8, [zs.toArray], r7, []⟩ ⟨e9, [zs.toArray], r8, []⟩ 1 :=
      .readIn _ (by simp [r7, r8, List.append_assoc]) (hmem _ (by simp))
    obtain ⟨e10, k10, s10, hk10, hfa10, hpres10⟩ := readArray_exec (procs := []) (W := W)
      (arrV := pFlowA) (lenV := pFLen) (idxV := pIdx) (tmpV := pTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := flows) (rest := r9) (st := ⟨e9, [zs.toArray], r8, []⟩) (by omega) (by simp [e9])
      (by omega) (by change 1 < W; omega) rfl (fun w hw => hmem w (by simp [hw]))
    let e11 := e10.set pLLen labels.length
    have s11 : Exec [] W (.readIn pLLen) ⟨e10, [zs.toArray, flows.toArray], r9, []⟩
        ⟨e11, [zs.toArray, flows.toArray], labels ++ [], []⟩ 1 :=
      .readIn _ (by simp [r9]) (hmem _ (by simp))
    obtain ⟨e12, k12, s12, hk12, hla12, hpres12⟩ := readArray_exec (procs := []) (W := W)
      (arrV := pLblA) (lenV := pLLen) (idxV := pIdx) (tmpV := pTmp)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (xs := labels) (rest := []) (st := ⟨e11, [zs.toArray, flows.toArray], labels ++ [], []⟩)
      (by omega) (by simp [e11]) (by omega) (by change 2 < W; omega) rfl (fun w hw => hmem w (by simp [hw]))
    refine ⟨e12, 1 + (1 + (1 + (1 + (1 + (k6 + (1 + (1 + (1 + (k10 + (1 + k12)))))))))),
      .seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8
        (.seq s9 (.seq s10 (.seq s11 s12)))))))))), by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pValid ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp only [e9, e8, e7, Env.set_ne _ _ (by decide : pValid ≠ pFLen), Env.set_ne _ _ (by decide : pValid ≠ pVal), Env.set_ne _ _ (by decide : pValid ≠ pFlag)]
      rw [hpres6 _ (by decide) (by decide) (by decide)]; simp [e5, e4, e3, e2]
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pN ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp only [e9, e8, e7, Env.set_ne _ _ (by decide : pN ≠ pFLen), Env.set_ne _ _ (by decide : pN ≠ pVal), Env.set_ne _ _ (by decide : pN ≠ pFlag)]
      rw [hpres6 _ (by decide) (by decide) (by decide)]; simp [e5, e4, e3]
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pM ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp only [e9, e8, e7, Env.set_ne _ _ (by decide : pM ≠ pFLen), Env.set_ne _ _ (by decide : pM ≠ pVal), Env.set_ne _ _ (by decide : pM ≠ pFlag)]
      rw [hpres6 _ (by decide) (by decide) (by decide)]; simp [e5, e4]
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pMarkA ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp only [e9, e8, e7, Env.set_ne _ _ (by decide : pMarkA ≠ pFLen), Env.set_ne _ _ (by decide : pMarkA ≠ pVal), Env.set_ne _ _ (by decide : pMarkA ≠ pFlag)]
      simpa using hma6
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pFlag ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp [e9, e8, e7]
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pFLen ≠ pLLen)]
      rw [hpres10 _ (by decide) (by decide) (by decide)]; simp [e9]
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp only [e11, Env.set_ne _ _ (by decide : pFlowA ≠ pLLen)]
      simpa using hfa10
    · rw [hpres12 _ (by decide) (by decide) (by decide)]; simp [e11]
    · simpa using hla12
  -- Now split on `isValidInput x` and `x.2.1 = 0`
  by_cases hval : isValidInput x = true
  · by_cases hm0 : x.2.1 = 0
    · -- Valid input with `m = 0` (`metaOf x = [2, n, s]`): output `[1, 0, 0]`
      have hm : metaOf x = [2, x.1, x.2.2.2.2.1] ++ [] := by
        unfold metaOf; rw [if_pos hval, if_pos hm0]; simp
      have hcz := hcode_z 2 x.1 x.2.2.2.2.1 [] hm
      have hlen_z : (Code.encode (Value := ℕ) z).length = flows.length + labels.length + 8 := by
        rw [hcz]; simp; omega
      obtain ⟨e12, kpre, hpre, hkpre, hV12, _, _, _, _, _, _, _, _⟩ :=
        runPrefix 2 x.1 x.2.2.2.2.1 [] hm
      have hcondV2 : evalExpr W e12 (.bin .eq (.var pValid) (.lit 2)) = some 1 := by
        simp [evalExpr, evalBinOp, hV12, show 2 < W by omega, show 1 < W by omega]
      let hp := [([] : List ℕ).toArray, flows.toArray, labels.toArray]
      have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e12, hp, [], []⟩ ⟨e12, hp, [], [1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have hw2 : Exec [] W (.writeOut (.lit 0)) ⟨e12, hp, [], [1]⟩ ⟨e12, hp, [], [1, 0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hw3 : Exec [] W (.writeOut (.lit 0)) ⟨e12, hp, [], [1, 0]⟩ ⟨e12, hp, [], [1, 0, 0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hfull : Exec postProg.procs W postProg.main ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
          ⟨e12, hp, [], [1, 0, 0]⟩ _ :=
        .seq hpre (.ifTrue hcondV2 (by decide) (.seq hw1 (.seq hw2 hw3)))
      have hout_eq : [1, 0, 0] =
          Code.encode (Value := ℕ) (postOut (metaOf x, (flag, val, flows, labels))) := by
        rw [hm]; simp [postOut, code_option_eq, code_pubOutput]
      refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
      simp only [List.length_nil] at hkpre
      omega
    have hm : metaOf x = [1, x.1, x.2.1] ++ List.replicate x.1 0 := by
      unfold metaOf; rw [if_pos hval, if_neg hm0]
    have hcz := hcode_z 1 x.1 x.2.1 (List.replicate x.1 0) hm
    have hlen_z : (Code.encode (Value := ℕ) z).length = x.1 + flows.length + labels.length + 8 := by
      rw [hcz]; simp; omega
    have hmem : ∀ w, w ∈ [x.1 + 3, 1, x.1, x.2.1] ++ List.replicate x.1 0 ++
        [flag, val, flows.length] ++ flows ++ [labels.length] ++ labels → w < W := fun w hw =>
      hval_lt w (by rw [hcz]; simpa using hw)
    obtain ⟨e12, kpre, hpre, hkpre, hV12, _, hM12, _, hFl12, hFL12, hFA12, _, _⟩ :=
      runPrefix 1 x.1 x.2.1 (List.replicate x.1 0) hm
    have hcondV2 : evalExpr W e12 (.bin .eq (.var pValid) (.lit 2)) = some 0 := by
      simp [evalExpr, evalBinOp, hV12, show 1 < W by omega, show 2 < W by omega, show 0 < W by omega]
    have hcondV : evalExpr W e12 (.bin .eq (.var pValid) (.lit 1)) = some 1 := by
      simp [evalExpr, evalBinOp, hV12, show 1 < W by omega]
    by_cases hok : flag = 1 ∧ flows.length = x.2.1
    · rcases hok with ⟨rfl, hflen⟩
      have hcondOk : evalExpr W e12 (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .eq (.var pFLen) (.var pM))) = some 1 := by
        simp [evalExpr, evalBinOp, hFl12, hFL12, hM12, hflen, show 1 < W by omega,
          hmem x.2.1 (by simp)]
      let hp := [(List.replicate x.1 0).toArray, flows.toArray, labels.toArray]
      have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e12, hp, [], []⟩ ⟨e12, hp, [], [1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 1 < W by omega])
      have hw2 : Exec [] W (.writeOut (.var pM)) ⟨e12, hp, [], [1]⟩ ⟨e12, hp, [], [1, x.2.1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hM12, hmem x.2.1 (by simp)])
      have hw3 : Exec [] W (.writeOut (.var pM)) ⟨e12, hp, [], [1, x.2.1]⟩
          ⟨e12, hp, [], [1, x.2.1, x.2.1]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hM12, hmem x.2.1 (by simp)])
      obtain ⟨e14, kF, hF, hkF, _⟩ := writeArray_exec (procs := []) (W := W)
        (arrV := pFlowA) (lenV := pM) (idxV := pIdx) (tmpV := pTmp)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (b := 1) (xs := flows) (st := ⟨e12, hp, [], [1, x.2.1, x.2.1]⟩) (by omega)
        hFA12 (by simp [hp]) (by omega) (by dsimp only; rw [hM12, hflen]) (by omega)
        (fun w hw => hmem w (by simp [hw]))
      have hfull : Exec postProg.procs W postProg.main ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
          ⟨e14, hp, [], [1, x.2.1, x.2.1] ++ flows⟩ _ :=
        .seq hpre (.ifFalse hcondV2 (.ifTrue hcondV (by decide) (.ifTrue hcondOk (by decide)
          (.seq hw1 (.seq hw2 (.seq hw3 hF))))))
      have hout_eq : [1, x.2.1, x.2.1] ++ flows =
          Code.encode (Value := ℕ) (postOut (metaOf x, (1, val, flows, labels))) := by
        have hpo : postOut (metaOf x, (1, val, flows, labels)) =
            some ⟨x.2.1, fun i => flows.getD i.val 0⟩ := by
          rw [hm]; simp [postOut, hflen]
        rw [hpo, code_option_eq]
        dsimp only
        rw [code_pubOutput]
        have hofFn : List.ofFn (fun i : Fin x.2.1 => flows.getD i.val 0) = flows := by
          apply List.ext_getElem (by simp [hflen])
          intro i hi1 hi2
          simp [List.getD, hi2]
        rw [hofFn]
        simp [List.append_assoc]
      refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
      simp only [List.length_replicate] at hkpre
      omega
    · -- Solver rejected (`flag ≠ 1 ∨ flows.length ≠ m`): output `[0] = Code.encode none`
      have hcondBad : evalExpr W e12 (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .eq (.var pFLen) (.var pM))) = some 0 := by
        have hflW : flag < W := hmem _ (by simp)
        have hfLW : flows.length < W := hmem _ (by simp)
        have hmW : x.2.1 < W := hmem _ (by simp)
        simp only [evalExpr, evalBinOp, hFl12, hFL12, hM12, hflW, hfLW, hmW,
          show 1 < W by omega, ↓reduceIte, Option.bind_some]
        by_cases h1 : flag = 1
        · have h2 : flows.length ≠ x.2.1 := fun h2 => hok ⟨h1, h2⟩
          simp [h1, h2, show 0 < W by omega, show 1 < W by omega]
        · simp [h1, show 0 < W by omega, show 1 < W by omega]
      have hw0 : Exec [] W (.writeOut (.lit 0))
          ⟨e12, [(List.replicate x.1 0).toArray, flows.toArray, labels.toArray], [], []⟩
          ⟨e12, [(List.replicate x.1 0).toArray, flows.toArray, labels.toArray], [], [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hfull : Exec postProg.procs W postProg.main ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
          ⟨e12, [(List.replicate x.1 0).toArray, flows.toArray, labels.toArray], [], [0]⟩ _ :=
        .seq hpre (.ifFalse hcondV2 (.ifTrue hcondV (by decide) (.ifFalse hcondBad hw0)))
      have hout_eq : [0] = Code.encode (Value := ℕ) (postOut (metaOf x, (flag, val, flows, labels))) := by
        rw [hm]; simp [postOut, hok, code_option_eq]
      refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
      simp only [List.length_replicate] at hkpre
      omega
  · -- Invalid input (`metaOf x = [0, 0, 0]`): output `[1, 0, 0] = Code.encode (some ⟨0, Fin.elim0⟩)`
    have hm : metaOf x = [0, 0, 0] ++ [] := by unfold metaOf; rw [if_neg hval]; simp
    have hcz := hcode_z 0 0 0 [] hm
    have hlen_z : (Code.encode (Value := ℕ) z).length = flows.length + labels.length + 8 := by
      rw [hcz]; simp; omega
    obtain ⟨e12, kpre, hpre, hkpre, hV12, _, _, _, _, _, _, _, _⟩ := runPrefix 0 0 0 [] hm
    have hcondV2 : evalExpr W e12 (.bin .eq (.var pValid) (.lit 2)) = some 0 := by
      simp [evalExpr, evalBinOp, hV12, show 0 < W by omega, show 1 < W by omega, show 2 < W by omega]
    have hcondV : evalExpr W e12 (.bin .eq (.var pValid) (.lit 1)) = some 0 := by
      simp [evalExpr, evalBinOp, hV12, show 0 < W by omega, show 1 < W by omega]
    let hp := [([] : List ℕ).toArray, flows.toArray, labels.toArray]
    have hw1 : Exec [] W (.writeOut (.lit 1)) ⟨e12, hp, [], []⟩ ⟨e12, hp, [], [1]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 1 < W by omega])
    have hw2 : Exec [] W (.writeOut (.lit 0)) ⟨e12, hp, [], [1]⟩ ⟨e12, hp, [], [1, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hw3 : Exec [] W (.writeOut (.lit 0)) ⟨e12, hp, [], [1, 0]⟩ ⟨e12, hp, [], [1, 0, 0]⟩ 1 :=
      .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hfull : Exec postProg.procs W postProg.main ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
        ⟨e12, hp, [], [1, 0, 0]⟩ _ :=
      .seq hpre (.ifFalse hcondV2 (.ifFalse hcondV (.seq hw1 (.seq hw2 hw3))))
    have hout_eq : [1, 0, 0] = Code.encode (Value := ℕ) (postOut (metaOf x, (flag, val, flows, labels))) := by
      rw [hm]; simp [postOut, code_option_eq, code_pubOutput]
    refine ⟨_, _, hfull, ?_, rfl, hout_eq⟩
    simp only [List.length_nil] at hkpre
    omega

end Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow.Codec

