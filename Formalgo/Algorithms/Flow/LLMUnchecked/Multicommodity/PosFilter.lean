import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMultiExec

set_option linter.all false
set_option linter.style.longLine false
set_option synthInstance.maxSize 512

/-! # Nonnegative per-commodity throughput post-filter for `MaxMultiflow`

LLM-generated; not checked by a human.

Extends `preMultiProg` and `postFlowProg` to forward edge endpoints and commodity sinks
(`extraMeta = epFlat ++ List.ofFn t`) through `Certificate.prependList`, then zero out any
commodity `i` with `inflow(t_i) < outflow(t_i)` in `O(k * m)` WordRAM time.
-/

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PosFilter

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

/-! ## 1. Generic `outStream` replacement lemma -/

theorem exec_outStream_replace {procs : List Proc} {W : ℕ} {s : Stmt}
    {st₀ st₁ : State} {k : ℕ} (h : Exec procs W s st₀ st₁ k) :
    ∃ produced, st₁.outStream = st₀.outStream ++ produced ∧
      ∀ pref, Exec procs W s { st₀ with outStream := pref }
        { st₁ with outStream := pref ++ produced } k := by
  induction h with
  | skip st => exact ⟨[], by simp, fun pref => by simpa using Exec.skip { st with outStream := pref }⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨p₁, h₁, hp₁⟩ := ih₁
    obtain ⟨p₂, h₂, hp₂⟩ := ih₂
    refine ⟨p₁ ++ p₂, by rw [h₂, h₁, List.append_assoc], fun pref => ?_⟩
    rw [← List.append_assoc]
    exact .seq (hp₁ pref) (hp₂ (pref ++ p₁))
  | setVar st he => exact ⟨[], by simp, fun pref => by simpa using Exec.setVar { st with outStream := pref } he⟩
  | alloc st hl hi hcap => exact ⟨[], by simp, fun pref => by simpa using Exec.alloc { st with outStream := pref } hl hi hcap⟩
  | load st hb hi hget hidx hlt => exact ⟨[], by simp, fun pref => by simpa using Exec.load { st with outStream := pref } hb hi hget hidx hlt⟩
  | store st hb hi hv hget hidx => exact ⟨[], by simp, fun pref => by simpa using Exec.store { st with outStream := pref } hb hi hv hget hidx⟩
  | lenOf st hb hget hlt => exact ⟨[], by simp, fun pref => by simpa using Exec.lenOf { st with outStream := pref } hb hget hlt⟩
  | ifTrue hc hne _ ih =>
    obtain ⟨p, h1, hp⟩ := ih; exact ⟨p, h1, fun pref => .ifTrue hc hne (hp pref)⟩
  | ifFalse hc _ ih =>
    obtain ⟨p, h1, hp⟩ := ih; exact ⟨p, h1, fun pref => .ifFalse hc (hp pref)⟩
  | @whileFalse _ _ st hc =>
    exact ⟨[], by simp, fun pref => by simpa using Exec.whileFalse (st := { st with outStream := pref }) hc⟩
  | whileTrue hc hne _ _ ih₁ ih₂ =>
    obtain ⟨p₁, h₁, hp₁⟩ := ih₁
    obtain ⟨p₂, h₂, hp₂⟩ := ih₂
    refine ⟨p₁ ++ p₂, by rw [h₂, h₁, List.append_assoc], fun pref => ?_⟩
    rw [← List.append_assoc]
    exact .whileTrue hc hne (hp₁ pref) (hp₂ (pref ++ p₁))
  | @call _ _ _ _ _ st₀ st₁ _ hpid hargs hplen hretlen _ hret ih =>
    obtain ⟨p, h1, hp⟩ := ih
    exact ⟨p, h1, fun pref => .call (st₀ := { st₀ with outStream := pref })
      (st₁ := { st₁ with outStream := pref ++ p }) hpid hargs hplen hretlen (hp pref) hret⟩
  | withArena _ ih =>
    obtain ⟨p, h1, hp⟩ := ih; exact ⟨p, h1, fun pref => .withArena (hp pref)⟩
  | readIn st hin hlt => exact ⟨[], by simp, fun pref => by simpa using Exec.readIn { st with outStream := pref } hin hlt⟩
  | writeOut st he => exact ⟨[_], rfl, fun pref => .writeOut { st with outStream := pref } he⟩

/-- Variables ≥ `maxVar` are untouched by execution. -/
theorem exec_preserves_ge {procs : List Proc} {W : ℕ} {s : Stmt}
    {st₀ st₁ : State} {k : ℕ} (h : Exec procs W s st₀ st₁ k)
    (z : Var) (hz : s.maxVar ≤ z) (hprocs : procs = []) :
    st₁.env z = st₀.env z := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact (ih₂ hz.2).trans (ih₁ hz.1)
  | setVar _ _ =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact Env.set_ne _ _ (by omega)
  | alloc _ _ _ _ =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact Env.set_ne _ _ (by omega)
  | load _ _ _ _ _ _ =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact Env.set_ne _ _ (by omega)
  | store => rfl
  | lenOf _ _ _ _ =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact Env.set_ne _ _ (by omega)
  | ifTrue _ _ _ ih =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact ih hz.2.1
  | ifFalse _ _ ih =>
    simp only [Stmt.maxVar, max_le_iff] at hz
    exact ih hz.2.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ =>
    have hb : _ ≤ z := (le_max_right _ _).trans hz
    exact (ih₂ hz).trans (ih₁ hb)
  | call hpid => subst hprocs; simp at hpid
  | withArena _ ih => exact ih hz
  | readIn _ _ _ =>
    simp only [Stmt.maxVar] at hz
    exact Env.set_ne _ _ (by omega)
  | writeOut => rfl

/-! ## 2. Extra metadata `(epFlat ++ List.ofFn t)` emitted by `preMultiPosProg` -/

open Classical in
noncomputable def multiExtraMetaOf (x : MultiflowInput) : List ℕ :=
  if isValidMulti x = true then
    let ⟨_, _, _, G, _, pairs, _⟩ := x
    ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten ++
    List.ofFn fun i => (pairs i).2
  else []

private abbrev vM : Var := 1
private abbrev vK : Var := 2
private abbrev vEpA : Var := 7
private abbrev vComA : Var := 9
private abbrev vValid : Var := 13
private abbrev vBits : Var := 29
private abbrev vXLen : Var := 35
private abbrev vXIdx : Var := 36
private abbrev vXVal : Var := 37

/-- Emit `Code.encode (epFlat ++ List.ofFn t)` using only scratch vars `35..37`, restoring them
to `0` afterwards. -/
def emitExtraMetaStmt : Stmt :=
  .seq (.setVar vXLen (.bin .add (.var vM) (.var vM)))
    (.seq (.writeOut (.bin .add (.var vXLen) (.var vK)))
      (.seq (.setVar vXIdx (.lit 0))
        (.seq (.whileLoop (.bin .less (.var vXIdx) (.var vXLen))
            (.seq (.load vXVal (.var vEpA) (.var vXIdx))
              (.seq (.writeOut (.var vXVal))
                (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1))))))
          (.seq (.setVar vXIdx (.lit 0))
            (.seq (.whileLoop (.bin .less (.var vXIdx) (.var vK))
                (.seq (.setVar vXVal (.bin .add (.bin .add (.var vXIdx) (.var vXIdx)) (.lit 1)))
                  (.seq (.load vXVal (.var vComA) (.var vXVal))
                    (.seq (.writeOut (.var vXVal))
                      (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1)))))))
              (.seq (.setVar vXLen (.lit 0))
                (.seq (.setVar vXIdx (.lit 0))
                  (.setVar vXVal (.lit 0)))))))))

theorem emitExtraMetaStmt_wf : emitExtraMetaStmt.wfCalls [] := by
  simp [emitExtraMetaStmt, Stmt.wfCalls]

theorem emitExtraMetaStmt_maxVar : emitExtraMetaStmt.maxVar ≤ 38 := by decide

/-- Tail of `emitMultiValidStmt` after `.writeOut (.var vBits)`. -/
def emitMultiValidTail : Stmt :=
  match emitMultiValidStmt ⟨0, 0⟩ with
  | .seq _ (.seq _ (.seq _ (.seq _ tail))) => tail
  | _ => .skip

theorem emitMultiValidStmt_eq (bits : Budget) :
    emitMultiValidStmt bits =
      .seq computeScaleStmt
        (.seq (.setVar 34 (.bin .add
            (.bin .add (.bin .add (.bin .add (.var 0) (.bin .mul (.lit 4) (.var 1)))
              (.bin .mul (.lit 2) (.var 2))) (.lit 11))
            (.bin .add (.var 32) (.var 31))))
          (.seq (computeBitsStmt bits true)
            (.seq (.writeOut (.var vBits)) emitMultiValidTail))) := rfl

def emitMultiValidPosStmt (bits : Budget) : Stmt :=
  .seq computeScaleStmt
    (.seq (.setVar 34 (.bin .add
        (.bin .add (.bin .add (.bin .add (.var 0) (.bin .mul (.lit 4) (.var 1)))
          (.bin .mul (.lit 2) (.var 2))) (.lit 11))
        (.bin .add (.var 32) (.var 31))))
      (.seq (computeBitsStmt bits true)
        (.seq (.writeOut (.var vBits))
          (.seq emitExtraMetaStmt emitMultiValidTail))))

/-- Tail of `emitMultiInvalidStmt` after its initial `.writeOut (.lit 0)`. -/
def emitMultiInvalidTail : Stmt :=
  match emitMultiInvalidStmt with
  | .seq _ tail => tail
  | _ => .skip

theorem emitMultiInvalidStmt_eq :
    emitMultiInvalidStmt = .seq (.writeOut (.lit 0)) emitMultiInvalidTail := rfl

def emitMultiInvalidPosStmt : Stmt :=
  .seq (.writeOut (.lit 0)) (.seq (.writeOut (.lit 0)) emitMultiInvalidTail)

def bodyMultiPosStmt (bits : Budget) : Stmt :=
  .seq (.setVar vValid
      (.bin .and (.bin .eq (.var 3) (.var 0))
        (.bin .and (.bin .eq (.var 4) (.var 1))
          (.bin .and (.bin .le (.lit 1) (.var 2))
            (.bin .and (.bin .eq (.var 12) (.lit 0))
              (.bin .and (.bin .le (.lit 1) (.var 30))
                (.bin .le (.var 30) (.var 31))))))))
    (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkMultiPairsStmt) .skip)
      (.ifThenElse (.var vValid) (emitMultiValidPosStmt bits) emitMultiInvalidPosStmt))

theorem emitExtraMetaStmt_exec {W m k : ℕ} {epFlat pairFlat : List ℕ}
    {env : Env} {hp : FullHeap} {pref : List ℕ}
    (h1W : 1 < W) (h2mW : 2 * m + 2 * k + 2 < W)
    (hEpLen : epFlat.length = 2 * m) (hPrLen : pairFlat.length = 2 * k)
    (hEpVals : ∀ v ∈ epFlat, v < W) (hPrVals : ∀ v ∈ pairFlat, v < W)
    (hM : env vM = m) (hK : env vK = k)
    (hEpA : env vEpA = 0) (hComA : env vComA = 2)
    (hGet0 : hp[0]? = some epFlat.toArray) (hGet2 : hp[2]? = some pairFlat.toArray)
    (hZ35 : env vXLen = 0) (hZ36 : env vXIdx = 0) (hZ37 : env vXVal = 0) :
    let sinks : List ℕ := List.ofFn fun i : Fin k => pairFlat[2 * i.val + 1]'(by omega)
    ∃ steps,
      Exec [] W emitExtraMetaStmt ⟨env, hp, [], pref⟩
        ⟨env, hp, [], pref ++ Code.encode (Value := ℕ) (epFlat ++ sinks)⟩ steps ∧
      steps ≤ 8 * m + 6 * k + 12 := by
  intro sinks
  have h2m : m + m = 2 * m := by omega
  let e1 := env.set vXLen (m + m)
  have s1 : Exec [] W (.setVar vXLen (.bin .add (.var vM) (.var vM)))
      ⟨env, hp, [], pref⟩ ⟨e1, hp, [], pref⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, hM, show m < W by omega, show m + m < W by omega])
  have s2 : Exec [] W (.writeOut (.bin .add (.var vXLen) (.var vK)))
      ⟨e1, hp, [], pref⟩ ⟨e1, hp, [], pref ++ [m + m + k]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, e1, hK, show m + m < W by omega,
      show k < W by omega, show m + m + k < W by omega])
  let e2 := e1.set vXIdx 0
  have s3 : Exec [] W (.setVar vXIdx (.lit 0))
      ⟨e1, hp, [], pref ++ [m + m + k]⟩ ⟨e2, hp, [], pref ++ [m + m + k]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  -- Loop 1: emit `epFlat`
  have hL1 : ∀ (i : ℕ) (hi : i ≤ 2 * m) (ev : Env) (out : List ℕ),
      ev vXLen = 2 * m → ev vEpA = 0 → ev vXIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vXIdx) (.var vXLen))
          (.seq (.load vXVal (.var vEpA) (.var vXIdx))
            (.seq (.writeOut (.var vXVal))
              (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ epFlat.drop i⟩ steps ∧
        steps = 4 * (2 * m - i) + 1 ∧
        (∀ z, z ≠ vXIdx → z ≠ vXVal → ev' z = ev z) := by
    intro i
    induction hrem : 2 * m - i generalizing i with
    | zero =>
      intro hi ev out hL _ hI
      have hi' : i = 2 * m := by omega
      have hd : epFlat.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hd, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hL, hI, hi', show 2 * m < W by omega, h1W]),
        rfl, fun _ _ _ => rfl⟩
    | succ d ih =>
      intro hi ev out hL hEp hI
      have hilt : i < 2 * m := by omega
      have hcond : evalExpr W ev (.bin .less (.var vXIdx) (.var vXLen)) = some 1 := by
        simp [evalExpr, evalBinOp, hL, hI, show i < W by omega, show 2 * m < W by omega, h1W, hilt]
      let a := epFlat[i]'(by omega)
      have haW : a < W := hEpVals a (List.getElem_mem (by omega))
      let b1 := ev.set vXVal a
      let b2 := b1.set vXIdx (i + 1)
      have t1 : Exec [] W (.load vXVal (.var vEpA) (.var vXIdx)) ⟨ev, hp, [], out⟩ ⟨b1, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vXVal) (blkE := .var vEpA) (idxE := .var vXIdx)
          (b := 0) (idx := i) (a := epFlat.toArray) ⟨ev, hp, [], out⟩
          (by simp [evalExpr, hEp, show 0 < W by omega]) (by simp [evalExpr, hI, show i < W by omega])
          hGet0 (by simp [hEpLen, hilt]) (by simpa [a] using haW)
        simpa [b1, a] using h
      have t2 : Exec [] W (.writeOut (.var vXVal)) ⟨b1, hp, [], out⟩ ⟨b1, hp, [], out ++ [a]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, b1, haW])
      have t3 : Exec [] W (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1)))
          ⟨b1, hp, [], out ++ [a]⟩ ⟨b2, hp, [], out ++ [a]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b1, hI, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) (by omega) b2 (out ++ [a])
        (by simp [b2, b1, hL]) (by simp [b2, b1, hEp]) (by simp [b2])
      have ho : out ++ [a] ++ epFlat.drop (i + 1) = out ++ epFlat.drop i := by
        have hdr := List.drop_eq_getElem_cons (l := epFlat) (i := i) (by omega)
        rw [hdr]; simp [a, List.append_assoc]
      rw [ho] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 t3)) hrec, by omega,
        fun z h1 h2 => by rw [hpres z h1 h2]; simp [b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]⟩
  obtain ⟨e3, kL1, s4, hkL1, hpL1⟩ := hL1 0 (Nat.zero_le _) e2 (pref ++ [m + m + k])
    (by simp [e2, e1, h2m]) (by simp [e2, e1, hEpA]) (by simp [e2])
  simp only [List.drop_zero, Nat.sub_zero] at s4 hkL1
  let e4 := e3.set vXIdx 0
  have s5 : Exec [] W (.setVar vXIdx (.lit 0))
      ⟨e3, hp, [], pref ++ [m + m + k] ++ epFlat⟩
      ⟨e4, hp, [], pref ++ [m + m + k] ++ epFlat⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  -- Loop 2: emit `sinks`
  have hL2 : ∀ (i : ℕ) (hi : i ≤ k) (ev : Env) (out : List ℕ),
      ev vK = k → ev vComA = 2 → ev vXIdx = i →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var vXIdx) (.var vK))
          (.seq (.setVar vXVal (.bin .add (.bin .add (.var vXIdx) (.var vXIdx)) (.lit 1)))
            (.seq (.load vXVal (.var vComA) (.var vXVal))
              (.seq (.writeOut (.var vXVal))
                (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1)))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ sinks.drop i⟩ steps ∧
        steps = 5 * (k - i) + 1 ∧
        (∀ z, z ≠ vXIdx → z ≠ vXVal → ev' z = ev z) := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro hi ev out hKe _ hI
      have hi' : i = k := by omega
      have hd : sinks.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [sinks, hi'])
      rw [hd, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hI, hi', show k < W by omega, h1W]),
        rfl, fun _ _ _ => rfl⟩
    | succ d ih =>
      intro hi ev out hKe hCom hI
      have hilt : i < k := by omega
      have hcond : evalExpr W ev (.bin .less (.var vXIdx) (.var vK)) = some 1 := by
        simp [evalExpr, evalBinOp, hKe, hI, show i < W by omega, show k < W by omega, h1W, hilt]
      let a := pairFlat[i + i + 1]'(by omega)
      have haW : a < W := hPrVals a (List.getElem_mem (by omega))
      let b1 := ev.set vXVal (i + i + 1)
      let b2 := b1.set vXVal a
      let b3 := b2.set vXIdx (i + 1)
      have t1 : Exec [] W (.setVar vXVal (.bin .add (.bin .add (.var vXIdx) (.var vXIdx)) (.lit 1)))
          ⟨ev, hp, [], out⟩ ⟨b1, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hI, show i < W by omega, show i + i < W by omega,
          h1W, show i + i + 1 < W by omega])
      have t2 : Exec [] W (.load vXVal (.var vComA) (.var vXVal)) ⟨b1, hp, [], out⟩ ⟨b2, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := vXVal) (blkE := .var vComA) (idxE := .var vXVal)
          (b := 2) (idx := i + i + 1) (a := pairFlat.toArray) ⟨b1, hp, [], out⟩
          (by simp [evalExpr, b1, hCom, show 2 < W by omega]) (by simp [evalExpr, b1, show i + i + 1 < W by omega])
          hGet2 (by simp [hPrLen]; omega) (by simpa [a] using haW)
        simpa [b2, a] using h
      have t3 : Exec [] W (.writeOut (.var vXVal)) ⟨b2, hp, [], out⟩ ⟨b2, hp, [], out ++ [a]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, b2, haW])
      have t4 : Exec [] W (.setVar vXIdx (.bin .add (.var vXIdx) (.lit 1)))
          ⟨b2, hp, [], out ++ [a]⟩ ⟨b3, hp, [], out ++ [a]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, b2, b1, hI, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) (by omega) b3 (out ++ [a])
        (by simp [b3, b2, b1, hKe]) (by simp [b3, b2, b1, hCom]) (by simp [b3])
      have ho : out ++ [a] ++ sinks.drop (i + 1) = out ++ sinks.drop i := by
        have hdr := List.drop_eq_getElem_cons (l := sinks) (i := i) (by simp [sinks, hilt])
        have hget : sinks[i]'(by simp [sinks, hilt]) = a := by
          simp only [sinks, List.getElem_ofFn, a]; congr 1; omega
        rw [hdr, hget]; simp [List.append_assoc]
      rw [ho] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 t4))) hrec, by omega,
        fun z h1 h2 => by rw [hpres z h1 h2]; simp [b3, b2, b1, Env.set_ne _ _ h1, Env.set_ne _ _ h2]⟩
  obtain ⟨e5, kL2, s6, hkL2, hpL2⟩ := hL2 0 (Nat.zero_le _) e4 (pref ++ [m + m + k] ++ epFlat)
    (by simp [e4, hpL1 vK (by decide) (by decide), e2, e1, hK])
    (by simp [e4, hpL1 vComA (by decide) (by decide), e2, e1, hComA]) (by simp [e4])
  simp only [List.drop_zero, Nat.sub_zero] at s6 hkL2
  let e6 := e5.set vXLen 0
  let e7 := e6.set vXIdx 0
  let e8 := e7.set vXVal 0
  have s7 : Exec [] W (.setVar vXLen (.lit 0)) ⟨e5, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩
      ⟨e6, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s8 : Exec [] W (.setVar vXIdx (.lit 0)) ⟨e6, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩
      ⟨e7, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have s9 : Exec [] W (.setVar vXVal (.lit 0)) ⟨e7, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩
      ⟨e8, hp, [], pref ++ [m + m + k] ++ epFlat ++ sinks⟩ 1 := .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have he8 : e8 = env := by
    funext z
    by_cases h35 : z = vXLen
    · subst h35; simp [e8, e7, e6, hZ35]
    by_cases h36 : z = vXIdx
    · subst h36; simp [e8, e7, hZ36]
    by_cases h37 : z = vXVal
    · subst h37; simp [e8, hZ37]
    simp only [e8, e7, e6, Env.set_ne _ _ h37, Env.set_ne _ _ h36, Env.set_ne _ _ h35]
    rw [hpL2 z h36 h37]
    simp only [e4, Env.set_ne _ _ h36]
    rw [hpL1 z h36 h37]
    simp [e2, e1, Env.set_ne _ _ h36, Env.set_ne _ _ h35]
  have hout : pref ++ [m + m + k] ++ epFlat ++ sinks = pref ++ Code.encode (Value := ℕ) (epFlat ++ sinks) := by
    rw [code_list_nat]; simp [sinks, hEpLen, List.append_assoc]; omega
  rw [he8] at s9
  have sAll := Exec.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s5 (.seq s6 (.seq s7 (.seq s8 s9)))))))
  rw [hout] at sAll
  refine ⟨_, sAll, by omega⟩

/-! ## 3. Post-filter `postFlowPosProg` zeroing negative-throughput commodities -/

/-- Sum of `nonnegDiff (flows[i*m + e])` over edges with endpoint `(off = 0: tail, off = 1: head)`
matching sink `extra[2*m + i]`. -/
def commEndpointSum (extra : List ℕ) (flows : List (ℕ × ℕ)) (m i off : ℕ) : ℕ :=
  let sink := extra.getD (2 * m + i) 0
  ∑ e : Fin m, if extra.getD (2 * e.val + off) 0 = sink then
    nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0

/-- Semantic post-map with per-commodity nonnegative throughput filtering:
zeroes out commodity `i` whenever `inSum < outSum` at its sink. -/
def postFlowPosOut : List ℕ × (List ℕ × InnerOut) → Option MultiFlowOutput
  | (extra, (1 :: k :: m :: _ :: _, (flag, D, flows, _))) =>
      if flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = 2 * m + k then
        some ⟨k, m, fun i e =>
          if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
            ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
          else 0⟩
      else none
  | _ => some ⟨0, 0, fun i => Fin.elim0 i⟩

private abbrev pExtraLen : Var := 0
private abbrev pExtraA : Var := 1
private abbrev pMdLen : Var := 2
private abbrev pValid : Var := 3
private abbrev pK : Var := 4
private abbrev pM : Var := 5
private abbrev pMaxV : Var := 6
private abbrev pFlag : Var := 7
private abbrev pD : Var := 8
private abbrev pFLen : Var := 9
private abbrev pFLen2 : Var := 10
private abbrev pFlowA : Var := 11
private abbrev pPLen : Var := 12
private abbrev pPLen2 : Var := 13
private abbrev pIdx : Var := 14
private abbrev pTmp : Var := 15
private abbrev pI : Var := 16
private abbrev pE : Var := 17
private abbrev pPos : Var := 18
private abbrev pA : Var := 19
private abbrev pB : Var := 20
private abbrev pNum : Var := 21
private abbrev pG : Var := 22
private abbrev pGb : Var := 23
private abbrev pGr : Var := 24
private abbrev pSink : Var := 25
private abbrev pInSum : Var := 26
private abbrev pOutSum : Var := 27
private abbrev pEpPos : Var := 28
private abbrev pTail : Var := 29
private abbrev pHead : Var := 30
private abbrev pSavePos : Var := 31

private def postPosPrefix : Stmt :=
  .seq (.readIn pExtraLen)
    (.seq (readArray pExtraA pExtraLen pIdx pTmp)
      (.seq (.readIn pMdLen)
        (.seq (.readIn pValid)
          (.seq (.readIn pK)
            (.seq (.readIn pM)
              (.seq (.readIn pMaxV)
                (.seq (.setVar pMdLen (.bin .sub (.var pMdLen) (.lit 4)))
                  (.seq (skipN pMdLen pIdx pTmp)
                    (.seq (.readIn pFlag)
                      (.seq (.readIn pD)
                        (.seq (.readIn pFLen)
                          (.seq (.setVar pFLen2 (.bin .add (.var pFLen) (.var pFLen)))
                            (.seq (readArray pFlowA pFLen2 pIdx pTmp)
                              (.seq (.readIn pPLen)
                                (.seq (.setVar pPLen2 (.bin .add (.var pPLen) (.var pPLen)))
                                  (skipN pPLen2 pIdx pTmp))))))))))))))))

/-- Emit `postFlowPosOut` filtered flow rows: for each commodity `i`, first sum `inSum` and
`outSum` at `sink = pExtraA[2*m + i]`, then emit `fRaw i` if `outSum ≤ inSum`, else all `0/1`. -/
private def emitPosFlowOutStmt : Stmt :=
  .seq (.writeOut (.var pK))
    (.seq (.writeOut (.var pM))
      (.seq (.writeOut (.var pK))
        (.seq (.setVar pI (.lit 0))
          (.seq (.setVar pPos (.lit 0))
            (.whileLoop (.bin .less (.var pI) (.var pK))
              (.seq (.load pSink (.var pExtraA) (.bin .add (.bin .add (.var pM) (.var pM)) (.var pI)))
                (.seq (.setVar pInSum (.lit 0))
                  (.seq (.setVar pOutSum (.lit 0))
                    (.seq (.setVar pSavePos (.var pPos))
                      (.seq (.setVar pE (.lit 0))
                        (.seq (.whileLoop (.bin .less (.var pE) (.var pM))
                            (.seq (.load pA (.var pFlowA) (.var pPos))
                              (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                                (.seq (.load pB (.var pFlowA) (.var pPos))
                                  (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                                    (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                                        (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                                        (.setVar pNum (.lit 0)))
                                      (.seq (.setVar pEpPos (.bin .add (.var pE) (.var pE)))
                                        (.seq (.load pTail (.var pExtraA) (.var pEpPos))
                                          (.seq (.ifThenElse (.bin .eq (.var pTail) (.var pSink))
                                              (.setVar pOutSum (.bin .add (.var pOutSum) (.var pNum)))
                                              .skip)
                                            (.seq (.setVar pEpPos (.bin .add (.var pEpPos) (.lit 1)))
                                              (.seq (.load pHead (.var pExtraA) (.var pEpPos))
                                                (.seq (.ifThenElse (.bin .eq (.var pHead) (.var pSink))
                                                    (.setVar pInSum (.bin .add (.var pInSum) (.var pNum)))
                                                    .skip)
                                                  (.setVar pE (.bin .add (.var pE) (.lit 1)))))))))))))))
                          (.seq (.writeOut (.var pM))
                            (.seq (.ifThenElse (.bin .le (.var pOutSum) (.var pInSum))
                                (.seq (.setVar pPos (.var pSavePos))
                                  (.seq (.setVar pE (.lit 0))
                                    (.whileLoop (.bin .less (.var pE) (.var pM))
                                      (.seq (.load pA (.var pFlowA) (.var pPos))
                                        (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                                          (.seq (.load pB (.var pFlowA) (.var pPos))
                                            (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
                                              (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                                                  (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                                                  (.setVar pNum (.lit 0)))
                                                (.seq (writeNatRat pNum pD pG pGb pGr)
                                                  (.setVar pE (.bin .add (.var pE) (.lit 1))))))))))))
                                (.seq (.setVar pE (.lit 0))
                                  (.whileLoop (.bin .less (.var pE) (.var pM))
                                    (.seq (.writeOut (.lit 0))
                                      (.seq (.writeOut (.lit 0))
                                        (.seq (.writeOut (.lit 1))
                                          (.setVar pE (.bin .add (.var pE) (.lit 1)))))))))
                              (.setVar pI (.bin .add (.var pI) (.lit 1))))))))))))))))

def postFlowPosProg : Prog where
  procs := []
  mainLocals := 32
  main := .seq postPosPrefix
    (.ifThenElse (.var pValid)
      (.ifThenElse (.bin .and (.bin .eq (.var pFlag) (.lit 1))
          (.bin .and (.bin .less (.lit 0) (.var pD))
            (.bin .and (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM)))
              (.bin .eq (.var pExtraLen) (.bin .add (.bin .add (.var pM) (.var pM)) (.var pK))))))
        (.seq (.writeOut (.lit 1)) emitPosFlowOutStmt)
        (.writeOut (.lit 0)))
      (.seq (.writeOut (.lit 1))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.writeOut (.lit 0))))))

theorem postFlowPosProg_wf : postFlowPosProg.wf := by
  refine ⟨by decide, ?_, by simp [postFlowPosProg]⟩
  simp [postFlowPosProg, postPosPrefix, emitPosFlowOutStmt, readArray_wf, skipN_wf, writeNatRat_wf, Stmt.wfCalls]

private theorem flat_pairs_length' (l : List (ℕ × ℕ)) :
    (l.map fun p => [p.1, p.2]).flatten.length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem flat_pairs_getElem' (l : List (ℕ × ℕ)) (idx : ℕ) (hidx : idx < l.length) :
    let fl := (l.map fun p => [p.1, p.2]).flatten
    fl[2 * idx]'(by rw [flat_pairs_length']; omega) = (l[idx]'hidx).1 ∧
    fl[2 * idx + 1]'(by rw [flat_pairs_length']; omega) = (l[idx]'hidx).2 := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    cases idx with
    | zero => simp
    | succ j =>
      have hj : j < t.length := by simpa using hidx
      have h := ih j hj
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega] using h

set_option maxHeartbeats 1600000 in
private theorem postPosPrefix_exec {W v k m mv : ℕ} (extra pad : List ℕ) (out : InnerOut)
    (hW : inputMetric (extra, ([v, k, m, mv] ++ pad, out)) + 10 < W) :
    let (flag, D, flows, prices) := out
    let fFlat := (flows.map fun p => [p.1, p.2]).flatten
    let pFlat := (prices.map fun p => [p.1, p.2]).flatten
    ∃ env steps,
      Exec [] W postPosPrefix
        ⟨Env.empty, [], Code.encode (Value := ℕ) (extra, ([v, k, m, mv] ++ pad, out)), []⟩
        ⟨env, [extra.toArray, fFlat.toArray], [], []⟩ steps ∧
      steps = 5 * extra.length + 3 * pad.length + 5 * fFlat.length + 3 * pFlat.length + 23 ∧
      env pExtraLen = extra.length ∧ env pExtraA = 0 ∧
      env pValid = v ∧ env pK = k ∧ env pM = m ∧ env pFlag = flag ∧ env pD = D ∧
      env pFLen = flows.length ∧ env pFlowA = 1 := by
  rcases out with ⟨flag, D, flows, prices⟩
  set z : List ℕ × (List ℕ × InnerOut) := (extra, ([v, k, m, mv] ++ pad, (flag, D, flows, prices)))
  let fFlat := (flows.map fun p => [p.1, p.2]).flatten
  let pFlat := (prices.map fun p => [p.1, p.2]).flatten
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length' flows
  have hpLen : pFlat.length = 2 * prices.length := flat_pairs_length' prices
  have hcz : Code.encode (Value := ℕ) z =
      [extra.length] ++ extra ++ [4 + pad.length, v, k, m, mv] ++ pad ++
      [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat := by
    change Code.encode (Value := ℕ) extra ++
      (Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad) ++ Code.encode (Value := ℕ) (flag, D, flows, prices)) = _
    have hlen4 : ([v, k, m, mv] ++ pad).length = 4 + pad.length := by simp; omega
    rw [code_list_nat, code_list_nat, hlen4, code_innerOut]; simp [fFlat, pFlat, List.append_assoc]
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hlen_z : (Code.encode (Value := ℕ) z).length = extra.length + pad.length + fFlat.length + pFlat.length + 10 := by
    rw [hcz]; simp; omega
  have hmem : ∀ w, w ∈ [extra.length] ++ extra ++ [4 + pad.length, v, k, m, mv] ++ pad ++
      [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat → w < W :=
    fun w hw => lt_of_le_of_lt (le_inputMetric z (hcz ▸ hw)) (by omega)
  let tailMd := [4 + pad.length, v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r1 := [v, k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r2 := [k, m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r3 := [m, mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r4 := [mv] ++ pad ++ [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r4a := pad ++ ([flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat)
  let r5 := [flag, D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r6 := [D, flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r7 := [flows.length] ++ fFlat ++ [prices.length] ++ pFlat
  let r8 := fFlat ++ ([prices.length] ++ pFlat)
  let r9 := [prices.length] ++ pFlat
  let e0 := Env.empty.set pExtraLen extra.length
  have s0 : Exec [] W (.readIn pExtraLen) ⟨Env.empty, [], Code.encode (Value := ℕ) z, []⟩
      ⟨e0, [], extra ++ tailMd, []⟩ 1 :=
    .readIn _ (by rw [hcz]; simp [tailMd, List.append_assoc]) (hmem _ (by simp))
  obtain ⟨e0b, k0b, s0b, hk0b, hExA, hpres0b⟩ := readArray_exec (procs := []) (W := W)
    (arrV := pExtraA) (lenV := pExtraLen) (idxV := pIdx) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := extra) (rest := tailMd) (st := ⟨e0, [], extra ++ tailMd, []⟩) (by omega)
    (by simp [e0]) (by omega) (by simp; omega) rfl (fun w hw => hmem w (by simp [hw]))
  let e1 := e0b.set pMdLen (4 + pad.length)
  let e2 := e1.set pValid v
  let e3 := e2.set pK k
  let e4 := e3.set pM m
  let e4' := e4.set pMaxV mv
  let e4a := e4'.set pMdLen pad.length
  have s1 : Exec [] W (.readIn pMdLen) ⟨e0b, [extra.toArray], tailMd, []⟩ ⟨e1, [extra.toArray], r1, []⟩ 1 :=
    .readIn _ (by simp [tailMd, r1]) (hmem _ (by simp))
  have s2 : Exec [] W (.readIn pValid) ⟨e1, [extra.toArray], r1, []⟩ ⟨e2, [extra.toArray], r2, []⟩ 1 :=
    .readIn _ rfl (hmem _ (by simp))
  have s3 : Exec [] W (.readIn pK) ⟨e2, [extra.toArray], r2, []⟩ ⟨e3, [extra.toArray], r3, []⟩ 1 :=
    .readIn _ rfl (hmem _ (by simp))
  have s4 : Exec [] W (.readIn pM) ⟨e3, [extra.toArray], r3, []⟩ ⟨e4, [extra.toArray], r4, []⟩ 1 :=
    .readIn _ rfl (hmem _ (by simp))
  have s4' : Exec [] W (.readIn pMaxV) ⟨e4, [extra.toArray], r4, []⟩ ⟨e4', [extra.toArray], r4a, []⟩ 1 :=
    .readIn _ (by simp [r4, r4a, List.append_assoc]) (hmem _ (by simp))
  have s4a : Exec [] W (.setVar pMdLen (.bin .sub (.var pMdLen) (.lit 4)))
      ⟨e4', [extra.toArray], r4a, []⟩ ⟨e4a, [extra.toArray], r4a, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e4', e4, e3, e2, e1, show 4 + pad.length < W by omega,
      show 4 < W by omega, show 4 + pad.length - 4 = pad.length by omega])
  obtain ⟨e4b, k4b, s4b, hk4b, hpres4b⟩ := skipN_exec (procs := []) (W := W)
    (cntV := pMdLen) (idxV := pIdx) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (xs := pad) (rest := r5) (st := ⟨e4a, [extra.toArray], r4a, []⟩) (by omega)
    (by simp [e4a]) (by omega) rfl (fun w hw => hmem w (by simp [hw]))
  let e5 := e4b.set pFlag flag
  let e6 := e5.set pD D
  let e7 := e6.set pFLen flows.length
  let e8 := e7.set pFLen2 (flows.length + flows.length)
  have s5 : Exec [] W (.readIn pFlag) ⟨e4b, [extra.toArray], r5, []⟩ ⟨e5, [extra.toArray], r6, []⟩ 1 :=
    .readIn _ rfl (hmem _ (by simp))
  have s6 : Exec [] W (.readIn pD) ⟨e5, [extra.toArray], r6, []⟩ ⟨e6, [extra.toArray], r7, []⟩ 1 :=
    .readIn _ rfl (hmem _ (by simp))
  have s7 : Exec [] W (.readIn pFLen) ⟨e6, [extra.toArray], r7, []⟩ ⟨e7, [extra.toArray], r8, []⟩ 1 :=
    .readIn _ (by simp [r7, r8, List.append_assoc]) (hmem _ (by simp))
  have s8 : Exec [] W (.setVar pFLen2 (.bin .add (.var pFLen) (.var pFLen)))
      ⟨e7, [extra.toArray], r8, []⟩ ⟨e8, [extra.toArray], r8, []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e7, show flows.length < W by omega,
      show flows.length + flows.length < W by omega])
  obtain ⟨e9, k9, s9, hk9, hfa9, hpres9⟩ := readArray_exec (procs := []) (W := W)
    (arrV := pFlowA) (lenV := pFLen2) (idxV := pIdx) (tmpV := pTmp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (xs := fFlat) (rest := r9) (st := ⟨e8, [extra.toArray], r8, []⟩) (by omega)
    (by simp [e8, hfLen]; omega) (by omega) (by simp; omega) rfl (fun w hw => hmem w (by simp [hw]))
  let e10 := e9.set pPLen prices.length
  let e11 := e10.set pPLen2 (prices.length + prices.length)
  have s10 : Exec [] W (.readIn pPLen) ⟨e9, [extra.toArray, fFlat.toArray], r9, []⟩
      ⟨e10, [extra.toArray, fFlat.toArray], pFlat ++ [], []⟩ 1 :=
    .readIn _ (by simp [r9]) (hmem _ (by simp))
  have s11 : Exec [] W (.setVar pPLen2 (.bin .add (.var pPLen) (.var pPLen)))
      ⟨e10, [extra.toArray, fFlat.toArray], pFlat ++ [], []⟩
      ⟨e11, [extra.toArray, fFlat.toArray], pFlat ++ [], []⟩ 1 :=
    .setVar _ (by simp [evalExpr, evalBinOp, e10, show prices.length < W by omega,
      show prices.length + prices.length < W by omega])
  obtain ⟨e12, k12, s12, hk12, hpres12⟩ := skipN_exec (procs := []) (W := W)
    (cntV := pPLen2) (idxV := pIdx) (tmpV := pTmp) (by decide) (by decide) (by decide)
    (xs := pFlat) (rest := []) (st := ⟨e11, [extra.toArray, fFlat.toArray], pFlat ++ [], []⟩) (by omega)
    (by simp [e11, hpLen]; omega) (by omega) rfl (fun w hw => hmem w (by simp [hw]))
  refine ⟨e12, _, .seq s0 (.seq s0b (.seq s1 (.seq s2 (.seq s3 (.seq s4 (.seq s4' (.seq s4a (.seq s4b
    (.seq s5 (.seq s6 (.seq s7 (.seq s8 (.seq s9 (.seq s10 (.seq s11 s12))))))))))))))),
    by rw [hk0b, hk4b, hk9, hk12]; dsimp only [fFlat, pFlat]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pExtraLen ≠ pPLen2), Env.set_ne _ _ (by decide : pExtraLen ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pExtraLen ≠ pFLen2), Env.set_ne _ _ (by decide : pExtraLen ≠ pFLen),
      Env.set_ne _ _ (by decide : pExtraLen ≠ pD), Env.set_ne _ _ (by decide : pExtraLen ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]
    simp only [e4a, e4', e4, e3, e2, e1, Env.set_ne _ _ (by decide : pExtraLen ≠ pMdLen),
      Env.set_ne _ _ (by decide : pExtraLen ≠ pMaxV), Env.set_ne _ _ (by decide : pExtraLen ≠ pM),
      Env.set_ne _ _ (by decide : pExtraLen ≠ pK), Env.set_ne _ _ (by decide : pExtraLen ≠ pValid)]
    rw [hpres0b _ (by decide) (by decide) (by decide)]; simp [e0]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pExtraA ≠ pPLen2), Env.set_ne _ _ (by decide : pExtraA ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pExtraA ≠ pFLen2), Env.set_ne _ _ (by decide : pExtraA ≠ pFLen),
      Env.set_ne _ _ (by decide : pExtraA ≠ pD), Env.set_ne _ _ (by decide : pExtraA ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]
    simp only [e4a, e4', e4, e3, e2, e1, Env.set_ne _ _ (by decide : pExtraA ≠ pMdLen),
      Env.set_ne _ _ (by decide : pExtraA ≠ pMaxV), Env.set_ne _ _ (by decide : pExtraA ≠ pM),
      Env.set_ne _ _ (by decide : pExtraA ≠ pK), Env.set_ne _ _ (by decide : pExtraA ≠ pValid)]
    exact hExA
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pValid ≠ pPLen2), Env.set_ne _ _ (by decide : pValid ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pValid ≠ pFLen2), Env.set_ne _ _ (by decide : pValid ≠ pFLen),
      Env.set_ne _ _ (by decide : pValid ≠ pD), Env.set_ne _ _ (by decide : pValid ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4, e3, e2]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pK ≠ pPLen2), Env.set_ne _ _ (by decide : pK ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pK ≠ pFLen2), Env.set_ne _ _ (by decide : pK ≠ pFLen),
      Env.set_ne _ _ (by decide : pK ≠ pD), Env.set_ne _ _ (by decide : pK ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4, e3]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pM ≠ pPLen2), Env.set_ne _ _ (by decide : pM ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]
    simp only [e8, e7, e6, e5, Env.set_ne _ _ (by decide : pM ≠ pFLen2), Env.set_ne _ _ (by decide : pM ≠ pFLen),
      Env.set_ne _ _ (by decide : pM ≠ pD), Env.set_ne _ _ (by decide : pM ≠ pFlag)]
    rw [hpres4b _ (by decide) (by decide)]; simp [e4a, e4', e4]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFlag ≠ pPLen2), Env.set_ne _ _ (by decide : pFlag ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7, e6, e5]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pD ≠ pPLen2), Env.set_ne _ _ (by decide : pD ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7, e6]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFLen ≠ pPLen2), Env.set_ne _ _ (by decide : pFLen ≠ pPLen)]
    rw [hpres9 _ (by decide) (by decide) (by decide)]; simp [e8, e7]
  · rw [hpres12 _ (by decide) (by decide)]
    simp only [e11, e10, Env.set_ne _ _ (by decide : pFlowA ≠ pPLen2), Env.set_ne _ _ (by decide : pFlowA ≠ pPLen)]
    exact hfa9

private theorem partialSum_step {extra : List ℕ} {flows : List (ℕ × ℕ)} {m i off j : ℕ}
    (hj : j < m) :
    let sink := extra.getD (2 * m + i) 0
    (∑ e : Fin m, if e.val < j + 1 then
      if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
    else 0) =
    (∑ e : Fin m, if e.val < j then
      if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
    else 0) +
    (if extra.getD (2 * j + off) 0 = sink then nonnegDiff (flows.getD (i * m + j) (0, 0)) else 0) := by
  intro sink
  have hsplit : ∀ e : Fin m,
      (if e.val < j + 1 then
        if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
      else 0) =
      (if e.val < j then
        if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
      else 0) +
      (if e = ⟨j, hj⟩ then
        if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
      else 0) := by
    intro e
    by_cases he : e = ⟨j, hj⟩
    · subst he; simp
    · have hne : e.val ≠ j := fun h => he (Fin.ext h)
      have hiff : e.val < j + 1 ↔ e.val < j := by omega
      simp [he, hiff]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

private theorem partialSum_le {extra : List ℕ} {flows : List (ℕ × ℕ)} {m i off j M : ℕ}
    (hvals : ∀ p ∈ flows, p.1 ≤ M) :
    let sink := extra.getD (2 * m + i) 0
    (∑ e : Fin m, if e.val < j then
      if extra.getD (2 * e.val + off) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0
    else 0) ≤ m * M := by
  intro sink
  calc _ ≤ ∑ _e : Fin m, M := by
        refine Finset.sum_le_sum fun e _ => ?_
        split_ifs
        · by_cases hlt : i * m + e.val < flows.length
          · have h1 := hvals (flows[i * m + e.val]'hlt) (List.getElem_mem hlt)
            have hgd : flows.getD (i * m + e.val) (0, 0) = flows[i * m + e.val]'hlt := by
              simp [List.getD, hlt]
            rw [hgd]
            rcases hp : flows[i * m + e.val]'hlt with ⟨a, b⟩
            rw [hp] at h1
            dsimp only [nonnegDiff] at h1 ⊢
            omega
          · simp [List.getD, hlt, nonnegDiff]
        · exact Nat.zero_le M
        · exact Nat.zero_le M
    _ = m * M := by simp

private theorem code_rat_zero : Code.encode (Value := ℕ) (0 : ℚ) = [0, 0, 1] := by
  rw [code_rat]; rfl

set_option maxHeartbeats 1600000 in
private theorem emitPosFlowOutStmt_exec {W k m D M : ℕ} (extra : List ℕ) (flows : List (ℕ × ℕ))
    {env : Env} {pref : List ℕ}
    (hDpos : 0 < D) (hlen : flows.length = k * m) (hExLen : extra.length = 2 * m + k)
    (hW : m * M + k + m + D + 2 * flows.length + extra.length + 20 < W)
    (hD_le : D ≤ M) (hExVals : ∀ v ∈ extra, v < W)
    (hvals : ∀ p ∈ flows, p.1 < W ∧ p.2 < W ∧ p.1 ≤ M)
    (hK : env pK = k) (hM : env pM = m) (hD : env pD = D)
    (hExA : env pExtraA = 0) (hFA : env pFlowA = 1) :
    let fFlat := (flows.map fun p => [p.1, p.2]).flatten
    ∃ env' steps,
      Exec [] W emitPosFlowOutStmt ⟨env, [extra.toArray, fFlat.toArray], [], pref⟩
        ⟨env', [extra.toArray, fFlat.toArray], [],
          pref ++ Code.encode (Value := ℕ)
            (⟨k, m, fun (i : Fin k) (e : Fin m) =>
              if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
                ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
              else 0⟩ : MultiFlowOutput)⟩ steps ∧
      steps ≤ (16 * Nat.log 2 (2 * M + 2) + 55) * (k * m) + 16 * k + 10 := by
  intro fFlat
  have hfLen : fFlat.length = 2 * flows.length := flat_pairs_length' flows
  have h1W : 1 < W := by omega
  let hp := [extra.toArray, fFlat.toArray]
  set perEdge := 16 * Nat.log 2 (2 * M + 2) + 30
  let sumLoop : Stmt :=
    .whileLoop (.bin .less (.var pE) (.var pM))
      (.seq (.load pA (.var pFlowA) (.var pPos))
        (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
          (.seq (.load pB (.var pFlowA) (.var pPos))
            (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
              (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                  (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                  (.setVar pNum (.lit 0)))
                (.seq (.setVar pEpPos (.bin .add (.var pE) (.var pE)))
                  (.seq (.load pTail (.var pExtraA) (.var pEpPos))
                    (.seq (.ifThenElse (.bin .eq (.var pTail) (.var pSink))
                        (.setVar pOutSum (.bin .add (.var pOutSum) (.var pNum)))
                        .skip)
                      (.seq (.setVar pEpPos (.bin .add (.var pEpPos) (.lit 1)))
                        (.seq (.load pHead (.var pExtraA) (.var pEpPos))
                          (.seq (.ifThenElse (.bin .eq (.var pHead) (.var pSink))
                              (.setVar pInSum (.bin .add (.var pInSum) (.var pNum)))
                              .skip)
                            (.setVar pE (.bin .add (.var pE) (.lit 1))))))))))))))
  let emitRatLoop : Stmt :=
    .whileLoop (.bin .less (.var pE) (.var pM))
      (.seq (.load pA (.var pFlowA) (.var pPos))
        (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
          (.seq (.load pB (.var pFlowA) (.var pPos))
            (.seq (.setVar pPos (.bin .add (.var pPos) (.lit 1)))
              (.seq (.ifThenElse (.bin .le (.var pB) (.var pA))
                  (.setVar pNum (.bin .sub (.var pA) (.var pB)))
                  (.setVar pNum (.lit 0)))
                (.seq (writeNatRat pNum pD pG pGb pGr)
                  (.setVar pE (.bin .add (.var pE) (.lit 1)))))))))
  let emitZeroLoop : Stmt :=
    .whileLoop (.bin .less (.var pE) (.var pM))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 1))
            (.setVar pE (.bin .add (.var pE) (.lit 1))))))
  -- Helper 1: sumLoop computes `outSum` and `inSum`
  have hSumLoop : ∀ (i : ℕ) (hi : i < k) (j : ℕ) (ev : Env) (out : List ℕ),
      j ≤ m → ev pM = m → ev pExtraA = 0 → ev pFlowA = 1 → ev pE = j →
      ev pPos = 2 * (i * m + j) → ev pSink = extra.getD (2 * m + i) 0 →
      ev pOutSum = (∑ e : Fin m, if e.val < j then
        if extra.getD (2 * e.val + 0) 0 = extra.getD (2 * m + i) 0 then
          nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0 else 0) →
      ev pInSum = (∑ e : Fin m, if e.val < j then
        if extra.getD (2 * e.val + 1) 0 = extra.getD (2 * m + i) 0 then
          nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0 else 0) →
      ∃ ev' steps,
        Exec [] W sumLoop ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out⟩ steps ∧
        steps ≤ 16 * (m - j) + 1 ∧
        ev' pPos = 2 * ((i + 1) * m) ∧
        ev' pOutSum = commEndpointSum extra flows m i 0 ∧
        ev' pInSum = commEndpointSum extra flows m i 1 ∧
        (∀ z, z ≠ pE → z ≠ pPos → z ≠ pA → z ≠ pB → z ≠ pNum → z ≠ pEpPos →
          z ≠ pTail → z ≠ pHead → z ≠ pOutSum → z ≠ pInSum → ev' z = ev z) := by
    intro i hi j
    induction hrem : m - j generalizing j with
    | zero =>
      intro ev out hj hMe _ _ hEe hPose _ hO hIn
      have hj' : j = m := by omega
      have hlt : ∀ e : Fin m, e.val < j := fun e => by omega
      simp only [hlt, ↓reduceIte] at hO hIn
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hMe, hEe, hj', show m < W by omega, h1W]),
        by simp, by rw [hPose, hj']; ring, hO, hIn, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hj hMe hExAe hFAe hEe hPose hSinke hO hIn
      have hj_lt : j < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var pE) (.var pM)) = some 1 := by
        simp [evalExpr, evalBinOp, hMe, hEe, show j < W by omega, show m < W by omega, h1W, hj_lt]
      have hidx_lt : i * m + j < flows.length := by
        rw [hlen]
        have : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
        have : (i + 1) * m = i * m + m := by ring
        omega
      have hg := flat_pairs_getElem' flows (i * m + j) hidx_lt
      let p := flows[i * m + j]'hidx_lt
      have hpW := hvals p (List.getElem_mem hidx_lt)
      have hsink_lt : 2 * m + i < extra.length := by omega
      let sink := extra.getD (2 * m + i) 0
      have hsinkW : sink < W := by
        have h1 : sink = extra[2 * m + i]'hsink_lt := by simp [sink, List.getD, hsink_lt]
        rw [h1]; exact hExVals _ (List.getElem_mem hsink_lt)
      let tailV := extra[2 * j]'(by omega)
      let headV := extra[2 * j + 1]'(by omega)
      have htailW : tailV < W := hExVals _ (List.getElem_mem (by omega))
      have hheadW : headV < W := hExVals _ (List.getElem_mem (by omega))
      have htail_getD : tailV = extra.getD (2 * j + 0) 0 := by simp [tailV, List.getD, show 2 * j < extra.length by omega]
      have hhead_getD : headV = extra.getD (2 * j + 1) 0 := by simp [headV, List.getD, show 2 * j + 1 < extra.length by omega]
      have hp_getD : nonnegDiff (flows.getD (i * m + j) (0, 0)) = p.1 - p.2 := by
        simp [nonnegDiff, List.getD, hidx_lt, p]
      have hstepO := partialSum_step (extra := extra) (flows := flows) (m := m) (i := i) (off := 0) hj_lt
      have hstepI := partialSum_step (extra := extra) (flows := flows) (m := m) (i := i) (off := 1) hj_lt
      have hleO := partialSum_le (extra := extra) (flows := flows) (m := m) (i := i) (off := 0) (j := j + 1) (M := M) (fun q hq => (hvals q hq).2.2)
      have hleI := partialSum_le (extra := extra) (flows := flows) (m := m) (i := i) (off := 1) (j := j + 1) (M := M) (fun q hq => (hvals q hq).2.2)
      let e1 := ev.set pA p.1
      let e2 := e1.set pPos (2 * (i * m + j) + 1)
      let e3 := e2.set pB p.2
      let e4 := e3.set pPos (2 * (i * m + j) + 2)
      let e5 := e4.set pNum (p.1 - p.2)
      let e6 := e5.set pEpPos (j + j)
      let e7 := e6.set pTail tailV
      let newOut := ev pOutSum + if tailV = sink then p.1 - p.2 else 0
      let e8 := e7.set pOutSum newOut
      let e9 := e8.set pEpPos (j + j + 1)
      let e10 := e9.set pHead headV
      let newIn := ev pInSum + if headV = sink then p.1 - p.2 else 0
      let e11 := e10.set pInSum newIn
      let e12 := e11.set pE (j + 1)
      have hnewOut_eq : newOut = ∑ e : Fin m, if e.val < j + 1 then
          if extra.getD (2 * e.val + 0) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0 else 0 := by
        rw [hstepO, ← hO, ← htail_getD, hp_getD]
      have hnewIn_eq : newIn = ∑ e : Fin m, if e.val < j + 1 then
          if extra.getD (2 * e.val + 1) 0 = sink then nonnegDiff (flows.getD (i * m + e.val) (0, 0)) else 0 else 0 := by
        rw [hstepI, ← hIn, ← hhead_getD, hp_getD]
      have hnewOutW : newOut < W := by rw [hnewOut_eq]; exact lt_of_le_of_lt hleO (by omega)
      have hnewInW : newIn < W := by rw [hnewIn_eq]; exact lt_of_le_of_lt hleI (by omega)
      have t1 : Exec [] W (.load pA (.var pFlowA) (.var pPos)) ⟨ev, hp, [], out⟩ ⟨e1, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pA) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 1) (idx := 2 * (i * m + j)) (a := fFlat.toArray) ⟨ev, hp, [], out⟩
          (by simp [evalExpr, hFAe, h1W]) (by simp [evalExpr, hPose, show 2 * (i * m + j) < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.1]; exact hpW.1)
        simpa [e1, fFlat, hg.1] using h
      have t2 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e1, hp, [], out⟩ ⟨e2, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e1, hPose, show 2 * (i * m + j) < W by omega, h1W,
          show 2 * (i * m + j) + 1 < W by omega])
      have t3 : Exec [] W (.load pB (.var pFlowA) (.var pPos)) ⟨e2, hp, [], out⟩ ⟨e3, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pB) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 1) (idx := 2 * (i * m + j) + 1) (a := fFlat.toArray) ⟨e2, hp, [], out⟩
          (by simp [evalExpr, e2, e1, hFAe, h1W]) (by simp [evalExpr, e2, show 2 * (i * m + j) + 1 < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) + 1 < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.2]; exact hpW.2.1)
        simpa [e3, fFlat, hg.2] using h
      have t4 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e3, hp, [], out⟩ ⟨e4, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e3, e2, show 2 * (i * m + j) + 1 < W by omega, h1W,
          show 2 * (i * m + j) + 1 + 1 = 2 * (i * m + j) + 2 by omega, show 2 * (i * m + j) + 2 < W by omega])
      have t5 : Exec [] W (.ifThenElse (.bin .le (.var pB) (.var pA))
          (.setVar pNum (.bin .sub (.var pA) (.var pB))) (.setVar pNum (.lit 0)))
          ⟨e4, hp, [], out⟩ ⟨e5, hp, [], out⟩ 2 := by
        by_cases hle : p.2 ≤ p.1
        · exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W]) (by decide)
            (.setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle]))
        · have hz : p.1 - p.2 = 0 := by omega
          have he5 : e5 = e4.set pNum 0 := by simp [e5, hz]
          rw [he5]
          exact .ifFalse (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W])
            (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
      have t6 : Exec [] W (.setVar pEpPos (.bin .add (.var pE) (.var pE))) ⟨e5, hp, [], out⟩ ⟨e6, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e5, e4, e3, e2, e1, hEe, show j < W by omega, show j + j < W by omega])
      have t7 : Exec [] W (.load pTail (.var pExtraA) (.var pEpPos)) ⟨e6, hp, [], out⟩ ⟨e7, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pTail) (blkE := .var pExtraA) (idxE := .var pEpPos)
          (b := 0) (idx := j + j) (a := extra.toArray) ⟨e6, hp, [], out⟩
          (by simp [evalExpr, e6, e5, e4, e3, e2, e1, hExAe, show 0 < W by omega])
          (by simp [evalExpr, e6, show j + j < W by omega])
          (by simp [hp]) (by simp [hExLen]; omega)
          (by simp only [List.getElem_toArray]; convert htailW using 2; omega)
        have hg' : extra.toArray[j + j]'(by simp [hExLen]; omega) = tailV := by
          simp only [List.getElem_toArray, tailV]; congr 1; omega
        simpa [e7, hg'] using h
      have t8 : Exec [] W (.ifThenElse (.bin .eq (.var pTail) (.var pSink))
          (.setVar pOutSum (.bin .add (.var pOutSum) (.var pNum))) .skip)
          ⟨e7, hp, [], out⟩ ⟨e8, hp, [], out⟩ 2 := by
        have hSinke' : ev pSink = sink := hSinke
        by_cases hts : tailV = sink
        · have he8 : e8 = e7.set pOutSum (ev pOutSum + (p.1 - p.2)) := by simp [e8, newOut, hts]
          rw [he8]
          exact .ifTrue (v := 1) (by simp only [evalExpr, evalBinOp, e7, e6, e5, e4, e3, e2, e1,
              Env.set_self, Env.set_ne _ _ (by decide : pSink ≠ pTail), Env.set_ne _ _ (by decide : pSink ≠ pEpPos),
              Env.set_ne _ _ (by decide : pSink ≠ pNum), Env.set_ne _ _ (by decide : pSink ≠ pPos),
              Env.set_ne _ _ (by decide : pSink ≠ pB), Env.set_ne _ _ (by decide : pSink ≠ pA),
              hSinke', htailW, hsinkW, hts, h1W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some])
            (by decide) (.setVar _ (by simp [evalExpr, evalBinOp, e7, e6, e5, e4, e3, e2, e1,
              show ev pOutSum < W by dsimp only [newOut] at hnewOutW; omega, show p.1 - p.2 < W by omega,
              show ev pOutSum + (p.1 - p.2) < W by simpa [newOut, hts] using hnewOutW]))
        · have he8 : e8 = e7 := by
            funext z; by_cases hz : z = pOutSum
            · subst hz; simp [e8, e7, e6, e5, e4, e3, e2, e1, newOut, hts]
            · simp [e8, Env.set_ne _ _ hz]
          rw [he8]
          exact .ifFalse (by simp only [evalExpr, evalBinOp, e7, e6, e5, e4, e3, e2, e1,
            Env.set_self, Env.set_ne _ _ (by decide : pSink ≠ pTail), Env.set_ne _ _ (by decide : pSink ≠ pEpPos),
            Env.set_ne _ _ (by decide : pSink ≠ pNum), Env.set_ne _ _ (by decide : pSink ≠ pPos),
            Env.set_ne _ _ (by decide : pSink ≠ pB), Env.set_ne _ _ (by decide : pSink ≠ pA),
            hSinke', htailW, hsinkW, hts, h1W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]) (.skip _)
      have t9 : Exec [] W (.setVar pEpPos (.bin .add (.var pEpPos) (.lit 1))) ⟨e8, hp, [], out⟩ ⟨e9, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e8, e7, e6, show j + j < W by omega, h1W, show j + j + 1 < W by omega])
      have t10 : Exec [] W (.load pHead (.var pExtraA) (.var pEpPos)) ⟨e9, hp, [], out⟩ ⟨e10, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pHead) (blkE := .var pExtraA) (idxE := .var pEpPos)
          (b := 0) (idx := j + j + 1) (a := extra.toArray) ⟨e9, hp, [], out⟩
          (by simp [evalExpr, e9, e8, e7, e6, e5, e4, e3, e2, e1, hExAe, show 0 < W by omega])
          (by simp [evalExpr, e9, show j + j + 1 < W by omega])
          (by simp [hp]) (by simp [hExLen]; omega)
          (by simp only [List.getElem_toArray]; convert hheadW using 2; omega)
        have hg' : extra.toArray[j + j + 1]'(by simp [hExLen]; omega) = headV := by
          simp only [List.getElem_toArray, headV]; congr 1; omega
        simpa [e10, hg'] using h
      have t11 : Exec [] W (.ifThenElse (.bin .eq (.var pHead) (.var pSink))
          (.setVar pInSum (.bin .add (.var pInSum) (.var pNum))) .skip)
          ⟨e10, hp, [], out⟩ ⟨e11, hp, [], out⟩ 2 := by
        have hSinke' : ev pSink = sink := hSinke
        by_cases hhs : headV = sink
        · have he11 : e11 = e10.set pInSum (ev pInSum + (p.1 - p.2)) := by simp [e11, newIn, hhs]
          rw [he11]
          exact .ifTrue (v := 1) (by simp only [evalExpr, evalBinOp, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1,
              Env.set_self, Env.set_ne _ _ (by decide : pSink ≠ pHead), Env.set_ne _ _ (by decide : pSink ≠ pEpPos),
              Env.set_ne _ _ (by decide : pSink ≠ pOutSum), Env.set_ne _ _ (by decide : pSink ≠ pTail),
              Env.set_ne _ _ (by decide : pSink ≠ pNum), Env.set_ne _ _ (by decide : pSink ≠ pPos),
              Env.set_ne _ _ (by decide : pSink ≠ pB), Env.set_ne _ _ (by decide : pSink ≠ pA),
              hSinke', hheadW, hsinkW, hhs, h1W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]) (by decide)
            (.setVar _ (by simp [evalExpr, evalBinOp, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1,
              show ev pInSum < W by dsimp only [newIn] at hnewInW; omega, show p.1 - p.2 < W by omega,
              show ev pInSum + (p.1 - p.2) < W by simpa [newIn, hhs] using hnewInW]))
        · have he11 : e11 = e10 := by
            funext z; by_cases hz : z = pInSum
            · subst hz; simp [e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, newIn, hhs]
            · simp [e11, Env.set_ne _ _ hz]
          rw [he11]
          exact .ifFalse (by simp only [evalExpr, evalBinOp, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1,
            Env.set_self, Env.set_ne _ _ (by decide : pSink ≠ pHead), Env.set_ne _ _ (by decide : pSink ≠ pEpPos),
            Env.set_ne _ _ (by decide : pSink ≠ pOutSum), Env.set_ne _ _ (by decide : pSink ≠ pTail),
            Env.set_ne _ _ (by decide : pSink ≠ pNum), Env.set_ne _ _ (by decide : pSink ≠ pPos),
            Env.set_ne _ _ (by decide : pSink ≠ pB), Env.set_ne _ _ (by decide : pSink ≠ pA),
            hSinke', hheadW, hsinkW, hhs, h1W, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]) (.skip _)
      have t12 : Exec [] W (.setVar pE (.bin .add (.var pE) (.lit 1))) ⟨e11, hp, [], out⟩ ⟨e12, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hEe,
          show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hPos', hO', hI', hpres'⟩ := ih (j + 1) (by omega) e12 out (by omega)
        (by simp [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hMe])
        (by simp [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hExAe])
        (by simp [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hFAe])
        (by simp [e12]) (by simp [e12, e11, e10, e9, e8, e7, e6, e5, e4]; omega)
        (by simp [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, hSinke])
        (by simp only [e12, e11, e10, e9, e8, Env.set_self,
              Env.set_ne _ _ (by decide : pOutSum ≠ pE), Env.set_ne _ _ (by decide : pOutSum ≠ pInSum),
              Env.set_ne _ _ (by decide : pOutSum ≠ pHead), Env.set_ne _ _ (by decide : pOutSum ≠ pEpPos)]
            exact hnewOut_eq)
        (by simp only [e12, e11, Env.set_self, Env.set_ne _ _ (by decide : pInSum ≠ pE)]
            exact hnewIn_eq)
      refine ⟨ev', _, .whileTrue hcond (by decide)
        (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 (.seq t7 (.seq t8 (.seq t9 (.seq t10 (.seq t11 t12))))))))))) hrec,
        by omega, hPos', hO', hI', fun z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' => by
          rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8' h9' h10']
          simp [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, Env.set_ne _ _ h1', Env.set_ne _ _ h2',
            Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5', Env.set_ne _ _ h6',
            Env.set_ne _ _ h7', Env.set_ne _ _ h8', Env.set_ne _ _ h9', Env.set_ne _ _ h10']⟩
  -- Helper 2: emitRatLoop emits `fRaw i`
  have hRatLoop : ∀ (i : ℕ) (hi : i < k) (j : ℕ) (ev : Env) (out : List ℕ),
      j ≤ m → ev pM = m → ev pD = D → ev pFlowA = 1 → ev pE = j → ev pPos = 2 * (i * m + j) →
      ∃ ev' steps,
        Exec [] W emitRatLoop ⟨ev, hp, [], out⟩
          ⟨ev', hp, [], out ++ ((List.ofFn fun e : Fin m =>
            Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j).flatten⟩ steps ∧
        steps ≤ perEdge * (m - j) + 1 ∧
        ev' pPos = 2 * ((i + 1) * m) ∧
        (∀ z, z ≠ pE → z ≠ pPos → z ≠ pA → z ≠ pB → z ≠ pNum → z ≠ pG → z ≠ pGb → z ≠ pGr → ev' z = ev z) := by
    intro i hi j
    induction hrem : m - j generalizing j with
    | zero =>
      intro ev out hj hMe _ _ hEe hPose
      have hj' : j = m := by omega
      have hdrop : (List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j = [] :=
        List.drop_eq_nil_iff.mpr (by simp [hj'])
      rw [hdrop, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hMe, hEe, hj', show m < W by omega, h1W]),
        by simp, by rw [hPose, hj']; ring, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    | succ d ih =>
      intro ev out hj hMe hDe hFAe hEe hPose
      have hj_lt : j < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var pE) (.var pM)) = some 1 := by
        simp [evalExpr, evalBinOp, hMe, hEe, show j < W by omega, show m < W by omega, h1W, hj_lt]
      have hidx_lt : i * m + j < flows.length := by
        rw [hlen]
        have : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
        have : (i + 1) * m = i * m + m := by ring
        omega
      have hg := flat_pairs_getElem' flows (i * m + j) hidx_lt
      let p := flows[i * m + j]'hidx_lt
      have hpW := hvals p (List.getElem_mem hidx_lt)
      let e1 := ev.set pA p.1
      let e2 := e1.set pPos (2 * (i * m + j) + 1)
      let e3 := e2.set pB p.2
      let e4 := e3.set pPos (2 * (i * m + j) + 2)
      let e5 := e4.set pNum (p.1 - p.2)
      have t1 : Exec [] W (.load pA (.var pFlowA) (.var pPos)) ⟨ev, hp, [], out⟩ ⟨e1, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pA) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 1) (idx := 2 * (i * m + j)) (a := fFlat.toArray) ⟨ev, hp, [], out⟩
          (by simp [evalExpr, hFAe, h1W]) (by simp [evalExpr, hPose, show 2 * (i * m + j) < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.1]; exact hpW.1)
        simpa [e1, fFlat, hg.1] using h
      have t2 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e1, hp, [], out⟩ ⟨e2, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e1, hPose, show 2 * (i * m + j) < W by omega, h1W,
          show 2 * (i * m + j) + 1 < W by omega])
      have t3 : Exec [] W (.load pB (.var pFlowA) (.var pPos)) ⟨e2, hp, [], out⟩ ⟨e3, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pB) (blkE := .var pFlowA) (idxE := .var pPos)
          (b := 1) (idx := 2 * (i * m + j) + 1) (a := fFlat.toArray) ⟨e2, hp, [], out⟩
          (by simp [evalExpr, e2, e1, hFAe, h1W]) (by simp [evalExpr, e2, show 2 * (i * m + j) + 1 < W by omega])
          (by simp [hp]) (by simpa [hfLen] using show 2 * (i * m + j) + 1 < 2 * flows.length by omega)
          (by simp only [List.getElem_toArray]; dsimp only [fFlat]; rw [hg.2]; exact hpW.2.1)
        simpa [e3, fFlat, hg.2] using h
      have t4 : Exec [] W (.setVar pPos (.bin .add (.var pPos) (.lit 1))) ⟨e3, hp, [], out⟩ ⟨e4, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, e3, e2, show 2 * (i * m + j) + 1 < W by omega, h1W,
          show 2 * (i * m + j) + 1 + 1 = 2 * (i * m + j) + 2 by omega, show 2 * (i * m + j) + 2 < W by omega])
      have t5 : Exec [] W (.ifThenElse (.bin .le (.var pB) (.var pA))
          (.setVar pNum (.bin .sub (.var pA) (.var pB))) (.setVar pNum (.lit 0)))
          ⟨e4, hp, [], out⟩ ⟨e5, hp, [], out⟩ 2 := by
        by_cases hle : p.2 ≤ p.1
        · exact .ifTrue (v := 1) (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W]) (by decide)
            (.setVar _ (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle]))
        · have hz : p.1 - p.2 = 0 := by omega
          have he5 : e5 = e4.set pNum 0 := by simp [e5, hz]
          rw [he5]
          exact .ifFalse (by simp [evalExpr, evalBinOp, e4, e3, e2, e1, hpW.1, hpW.2.1, hle, h1W])
            (.setVar _ (by simp [evalExpr, show 0 < W by omega]))
      obtain ⟨e6, kR, t6, hkR, hpresR⟩ := writeNatRat_exec (procs := []) (W := W)
        (numV := pNum) (dV := pD) (gV := pG) (bV := pGb) (rV := pGr)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (num := p.1 - p.2) (D := D) (st := ⟨e5, hp, [], out⟩)
        h1W hDpos (by simp [e5]) (by simp [e5, e4, e3, e2, e1, hDe]) (by omega) (by omega)
      have hlog_le : Nat.log 2 ((p.1 - p.2) + D + 2) ≤ Nat.log 2 (2 * M + 2) :=
        Nat.log_mono_right (by have := hpW.2.2; omega)
      let out' := out ++ Code.encode (Value := ℕ) (((p.1 - p.2 : ℕ) : ℚ) / (D : ℚ))
      let e7 := e6.set pE (j + 1)
      have he6_E : e6 pE = j := by
        rw [hpresR pE (by decide) (by decide) (by decide)]
        simp [e5, e4, e3, e2, e1, hEe]
      have t7 : Exec [] W (.setVar pE (.bin .add (.var pE) (.lit 1)))
          ⟨e6, hp, [], out'⟩ ⟨e7, hp, [], out'⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, he6_E, show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hPos', hpres'⟩ := ih (j + 1) (by omega) e7 out' (by omega)
        (by simp [e7, hpresR pM (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hMe])
        (by simp [e7, hpresR pD (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hDe])
        (by simp [e7, hpresR pFlowA (by decide) (by decide) (by decide), e5, e4, e3, e2, e1, hFAe])
        (by simp [e7])
        (by simp [e7, hpresR pPos (by decide) (by decide) (by decide), e5, e4]; omega)
      have hout : out' ++ ((List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop (j + 1)).flatten =
          out ++ ((List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).drop j).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := List.ofFn fun e : Fin m =>
          Code.encode (Value := ℕ) (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)))
          (i := j) (by simp; omega)
        rw [hdr, List.flatten_cons]
        simp [out', nonnegDiff, List.getD, hidx_lt, p, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq t1 (.seq t2 (.seq t3 (.seq t4 (.seq t5 (.seq t6 t7)))))) hrec,
        ?_, hPos', fun z h1' h2' h3' h4' h5' h6' h7' h8' => by
          rw [hpres' z h1' h2' h3' h4' h5' h6' h7' h8']
          simp only [e7, Env.set_ne _ _ h1']
          rw [hpresR z h6' h7' h8']
          simp [e5, e4, e3, e2, e1, Env.set_ne _ _ h2', Env.set_ne _ _ h3', Env.set_ne _ _ h4', Env.set_ne _ _ h5']⟩
      have hmul : perEdge * (d + 1) = perEdge * d + perEdge := by ring
      dsimp only [perEdge] at hmul hk' ⊢; omega
  -- Helper 3: emitZeroLoop emits `m` copies of `[0, 0, 1]` = `Code.encode (0 : ℚ)`
  have hZeroLoop : ∀ (j : ℕ) (ev : Env) (out : List ℕ),
      j ≤ m → ev pM = m → ev pE = j →
      ∃ ev' steps,
        Exec [] W emitZeroLoop ⟨ev, hp, [], out⟩
          ⟨ev', hp, [], out ++ ((List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ)).drop j).flatten⟩ steps ∧
        steps = 5 * (m - j) + 1 ∧
        (∀ z, z ≠ pE → ev' z = ev z) := by
    intro j
    induction hrem : m - j generalizing j with
    | zero =>
      intro ev out hj hMe hEe
      have hj' : j = m := by omega
      have hd : (List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ)).drop j = [] :=
        List.drop_eq_nil_iff.mpr (by simp [hj'])
      rw [hd, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hMe, hEe, hj', show m < W by omega, h1W]),
        rfl, fun _ _ => rfl⟩
    | succ d ih =>
      intro ev out hj hMe hEe
      have hj_lt : j < m := by omega
      have hcond : evalExpr W ev (.bin .less (.var pE) (.var pM)) = some 1 := by
        simp [evalExpr, evalBinOp, hMe, hEe, show j < W by omega, show m < W by omega, h1W, hj_lt]
      have w1 : Exec [] W (.writeOut (.lit 0)) ⟨ev, hp, [], out⟩ ⟨ev, hp, [], out ++ [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have w2 : Exec [] W (.writeOut (.lit 0)) ⟨ev, hp, [], out ++ [0]⟩ ⟨ev, hp, [], out ++ [0, 0]⟩ 1 := by
        have h : out ++ [0] ++ [0] = out ++ [0, 0] := by simp
        rw [← h]
        exact .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have w3 : Exec [] W (.writeOut (.lit 1)) ⟨ev, hp, [], out ++ [0, 0]⟩ ⟨ev, hp, [], out ++ [0, 0, 1]⟩ 1 := by
        have h : out ++ [0, 0] ++ [1] = out ++ [0, 0, 1] := by simp
        rw [← h]
        exact .writeOut _ (by simp [evalExpr, h1W])
      let ev1 := ev.set pE (j + 1)
      have sE : Exec [] W (.setVar pE (.bin .add (.var pE) (.lit 1)))
          ⟨ev, hp, [], out ++ [0, 0, 1]⟩ ⟨ev1, hp, [], out ++ [0, 0, 1]⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hEe, show j < W by omega, h1W, show j + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk', hpres⟩ := ih (j + 1) (by omega) ev1 (out ++ [0, 0, 1]) (by omega)
        (by simp [ev1, hMe]) (by simp [ev1])
      have ho : out ++ [0, 0, 1] ++ ((List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ)).drop (j + 1)).flatten =
          out ++ ((List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ)).drop j).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ))
          (i := j) (by simp; omega)
        rw [hdr, List.flatten_cons]; simp [code_rat_zero, List.append_assoc]
      rw [ho] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide) (.seq w1 (.seq w2 (.seq w3 sE))) hrec, by omega,
        fun z hz => by rw [hpres z hz]; simp [ev1, Env.set_ne _ _ hz]⟩
  -- Outer loop over `i = 0..k-1`
  let rows := List.ofFn fun i : Fin k => m :: (List.ofFn fun e : Fin m =>
    Code.encode (Value := ℕ) (if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
      ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ) else 0)).flatten
  have hOuter : ∀ (i : ℕ) (ev : Env) (out : List ℕ),
      i ≤ k → ev pK = k → ev pM = m → ev pD = D → ev pExtraA = 0 → ev pFlowA = 1 →
      ev pI = i → ev pPos = 2 * (i * m) →
      ∃ ev' steps,
        Exec [] W (.whileLoop (.bin .less (.var pI) (.var pK))
          (.seq (.load pSink (.var pExtraA) (.bin .add (.bin .add (.var pM) (.var pM)) (.var pI)))
            (.seq (.setVar pInSum (.lit 0))
              (.seq (.setVar pOutSum (.lit 0))
                (.seq (.setVar pSavePos (.var pPos))
                  (.seq (.setVar pE (.lit 0))
                    (.seq sumLoop
                      (.seq (.writeOut (.var pM))
                        (.seq (.ifThenElse (.bin .le (.var pOutSum) (.var pInSum))
                            (.seq (.setVar pPos (.var pSavePos)) (.seq (.setVar pE (.lit 0)) emitRatLoop))
                            (.seq (.setVar pE (.lit 0)) emitZeroLoop))
                          (.setVar pI (.bin .add (.var pI) (.lit 1))))))))))))
          ⟨ev, hp, [], out⟩ ⟨ev', hp, [], out ++ (rows.drop i).flatten⟩ steps ∧
        steps ≤ ((perEdge + 25) * m + 16) * (k - i) + 1 := by
    intro i
    induction hrem : k - i generalizing i with
    | zero =>
      intro ev out hi hKe _ _ _ _ hIe _
      have hi' : i = k := by omega
      have hd : rows.drop i = [] := List.drop_eq_nil_iff.mpr (by simp [rows, hi'])
      rw [hd, List.flatten_nil, List.append_nil]
      refine ⟨ev, 1, .whileFalse (by simp [evalExpr, evalBinOp, hKe, hIe, hi', show k < W by omega, h1W]), by simp⟩
    | succ d ih =>
      intro ev out hi hKe hMe hDe hExAe hFAe hIe hPose
      have hi_lt : i < k := by omega
      have hcond : evalExpr W ev (.bin .less (.var pI) (.var pK)) = some 1 := by
        simp [evalExpr, evalBinOp, hKe, hIe, show i < W by omega, show k < W by omega, h1W, hi_lt]
      have hsink_lt : 2 * m + i < extra.length := by omega
      let sink := extra.getD (2 * m + i) 0
      have hsink_eq : extra.toArray[m + m + i]'(by simp [hExLen]; omega) = sink := by
        simp only [List.getElem_toArray, sink, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hsink_lt, Option.getD_some]
        congr 1; omega
      have hsinkW : sink < W := by
        have h1 : sink = extra[2 * m + i]'hsink_lt := by simp [sink, List.getD, hsink_lt]
        rw [h1]; exact hExVals _ (List.getElem_mem hsink_lt)
      let a1 := ev.set pSink sink
      let a2 := a1.set pInSum 0
      let a3 := a2.set pOutSum 0
      let a4 := a3.set pSavePos (2 * (i * m))
      let a5 := a4.set pE 0
      have r1 : Exec [] W (.load pSink (.var pExtraA) (.bin .add (.bin .add (.var pM) (.var pM)) (.var pI)))
          ⟨ev, hp, [], out⟩ ⟨a1, hp, [], out⟩ 1 := by
        have h := Exec.load (procs := []) (W := W) (dst := pSink) (blkE := .var pExtraA)
          (idxE := .bin .add (.bin .add (.var pM) (.var pM)) (.var pI))
          (b := 0) (idx := m + m + i) (a := extra.toArray) ⟨ev, hp, [], out⟩
          (by simp [evalExpr, hExAe, show 0 < W by omega])
          (by simp [evalExpr, evalBinOp, hMe, hIe, show m < W by omega, show m + m < W by omega,
            show i < W by omega, show m + m + i < W by omega])
          (by simp [hp]) (by simp [hExLen]; omega) (by rw [hsink_eq]; exact hsinkW)
        simpa [a1, hsink_eq] using h
      have r2 : Exec [] W (.setVar pInSum (.lit 0)) ⟨a1, hp, [], out⟩ ⟨a2, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have r3 : Exec [] W (.setVar pOutSum (.lit 0)) ⟨a2, hp, [], out⟩ ⟨a3, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have r4 : Exec [] W (.setVar pSavePos (.var pPos)) ⟨a3, hp, [], out⟩ ⟨a4, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, a3, a2, a1, hPose, show 2 * (i * m) < W by
          have : i * m ≤ k * m := Nat.mul_le_mul_right m (by omega); omega])
      have r5 : Exec [] W (.setVar pE (.lit 0)) ⟨a4, hp, [], out⟩ ⟨a5, hp, [], out⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      obtain ⟨evS, kS, sSum, hkS, hPosS, hOS, hIS, hpS⟩ := hSumLoop i hi_lt 0 a5 out (Nat.zero_le _)
        (by simp [a5, a4, a3, a2, a1, hMe]) (by simp [a5, a4, a3, a2, a1, hExAe])
        (by simp [a5, a4, a3, a2, a1, hFAe]) (by simp [a5]) (by simp [a5, a4, a3, a2, a1, hPose])
        (by simp [a5, a4, a3, a2, a1, sink]) (by simp [a5, a4, a3]) (by simp [a5, a4, a3, a2])
      simp only [Nat.sub_zero] at hkS
      have hSM : evS pM = m := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hMe]
      have hSK : evS pK = k := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hKe]
      have hSD : evS pD = D := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hDe]
      have hSEx : evS pExtraA = 0 := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hExAe]
      have hSFA : evS pFlowA = 1 := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hFAe]
      have hSI : evS pI = i := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4, a3, a2, a1, hIe]
      have hSSave : evS pSavePos = 2 * (i * m) := by rw [hpS _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [a5, a4]
      have wM : Exec [] W (.writeOut (.var pM)) ⟨evS, hp, [], out⟩ ⟨evS, hp, [], out ++ [m]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, hSM, show m < W by omega])
      have hOutW : commEndpointSum extra flows m i 0 < W := by
        have h1 := partialSum_le (extra := extra) (flows := flows) (m := m) (i := i) (off := 0) (j := m) (M := M) (fun q hq => (hvals q hq).2.2)
        have hlt : ∀ e : Fin m, e.val < m := fun e => e.isLt
        simp only [hlt, ↓reduceIte] at h1
        exact lt_of_le_of_lt h1 (by omega)
      have hInW : commEndpointSum extra flows m i 1 < W := by
        have h1 := partialSum_le (extra := extra) (flows := flows) (m := m) (i := i) (off := 1) (j := m) (M := M) (fun q hq => (hvals q hq).2.2)
        have hlt : ∀ e : Fin m, e.val < m := fun e => e.isLt
        simp only [hlt, ↓reduceIte] at h1
        exact lt_of_le_of_lt h1 (by omega)
      let rowI := (List.ofFn fun e : Fin m =>
        Code.encode (Value := ℕ) (if commEndpointSum extra flows m i 0 ≤ commEndpointSum extra flows m i 1 then
          ((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ) else 0)).flatten
      have hEmitBranch : ∃ evE kE,
          Exec [] W (.ifThenElse (.bin .le (.var pOutSum) (.var pInSum))
            (.seq (.setVar pPos (.var pSavePos)) (.seq (.setVar pE (.lit 0)) emitRatLoop))
            (.seq (.setVar pE (.lit 0)) emitZeroLoop))
            ⟨evS, hp, [], out ++ [m]⟩ ⟨evE, hp, [], out ++ [m] ++ rowI⟩ kE ∧
          kE ≤ perEdge * m + 5 ∧
          evE pK = k ∧ evE pM = m ∧ evE pD = D ∧ evE pExtraA = 0 ∧ evE pFlowA = 1 ∧
          evE pI = i ∧ evE pPos = 2 * ((i + 1) * m) := by
        by_cases hle : commEndpointSum extra flows m i 0 ≤ commEndpointSum extra flows m i 1
        · have hc : evalExpr W evS (.bin .le (.var pOutSum) (.var pInSum)) = some 1 := by
            simp [evalExpr, evalBinOp, hOS, hIS, hOutW, hInW, hle, h1W]
          let b1 := evS.set pPos (2 * (i * m))
          let b2 := b1.set pE 0
          have sP : Exec [] W (.setVar pPos (.var pSavePos)) ⟨evS, hp, [], out ++ [m]⟩ ⟨b1, hp, [], out ++ [m]⟩ 1 :=
            .setVar _ (by simp [evalExpr, hSSave, show 2 * (i * m) < W by
              have : i * m ≤ k * m := Nat.mul_le_mul_right m (by omega); omega])
          have sE : Exec [] W (.setVar pE (.lit 0)) ⟨b1, hp, [], out ++ [m]⟩ ⟨b2, hp, [], out ++ [m]⟩ 1 :=
            .setVar _ (by simp [evalExpr, show 0 < W by omega])
          obtain ⟨evE, kR, sR, hkR, hPosR, hpR⟩ := hRatLoop i hi_lt 0 b2 (out ++ [m]) (Nat.zero_le _)
            (by simp [b2, b1, hSM]) (by simp [b2, b1, hSD]) (by simp [b2, b1, hSFA]) (by simp [b2]) (by simp [b2, b1])
          simp only [List.drop_zero, Nat.sub_zero] at sR hkR
          have hrow : (List.ofFn fun e : Fin m => Code.encode (Value := ℕ)
              (((nonnegDiff (flows.getD (i * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ))).flatten = rowI := by
            simp [rowI, hle]
          rw [hrow] at sR
          refine ⟨evE, _, .ifTrue hc (by decide) (.seq sP (.seq sE sR)), by omega,
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSK],
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSM],
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSD],
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSEx],
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSFA],
            by rw [hpR _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [b2, b1, hSI],
            hPosR⟩
        · have hc : evalExpr W evS (.bin .le (.var pOutSum) (.var pInSum)) = some 0 := by
            simp [evalExpr, evalBinOp, hOS, hIS, hOutW, hInW, hle, h1W]
          let b1 := evS.set pE 0
          have sE : Exec [] W (.setVar pE (.lit 0)) ⟨evS, hp, [], out ++ [m]⟩ ⟨b1, hp, [], out ++ [m]⟩ 1 :=
            .setVar _ (by simp [evalExpr, show 0 < W by omega])
          obtain ⟨evE, kZ, sZ, hkZ, hpZ⟩ := hZeroLoop 0 b1 (out ++ [m]) (Nat.zero_le _)
            (by simp [b1, hSM]) (by simp [b1])
          simp only [List.drop_zero, Nat.sub_zero] at sZ hkZ
          have hrow : (List.ofFn fun _ : Fin m => Code.encode (Value := ℕ) (0 : ℚ)).flatten = rowI := by
            simp [rowI, hle]
          rw [hrow] at sZ
          have h5m : 5 * m ≤ perEdge * m := Nat.mul_le_mul_right m (by dsimp only [perEdge]; omega)
          refine ⟨evE, _, .ifFalse hc (.seq sE sZ), by omega,
            by rw [hpZ _ (by decide)]; simp [b1, hSK],
            by rw [hpZ _ (by decide)]; simp [b1, hSM],
            by rw [hpZ _ (by decide)]; simp [b1, hSD],
            by rw [hpZ _ (by decide)]; simp [b1, hSEx],
            by rw [hpZ _ (by decide)]; simp [b1, hSFA],
            by rw [hpZ _ (by decide)]; simp [b1, hSI],
            by rw [hpZ _ (by decide)]; simp [b1, hPosS]⟩
      obtain ⟨evE, kE, sEmit, hkE, hEK, hEM, hED, hEEx, hEFA, hEI, hEPos⟩ := hEmitBranch
      let ev2 := evE.set pI (i + 1)
      have sI : Exec [] W (.setVar pI (.bin .add (.var pI) (.lit 1)))
          ⟨evE, hp, [], out ++ [m] ++ rowI⟩ ⟨ev2, hp, [], out ++ [m] ++ rowI⟩ 1 :=
        .setVar _ (by simp [evalExpr, evalBinOp, hEI, show i < W by omega, h1W, show i + 1 < W by omega])
      obtain ⟨ev', k', hrec, hk'⟩ := ih (i + 1) (by omega) ev2 (out ++ [m] ++ rowI) (by omega)
        (by simp [ev2, hEK]) (by simp [ev2, hEM]) (by simp [ev2, hED])
        (by simp [ev2, hEEx]) (by simp [ev2, hEFA]) (by simp [ev2]) (by simp [ev2, hEPos])
      have hout : out ++ [m] ++ rowI ++ (rows.drop (i + 1)).flatten = out ++ (rows.drop i).flatten := by
        have hdr := List.drop_eq_getElem_cons (l := rows) (i := i) (by simp [rows]; omega)
        rw [hdr, List.flatten_cons]; simp [rows, rowI, List.append_assoc]
      rw [hout] at hrec
      refine ⟨ev', _, .whileTrue hcond (by decide)
        (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 (.seq sSum (.seq wM (.seq sEmit sI)))))))) hrec, ?_⟩
      have hmul : ((perEdge + 25) * m + 16) * (d + 1) = ((perEdge + 25) * m + 16) * d + ((perEdge + 25) * m + 16) := by ring
      have hstep : 16 * m + perEdge * m ≤ (perEdge + 25) * m := by nlinarith
      omega
  have hw1 : Exec [] W (.writeOut (.var pK)) ⟨env, hp, [], pref⟩ ⟨env, hp, [], pref ++ [k]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hK, show k < W by omega])
  have hw2 : Exec [] W (.writeOut (.var pM)) ⟨env, hp, [], pref ++ [k]⟩ ⟨env, hp, [], pref ++ [k, m]⟩ 1 := by
    simpa [List.append_assoc] using Exec.writeOut (procs := []) (W := W) (valE := .var pM) ⟨env, hp, [], pref ++ [k]⟩
      (by simp [evalExpr, hM, show m < W by omega])
  have hw3 : Exec [] W (.writeOut (.var pK)) ⟨env, hp, [], pref ++ [k, m]⟩ ⟨env, hp, [], pref ++ [k, m, k]⟩ 1 := by
    simpa [List.append_assoc] using Exec.writeOut (procs := []) (W := W) (valE := .var pK) ⟨env, hp, [], pref ++ [k, m]⟩
      (by simp [evalExpr, hK, show k < W by omega])
  let e1 := env.set pI 0
  let e2 := e1.set pPos 0
  have hs1 : Exec [] W (.setVar pI (.lit 0)) ⟨env, hp, [], pref ++ [k, m, k]⟩ ⟨e1, hp, [], pref ++ [k, m, k]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hs2 : Exec [] W (.setVar pPos (.lit 0)) ⟨e1, hp, [], pref ++ [k, m, k]⟩ ⟨e2, hp, [], pref ++ [k, m, k]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨ev', kO, hO, hkO⟩ := hOuter 0 e2 (pref ++ [k, m, k]) (Nat.zero_le _)
    (by simp [e2, e1, hK]) (by simp [e2, e1, hM]) (by simp [e2, e1, hD])
    (by simp [e2, e1, hExA]) (by simp [e2, e1, hFA]) (by simp [e2, e1]) (by simp [e2])
  simp only [List.drop_zero, Nat.sub_zero] at hO hkO
  have henc : pref ++ [k, m, k] ++ rows.flatten =
      pref ++ Code.encode (Value := ℕ)
        (⟨k, m, fun (i : Fin k) (e : Fin m) =>
          if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
            ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
          else 0⟩ : MultiFlowOutput) := by
    rw [code_multiFlowOutput]; simp [rows, List.append_assoc]
  rw [henc] at hO
  refine ⟨ev', _, .seq hw1 (.seq hw2 (.seq hw3 (.seq hs1 (.seq hs2 hO)))), ?_⟩
  have hmul : ((perEdge + 25) * m + 16) * k = (perEdge + 25) * (k * m) + 16 * k := by ring
  have h55 : (perEdge + 25) * (k * m) = (16 * Nat.log 2 (2 * M + 2) + 55) * (k * m) := by
    have : perEdge + 25 = 16 * Nat.log 2 (2 * M + 2) + 55 := by omega
    rw [this]
  rw [hmul, h55] at hkO; omega

set_option maxHeartbeats 800000 in
theorem postFlowPosProg_exec {W Clog : ℕ} (extra md : List ℕ) (out : InnerOut)
    (hmd : ∃ v k m mv pad, md = [v, k, m, mv] ++ pad ∧ (v = 0 ∨ v = 1) ∧
      (v = 1 → (k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric (extra, (md, out)) + 2) + 2) ≤
        Clog * (pad.length + 1)))
    (hW : (inputMetric (extra, (md, out)) + 4) ^ 2 + 20 < W) :
    ∃ st steps,
      Exec postFlowPosProg.procs W postFlowPosProg.main
        ⟨Env.empty, [], Code.encode (Value := ℕ) (extra, (md, out)), []⟩ st steps ∧
      steps ≤ (60 + 60 * Clog) * ((Code.encode (Value := ℕ) (extra, (md, out))).length + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ) (postFlowPosOut (extra, (md, out))) := by
  obtain ⟨v, k, m, mv, pad, rfl, hv01, hpad⟩ := hmd
  rcases out with ⟨flag, D, flows, prices⟩
  set z : List ℕ × (List ℕ × InnerOut) := (extra, ([v, k, m, mv] ++ pad, (flag, D, flows, prices)))
  have hMleW : inputMetric z + 10 < W := by
    have h1 : (inputMetric z + 4) ^ 2 = inputMetric z * inputMetric z + 8 * inputMetric z + 16 := by ring
    omega
  have h1W : 1 < W := by omega
  have hlen_le : (Code.encode (Value := ℕ) z).length ≤ inputMetric z := length_le_inputMetric z
  have hcz : Code.encode (Value := ℕ) z =
      [extra.length] ++ extra ++ [4 + pad.length, v, k, m, mv] ++ pad ++
      [flag, D, flows.length] ++ (flows.map fun p => [p.1, p.2]).flatten ++
      [prices.length] ++ (prices.map fun p => [p.1, p.2]).flatten := by
    change Code.encode (Value := ℕ) extra ++
      (Code.encode (Value := ℕ) ([v, k, m, mv] ++ pad) ++ Code.encode (Value := ℕ) (flag, D, flows, prices)) = _
    have hlen4 : ([v, k, m, mv] ++ pad).length = 4 + pad.length := by simp; omega
    rw [code_list_nat, code_list_nat, hlen4, code_innerOut]; simp [List.append_assoc]
  have hlen_z : (Code.encode (Value := ℕ) z).length =
      extra.length + pad.length + 2 * flows.length + 2 * prices.length + 10 := by
    rw [hcz]; simp only [List.length_append, List.length_cons, List.length_nil, flat_pairs_length']; omega
  obtain ⟨env, kP, sP, hkP, hExL, hExA, hV, hK, hM, hFl, hD, hFL, hFA⟩ :=
    postPosPrefix_exec (W := W) extra pad (flag, D, flows, prices) hMleW
  have hkP_le : kP ≤ 6 * (Code.encode (Value := ℕ) z).length := by
    rw [hkP, hlen_z, flat_pairs_length', flat_pairs_length']; omega
  have hmem : ∀ w ∈ Code.encode (Value := ℕ) z, w ≤ inputMetric z := fun w hw => le_inputMetric z hw
  have hkM : k ≤ inputMetric z := hmem k (by rw [hcz]; simp)
  have hmM : m ≤ inputMetric z := hmem m (by rw [hcz]; simp)
  have hflM : flag ≤ inputMetric z := hmem flag (by rw [hcz]; simp)
  have hDM : D ≤ inputMetric z := hmem D (by rw [hcz]; simp)
  have hflnM : flows.length ≤ inputMetric z := hmem flows.length (by rw [hcz]; simp)
  have hExM : extra.length ≤ inputMetric z := hmem extra.length (by rw [hcz]; simp)
  have hsq24 : (inputMetric z + 2) ^ 2 ≤ (inputMetric z + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hkmW : k * m < W := by
    have h1 : k * m ≤ (inputMetric z + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmMW : m * inputMetric z < (inputMetric z + 2) ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have h2mkW : m + m + k < W := by
    have h1 : 2 * m + k ≤ 3 * (inputMetric z + 2) := by omega
    have h2 : 3 * (inputMetric z + 2) ≤ (inputMetric z + 2) ^ 2 + 10 := by
      have : 2 ≤ inputMetric z + 2 := by omega
      rw [sq]; nlinarith
    omega
  let hp := [extra.toArray, (flows.map fun p => [p.1, p.2]).flatten.toArray]
  rcases hv01 with rfl | rfl
  · -- v = 0: invalid input → output `some ⟨0, 0, ...⟩`
    have hc0 : evalExpr W env (.var pValid) = some 0 := by simp [evalExpr, hV, show 0 < W by omega]
    have w1 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
    have w2 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1]⟩ ⟨env, hp, [], [1, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have w3 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1, 0]⟩ ⟨env, hp, [], [1, 0, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have w4 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], [1, 0, 0]⟩ ⟨env, hp, [], [1, 0, 0, 0]⟩ 1 := .writeOut _ (by simp [evalExpr, show 0 < W by omega])
    have hout : [1, 0, 0, 0] = Code.encode (Value := ℕ) (postFlowPosOut z) := by
      have hpo : postFlowPosOut z = some (⟨0, 0, fun i => Fin.elim0 i⟩ : MultiFlowOutput) := rfl
      have hsome : ∀ y : MultiFlowOutput,
          Code.encode (Value := ℕ) (some y) = [1] ++ Code.encode (Value := ℕ) y := fun y => by
        change [1] ++ (Code.encode (Value := ℕ) y ++ []) = _; simp
      rw [hpo, hsome, code_multiFlowOutput]; rfl
    rw [hout] at w4
    refine ⟨_, _, .seq sP (.ifFalse hc0 (.seq w1 (.seq w2 (.seq w3 w4)))), ?_, rfl, rfl⟩
    have : 60 * ((Code.encode (Value := ℕ) z).length + 1) ≤ (60 + 60 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · -- v = 1: valid input
    have hc1 : evalExpr W env (.var pValid) = some 1 := by simp [evalExpr, hV, h1W]
    have hcond_eval : evalExpr W env (.bin .and (.bin .eq (.var pFlag) (.lit 1))
        (.bin .and (.bin .less (.lit 0) (.var pD))
          (.bin .and (.bin .eq (.var pFLen) (.bin .mul (.var pK) (.var pM)))
            (.bin .eq (.var pExtraLen) (.bin .add (.bin .add (.var pM) (.var pM)) (.var pK)))))) =
        some (if flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = m + m + k then 1 else 0) := by
      have heqB : ∀ a b : ℕ, evalBinOp W .eq a b = some (if a = b then 1 else 0) := fun a b => by
        simp [evalBinOp, h1W, show 0 < W by omega]
      have hltB : ∀ a b : ℕ, evalBinOp W .less a b = some (if a < b then 1 else 0) := fun a b => by
        simp [evalBinOp, h1W, show 0 < W by omega]
      have handB : ∀ (p q : Prop) [Decidable p] [Decidable q],
          evalBinOp W .and (if p then 1 else 0) (if q then 1 else 0) = some (if p ∧ q then 1 else 0) := by
        intro p q _ _; by_cases hp' : p <;> by_cases hq' : q <;> simp [evalBinOp, hp', hq', h1W, show 0 < W by omega]
      have haddB : ∀ a b : ℕ, a + b < W → evalBinOp W .add a b = some (a + b) := fun a b h => by
        simp [evalBinOp, h]
      have hmulB : ∀ a b : ℕ, a * b < W → evalBinOp W .mul a b = some (a * b) := fun a b h => by
        simp [evalBinOp, h]
      simp only [evalExpr, hFl, hD, hFL, hK, hM, hExL,
        show flag < W by omega, show D < W by omega, show flows.length < W by omega,
        show k < W by omega, show m < W by omega, show extra.length < W by omega,
        show 0 < W by omega, h1W, show m + m < W by omega, h2mkW, hkmW,
        ↓reduceIte, Option.bind_eq_bind, Option.bind_some, haddB, hmulB, heqB, hltB, handB]
    by_cases hok : flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = 2 * m + k
    · have hok' : flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = m + m + k := by omega
      rw [if_pos hok'] at hcond_eval
      have w1 : Exec [] W (.writeOut (.lit 1)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [1]⟩ 1 := .writeOut _ (by simp [evalExpr, h1W])
      have hExVals : ∀ w ∈ extra, w < W := fun w hw => lt_of_le_of_lt (hmem w (by rw [hcz]; simp [hw])) (by omega)
      have hvals : ∀ p ∈ flows, p.1 < W ∧ p.2 < W ∧ p.1 ≤ inputMetric z := fun p hp => by
        have h1 : p.1 ≤ inputMetric z := hmem p.1 (by
          rw [hcz]; simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
          left; left; right; exact ⟨[p.1, p.2], ⟨p, hp, rfl⟩, by simp⟩)
        have h2 : p.2 ≤ inputMetric z := hmem p.2 (by
          rw [hcz]; simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
          left; left; right; exact ⟨[p.1, p.2], ⟨p, hp, rfl⟩, by simp⟩)
        exact ⟨by omega, by omega, h1⟩
      have hWemit : m * inputMetric z + k + m + D + 2 * flows.length + extra.length + 20 < W := by
        have h1 : m * inputMetric z ≤ inputMetric z * inputMetric z := Nat.mul_le_mul_right _ hmM
        have hsq : (inputMetric z + 4) ^ 2 = inputMetric z * inputMetric z + 8 * inputMetric z + 16 := by ring
        omega
      obtain ⟨ev', kE, sE, hkE⟩ := emitPosFlowOutStmt_exec (W := W) (k := k) (m := m) (D := D)
        (M := inputMetric z) extra flows (env := env) (pref := [1]) hok.2.1 hok.2.2.1 hok.2.2.2
        hWemit hDM hExVals hvals hK hM hD hExA hFA
      have hout : [1] ++ Code.encode (Value := ℕ)
          (⟨k, m, fun (i : Fin k) (e : Fin m) =>
            if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
              ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
            else 0⟩ : MultiFlowOutput) = Code.encode (Value := ℕ) (postFlowPosOut z) := by
        have hpo : postFlowPosOut z = some (⟨k, m, fun (i : Fin k) (e : Fin m) =>
            if commEndpointSum extra flows m i.val 0 ≤ commEndpointSum extra flows m i.val 1 then
              ((nonnegDiff (flows.getD (i.val * m + e.val) (0, 0)) : ℕ) : ℚ) / (D : ℚ)
            else 0⟩ : MultiFlowOutput) := by
          change (if flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = 2 * m + k then _ else none) = _
          rw [if_pos hok]
        rw [hpo]
        simp only [Code.encode, Option.toList, List.length_cons, List.length_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add]
      rw [hout] at sE
      have hpad1 := hpad rfl
      have hkm_le : k * m ≤ (k + 1) * (m + 1) := Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ m)
      have hk_le : k ≤ (k + 1) * (m + 1) := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
      have hlog_ge2 : 2 ≤ Nat.log 2 (2 * inputMetric z + 2) + 2 := by omega
      have hE_bound : kE ≤ 55 * Clog * (pad.length + 1) + 10 := by
        have h1 : (16 * Nat.log 2 (2 * inputMetric z + 2) + 55) * (k * m) + 16 * k ≤
            55 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by
          have hA : (16 * Nat.log 2 (2 * inputMetric z + 2) + 55) * (k * m) ≤
              39 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by
            have h2 : 16 * Nat.log 2 (2 * inputMetric z + 2) + 55 ≤ 39 * (Nat.log 2 (2 * inputMetric z + 2) + 2) := by omega
            calc _ ≤ (39 * (Nat.log 2 (2 * inputMetric z + 2) + 2)) * ((k + 1) * (m + 1)) := Nat.mul_le_mul h2 hkm_le
              _ = 39 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by ring
          have hB : 16 * k ≤ 16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) := by
            calc 16 * k ≤ 16 * ((k + 1) * (m + 1)) := Nat.mul_le_mul_left 16 hk_le
              _ ≤ 16 * ((k + 1) * (m + 1) * (Nat.log 2 (2 * inputMetric z + 2) + 2)) :=
                Nat.mul_le_mul_left 16 (Nat.le_mul_of_pos_right _ (by omega))
          omega
        have h2 := Nat.mul_le_mul_left 55 hpad1
        have h3 : 55 * (Clog * (pad.length + 1)) = 55 * Clog * (pad.length + 1) := by ring
        omega
      have hpad_len : pad.length + 1 ≤ (Code.encode (Value := ℕ) z).length + 1 := by omega
      have hClog_le : 55 * Clog * (pad.length + 1) ≤ 60 * Clog * ((Code.encode (Value := ℕ) z).length + 1) :=
        Nat.mul_le_mul (by omega) hpad_len
      have hdist : (60 + 60 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) =
          60 * ((Code.encode (Value := ℕ) z).length + 1) + 60 * Clog * ((Code.encode (Value := ℕ) z).length + 1) := by ring
      refine ⟨_, _, .seq sP (.ifTrue hc1 (by decide) (.ifTrue hcond_eval (by decide) (.seq w1 sE))), ?_, rfl, rfl⟩
      omega
    · have hok' : ¬ (flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = m + m + k) := by omega
      rw [if_neg hok'] at hcond_eval
      have w0 : Exec [] W (.writeOut (.lit 0)) ⟨env, hp, [], []⟩ ⟨env, hp, [], [0]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, show 0 < W by omega])
      have hout : [0] = Code.encode (Value := ℕ) (postFlowPosOut z) := by
        have hpo : postFlowPosOut z = none := by
          change (if flag = 1 ∧ 0 < D ∧ flows.length = k * m ∧ extra.length = 2 * m + k then _ else none) = none
          rw [if_neg hok]
        rw [hpo]; rfl
      rw [hout] at w0
      refine ⟨_, _, .seq sP (.ifTrue hc1 (by decide) (.ifFalse hcond_eval w0)), ?_, rfl, rfl⟩
      have : 60 * ((Code.encode (Value := ℕ) z).length + 1) ≤ (60 + 60 * Clog) * ((Code.encode (Value := ℕ) z).length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PosFilter
