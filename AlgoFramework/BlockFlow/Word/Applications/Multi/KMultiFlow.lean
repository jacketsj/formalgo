import BlockFlow.Word.Applications.Multi.KMultiBFS

/-!
# WP7c: Compiled `O(k * (n + m))` starting-flow & multi-commodity preprocessing (`Multi/KMultiFlow.lean`)

Provides verified small-word `VerifiedRegion`s:
1. `commStartFlow` / `commStartFlowRegion`: given CSR `(fwdOff, fwdAdj, bwdOff, bwdAdj)` and a
   commodity `(src, sink)`, runs forward BFS from `src` and backward BFS from `sink` in
   `O(n + m + 1)` time. If `sink` is reachable from `src`, constructs an integer starting flow
   `s : List ℕ` supported on `E_i = {e | tail e ∈ R_i ∧ head e ∈ B_i}` with `1 ≤ s[e] ≤ 2*m + 1`
   for `e ∈ E_i`, `0` outside, `inflow = 0` at interior vertices, `inflow src = -|E_i|`,
   `inflow sink = |E_i|`.
2. `prepAllComms` / `prepAllCommsRegion`: runs `commStartFlow` over all `k` commodities in
   `O(k * (n + m) + 1)` time and compacts the active commodities, active edge groups, and
   kept `(i, e)` edge indices into `PrepResult`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Direct

/-! ## 1. Per-commodity `O(n + m)` starting flow (`commStartFlow`, `commStartFlowRegion`) -/

/-- Pass 0: initialize `flow[e] = 1` on `E_i`, accumulate `outAcc[tail e]` and `inAcc[head e]`,
and count `keptCnt = |E_i|`.
State: `((rem, e, keptCnt), raw, visFwd, visBwd, flow, outAcc, inAcc)`. -/
private abbrev EdgeInitState :=
  (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def edgeInitRem (s : EdgeInitState) : ℕ := s.1.1
private def edgeInitFlag (_ : EdgeInitState) : ℕ := 0

private def edgeInitStep (s : EdgeInitState) : EdgeInitState :=
  let rem := s.1.1
  let e := s.1.2.1
  let cnt := s.1.2.2
  let raw := s.2.1
  let vf := s.2.2.1
  let vb := s.2.2.2.1
  let fl := s.2.2.2.2.1
  let oa := s.2.2.2.2.2.1
  let ia := s.2.2.2.2.2.2
  let u := raw.getD (9 + 4 * e + 1) 0
  let v := raw.getD (9 + 4 * e + 2) 0
  if vf.getD u 0 = 1 ∧ vb.getD v 0 = 1 then
    ((rem - 1, e + 1, cnt + 1), raw, vf, vb, fl.set e 1,
      oa.set u (oa.getD u 0 + 1), ia.set v (ia.getD v 0 + 1))
  else
    ((rem - 1, e + 1, cnt), raw, vf, vb, fl, oa, ia)

private noncomputable def edgeInitStepRegion : VerifiedRegion edgeInitStep :=
  verified_action(edgeInitStep)

private noncomputable def edgeInitProbe : CheckedProbe (Countdown.more edgeInitRem edgeInitFlag) :=
  compile_checked_probe(Countdown.more edgeInitRem edgeInitFlag)

private def edgeInitBound :
    IterationBound (Kernel.call edgeInitStep edgeInitStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h122,
      h21, h221, h2221, by simpa using h22221, by simpa using h222221, by simpa using h222222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, he, hc, hraw, hvf, hvb, hfl, hoa, hia⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hcv := SizeOK.nat_iff.mp hc
    have hpos : 0 < m + k := by omega
    have hw1 : m + k ≤ m + (k + 1) := by omega
    unfold edgeInitStep; dsimp only
    split_ifs
    · have hoav : s.2.2.2.2.2.1.getD (s.2.1.getD (9 + 4 * s.1.2.1 + 1) 0) 0 < m + k := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet hoa (SizeOK.nat_iff.mpr hpos))
      have hiav : s.2.2.2.2.2.2.getD (s.2.1.getD (9 + 4 * s.1.2.1 + 2) 0) 0 < m + k := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet hia (SizeOK.nat_iff.mpr hpos))
      dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hraw, hvf, hvb,
        SizeOK.rowSet (hfl.widen hw1) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hoa.widen hw1) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hia.widen hw1) (SizeOK.nat_iff.mpr (by omega))⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hc.widen hw1,
        hraw, hvf, hvb, hfl.widen hw1, hoa.widen hw1, hia.widen hw1⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, he, hc, hraw, hvf, hvb, hfl, hoa, hia⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨he.widen (by omega), hc.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hvf.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hvb.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hfl.widen (by omega),
              SizeOK.pair_iff.mpr ⟨hoa.widen (by omega), hia.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth edgeInitRem := by unfold edgeInitRem; infer_instance

private noncomputable def edgeInitLoopRegion :
    VerifiedRegion (Countdown.output edgeInitRem edgeInitFlag edgeInitStep) :=
  VerifiedRegion.countdown edgeInitRem edgeInitFlag edgeInitStep edgeInitStepRegion edgeInitProbe
    (fun s _ => by unfold edgeInitRem edgeInitStep; dsimp only; split_ifs <;> rfl) edgeInitBound

/-- Pass 1 & Pass 2 (unified tree push pass parameterized by `parFieldOff`:
`1` for forward push-up using `tail`, `2` for backward push-down using `head`).
State: `((rem, cap, parFieldOff), raw, queue, par, flow, acc)`.
When `rem = j ≥ 1`, processes `v = queue[j]`, pushes `c = acc[v]` along `e = par[v]` to
`parentVert = raw[9 + 4*e + parFieldOff]`, capping values at `cap = 2 * m + 2`. -/
private abbrev TreePushState :=
  (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def treePushRem (s : TreePushState) : ℕ := s.1.1
private def treePushFlag (_ : TreePushState) : ℕ := 0

private def treePushStep (s : TreePushState) : TreePushState :=
  let j := s.1.1
  let cap := s.1.2.1
  let pfo := s.1.2.2
  let raw := s.2.1
  let que := s.2.2.1
  let par := s.2.2.2.1
  let fl := s.2.2.2.2.1
  let acc := s.2.2.2.2.2
  let v := que.getD j 0
  let c := acc.getD v 0
  if c = 0 then
    ((j - 1, cap, pfo), raw, que, par, fl, acc)
  else
    let e := par.getD v 0
    let p := raw.getD (9 + 4 * e + pfo) 0
    let f1 := fl.getD e 0 + c
    let f2 := if cap < f1 then cap else f1
    let a1 := acc.getD p 0 + c
    let a2 := if cap < a1 then cap else a1
    ((j - 1, cap, pfo), raw, que, par, fl.set e f2, acc.set p a2)

private noncomputable def treePushStepRegion : VerifiedRegion treePushStep :=
  verified_action(treePushStep)

private noncomputable def treePushProbe : CheckedProbe (Countdown.more treePushRem treePushFlag) :=
  compile_checked_probe(Countdown.more treePushRem treePushFlag)

private def treePushBound :
    IterationBound (Kernel.call treePushStep treePushStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK m s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    exact ⟨by simpa using h11, h121, h122, h21, h221, h2221,
      by simpa using h22221, by simpa using h22222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hcap, hpfo, hraw, hq, hpar, hfl, hacc⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hcapv := SizeOK.nat_iff.mp hcap
    have hw1 : m + k ≤ m + (k + 1) := by omega
    unfold treePushStep; dsimp only
    by_cases hc0 : s.2.2.2.2.2.getD (s.2.2.1.getD s.1.1 0) 0 = 0
    · rw [if_pos hc0]; dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), hcap, hpfo, hraw, hq, hpar,
        hfl.widen hw1, hacc.widen hw1⟩
    · rw [if_neg hc0]; dsimp only
      have hle_cap : ∀ v, (if s.1.2.1 < v then s.1.2.1 else v) < m + (k + 1) := fun v => by
        split_ifs <;> omega
      exact ⟨SizeOK.nat_iff.mpr (by omega), hcap, hpfo, hraw, hq, hpar,
        SizeOK.rowSet (hfl.widen hw1) (SizeOK.nat_iff.mpr (hle_cap _)),
        SizeOK.rowSet (hacc.widen hw1) (SizeOK.nat_iff.mpr (hle_cap _))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hcap, hpfo, hraw, hq, hpar, hfl, hacc⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hcap.widen (by omega), hpfo.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hraw.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hq.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hpar.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hfl.widen (by omega), hacc.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth treePushRem := by unfold treePushRem; infer_instance

private noncomputable def treePushLoopRegion :
    VerifiedRegion (Countdown.output treePushRem treePushFlag treePushStep) :=
  VerifiedRegion.countdown treePushRem treePushFlag treePushStep treePushStepRegion treePushProbe
    (fun s _ => by unfold treePushRem treePushStep; dsimp only; split_ifs <;> rfl) treePushBound

/-- Input to `commStartFlow`: `(raw, n, m, src, sink, fwdOff, fwdAdj, bwdOff, bwdAdj)`. -/
abbrev CommFlowInput :=
  List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ
/-- Output of `commStartFlow`: `(active, keptCnt, flow)`. -/
abbrev CommFlowOutput := ℕ × ℕ × List ℕ

/-- Compute `(active, keptCnt, startFlow)` for one commodity in `O(n + m + 1)` time. -/
def commStartFlow (x : CommFlowInput) : CommFlowOutput :=
  let raw := x.1
  let n := x.2.1
  let m := x.2.2.1
  let src := x.2.2.2.1
  let sink := x.2.2.2.2.1
  let fwdOff := x.2.2.2.2.2.1
  let fwdAdj := x.2.2.2.2.2.2.1
  let bwdOff := x.2.2.2.2.2.2.2.1
  let bwdAdj := x.2.2.2.2.2.2.2.2
  let bfsF := runBFS (raw, n, m, 2, src, fwdOff, fwdAdj)
  let bfsB := runBFS (raw, n, m, 1, sink, bwdOff, bwdAdj)
  if bfsF.1.getD sink 0 = 1 then
    let fl0 := List.replicate m 0
    let oa0 := List.replicate n 0
    let ia0 := List.replicate n 0
    let s0 := Countdown.output edgeInitRem edgeInitFlag edgeInitStep
      ((m, 0, 0), raw, bfsF.1, bfsB.1, fl0, oa0, ia0)
    let cap := 2 * m + 2
    let s1 := Countdown.output treePushRem treePushFlag treePushStep
      ((bfsF.2.2.2 - 1, cap, 1), raw, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    let s2 := Countdown.output treePushRem treePushFlag treePushStep
      ((bfsB.2.2.2 - 1, cap, 2), raw, bfsB.2.1, bfsB.2.2.1, s1.2.2.2.2.1, s0.2.2.2.2.2.2)
    (1, s0.1.2.2, s2.2.2.2.2.1)
  else
    (0, 0, List.replicate m 0)

/-- All 5 read-only graph arrays threaded without aliasing: `(raw, fwdOff, fwdAdj, bwdOff, bwdAdj)`. -/
abbrev CommGraphs := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

/-- Variant of `commStartFlow` retaining all 5 graph arrays for zero-aliasing composition. -/
def commStartFlowKeep (x : CommFlowInput) : CommFlowOutput × CommGraphs :=
  (commStartFlow x, (x.1, x.2.2.2.2.2))

private theorem edgeInit_raw (k : ℕ) (s : EdgeInitState) :
    (Countdown.run edgeInitFlag edgeInitStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h1 : (edgeInitStep s).2.1 = s.2.1 := by
        unfold edgeInitStep; dsimp only; split_ifs <;> rfl
      exact (ih (edgeInitStep s)).trans h1
    · rfl

private theorem treePush_raw (k : ℕ) (s : TreePushState) :
    (Countdown.run treePushFlag treePushStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h := ih (treePushStep s)
      have h1 : (treePushStep s).2.1 = s.2.1 := by
        unfold treePushStep; dsimp only; split_ifs <;> rfl
      exact h.trans h1
    · rfl

-- Zero-aliasing compiled region for `commStartFlowKeep`
private abbrev CfMid :=
  BfsOutput × BfsOutput × CommGraphs × (ℕ × ℕ × ℕ)
private abbrev CfBfsRest1 := ℕ × ℕ × ℕ × List ℕ × List ℕ
private abbrev CfBfsRest2 := BfsOutput × (ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def cfStep0 (x : CommFlowInput) : BfsInput × CfBfsRest1 :=
  ((x.1, x.2.1, x.2.2.1, 2, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1),
   (x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2))

private def cfStep1 (z : (BfsOutput × (List ℕ × List ℕ × List ℕ)) × CfBfsRest1) :
    BfsInput × CfBfsRest2 :=
  let bfsF := z.1.1
  let raw := z.1.2.1
  let fwdOff := z.1.2.2.1
  let fwdAdj := z.1.2.2.2
  let n := z.2.1
  let m := z.2.2.1
  let sink := z.2.2.2.1
  let bwdOff := z.2.2.2.2.1
  let bwdAdj := z.2.2.2.2.2
  ((raw, n, m, 1, sink, bwdOff, bwdAdj), (bfsF, (n, m, sink), (fwdOff, fwdAdj)))

private def cfStep2 (z : (BfsOutput × (List ℕ × List ℕ × List ℕ)) × CfBfsRest2) : CfMid :=
  let bfsB := z.1.1
  let raw := z.1.2.1
  let bwdOff := z.1.2.2.1
  let bwdAdj := z.1.2.2.2
  let bfsF := z.2.1
  let dims := z.2.2.1
  let fwdOff := z.2.2.2.1
  let fwdAdj := z.2.2.2.2
  (bfsF, bfsB, (raw, fwdOff, fwdAdj, bwdOff, bwdAdj), dims)

private def cfActiveTest (z : CfMid) : Prop := z.1.1.getD z.2.2.2.2.2 0 = 1
private instance : DecidablePred cfActiveTest :=
  fun z => inferInstanceAs (Decidable (z.1.1.getD z.2.2.2.2.2 0 = 1))
private noncomputable def cfActiveProbe : CheckedProbe cfActiveTest :=
  compile_checked_probe(cfActiveTest)

private def cfInactPrep (z : CfMid) : ℕ × CommGraphs := (z.2.2.2.2.1, z.2.2.1)
private def cfInactFin (z : List ℕ × CommGraphs) : CommFlowOutput × CommGraphs :=
  ((0, 0, z.1), z.2)

private noncomputable def cfInactRegion :
    VerifiedRegion (fun z : CfMid =>
      (((0, 0, List.replicate z.2.2.2.2.1 0), z.2.2.1) : CommFlowOutput × CommGraphs)) :=
  (((verified_action(cfInactPrep)).thenDo (zerosRegion.first CommGraphs)).thenDo
    (verified_action(cfInactFin))).congr (fun _ => rfl)

private abbrev CfActRest0 :=
  (List ℕ × List ℕ × ℕ) × (List ℕ × List ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × ℕ
private abbrev CfActRest1 :=
  ℕ × List ℕ × (List ℕ × List ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × ℕ
private abbrev CfActRest2 :=
  ℕ × (List ℕ × List ℕ × List ℕ × List ℕ)

private def cfAct0 (z : CfMid) : ℕ × CfMid := (z.2.2.2.2.1, z)
private def cfAct1 (z : List ℕ × CfMid) : ℕ × (List ℕ × CfMid) := (z.2.2.2.2.1, z)
private def cfAct2 (z : List ℕ × (List ℕ × CfMid)) : ℕ × (List ℕ × List ℕ × CfMid) :=
  (z.2.2.2.2.2.1, z)
private def cfAct3 (z : List ℕ × (List ℕ × List ℕ × CfMid)) : EdgeInitState × CfActRest0 :=
  let ia0 := z.1
  let oa0 := z.2.1
  let fl0 := z.2.2.1
  let mid := z.2.2.2
  let bfsF := mid.1
  let bfsB := mid.2.1
  let gr := mid.2.2.1
  let m := mid.2.2.2.2.1
  (((m, 0, 0), gr.1, bfsF.1, bfsB.1, fl0, oa0, ia0),
   ((bfsF.2.1, bfsF.2.2.1, bfsF.2.2.2), (bfsB.2.1, bfsB.2.2.1, bfsB.2.2.2), gr.2, m))
private def cfAct4 (z : EdgeInitState × CfActRest0) : TreePushState × CfActRest1 :=
  let s0 := z.1
  let r0 := z.2
  let qF := r0.1.1
  let pF := r0.1.2.1
  let tF := r0.1.2.2
  let bB := r0.2.1
  let csrs := r0.2.2.1
  let m := r0.2.2.2
  (((tF - 1, 2 * m + 2, 1), s0.2.1, qF, pF, s0.2.2.2.2.1, s0.2.2.2.2.2.1),
   (s0.1.2.2, s0.2.2.2.2.2.2, bB, csrs, m))
private def cfAct5 (z : TreePushState × CfActRest1) : TreePushState × CfActRest2 :=
  let s1 := z.1
  let keptCnt := z.2.1
  let ia := z.2.2.1
  let bB := z.2.2.2.1
  let csrs := z.2.2.2.2.1
  let m := z.2.2.2.2.2
  (((bB.2.2 - 1, 2 * m + 2, 2), s1.2.1, bB.1, bB.2.1, s1.2.2.2.2.1, ia), (keptCnt, csrs))
private def cfAct6 (z : TreePushState × CfActRest2) : CommFlowOutput × CommGraphs :=
  ((1, z.2.1, z.1.2.2.2.2.1), (z.1.2.1, z.2.2))

private noncomputable def cfActRegion : VerifiedRegion (fun z : CfMid =>
    let bfsF := z.1
    let bfsB := z.2.1
    let raw := z.2.2.1.1
    let n := z.2.2.2.1
    let m := z.2.2.2.2.1
    let s0 := Countdown.output edgeInitRem edgeInitFlag edgeInitStep
      ((m, 0, 0), raw, bfsF.1, bfsB.1, List.replicate m 0, List.replicate n 0, List.replicate n 0)
    let s1 := Countdown.output treePushRem treePushFlag treePushStep
      ((bfsF.2.2.2 - 1, 2 * m + 2, 1), raw, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    let s2 := Countdown.output treePushRem treePushFlag treePushStep
      ((bfsB.2.2.2 - 1, 2 * m + 2, 2), raw, bfsB.2.1, bfsB.2.2.1, s1.2.2.2.2.1, s0.2.2.2.2.2.2)
    (((1, s0.1.2.2, s2.2.2.2.2.1), z.2.2.1) : CommFlowOutput × CommGraphs)) :=
  (((((((((((((verified_action(cfAct0)).thenDo
    (zerosRegion.first CfMid)).thenDo
    (verified_action(cfAct1))).thenDo
    (zerosRegion.first (List ℕ × CfMid))).thenDo
    (verified_action(cfAct2))).thenDo
    (zerosRegion.first (List ℕ × List ℕ × CfMid))).thenDo
    (verified_action(cfAct3))).thenDo
    (edgeInitLoopRegion.first CfActRest0)).thenDo
    (verified_action(cfAct4))).thenDo
    (treePushLoopRegion.first CfActRest1)).thenDo
    (verified_action(cfAct5))).thenDo
    (treePushLoopRegion.first CfActRest2)).thenDo
    (verified_action(cfAct6))).congr (fun z => by
      dsimp only [cfAct0, cfAct1, cfAct2, cfAct3, cfAct4, cfAct5, cfAct6,
        Countdown.output, edgeInitRem, treePushRem]
      have hr0 : (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
          ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
            List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
            List.replicate z.2.2.2.1 0)).2.1 = z.2.2.1.1 := edgeInit_raw _ _
      rw [hr0]
      have hr1 : (Countdown.run treePushFlag treePushStep (z.1.2.2.2 - 1)
          ((z.1.2.2.2 - 1, 2 * z.2.2.2.2.1 + 2, 1), z.2.2.1.1, z.1.2.1, z.1.2.2.1,
            (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
              ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
                List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
                List.replicate z.2.2.2.1 0)).2.2.2.2.1,
            (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
              ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
                List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
                List.replicate z.2.2.2.1 0)).2.2.2.2.2.1)).2.1 = z.2.2.1.1 := treePush_raw _ _
      rw [hr1]
      have hr2 := treePush_raw (z.2.1.2.2.2 - 1)
        ((z.2.1.2.2.2 - 1, 2 * z.2.2.2.2.1 + 2, 2), z.2.2.1.1, z.2.1.2.1, z.2.1.2.2.1,
          (Countdown.run treePushFlag treePushStep (z.1.2.2.2 - 1)
            ((z.1.2.2.2 - 1, 2 * z.2.2.2.2.1 + 2, 1), z.2.2.1.1, z.1.2.1, z.1.2.2.1,
              (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
                ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
                  List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
                  List.replicate z.2.2.2.1 0)).2.2.2.2.1,
              (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
                ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
                  List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
                  List.replicate z.2.2.2.1 0)).2.2.2.2.2.1)).2.2.2.2.1,
          (Countdown.run edgeInitFlag edgeInitStep z.2.2.2.2.1
            ((z.2.2.2.2.1, 0, 0), z.2.2.1.1, z.1.1, z.2.1.1,
              List.replicate z.2.2.2.2.1 0, List.replicate z.2.2.2.1 0,
              List.replicate z.2.2.2.1 0)).2.2.2.2.2.2)
      rw [hr2])

/-- Compiled `O(n + m + 1)` zero-aliasing region computing `commStartFlowKeep`. -/
noncomputable def commStartFlowKeepRegion : VerifiedRegion commStartFlowKeep :=
  ((((((verified_action(cfStep0)).thenDo
    (runBFSKeepRegion.first CfBfsRest1)).thenDo
    (verified_action(cfStep1))).thenDo
    (runBFSKeepRegion.first CfBfsRest2)).thenDo
    (verified_action(cfStep2))).thenDo
    (VerifiedRegion.branch cfActiveTest cfActiveProbe cfActRegion cfInactRegion)).congr
    (fun x => by
      unfold commStartFlowKeep commStartFlow cfStep0 cfStep1 cfStep2 runBFSKeep cfActiveTest
      dsimp only
      split_ifs <;> rfl)

theorem commStartFlowKeepRegion_cost (x : CommFlowInput) :
    let n := x.2.1
    let m := x.2.2.1
    commStartFlowKeepRegion.plan.cost x ≤ 100 * (n + m + 1) + 120 := by
  intro n m
  set bfsF := runBFS (x.1, n, m, 2, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1)
  set bfsB := runBFS (x.1, n, m, 1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2)
  have hqF : bfsF.2.2.2 ≤ n + m + 1 := runBFS_qTail_le _
  have hqB : bfsB.2.2.2 ≤ n + m + 1 := runBFS_qTail_le _
  have hcF := runBFSKeepRegion_cost (x.1, n, m, 2, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1)
  have hcB := runBFSKeepRegion_cost (x.1, n, m, 1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2)
  have hzm := zerosRegion_cost m
  have hzn := zerosRegion_cost n
  dsimp only [commStartFlowKeepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo,
    VerifiedRegion.first, VerifiedRegion.branch, VerifiedRegion.action,
    Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.branchMetered, Algorithm.act,
    cfStep0, cfStep1, cfStep2, runBFSKeep, cfActiveTest]
  split_ifs
  · dsimp only [cfActRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
      VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
      cfAct0, cfAct1, cfAct2, cfAct3, cfAct4, cfAct5, cfAct6,
      edgeInitLoopRegion, treePushLoopRegion, VerifiedRegion.countdown,
      Countdown.metered, Countdown.output, edgeInitRem, treePushRem, edgeInitStepRegion,
      treePushStepRegion]
    have h0 := countdown_charge_le_const_one edgeInitFlag edgeInitStep m
      ((m, 0, 0), x.1, bfsF.1, bfsB.1, List.replicate m 0, List.replicate n 0, List.replicate n 0)
    set s0 := Countdown.run edgeInitFlag edgeInitStep m
      ((m, 0, 0), x.1, bfsF.1, bfsB.1, List.replicate m 0, List.replicate n 0, List.replicate n 0)
    have h1 := countdown_charge_le_const_one treePushFlag treePushStep (bfsF.2.2.2 - 1)
      ((bfsF.2.2.2 - 1, 2 * m + 2, 1), s0.2.1, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    set s1 := Countdown.run treePushFlag treePushStep (bfsF.2.2.2 - 1)
      ((bfsF.2.2.2 - 1, 2 * m + 2, 1), s0.2.1, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    have h2 := countdown_charge_le_const_one treePushFlag treePushStep (bfsB.2.2.2 - 1)
      ((bfsB.2.2.2 - 1, 2 * m + 2, 2), s1.2.1, bfsB.2.1, bfsB.2.2.1, s1.2.2.2.2.1, s0.2.2.2.2.2.2)
    dsimp only [n, m, bfsF, bfsB, s0, s1] at hcF hcB hzm hzn hqF hqB h0 h1 h2 ⊢
    omega
  · dsimp only [cfInactRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
      VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
      cfInactPrep, cfInactFin]
    dsimp only [n, m] at hcF hcB hzm ⊢
    omega

private theorem mem_set_elim {α : Type} : ∀ (l : List α) (i : ℕ) (a x : α),
    x ∈ l.set i a → x = a ∨ x ∈ l
  | [], _, _, _, h => nomatch h
  | y :: ys, 0, a, x, h => by
    simp only [List.set, List.mem_cons] at h
    rcases h with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h')
  | y :: ys, i + 1, a, x, h => by
    simp only [List.set, List.mem_cons] at h
    rcases h with rfl | h'
    · exact Or.inr List.mem_cons_self
    · rcases mem_set_elim ys i a x h' with rfl | h''
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h'')

/-- Unconditional entry bounds on `commStartFlow` (for `IterationBound` even on arbitrary inputs). -/
theorem commStartFlow_uncond_bounds (x : CommFlowInput) :
    let out := commStartFlow x
    let m := x.2.2.1
    out.1 ≤ 1 ∧ out.2.1 ≤ m ∧ out.2.2.length = m ∧
      ∀ v ∈ out.2.2, v ≤ 2 * m + 2 := by
  set m := x.2.2.1
  set n := x.2.1
  unfold commStartFlow
  dsimp only
  split_ifs
  · have hinit : ∀ (k e c : ℕ) (fl oa ia : List ℕ) (vf vb : List ℕ),
        fl.length = m → (∀ v ∈ fl, v ≤ 2 * m + 2) →
        let fin := Countdown.run edgeInitFlag edgeInitStep k ((k, e, c), x.1, vf, vb, fl, oa, ia)
        fin.1.2.2 ≤ c + k ∧ fin.2.2.2.2.1.length = m ∧ ∀ v ∈ fin.2.2.2.2.1, v ≤ 2 * m + 2 := by
      intro k
      induction k with
      | zero => intro e c fl oa ia vf vb hl hb; exact ⟨by simp [Countdown.run], hl, hb⟩
      | succ k ih =>
        intro e c fl oa ia vf vb hl hb
        simp only [Countdown.run, edgeInitFlag, if_true]
        unfold edgeInitStep; dsimp only
        split_ifs
        · have hb' : ∀ v ∈ fl.set e 1, v ≤ 2 * m + 2 := fun v hv => by
            rcases mem_set_elim _ _ _ v hv with rfl | hmem
            · omega
            · exact hb v hmem
          have h := ih (e + 1) (c + 1) (fl.set e 1)
            (oa.set (x.1.getD (9 + 4 * e + 1) 0) (oa.getD (x.1.getD (9 + 4 * e + 1) 0) 0 + 1))
            (ia.set (x.1.getD (9 + 4 * e + 2) 0) (ia.getD (x.1.getD (9 + 4 * e + 2) 0) 0 + 1))
            vf vb (by simp [hl]) hb'
          rw [Nat.add_sub_cancel]
          exact ⟨(h.1).trans (by omega), h.2.1, h.2.2⟩
        · have h := ih (e + 1) c fl oa ia vf vb hl hb
          rw [Nat.add_sub_cancel]
          exact ⟨(h.1).trans (by omega), h.2.1, h.2.2⟩
    have hpush : ∀ (k pfo : ℕ) (que par fl acc : List ℕ),
        fl.length = m → (∀ v ∈ fl, v ≤ 2 * m + 2) →
        let fin := Countdown.run treePushFlag treePushStep k
          ((k, 2 * m + 2, pfo), x.1, que, par, fl, acc)
        fin.2.2.2.2.1.length = m ∧ ∀ v ∈ fin.2.2.2.2.1, v ≤ 2 * m + 2 := by
      intro k
      induction k with
      | zero => intro pfo que par fl acc hl hb; exact ⟨hl, hb⟩
      | succ k ih =>
        intro pfo que par fl acc hl hb
        simp only [Countdown.run, treePushFlag, if_true]
        unfold treePushStep; dsimp only
        by_cases hc : acc.getD (que.getD (k + 1) 0) 0 = 0
        · rw [if_pos hc]
          exact ih pfo que par fl acc hl hb
        · rw [if_neg hc]
          have hb' : ∀ v ∈ fl.set (par.getD (que.getD (k + 1) 0) 0)
              (if 2 * m + 2 < fl.getD (par.getD (que.getD (k + 1) 0) 0) 0 +
                acc.getD (que.getD (k + 1) 0) 0
              then 2 * m + 2
              else fl.getD (par.getD (que.getD (k + 1) 0) 0) 0 +
                acc.getD (que.getD (k + 1) 0) 0), v ≤ 2 * m + 2 := fun v hv => by
            rcases mem_set_elim _ _ _ v hv with rfl | hmem
            · split_ifs <;> omega
            · exact hb v hmem
          exact ih pfo que par _ _ (by simp [hl]) hb'
    set bfsF := runBFS (x.1, n, m, 2, x.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1)
    set bfsB := runBFS (x.1, n, m, 1, x.2.2.2.2.1, x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2)
    have h0 := hinit m 0 0 (List.replicate m 0) (List.replicate n 0) (List.replicate n 0)
      bfsF.1 bfsB.1
      (by simp) (fun v hv => by simp [List.mem_replicate] at hv; omega)
    set s0 := Countdown.run edgeInitFlag edgeInitStep m
      ((m, 0, 0), x.1, bfsF.1, bfsB.1, List.replicate m 0, List.replicate n 0, List.replicate n 0)
    have h1 := hpush (bfsF.2.2.2 - 1) 1 bfsF.2.1 bfsF.2.2.1 s0.2.2.2.2.1 s0.2.2.2.2.2.1 h0.2.1 h0.2.2
    set s1 := Countdown.run treePushFlag treePushStep (bfsF.2.2.2 - 1)
      ((bfsF.2.2.2 - 1, 2 * m + 2, 1), x.1, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    have h2 := hpush (bfsB.2.2.2 - 1) 2 bfsB.2.1 bfsB.2.2.1 s1.2.2.2.2.1 s0.2.2.2.2.2.2 h1.1 h1.2
    simp only [Countdown.output, edgeInitRem, treePushRem]
    exact ⟨le_rfl, by simpa using h0.1, h2.1, h2.2⟩
  · refine ⟨Nat.zero_le _, Nat.zero_le _, List.length_replicate, fun v hv => ?_⟩
    simp [List.mem_replicate] at hv; omega

/-- Exact specification of `commStartFlow` on a directed graph `G = ⟨tail, head⟩` with `src ≠ sink`. -/
structure CommFlowSpec {n m : ℕ} (G : Digraph n m) (src sink : Fin n)
    (out : CommFlowOutput) : Prop where
  active_bin : out.1 = 0 ∨ out.1 = 1
  flow_len : out.2.2.length = m
  inactive_cut : out.1 = 0 →
    out.2.1 = 0 ∧ (∀ e : Fin m, out.2.2.getD e.val 0 = 0) ∧
    ∃ R : Fin n → Prop, R src ∧ ¬ R sink ∧ ∀ e : Fin m, R (G.tail e) → R (G.head e)
  active_spec : out.1 = 1 →
    ∃ (R B : Fin n → Prop),
      R src ∧ R sink ∧ B sink ∧
      (∀ e : Fin m, R (G.tail e) → R (G.head e)) ∧
      (∀ e : Fin m, B (G.head e) → B (G.tail e)) ∧
      1 ≤ out.2.1 ∧ out.2.1 ≤ m ∧
      out.2.1 = (Finset.univ.filter fun e : Fin m => 0 < out.2.2.getD e.val 0).card ∧
      (∀ e : Fin m,
        (R (G.tail e) ∧ B (G.head e) →
          1 ≤ out.2.2.getD e.val 0 ∧ out.2.2.getD e.val 0 ≤ 2 * m + 1) ∧
        (¬ (R (G.tail e) ∧ B (G.head e)) → out.2.2.getD e.val 0 = 0)) ∧
      (∀ v : Fin n, v ≠ src → v ≠ sink →
        G.inflow (fun e => (out.2.2.getD e.val 0 : ℤ)) v = 0) ∧
      G.inflow (fun e => (out.2.2.getD e.val 0 : ℤ)) src = -(out.2.1 : ℤ) ∧
      G.inflow (fun e => (out.2.2.getD e.val 0 : ℤ)) sink = (out.2.1 : ℤ)

private theorem inflow_add_edge {n m : ℕ} (G : Digraph n m) (f : Fin m → ℤ)
    (e0 : Fin m) (c : ℤ) (v : Fin n) :
    G.inflow (fun e => if e = e0 then f e + c else f e) v =
      G.inflow f v + (if G.head e0 = v then c else 0) - (if G.tail e0 = v then c else 0) := by
  unfold Digraph.inflow
  have hsplit : ∑ e : Fin m,
      ((if G.head e = v then (if e = e0 then f e + c else f e) else 0) -
       (if G.tail e = v then (if e = e0 then f e + c else f e) else 0)) =
      ∑ e : Fin m,
        (((if G.head e = v then f e else 0) - (if G.tail e = v then f e else 0)) +
         ((if e = e0 then (if G.head e0 = v then c else 0) else 0) -
          (if e = e0 then (if G.tail e0 = v then c else 0) else 0))) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e = e0
    · subst he; split_ifs <;> ring
    · simp only [if_neg he]; ring
  have hs1 : (∑ e : Fin m, if e = e0 then (if G.head e0 = v then c else 0) else 0) =
      if G.head e0 = v then c else 0 := by
    rw [Finset.sum_eq_single e0]
    · simp
    · intro e _ hne; exact if_neg hne
    · intro h; exact absurd (Finset.mem_univ e0) h
  have hs2 : (∑ e : Fin m, if e = e0 then (if G.tail e0 = v then c else 0) else 0) =
      if G.tail e0 = v then c else 0 := by
    rw [Finset.sum_eq_single e0]
    · simp
    · intro e _ hne; exact if_neg hne
    · intro h; exact absurd (Finset.mem_univ e0) h
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hs1, hs2]
  ring

theorem commStartFlow_spec {n m : ℕ} (raw fwdOff fwdAdj bwdOff bwdAdj : List ℕ)
    (G : Digraph n m) (src sink : Fin n) (hne : src ≠ sink)
    (htail : ∀ e : Fin m, raw.getD (9 + 4 * e.val + 1) 0 = (G.tail e).val)
    (hhead : ∀ e : Fin m, raw.getD (9 + 4 * e.val + 2) 0 = (G.head e).val)
    (hcsrF : CSRSpec G.tail fwdOff fwdAdj)
    (hcsrB : CSRSpec G.head bwdOff bwdAdj) :
    CommFlowSpec G src sink
      (commStartFlow (raw, n, m, src.val, sink.val, fwdOff, fwdAdj, bwdOff, bwdAdj)) := by
  classical
  set bfsF := runBFS (raw, n, m, 2, src.val, fwdOff, fwdAdj)
  set bfsB := runBFS (raw, n, m, 1, sink.val, bwdOff, bwdAdj)
  have hF : BFSSpec G.tail G.head src bfsF := runBFS_spec raw fwdOff fwdAdj 2 G.tail G.head src hcsrF hhead
  have hB : BFSSpec G.head G.tail sink bfsB := runBFS_spec raw bwdOff bwdAdj 1 G.head G.tail sink hcsrB htail
  let R : Fin n → Prop := fun v => bfsF.1.getD v.val 0 = 1
  let B : Fin n → Prop := fun v => bfsB.1.getD v.val 0 = 1
  unfold commStartFlow
  dsimp only
  by_cases hact : bfsF.1.getD sink.val 0 = 1
  · rw [if_pos hact]
    -- Active case!
    let E : Finset (Fin m) := Finset.univ.filter fun e => R (G.tail e) ∧ B (G.head e)
    have hE_ne : 1 ≤ E.card := by
      obtain ⟨j, hj, hqj⟩ := hF.vis_in_queue sink hact
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        have := hF.queue_zero
        exact hne (Fin.ext (this.symm.trans hqj))
      obtain ⟨e, _, he_head, j', hj'lt, he_tail⟩ := hF.parent_tree j hj1 hj
      have he_R : R (G.tail e) := by
        dsimp only [R]; rw [he_tail]; exact hF.queue_vis j' (by omega)
      have he_B : B (G.head e) := by
        have hhs : G.head e = sink := Fin.ext (he_head.trans hqj)
        rw [hhs]; exact hB.vis_root
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_R, he_B⟩⟩
    have hE_le : E.card ≤ m := by
      calc E.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
    -- Pass 0 invariant
    let Ep (k : ℕ) := Finset.univ.filter fun e : Fin m => e.val < k ∧ R (G.tail e) ∧ B (G.head e)
    have hpass0 : ∀ (rem idx cnt : ℕ) (fl oa ia : List ℕ),
        idx + rem = m → fl.length = m → oa.length = n → ia.length = n →
        cnt = (Ep idx).card →
        (∀ e : Fin m, fl.getD e.val 0 = if e ∈ Ep idx then 1 else 0) →
        (∀ v : Fin n, oa.getD v.val 0 = ((Ep idx).filter fun e => G.tail e = v).card) →
        (∀ v : Fin n, ia.getD v.val 0 = ((Ep idx).filter fun e => G.head e = v).card) →
        let fin := Countdown.run edgeInitFlag edgeInitStep rem
          ((rem, idx, cnt), raw, bfsF.1, bfsB.1, fl, oa, ia)
        fin.1.2.2 = E.card ∧ fin.2.2.2.2.1.length = m ∧
        fin.2.2.2.2.2.1.length = n ∧ fin.2.2.2.2.2.2.length = n ∧
        (∀ e : Fin m, fin.2.2.2.2.1.getD e.val 0 = if e ∈ E then 1 else 0) ∧
        (∀ v : Fin n, fin.2.2.2.2.2.1.getD v.val 0 = (E.filter fun e => G.tail e = v).card) ∧
        (∀ v : Fin n, fin.2.2.2.2.2.2.getD v.val 0 = (E.filter fun e => G.head e = v).card) := by
      intro rem
      induction rem with
      | zero =>
        intro idx cnt fl oa ia hsum hfl hoa hia hcnt hfl_v hoa_v hia_v
        have hidx_eq : idx = m := by omega
        subst idx
        have hEp : Ep m = E := by ext e; simp [Ep, E, e.isLt]
        rw [hEp] at hcnt hfl_v hoa_v hia_v
        exact ⟨hcnt, hfl, hoa, hia, hfl_v, hoa_v, hia_v⟩
      | succ rem ih =>
        intro idx cnt fl oa ia hsum hfl hoa hia hcnt hfl_v hoa_v hia_v
        simp only [Countdown.run, edgeInitFlag, if_true]
        have hidx : idx < m := by omega
        let e0 : Fin m := ⟨idx, hidx⟩
        unfold edgeInitStep; dsimp only
        rw [htail e0, hhead e0]
        by_cases hmem : R (G.tail e0) ∧ B (G.head e0)
        · rw [if_pos hmem]
          have hEp_ins : Ep (idx + 1) = insert e0 (Ep idx) := by
            ext e; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases he : e.val = idx
              · left; exact Fin.ext he
              · right; exact ⟨by omega, h2, h3⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨by simp [e0], hmem.1, hmem.2⟩
              · exact ⟨by omega, h2, h3⟩
          have hnot : e0 ∉ Ep idx := by simp [Ep, e0]
          refine ih (idx + 1) (cnt + 1) _ _ _ (by omega) (by simp [hfl]) (by simp [hoa])
            (by simp [hia]) ?_ ?_ ?_ ?_
          · rw [hEp_ins, Finset.card_insert_of_notMem hnot, hcnt]
          · intro e
            by_cases he : e = e0
            · subst he
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hfl.symm ▸ hidx),
                Option.getD_some, hEp_ins, if_pos (Finset.mem_insert_self _ _)]
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => he (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD, hfl_v e, hEp_ins]
              by_cases hmem_e : e ∈ Ep idx
              · rw [if_pos hmem_e, if_pos (Finset.mem_insert_of_mem hmem_e)]
              · rw [if_neg hmem_e, if_neg (by simp [Finset.mem_insert, he, hmem_e])]
          · intro v
            rw [hEp_ins, Finset.filter_insert]
            by_cases hv : G.tail e0 = v
            · subst hv
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hoa.symm ▸ (G.tail e0).isLt),
                Option.getD_some, hoa_v (G.tail e0),
                if_pos rfl, Finset.card_insert_of_notMem (by simp [hnot])]
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => hv (Fin.ext h)),
                ← List.getD_eq_getElem?_getD, hoa_v v, if_neg hv]
          · intro v
            rw [hEp_ins, Finset.filter_insert]
            by_cases hv : G.head e0 = v
            · subst hv
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hia.symm ▸ (G.head e0).isLt),
                Option.getD_some, hia_v (G.head e0),
                if_pos rfl, Finset.card_insert_of_notMem (by simp [hnot])]
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => hv (Fin.ext h)),
                ← List.getD_eq_getElem?_getD, hia_v v, if_neg hv]
        · rw [if_neg hmem]
          have hEp_eq : Ep (idx + 1) = Ep idx := by
            ext e; simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨?_, h2, h3⟩
              by_cases he : e.val = idx
              · exfalso; apply hmem
                have hEq : e = e0 := Fin.ext he
                rw [hEq] at h2 h3
                exact ⟨h2, h3⟩
              · omega
            · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
          rw [← hEp_eq] at hcnt hfl_v hoa_v hia_v
          exact ih (idx + 1) cnt fl oa ia (by omega) hfl hoa hia hcnt hfl_v hoa_v hia_v
    have h0 := hpass0 m 0 0 (List.replicate m 0) (List.replicate n 0) (List.replicate n 0)
      (by omega) (by simp) (by simp) (by simp) (by simp [Ep])
      (fun e => by simp [Ep]) (fun v => by simp [Ep]) (fun v => by simp [Ep])
    set s0 := Countdown.run edgeInitFlag edgeInitStep m
      ((m, 0, 0), raw, bfsF.1, bfsB.1, List.replicate m 0, List.replicate n 0, List.replicate n 0)
    -- Queue index helper for `bfsF` and `bfsB`
    let qF (t : ℕ) (ht : t < bfsF.2.2.2) : Fin n := ⟨bfsF.2.1.getD t 0, hF.queue_lt t ht⟩
    let qB (t : ℕ) (ht : t < bfsB.2.2.2) : Fin n := ⟨bfsB.2.1.getD t 0, hB.queue_lt t ht⟩
    -- Pass 1 invariant (`j = bfsF.2.2.2 - 1` down to `0`)
    have hpass1 : ∀ (j : ℕ) (hj : j < bfsF.2.2.2) (fl oa : List ℕ),
        fl.length = m → oa.length = n →
        (∀ e : Fin m, (e ∈ E → 1 ≤ fl.getD e.val 0 ∧ fl.getD e.val 0 ≤ m + 1) ∧
          (e ∉ E → fl.getD e.val 0 = 0)) →
        (∀ e : Fin m, e ∈ E → (∃ t, ∃ (ht : t ≤ j), G.head e = qF t (by omega)) → fl.getD e.val 0 = 1) →
        (∑ t ∈ Finset.range (j + 1), oa.getD (bfsF.2.1.getD t 0) 0) = E.card →
        (∀ t (ht : t ≤ j), 0 < oa.getD (bfsF.2.1.getD t 0) 0 → B (qF t (by omega))) →
        (∀ v : Fin n,
          G.inflow (fun e => (fl.getD e.val 0 : ℤ)) v =
            ((E.filter fun e => G.head e = v).card : ℤ) -
            if ∃ t ≤ j, bfsF.2.1.getD t 0 = v.val then (oa.getD v.val 0 : ℤ) else 0) →
        let fin := Countdown.run treePushFlag treePushStep j
          ((j, 2 * m + 2, 1), raw, bfsF.2.1, bfsF.2.2.1, fl, oa)
        fin.2.2.2.2.1.length = m ∧
        (∀ e : Fin m, (e ∈ E → 1 ≤ fin.2.2.2.2.1.getD e.val 0 ∧ fin.2.2.2.2.1.getD e.val 0 ≤ m + 1) ∧
          (e ∉ E → fin.2.2.2.2.1.getD e.val 0 = 0)) ∧
        (∀ v : Fin n,
          G.inflow (fun e => (fin.2.2.2.2.1.getD e.val 0 : ℤ)) v =
            ((E.filter fun e => G.head e = v).card : ℤ) -
            if v = src then (E.card : ℤ) else 0) := by
      intro j
      induction j with
      | zero =>
        intro hj fl oa hfl hoa hfb _ hsum _ hin
        simp only [Countdown.run]
        refine ⟨hfl, hfb, fun v => ?_⟩
        rw [hin v]
        congr 1
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, hF.queue_zero] at hsum
        have hiff : (∃ t ≤ 0, bfsF.2.1.getD t 0 = v.val) ↔ v = src := by
          constructor
          · rintro ⟨t, ht, hqt⟩
            have : t = 0 := by omega
            subst this; rw [hF.queue_zero] at hqt; exact Fin.ext hqt.symm
          · rintro rfl; exact ⟨0, le_rfl, hF.queue_zero⟩
        split_ifs with h1 h2 h2
        · rw [hiff.mp h1, hsum]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      | succ j ih =>
        intro hj fl oa hfl hoa hfb hfl1 hsum hB_oa hin
        simp only [Countdown.run, treePushFlag, if_true]
        unfold treePushStep; dsimp only
        set vVal := bfsF.2.1.getD (j + 1) 0
        let vFin : Fin n := qF (j + 1) hj
        set c := oa.getD vVal 0
        have hsum_split : (∑ t ∈ Finset.range (j + 1 + 1), oa.getD (bfsF.2.1.getD t 0) 0) =
            (∑ t ∈ Finset.range (j + 1), oa.getD (bfsF.2.1.getD t 0) 0) + c := by
          rw [Finset.sum_range_succ]
        by_cases hc0 : c = 0
        · rw [if_pos hc0]
          refine ih (by omega) fl oa hfl hoa hfb
            (fun e he ⟨t, ht, hht⟩ => hfl1 e he ⟨t, by omega, hht⟩)
            (by omega)
            (fun t ht hpos => hB_oa t (by omega) hpos)
            (fun v => ?_)
          rw [hin v]
          congr 1
          by_cases hv : v = vFin
          · subst hv
            have h1 : ∃ t ≤ j + 1, bfsF.2.1.getD t 0 = vFin.val := ⟨j + 1, le_rfl, rfl⟩
            have h2 : ¬ ∃ t ≤ j, bfsF.2.1.getD t 0 = vFin.val := by
              rintro ⟨t, ht, hqt⟩
              have := hF.queue_inj t (j + 1) (by omega) hj hqt; omega
            rw [if_pos h1, if_neg h2]; exact_mod_cast hc0
          · have hiff : (∃ t ≤ j + 1, bfsF.2.1.getD t 0 = v.val) ↔
                (∃ t ≤ j, bfsF.2.1.getD t 0 = v.val) := by
              constructor
              · rintro ⟨t, ht, hqt⟩
                by_cases hteq : t = j + 1
                · subst hteq; exact absurd (Fin.ext hqt.symm) hv
                · exact ⟨t, by omega, hqt⟩
              · rintro ⟨t, ht, hqt⟩; exact ⟨t, by omega, hqt⟩
            simp only [hiff]
        · rw [if_neg hc0]
          have hc_pos : 0 < c := by omega
          have hvB : B vFin := hB_oa (j + 1) le_rfl hc_pos
          obtain ⟨e0, he0_par, he0_head, j', hj'lt, he0_tail⟩ := hF.parent_tree (j + 1) (by omega) hj
          let uFin : Fin n := qF j' (by omega)
          have hu_eq : G.tail e0 = uFin := Fin.ext he0_tail
          have hv_eq : G.head e0 = vFin := Fin.ext he0_head
          have huR : R uFin := hF.queue_vis j' (by omega)
          have huB : B uFin := by rw [← hu_eq]; exact hB.closed e0 (hv_eq ▸ hvB)
          have he0_E : e0 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq ▸ huR, hv_eq ▸ hvB⟩
          have hfl_e0 : fl.getD e0.val 0 = 1 := hfl1 e0 he0_E ⟨j + 1, le_rfl, hv_eq⟩
          have hc_le : oa.getD uFin.val 0 + c ≤ E.card := by
            have hj'_mem : j' ∈ Finset.range (j + 1) := Finset.mem_range.mpr hj'lt
            have hle1 : oa.getD uFin.val 0 ≤ ∑ t ∈ Finset.range (j + 1), oa.getD (bfsF.2.1.getD t 0) 0 :=
              Finset.single_le_sum (f := fun t => oa.getD (bfsF.2.1.getD t 0) 0)
                (fun _ _ => Nat.zero_le _) hj'_mem
            omega
          have hf_cap : ¬ (2 * m + 2 < fl.getD e0.val 0 + c) := by omega
          have ha_cap : ¬ (2 * m + 2 < oa.getD uFin.val 0 + c) := by omega
          have hp_eq : raw.getD (9 + 4 * bfsF.2.2.1.getD vVal 0 + 1) 0 = uFin.val := by
            rw [he0_par, htail e0, hu_eq]
          rw [he0_par, htail e0, hu_eq, if_neg hf_cap, if_neg ha_cap]
          have hfl_fn : (fun e : Fin m => ((fl.set e0.val (fl.getD e0.val 0 + c)).getD e.val 0 : ℤ)) =
              fun e => if e = e0 then (fl.getD e.val 0 : ℤ) + (c : ℤ) else (fl.getD e.val 0 : ℤ) := by
            funext e
            by_cases he : e = e0
            · subst e
              rw [if_pos rfl, List.getD_eq_getElem?_getD,
                List.getElem?_set_self (hfl.symm ▸ e0.isLt), Option.getD_some]
              push_cast; rfl
            · rw [if_neg he, List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => he (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD]
          refine ih (by omega) _ _ (by simp [hfl]) (by simp [hoa]) ?_ ?_ ?_ ?_ ?_
          · intro e
            by_cases he : e = e0
            · subst e
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hfl.symm ▸ e0.isLt),
                Option.getD_some]
              exact ⟨fun _ => ⟨by omega, by omega⟩, fun hnot => absurd he0_E hnot⟩
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => he (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD]
              exact hfb e
          · intro e he ⟨t, ht, hht⟩
            have hne_e : e ≠ e0 := by
              intro hEq; subst hEq
              rw [hv_eq] at hht
              have := hF.queue_inj t (j + 1) (by omega) hj (congrArg Fin.val hht).symm
              omega
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (fun h => hne_e (Fin.ext h.symm)),
              ← List.getD_eq_getElem?_getD]
            exact hfl1 e he ⟨t, by omega, hht⟩
          · -- Sum of `oa'` over `t ≤ j` equals `E.card`
            have hj'_mem : j' ∈ Finset.range (j + 1) := Finset.mem_range.mpr hj'lt
            rw [← Finset.add_sum_erase _ _ hj'_mem]
            have hu_new : (oa.set uFin.val (oa.getD uFin.val 0 + c)).getD (bfsF.2.1.getD j' 0) 0 =
                oa.getD uFin.val 0 + c := by
              change (oa.set uFin.val (oa.getD uFin.val 0 + c)).getD uFin.val 0 = _
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hoa.symm ▸ uFin.isLt),
                Option.getD_some]
            rw [hu_new]
            have hrest : ∑ t ∈ (Finset.range (j + 1)).erase j',
                (oa.set uFin.val (oa.getD uFin.val 0 + c)).getD (bfsF.2.1.getD t 0) 0 =
                ∑ t ∈ (Finset.range (j + 1)).erase j', oa.getD (bfsF.2.1.getD t 0) 0 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne_t : t ≠ j' := (Finset.mem_erase.mp ht).1
              have ht_lt : t < j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
              have hne_v : uFin.val ≠ bfsF.2.1.getD t 0 := fun hEq =>
                hne_t (hF.queue_inj t j' (by omega) (by omega) hEq.symm)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_v,
                ← List.getD_eq_getElem?_getD]
            rw [hrest]
            have hbase := Finset.add_sum_erase (Finset.range (j + 1))
              (fun t => oa.getD (bfsF.2.1.getD t 0) 0) hj'_mem
            change oa.getD uFin.val 0 + ∑ t ∈ (Finset.range (j + 1)).erase j',
              oa.getD (bfsF.2.1.getD t 0) 0 = _ at hbase
            omega
          · intro t ht hpos
            by_cases htu : qF t (by omega) = uFin
            · rw [htu]; exact huB
            · have hne_u : uFin.val ≠ bfsF.2.1.getD t 0 := fun hEq => htu (Fin.ext hEq.symm)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_u,
                ← List.getD_eq_getElem?_getD] at hpos
              exact hB_oa t (by omega) hpos
          · intro v
            rw [hfl_fn, inflow_add_edge, hin v, hu_eq, hv_eq]
            have hu_ne_v : uFin ≠ vFin := fun hEq => by
              have := hF.queue_inj j' (j + 1) (by omega) hj (congrArg Fin.val hEq); omega
            by_cases hv : v = vFin
            · subst hv
              have h1 : ∃ t ≤ j + 1, bfsF.2.1.getD t 0 = vFin.val := ⟨j + 1, le_rfl, rfl⟩
              have h2 : ¬ ∃ t ≤ j, bfsF.2.1.getD t 0 = vFin.val := by
                rintro ⟨t, ht, hqt⟩
                have := hF.queue_inj t (j + 1) (by omega) hj hqt; omega
              rw [if_pos h1, if_neg h2, if_pos rfl, if_neg hu_ne_v]
              ring
            · by_cases hu : v = uFin
              · subst hu
                have h1 : ∃ t ≤ j + 1, bfsF.2.1.getD t 0 = uFin.val := ⟨j', by omega, rfl⟩
                have h2 : ∃ t ≤ j, bfsF.2.1.getD t 0 = uFin.val := ⟨j', by omega, rfl⟩
                have hoa_u : (oa.set uFin.val (oa.getD uFin.val 0 + c)).getD uFin.val 0 =
                    oa.getD uFin.val 0 + c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hoa.symm ▸ uFin.isLt),
                    Option.getD_some]
                rw [if_pos h1, if_pos h2, if_neg hu_ne_v.symm, if_pos rfl, hoa_u]
                push_cast; ring
              · have hiff : (∃ t ≤ j + 1, bfsF.2.1.getD t 0 = v.val) ↔
                    (∃ t ≤ j, bfsF.2.1.getD t 0 = v.val) := by
                  constructor
                  · rintro ⟨t, ht, hqt⟩
                    by_cases hteq : t = j + 1
                    · subst hteq; exact absurd (Fin.ext hqt.symm) hv
                    · exact ⟨t, by omega, hqt⟩
                  · rintro ⟨t, ht, hqt⟩; exact ⟨t, by omega, hqt⟩
                have hne_u : uFin.val ≠ v.val := fun hEq => hu (Fin.ext hEq.symm)
                have hoa_v : (oa.set uFin.val (oa.getD uFin.val 0 + c)).getD v.val 0 = oa.getD v.val 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_u,
                    ← List.getD_eq_getElem?_getD]
                rw [if_neg (Ne.symm hv), if_neg (Ne.symm hu), hoa_v]
                simp only [hiff]
                ring
    -- Apply Pass 1 at `j = bfsF.2.2.2 - 1`
    have h1 := hpass1 (bfsF.2.2.2 - 1) (by have := hF.qTail_pos; omega)
      s0.2.2.2.2.1 s0.2.2.2.2.2.1 h0.2.1 h0.2.2.1
      (fun e => by
        rw [h0.2.2.2.2.1 e]; split_ifs with he
        · exact ⟨fun _ => ⟨le_rfl, by omega⟩, fun h => absurd he h⟩
        · exact ⟨fun h => absurd h he, fun _ => rfl⟩)
      (fun e he _ => by rw [h0.2.2.2.2.1 e, if_pos he])
      (by
        have hlenF : bfsF.2.2.2 - 1 + 1 = bfsF.2.2.2 := by have := hF.qTail_pos; omega
        rw [hlenF]
        have hbij : ∑ t ∈ Finset.range bfsF.2.2.2, s0.2.2.2.2.2.1.getD (bfsF.2.1.getD t 0) 0 =
            ∑ v : Fin n, (E.filter fun e => G.tail e = v).card := by
          have hsub : ∑ t ∈ Finset.range bfsF.2.2.2, s0.2.2.2.2.2.1.getD (bfsF.2.1.getD t 0) 0 =
              ∑ v ∈ Finset.univ.filter R, (E.filter fun e => G.tail e = v).card := by
            refine Finset.sum_bij (fun t ht => ⟨bfsF.2.1.getD t 0, hF.queue_lt t (Finset.mem_range.mp ht)⟩)
              ?_ ?_ ?_ ?_
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R]
              exact hF.queue_vis t (Finset.mem_range.mp ht)
            · intro t1 ht1 t2 ht2 heq
              exact hF.queue_inj t1 t2 (Finset.mem_range.mp ht1) (Finset.mem_range.mp ht2)
                (congrArg Fin.val heq)
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hv
              obtain ⟨t, ht, hqt⟩ := hF.vis_in_queue v hv
              exact ⟨t, Finset.mem_range.mpr ht, Fin.ext hqt⟩
            · intro t ht
              exact h0.2.2.2.2.2.1 ⟨bfsF.2.1.getD t 0, hF.queue_lt t (Finset.mem_range.mp ht)⟩
          rw [hsub]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he htv
          apply hnot
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, htv ▸ (Finset.mem_filter.mp he).2.1⟩
        rw [hbij, ← Finset.card_biUnion]
        · congr 1; ext e; simp
        · intro u1 _ u2 _ hne'
          rw [Function.onFun, Finset.disjoint_left]
          intro e h1 h2
          exact hne' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      (fun t ht hpos => by
        have ht' : t < bfsF.2.2.2 := by have := hF.qTail_pos; omega
        rw [h0.2.2.2.2.2.1 (qF t ht')] at hpos
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at he
        have heB : B (G.head e) := (Finset.mem_filter.mp he.1).2.2
        exact he.2 ▸ hB.closed e heB)
      (fun v => by
        have hfl_eq : (fun e : Fin m => (s0.2.2.2.2.1.getD e.val 0 : ℤ)) =
            fun e => if e ∈ E then 1 else 0 := by
          funext e; rw [h0.2.2.2.2.1 e]; split_ifs <;> rfl
        rw [hfl_eq]
        unfold Digraph.inflow
        rw [Finset.sum_sub_distrib]
        have hhead_sum : ∑ e : Fin m, (if G.head e = v then (if e ∈ E then (1 : ℤ) else 0) else 0) =
            ((E.filter fun e => G.head e = v).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          have h1 : (∑ x ∈ E, ((if G.head x = v then 1 else 0 : ℕ) : ℤ)) =
              ∑ x ∈ Finset.univ, if x ∈ E then (if G.head x = v then (1 : ℤ) else 0) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          rw [h1]
          refine Finset.sum_congr rfl fun e _ => by
            by_cases he : e ∈ E <;> by_cases hh : G.head e = v <;> simp [he, hh]
        have htail_sum : ∑ e : Fin m, (if G.tail e = v then (if e ∈ E then (1 : ℤ) else 0) else 0) =
            ((E.filter fun e => G.tail e = v).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          have h1 : (∑ x ∈ E, ((if G.tail x = v then 1 else 0 : ℕ) : ℤ)) =
              ∑ x ∈ Finset.univ, if x ∈ E then (if G.tail x = v then (1 : ℤ) else 0) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
          rw [h1]
          refine Finset.sum_congr rfl fun e _ => by
            by_cases he : e ∈ E <;> by_cases hh : G.tail e = v <;> simp [he, hh]
        rw [hhead_sum, htail_sum]
        congr 1
        by_cases hvR : R v
        · obtain ⟨t, ht, hqt⟩ := hF.vis_in_queue v hvR
          have hex : ∃ t ≤ bfsF.2.2.2 - 1, bfsF.2.1.getD t 0 = v.val := ⟨t, by omega, hqt⟩
          rw [if_pos hex, h0.2.2.2.2.2.1 v]
        · have hnex : ¬ ∃ t ≤ bfsF.2.2.2 - 1, bfsF.2.1.getD t 0 = v.val := by
            rintro ⟨t, ht, hqt⟩
            have := hF.queue_vis t (by have := hF.qTail_pos; omega)
            rw [hqt] at this; exact hvR this
          rw [if_neg hnex]
          have h0c : (E.filter fun e => G.tail e = v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he htv; exact hvR (htv ▸ (Finset.mem_filter.mp he).2.1)
          rw [h0c]; rfl)
    set s1 := Countdown.run treePushFlag treePushStep (bfsF.2.2.2 - 1)
      ((bfsF.2.2.2 - 1, 2 * m + 2, 1), raw, bfsF.2.1, bfsF.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1)
    -- Pass 2 invariant (`j = bfsB.2.2.2 - 1` down to `0`)
    have hpass2 : ∀ (j : ℕ) (hj : j < bfsB.2.2.2) (fl ia : List ℕ),
        fl.length = m → ia.length = n →
        (∀ e : Fin m, (e ∈ E → 1 ≤ fl.getD e.val 0 ∧ fl.getD e.val 0 ≤ 2 * m + 1) ∧
          (e ∉ E → fl.getD e.val 0 = 0)) →
        (∀ e : Fin m, e ∈ E → (∃ t, ∃ (ht : t ≤ j), G.tail e = qB t (by omega)) → fl.getD e.val 0 ≤ m + 1) →
        (∑ t ∈ Finset.range (j + 1), ia.getD (bfsB.2.1.getD t 0) 0) = E.card →
        (∀ t (ht : t ≤ j), 0 < ia.getD (bfsB.2.1.getD t 0) 0 → R (qB t (by omega))) →
        (∀ v : Fin n,
          G.inflow (fun e => (fl.getD e.val 0 : ℤ)) v =
            (if ∃ t ≤ j, bfsB.2.1.getD t 0 = v.val then (ia.getD v.val 0 : ℤ) else 0) -
            if v = src then (E.card : ℤ) else 0) →
        let fin := Countdown.run treePushFlag treePushStep j
          ((j, 2 * m + 2, 2), raw, bfsB.2.1, bfsB.2.2.1, fl, ia)
        fin.2.2.2.2.1.length = m ∧
        (∀ e : Fin m, (e ∈ E → 1 ≤ fin.2.2.2.2.1.getD e.val 0 ∧ fin.2.2.2.2.1.getD e.val 0 ≤ 2 * m + 1) ∧
          (e ∉ E → fin.2.2.2.2.1.getD e.val 0 = 0)) ∧
        (∀ v : Fin n,
          G.inflow (fun e => (fin.2.2.2.2.1.getD e.val 0 : ℤ)) v =
            (if v = sink then (E.card : ℤ) else 0) -
            if v = src then (E.card : ℤ) else 0) := by
      intro j
      induction j with
      | zero =>
        intro hj fl ia hfl hia hfb _ hsum _ hin
        simp only [Countdown.run]
        refine ⟨hfl, hfb, fun v => ?_⟩
        rw [hin v]
        congr 1
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, hB.queue_zero] at hsum
        have hiff : (∃ t ≤ 0, bfsB.2.1.getD t 0 = v.val) ↔ v = sink := by
          constructor
          · rintro ⟨t, ht, hqt⟩
            have : t = 0 := by omega
            subst this; rw [hB.queue_zero] at hqt; exact Fin.ext hqt.symm
          · rintro rfl; exact ⟨0, le_rfl, hB.queue_zero⟩
        split_ifs with h1 h2 h2
        · rw [hiff.mp h1, hsum]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      | succ j ih =>
        intro hj fl ia hfl hia hfb hfl1 hsum hR_ia hin
        simp only [Countdown.run, treePushFlag, if_true]
        unfold treePushStep; dsimp only
        set vVal := bfsB.2.1.getD (j + 1) 0
        let vFin : Fin n := qB (j + 1) hj
        set c := ia.getD vVal 0
        have hsum_split : (∑ t ∈ Finset.range (j + 1 + 1), ia.getD (bfsB.2.1.getD t 0) 0) =
            (∑ t ∈ Finset.range (j + 1), ia.getD (bfsB.2.1.getD t 0) 0) + c := by
          rw [Finset.sum_range_succ]
        by_cases hc0 : c = 0
        · rw [if_pos hc0]
          refine ih (by omega) fl ia hfl hia hfb
            (fun e he ⟨t, ht, hht⟩ => hfl1 e he ⟨t, by omega, hht⟩)
            (by omega)
            (fun t ht hpos => hR_ia t (by omega) hpos)
            (fun v => ?_)
          rw [hin v]
          congr 1
          by_cases hv : v = vFin
          · subst hv
            have h1 : ∃ t ≤ j + 1, bfsB.2.1.getD t 0 = vFin.val := ⟨j + 1, le_rfl, rfl⟩
            have h2 : ¬ ∃ t ≤ j, bfsB.2.1.getD t 0 = vFin.val := by
              rintro ⟨t, ht, hqt⟩
              have := hB.queue_inj t (j + 1) (by omega) hj hqt; omega
            rw [if_pos h1, if_neg h2]; exact_mod_cast hc0
          · have hiff : (∃ t ≤ j + 1, bfsB.2.1.getD t 0 = v.val) ↔
                (∃ t ≤ j, bfsB.2.1.getD t 0 = v.val) := by
              constructor
              · rintro ⟨t, ht, hqt⟩
                by_cases hteq : t = j + 1
                · subst hteq; exact absurd (Fin.ext hqt.symm) hv
                · exact ⟨t, by omega, hqt⟩
              · rintro ⟨t, ht, hqt⟩; exact ⟨t, by omega, hqt⟩
            simp only [hiff]
        · rw [if_neg hc0]
          have hc_pos : 0 < c := by omega
          have hvR : R vFin := hR_ia (j + 1) le_rfl hc_pos
          obtain ⟨e0, he0_par, he0_tail, j', hj'lt, he0_head⟩ := hB.parent_tree (j + 1) (by omega) hj
          let wFin : Fin n := qB j' (by omega)
          have hw_eq : G.head e0 = wFin := Fin.ext he0_head
          have hv_eq : G.tail e0 = vFin := Fin.ext he0_tail
          have hwB : B wFin := hB.queue_vis j' (by omega)
          have hwR : R wFin := by rw [← hw_eq]; exact hF.closed e0 (hv_eq ▸ hvR)
          have he0_E : e0 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq ▸ hvR, hw_eq ▸ hwB⟩
          have hfl_e0 : fl.getD e0.val 0 ≤ m + 1 := hfl1 e0 he0_E ⟨j + 1, le_rfl, hv_eq⟩
          have hfl_e0_ge : 1 ≤ fl.getD e0.val 0 := (hfb e0).1 he0_E |>.1
          have hc_le : ia.getD wFin.val 0 + c ≤ E.card := by
            have hj'_mem : j' ∈ Finset.range (j + 1) := Finset.mem_range.mpr hj'lt
            have hle1 : ia.getD wFin.val 0 ≤ ∑ t ∈ Finset.range (j + 1), ia.getD (bfsB.2.1.getD t 0) 0 :=
              Finset.single_le_sum (f := fun t => ia.getD (bfsB.2.1.getD t 0) 0)
                (fun _ _ => Nat.zero_le _) hj'_mem
            omega
          have hf_cap : ¬ (2 * m + 2 < fl.getD e0.val 0 + c) := by omega
          have ha_cap : ¬ (2 * m + 2 < ia.getD wFin.val 0 + c) := by omega
          rw [he0_par, hhead e0, hw_eq, if_neg hf_cap, if_neg ha_cap]
          have hfl_fn : (fun e : Fin m => ((fl.set e0.val (fl.getD e0.val 0 + c)).getD e.val 0 : ℤ)) =
              fun e => if e = e0 then (fl.getD e.val 0 : ℤ) + (c : ℤ) else (fl.getD e.val 0 : ℤ) := by
            funext e
            by_cases he : e = e0
            · subst e
              rw [if_pos rfl, List.getD_eq_getElem?_getD,
                List.getElem?_set_self (hfl.symm ▸ e0.isLt), Option.getD_some]
              push_cast; rfl
            · rw [if_neg he, List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => he (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD]
          refine ih (by omega) _ _ (by simp [hfl]) (by simp [hia]) ?_ ?_ ?_ ?_ ?_
          · intro e
            by_cases he : e = e0
            · subst e
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hfl.symm ▸ e0.isLt),
                Option.getD_some]
              exact ⟨fun _ => ⟨by omega, by omega⟩, fun hnot => absurd he0_E hnot⟩
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (fun h => he (Fin.ext h.symm)),
                ← List.getD_eq_getElem?_getD]
              exact hfb e
          · intro e he ⟨t, ht, hht⟩
            have hne_e : e ≠ e0 := by
              intro hEq; subst hEq
              rw [hv_eq] at hht
              have := hB.queue_inj t (j + 1) (by omega) hj (congrArg Fin.val hht).symm
              omega
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (fun h => hne_e (Fin.ext h.symm)),
              ← List.getD_eq_getElem?_getD]
            exact hfl1 e he ⟨t, by omega, hht⟩
          · have hj'_mem : j' ∈ Finset.range (j + 1) := Finset.mem_range.mpr hj'lt
            rw [← Finset.add_sum_erase _ _ hj'_mem]
            have hw_new : (ia.set wFin.val (ia.getD wFin.val 0 + c)).getD (bfsB.2.1.getD j' 0) 0 =
                ia.getD wFin.val 0 + c := by
              change (ia.set wFin.val (ia.getD wFin.val 0 + c)).getD wFin.val 0 = _
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hia.symm ▸ wFin.isLt),
                Option.getD_some]
            rw [hw_new]
            have hrest : ∑ t ∈ (Finset.range (j + 1)).erase j',
                (ia.set wFin.val (ia.getD wFin.val 0 + c)).getD (bfsB.2.1.getD t 0) 0 =
                ∑ t ∈ (Finset.range (j + 1)).erase j', ia.getD (bfsB.2.1.getD t 0) 0 := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have hne_t : t ≠ j' := (Finset.mem_erase.mp ht).1
              have ht_lt : t < j + 1 := Finset.mem_range.mp (Finset.mem_erase.mp ht).2
              have hne_w : wFin.val ≠ bfsB.2.1.getD t 0 := fun hEq =>
                hne_t (hB.queue_inj t j' (by omega) (by omega) hEq.symm)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_w,
                ← List.getD_eq_getElem?_getD]
            rw [hrest]
            have hbase := Finset.add_sum_erase (Finset.range (j + 1))
              (fun t => ia.getD (bfsB.2.1.getD t 0) 0) hj'_mem
            change ia.getD wFin.val 0 + ∑ t ∈ (Finset.range (j + 1)).erase j',
              ia.getD (bfsB.2.1.getD t 0) 0 = _ at hbase
            omega
          · intro t ht hpos
            by_cases htw : qB t (by omega) = wFin
            · rw [htw]; exact hwR
            · have hne_w : wFin.val ≠ bfsB.2.1.getD t 0 := fun hEq => htw (Fin.ext hEq.symm)
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_w,
                ← List.getD_eq_getElem?_getD] at hpos
              exact hR_ia t (by omega) hpos
          · intro v
            rw [hfl_fn, inflow_add_edge, hin v, hw_eq, hv_eq]
            have hw_ne_v : wFin ≠ vFin := fun hEq => by
              have := hB.queue_inj j' (j + 1) (by omega) hj (congrArg Fin.val hEq); omega
            by_cases hv : v = vFin
            · subst hv
              have h1 : ∃ t ≤ j + 1, bfsB.2.1.getD t 0 = vFin.val := ⟨j + 1, le_rfl, rfl⟩
              have h2 : ¬ ∃ t ≤ j, bfsB.2.1.getD t 0 = vFin.val := by
                rintro ⟨t, ht, hqt⟩
                have := hB.queue_inj t (j + 1) (by omega) hj hqt; omega
              rw [if_pos h1, if_neg h2, if_neg hw_ne_v, if_pos rfl]
              ring
            · by_cases hw : v = wFin
              · subst hw
                have h1 : ∃ t ≤ j + 1, bfsB.2.1.getD t 0 = wFin.val := ⟨j', by omega, rfl⟩
                have h2 : ∃ t ≤ j, bfsB.2.1.getD t 0 = wFin.val := ⟨j', by omega, rfl⟩
                have hia_w : (ia.set wFin.val (ia.getD wFin.val 0 + c)).getD wFin.val 0 =
                    ia.getD wFin.val 0 + c := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (hia.symm ▸ wFin.isLt),
                    Option.getD_some]
                rw [if_pos h1, if_pos h2, if_pos rfl, if_neg hw_ne_v.symm, hia_w]
                push_cast; ring
              · have hiff : (∃ t ≤ j + 1, bfsB.2.1.getD t 0 = v.val) ↔
                    (∃ t ≤ j, bfsB.2.1.getD t 0 = v.val) := by
                  constructor
                  · rintro ⟨t, ht, hqt⟩
                    by_cases hteq : t = j + 1
                    · subst hteq; exact absurd (Fin.ext hqt.symm) hv
                    · exact ⟨t, by omega, hqt⟩
                  · rintro ⟨t, ht, hqt⟩; exact ⟨t, by omega, hqt⟩
                have hne_w : wFin.val ≠ v.val := fun hEq => hw (Fin.ext hEq.symm)
                have hia_v : (ia.set wFin.val (ia.getD wFin.val 0 + c)).getD v.val 0 = ia.getD v.val 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_w,
                    ← List.getD_eq_getElem?_getD]
                rw [if_neg (Ne.symm hw), if_neg (Ne.symm hv), hia_v]
                simp only [hiff]
                ring
    -- Apply Pass 2 at `j = bfsB.2.2.2 - 1`
    have h2 := hpass2 (bfsB.2.2.2 - 1) (by have := hB.qTail_pos; omega)
      s1.2.2.2.2.1 s0.2.2.2.2.2.2 h1.1 h0.2.2.2.1
      (fun e => ⟨fun he => ⟨(h1.2.1 e).1 he |>.1, by have := (h1.2.1 e).1 he |>.2; omega⟩,
        (h1.2.1 e).2⟩)
      (fun e he _ => (h1.2.1 e).1 he |>.2)
      (by
        have hlenB : bfsB.2.2.2 - 1 + 1 = bfsB.2.2.2 := by have := hB.qTail_pos; omega
        rw [hlenB]
        have hbij : ∑ t ∈ Finset.range bfsB.2.2.2, s0.2.2.2.2.2.2.getD (bfsB.2.1.getD t 0) 0 =
            ∑ v : Fin n, (E.filter fun e => G.head e = v).card := by
          have hsub : ∑ t ∈ Finset.range bfsB.2.2.2, s0.2.2.2.2.2.2.getD (bfsB.2.1.getD t 0) 0 =
              ∑ v ∈ Finset.univ.filter B, (E.filter fun e => G.head e = v).card := by
            refine Finset.sum_bij (fun t ht => ⟨bfsB.2.1.getD t 0, hB.queue_lt t (Finset.mem_range.mp ht)⟩)
              ?_ ?_ ?_ ?_
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
              exact hB.queue_vis t (Finset.mem_range.mp ht)
            · intro t1 ht1 t2 ht2 heq
              exact hB.queue_inj t1 t2 (Finset.mem_range.mp ht1) (Finset.mem_range.mp ht2)
                (congrArg Fin.val heq)
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hv
              obtain ⟨t, ht, hqt⟩ := hB.vis_in_queue v hv
              exact ⟨t, Finset.mem_range.mpr ht, Fin.ext hqt⟩
            · intro t ht
              exact h0.2.2.2.2.2.2 ⟨bfsB.2.1.getD t 0, hB.queue_lt t (Finset.mem_range.mp ht)⟩
          rw [hsub]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hnot => ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hhv
          apply hnot
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hhv ▸ (Finset.mem_filter.mp he).2.2⟩
        rw [hbij, ← Finset.card_biUnion]
        · congr 1; ext e; simp
        · intro u1 _ u2 _ hne'
          rw [Function.onFun, Finset.disjoint_left]
          intro e h1 h2
          exact hne' ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      (fun t ht hpos => by
        have ht' : t < bfsB.2.2.2 := by have := hB.qTail_pos; omega
        rw [h0.2.2.2.2.2.2 (qB t ht')] at hpos
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at he
        have heR : R (G.tail e) := (Finset.mem_filter.mp he.1).2.1
        exact he.2 ▸ hF.closed e heR)
      (fun v => by
        rw [h1.2.2 v]
        congr 1
        by_cases hvB : B v
        · obtain ⟨t, ht, hqt⟩ := hB.vis_in_queue v hvB
          have hex : ∃ t ≤ bfsB.2.2.2 - 1, bfsB.2.1.getD t 0 = v.val := ⟨t, by omega, hqt⟩
          rw [if_pos hex, h0.2.2.2.2.2.2 v]
        · have hnex : ¬ ∃ t ≤ bfsB.2.2.2 - 1, bfsB.2.1.getD t 0 = v.val := by
            rintro ⟨t, ht, hqt⟩
            have := hB.queue_vis t (by have := hB.qTail_pos; omega)
            rw [hqt] at this; exact hvB this
          rw [if_neg hnex]
          have h0c : (E.filter fun e => G.head e = v).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e he hhv; exact hvB (hhv ▸ (Finset.mem_filter.mp he).2.2)
          rw [h0c]; rfl)
    simp only [Countdown.output, edgeInitRem, treePushRem]
    refine ⟨Or.inr rfl, h2.1, fun h => by omega, fun _ => ?_⟩
    refine ⟨R, B, hF.vis_root, hact, hB.vis_root, hF.closed, hB.closed,
      by rw [h0.1]; exact hE_ne, by rw [h0.1]; exact hE_le, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0.1]
      dsimp only
      apply congrArg Finset.card
      ext e
      change (e ∈ Finset.univ.filter fun e : Fin m => R (G.tail e) ∧ B (G.head e)) ↔
        e ∈ Finset.univ.filter fun e : Fin m =>
          0 < (Countdown.run treePushFlag treePushStep (bfsB.2.2.2 - 1)
            ((bfsB.2.2.2 - 1, 2 * m + 2, 2), raw, bfsB.2.1, bfsB.2.2.1, s1.2.2.2.2.1,
              s0.2.2.2.2.2.2)).2.2.2.2.1.getD e.val 0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one
          ((h2.2.1 e).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).1
      · intro hpos; by_contra hnot
        have hz := (h2.2.1 e).2 (fun hmem => hnot (Finset.mem_filter.mp hmem).2)
        rw [hz] at hpos
        exact Nat.lt_irrefl 0 hpos
    · intro e
      have hmem_iff : e ∈ E ↔ R (G.tail e) ∧ B (G.head e) := by simp [E]
      exact ⟨fun h => (h2.2.1 e).1 (hmem_iff.mpr h), fun h => (h2.2.1 e).2 (by rwa [hmem_iff])⟩
    · intro v hvs hvt
      rw [h2.2.2 v, if_neg hvt, if_neg hvs, sub_self]
    · rw [h2.2.2 src, if_neg hne, if_pos rfl, zero_sub, h0.1]
    · rw [h2.2.2 sink, if_pos rfl, if_neg hne.symm, sub_zero, h0.1]
  · rw [if_neg hact]
    refine ⟨Or.inl rfl, List.length_replicate, fun _ => ⟨rfl, fun e => ?_,
      ⟨R, hF.vis_root, hact, hF.closed⟩⟩, fun h => by omega⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]

/-! ## 2. Multi-commodity preprocessing (`prepAllComms`, `prepAllCommsRegion`) -/

/-- Copy `flow_i` (length `m`) into `startFlows[i * m ..]` and mark `edgeActive[e] = 1`
whenever `flow_i[e] > 0`.
State: `((rem, e, base), flow_i, startFlows, edgeActive)`. -/
private abbrev CopyFlowState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

private def copyFlowRem (s : CopyFlowState) : ℕ := s.1.1
private def copyFlowFlag (_ : CopyFlowState) : ℕ := 0

private def copyFlowStep (s : CopyFlowState) : CopyFlowState :=
  let rem := s.1.1
  let e := s.1.2.1
  let base := s.1.2.2
  let fl := s.2.1
  let sf := s.2.2.1
  let ea := s.2.2.2
  let v := fl.getD e 0
  if v = 0 then
    ((rem - 1, e + 1, base), fl, sf, ea)
  else
    ((rem - 1, e + 1, base), fl, sf.set (base + e) v, ea.set e 1)

private noncomputable def copyFlowStepRegion : VerifiedRegion copyFlowStep :=
  verified_action(copyFlowStep)

private noncomputable def copyFlowProbe : CheckedProbe (Countdown.more copyFlowRem copyFlowFlag) :=
  compile_checked_probe(Countdown.more copyFlowRem copyFlowFlag)

private def copyFlowBound :
    IterationBound (Kernel.call copyFlowStep copyFlowStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK m s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, h122, h21,
      by simpa using h221, by simpa using h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, he, hbase, hfl, hsf, hea⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hw1 : m + k ≤ m + (k + 1) := by omega
    have hw2 : m ≤ m + (k + 1) := by omega
    unfold copyFlowStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hbase, hfl,
        hsf.widen hw1, hea.widen hw1⟩
    · dsimp only
      have hv_lt : s.2.1.getD s.1.2.1 0 < m + (k + 1) := by
        rw [List.getD_eq_getElem?_getD]
        exact SizeOK.nat_iff.mp (SizeOK.rowGet (hfl.widen hw2) (SizeOK.nat_iff.mpr (by omega)))
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), hbase, hfl,
        SizeOK.rowSet (hsf.widen hw1) (SizeOK.nat_iff.mpr hv_lt),
        SizeOK.rowSet (hea.widen hw1) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, he, hbase, hfl, hsf, hea⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨he.widen (by omega), hbase.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hfl.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hsf.widen (by omega), hea.widen (by omega)⟩⟩⟩

private instance : Growth copyFlowRem := by unfold copyFlowRem; infer_instance

private noncomputable def copyFlowLoopRegion :
    VerifiedRegion (Countdown.output copyFlowRem copyFlowFlag copyFlowStep) :=
  VerifiedRegion.countdown copyFlowRem copyFlowFlag copyFlowStep copyFlowStepRegion copyFlowProbe
    (fun s _ => by unfold copyFlowRem copyFlowStep; dsimp only; split_ifs <;> rfl) copyFlowBound

/-- Outer `k`-commodity loop state:
`(scalars, graphs, accumulators)` where
- `scalars = (rem, i, A_cnt, M_keep, n, m)`
- `graphs = (raw, fwdOff, fwdAdj, bwdOff, bwdAdj)`
- `accumulators = (startFlows, edgeActive, actCommIds, actCommKept)`. -/
private abbrev AllCommsScalars := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev AllCommsGraphs := List ℕ × List ℕ × List ℕ × List ℕ × List ℕ
private abbrev AllCommsAccs := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev AllCommsState := AllCommsScalars × AllCommsGraphs × AllCommsAccs

private def allCommsRem (s : AllCommsState) : ℕ := s.1.1
private def allCommsFlag (_ : AllCommsState) : ℕ := 0

private def allCommsStep (s : AllCommsState) : AllCommsState :=
  let rem := s.1.1
  let i := s.1.2.1
  let aCnt := s.1.2.2.1
  let mKeep := s.1.2.2.2.1
  let n := s.1.2.2.2.2.1
  let m := s.1.2.2.2.2.2
  let raw := s.2.1.1
  let fwdOff := s.2.1.2.1
  let fwdAdj := s.2.1.2.2.1
  let bwdOff := s.2.1.2.2.2.1
  let bwdAdj := s.2.1.2.2.2.2
  let sf := s.2.2.1
  let ea := s.2.2.2.1
  let ids := s.2.2.2.2.1
  let kepts := s.2.2.2.2.2
  let o := 9 + 4 * m + 1 + 3 * i
  let src := raw.getD (o + 1) 0
  let sink := raw.getD (o + 2) 0
  let res := commStartFlow (raw, n, m, src, sink, fwdOff, fwdAdj, bwdOff, bwdAdj)
  if res.1 = 1 then
    let cp := Countdown.output copyFlowRem copyFlowFlag copyFlowStep ((m, 0, i * m), res.2.2, sf, ea)
    ((rem - 1, i + 1, aCnt + 1, mKeep + res.2.1, n, m), s.2.1,
      (cp.2.2.1, cp.2.2.2, ids.set aCnt i, kepts.set aCnt res.2.1))
  else
    ((rem - 1, i + 1, aCnt, mKeep, n, m), s.2.1, s.2.2)

private abbrev AcRest := AllCommsScalars × AllCommsAccs

private def acStepOpen (s : AllCommsState) : CommFlowInput × AcRest :=
  let i := s.1.2.1
  let n := s.1.2.2.2.2.1
  let m := s.1.2.2.2.2.2
  let raw := s.2.1.1
  let o := 9 + 4 * m + 1 + 3 * i
  ((raw, n, m, raw.getD (o + 1) 0, raw.getD (o + 2) 0, s.2.1.2), (s.1, s.2.2))

private abbrev AcMid := (CommFlowOutput × CommGraphs) × AcRest

private def acActTest (z : AcMid) : Prop := z.1.1.1 = 1
private instance : DecidablePred acActTest := fun z => inferInstanceAs (Decidable (z.1.1.1 = 1))
private noncomputable def acActProbe : CheckedProbe acActTest := compile_checked_probe(acActTest)

private def acInactClose (z : AcMid) : AllCommsState :=
  let sc := z.2.1
  ((sc.1 - 1, sc.2.1 + 1, sc.2.2), z.1.2, z.2.2)

private abbrev AcActRest := ℕ × AllCommsScalars × CommGraphs × List ℕ × List ℕ

private def acActPrep (z : AcMid) : CopyFlowState × AcActRest :=
  let sc := z.2.1
  let arr := z.2.2
  let i := sc.2.1
  let m := sc.2.2.2.2.2
  (((m, 0, i * m), z.1.1.2.2, arr.1, arr.2.1),
   (z.1.1.2.1, sc, z.1.2, arr.2.2.1, arr.2.2.2))

private def acActClose (z : CopyFlowState × AcActRest) : AllCommsState :=
  let cp := z.1
  let keptCnt := z.2.1
  let sc := z.2.2.1
  let gr := z.2.2.2.1
  let ids := z.2.2.2.2.1
  let kepts := z.2.2.2.2.2
  let rem := sc.1
  let i := sc.2.1
  let aCnt := sc.2.2.1
  let mKeep := sc.2.2.2.1
  let n := sc.2.2.2.2.1
  let m := sc.2.2.2.2.2
  ((rem - 1, i + 1, aCnt + 1, mKeep + keptCnt, n, m), gr,
    (cp.2.2.1, cp.2.2.2, ids.set aCnt i, kepts.set aCnt keptCnt))

private noncomputable def acActBranchRegion :
    VerifiedRegion (fun z : AcMid =>
      let sc := z.2.1
      let arr := z.2.2
      let i := sc.2.1
      let aCnt := sc.2.2.1
      let mKeep := sc.2.2.2.1
      let n := sc.2.2.2.2.1
      let m := sc.2.2.2.2.2
      let cp := Countdown.output copyFlowRem copyFlowFlag copyFlowStep
        ((m, 0, i * m), z.1.1.2.2, arr.1, arr.2.1)
      ((sc.1 - 1, i + 1, aCnt + 1, mKeep + z.1.1.2.1, n, m), z.1.2,
        (cp.2.2.1, cp.2.2.2, arr.2.2.1.set aCnt i, arr.2.2.2.set aCnt z.1.1.2.1))) :=
  (((verified_action(acActPrep)).thenDo
    (copyFlowLoopRegion.first AcActRest)).thenDo
    (verified_action(acActClose))).congr (fun _ => rfl)

private noncomputable def allCommsStepRegion : VerifiedRegion allCommsStep :=
  (((verified_action(acStepOpen)).thenDo
    (commStartFlowKeepRegion.first AcRest)).thenDo
    (VerifiedRegion.branch acActTest acActProbe acActBranchRegion
      (verified_action(acInactClose)))).congr (fun _ => rfl)

private theorem allCommsStepRegion_cost (s : AllCommsState) :
    allCommsStepRegion.plan.cost s ≤ 105 * (s.1.2.2.2.2.1 + s.1.2.2.2.2.2 + 1) + 140 := by
  set n := s.1.2.2.2.2.1
  set m := s.1.2.2.2.2.2
  have hc1 := commStartFlowKeepRegion_cost (acStepOpen s).1
  dsimp only [acStepOpen] at hc1
  dsimp only [allCommsStepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
    VerifiedRegion.branch, VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo,
    Algorithm.first, Algorithm.branchMetered, Algorithm.act, commStartFlowKeep]
  split_ifs
  · dsimp only [acActBranchRegion, VerifiedRegion.congr, VerifiedRegion.thenDo, VerifiedRegion.first,
      VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo, Algorithm.first, Algorithm.act,
      acActPrep, acActClose, copyFlowLoopRegion, VerifiedRegion.countdown, Countdown.metered,
      copyFlowRem, copyFlowStepRegion]
    have hc2 := countdown_charge_le_const_one copyFlowFlag copyFlowStep m
      ((m, 0, s.1.2.1 * m), (commStartFlow (acStepOpen s).1).2.2, s.2.2.1, s.2.2.2.1)
    dsimp only [n, m, acStepOpen] at hc1 hc2 ⊢
    omega
  · dsimp only [n, m, acStepOpen] at hc1 ⊢
    omega

private noncomputable def allCommsProbe :
    CheckedProbe (Countdown.more allCommsRem allCommsFlag) :=
  compile_checked_probe(Countdown.more allCommsRem allCommsFlag)

/-- Envelope `3 * m * (k + 1) + 3 * m + 3 * k + 4` for `allCommsLoop`. -/
private def allCommsEnv : Envelope where
  eval m i := 3 * m * (i + 1) + 3 * m + 3 * i + 4
  mono := by
    intro m₁ m₂ i₁ i₂ hm hi
    have h1 : 3 * m₁ * (i₁ + 1) ≤ 3 * m₂ * (i₂ + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) (Nat.add_le_add_right hi 1)
    omega
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf; letI := hg
    exact Growth.add (f := fun x => 3 * f x * (g x + 1) + 3 * f x + 3 * g x) (g := fun _ => 4)

private def allCommsBound :
    IterationBound (Kernel.call allCommsStep allCommsStepRegion.plan.cost) where
  cap := allCommsEnv
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2.1 ∧
      SizeOK (m * (k + 1) + 1) s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧
      SizeOK (3 * m + 3 + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h1221,
      h12221.widen (by omega), h122221, h122222, h21,
      h221.widen (by omega), by simpa using h2221, by simpa using h22221, by simpa using h22222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hi, ha, hmk, hn, hm, hgr, hsf, hea, hids, hkepts⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hav := SizeOK.nat_iff.mp ha
    have hmkv := SizeOK.nat_iff.mp hmk
    have hmv := SizeOK.nat_iff.mp hm
    have hw1 : m + k ≤ m + (k + 1) := by omega
    have hwMk : m * (k + 1) + 1 ≤ m * (k + 1 + 1) + 1 := by
      have : m * (k + 1 + 1) = m * (k + 1) + m := by ring
      omega
    have hcf := commStartFlow_uncond_bounds (acStepOpen s).1
    dsimp only [acStepOpen] at hcf
    unfold allCommsStep; dsimp only
    split_ifs
    · have hmk' : s.1.2.2.2.1 + (commStartFlow (acStepOpen s).1).2.1 < m * (k + 1 + 1) + 1 := by
        have : m * (k + 1 + 1) = m * (k + 1) + m := by ring
        have h1 : (commStartFlow (acStepOpen s).1).2.1 ≤ s.1.2.2.2.2.2 := hcf.2.1
        omega
      -- `copyFlowStep` preserves `SizeOK (3 * m + 3 + (k + 1))` on `sf` and `SizeOK (m + (k + 1))` on `ea`
      have hcp_ok : ∀ (rem e base : ℕ) (fl sf ea : List ℕ),
          (∀ v ∈ fl, v ≤ 2 * s.1.2.2.2.2.2 + 2) →
          SizeOK (3 * m + 3 + (k + 1)) sf → SizeOK (m + (k + 1)) ea →
          let fin := Countdown.run copyFlowFlag copyFlowStep rem ((rem, e, base), fl, sf, ea)
          SizeOK (3 * m + 3 + (k + 1)) fin.2.2.1 ∧ SizeOK (m + (k + 1)) fin.2.2.2 := by
        intro rem
        induction rem with
        | zero => intro _ _ _ _ _ _ h1 h2; exact ⟨h1, h2⟩
        | succ rem ih =>
          intro e base fl sf ea hflb h1 h2
          simp only [Countdown.run, copyFlowFlag, if_true]
          unfold copyFlowStep; dsimp only
          split_ifs with hv0
          · exact ih (e + 1) base fl sf ea hflb h1 h2
          · have hv_lt : fl.getD e 0 < 3 * m + 3 + (k + 1) := by
              rw [List.getD_eq_getElem?_getD]
              cases hge : fl[e]? with
              | none => simp
              | some v =>
                have hmem : v ∈ fl := List.mem_of_getElem? hge
                have := hflb v hmem
                simp; omega
            exact ih (e + 1) base fl _ _ hflb
              (SizeOK.rowSet h1 (SizeOK.nat_iff.mpr hv_lt))
              (SizeOK.rowSet h2 (SizeOK.nat_iff.mpr (by omega)))
      have hcp := hcp_ok s.1.2.2.2.2.2 0 (s.1.2.1 * s.1.2.2.2.2.2) _ s.2.2.1 s.2.2.2.1
        hcf.2.2.2 (hsf.widen (by omega)) (hea.widen hw1)
      have hcf_le : (commStartFlow (s.2.1.1, s.1.2.2.2.2.1, s.1.2.2.2.2.2,
          s.2.1.1.getD (9 + 4 * s.1.2.2.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
          s.2.1.1.getD (9 + 4 * s.1.2.2.2.2.2 + 1 + 3 * s.1.2.1 + 2) 0,
          s.2.1.2.1, s.2.1.2.2.1, s.2.1.2.2.2.1, s.2.1.2.2.2.2)).2.1 ≤ s.1.2.2.2.2.2 := hcf.2.1
      dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr hmk', hn, hm, hgr,
        hcp.1, hcp.2,
        SizeOK.rowSet (hids.widen hw1) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hkepts.widen hw1) (SizeOK.nat_iff.mpr (by omega))⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega), ha.widen hw1,
        hmk.widen hwMk, hn, hm, hgr,
        hsf.widen (by omega), hea.widen hw1, hids.widen hw1, hkepts.widen hw1⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hi, ha, hmk, hn, hm, hgr, hsf, hea, hids, hkepts⟩ := hst
    change SizeOK (3 * m * (k + 1) + 3 * m + 3 * k + 4) s
    have h1 : m + k ≤ 3 * m * (k + 1) + 3 * m + 3 * k + 4 := by omega
    have h2 : m * (k + 1) + 1 ≤ 3 * m * (k + 1) + 3 * m + 3 * k + 4 := by nlinarith
    have h3 : 3 * m + 3 + k ≤ 3 * m * (k + 1) + 3 * m + 3 * k + 4 := by omega
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen h1,
        SizeOK.pair_iff.mpr ⟨hi.widen h1,
          SizeOK.pair_iff.mpr ⟨ha.widen h1,
            SizeOK.pair_iff.mpr ⟨hmk.widen h2,
              SizeOK.pair_iff.mpr ⟨hn.widen (by omega), hm.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hgr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hsf.widen h3,
          SizeOK.pair_iff.mpr ⟨hea.widen h1,
            SizeOK.pair_iff.mpr ⟨hids.widen h1, hkepts.widen h1⟩⟩⟩⟩⟩

private instance : Growth allCommsRem := by unfold allCommsRem; infer_instance

private noncomputable def allCommsLoopRegion :
    VerifiedRegion (Countdown.output allCommsRem allCommsFlag allCommsStep) :=
  VerifiedRegion.countdown allCommsRem allCommsFlag allCommsStep allCommsStepRegion allCommsProbe
    (fun s _ => by unfold allCommsRem allCommsStep; dsimp only; split_ifs <;> rfl) allCommsBound

/-! ## 3. Compacting active edge groups and kept `(i, e)` indices -/

/-- Compact `edgeActive` (length `m`) into `(K_act, grpOfEdge, edgeOfGrp)`.
State: `((rem, e, kAct), edgeActive, grpOfEdge, edgeOfGrp)`. -/
private abbrev GrpCompactState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ × List ℕ

private def grpCompRem (s : GrpCompactState) : ℕ := s.1.1
private def grpCompFlag (_ : GrpCompactState) : ℕ := 0

private def grpCompStep (s : GrpCompactState) : GrpCompactState :=
  let rem := s.1.1
  let e := s.1.2.1
  let ka := s.1.2.2
  let ea := s.2.1
  let gOfE := s.2.2.1
  let eOfG := s.2.2.2
  if ea.getD e 0 = 1 then
    ((rem - 1, e + 1, ka + 1), ea, gOfE.set e ka, eOfG.set ka e)
  else
    ((rem - 1, e + 1, ka), ea, gOfE, eOfG)

private noncomputable def grpCompStepRegion : VerifiedRegion grpCompStep :=
  verified_action(grpCompStep)
private noncomputable def grpCompProbe : CheckedProbe (Countdown.more grpCompRem grpCompFlag) :=
  compile_checked_probe(Countdown.more grpCompRem grpCompFlag)

private def grpCompBound :
    IterationBound (Kernel.call grpCompStep grpCompStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2.1 ∧ SizeOK (m + k) s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h122, h21,
      by simpa using h221, by simpa using h222⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, he, hka, hea, hg, heg⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hkav := SizeOK.nat_iff.mp hka
    have hw1 : m + k ≤ m + (k + 1) := by omega
    unfold grpCompStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hea,
        SizeOK.rowSet (hg.widen hw1) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (heg.widen hw1) (SizeOK.nat_iff.mpr (by omega))⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hka.widen hw1, hea, hg.widen hw1, heg.widen hw1⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, he, hka, hea, hg, heg⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨he.widen (by omega), hka.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hea.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hg.widen (by omega), heg.widen (by omega)⟩⟩⟩

private instance : Growth grpCompRem := by unfold grpCompRem; infer_instance

private noncomputable def grpCompLoopRegion :
    VerifiedRegion (Countdown.output grpCompRem grpCompFlag grpCompStep) :=
  VerifiedRegion.countdown grpCompRem grpCompFlag grpCompStep grpCompStepRegion grpCompProbe
    (fun s _ => by unfold grpCompRem grpCompStep; dsimp only; split_ifs <;> rfl) grpCompBound

/-- Compact nonzero entries of `startFlows` (length `k * m`) into `keptOrigIdx` (length `M_keep`).
State: `((rem, idx, ptr), startFlows, keptOrigIdx)`. -/
private abbrev KeptCompactState := (ℕ × ℕ × ℕ) × List ℕ × List ℕ

private def keptCompRem (s : KeptCompactState) : ℕ := s.1.1
private def keptCompFlag (_ : KeptCompactState) : ℕ := 0

private def keptCompStep (s : KeptCompactState) : KeptCompactState :=
  let rem := s.1.1
  let idx := s.1.2.1
  let ptr := s.1.2.2
  let sf := s.2.1
  let koi := s.2.2
  if sf.getD idx 0 = 0 then
    ((rem - 1, idx + 1, ptr), sf, koi)
  else
    ((rem - 1, idx + 1, ptr + 1), sf, koi.set ptr idx)

private noncomputable def keptCompStepRegion : VerifiedRegion keptCompStep :=
  verified_action(keptCompStep)
private noncomputable def keptCompProbe : CheckedProbe (Countdown.more keptCompRem keptCompFlag) :=
  compile_checked_probe(Countdown.more keptCompRem keptCompFlag)

private def keptCompBound :
    IterationBound (Kernel.call keptCompStep keptCompStepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧ SizeOK (m + k) s.1.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK (m + k) s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    exact ⟨by simpa using h11, by simpa using h121, by simpa using h122, h21, by simpa using h22⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hr, hi, hp, hsf, hkoi⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hpv := SizeOK.nat_iff.mp hp
    have hw1 : m + k ≤ m + (k + 1) := by omega
    unfold keptCompStep; dsimp only
    split_ifs
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hp.widen hw1, hsf, hkoi.widen hw1⟩
    · dsimp only
      exact ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hsf,
        SizeOK.rowSet (hkoi.widen hw1) (SizeOK.nat_iff.mpr (by omega))⟩
  fits := by
    intro m k s _ hst
    obtain ⟨hr, hi, hp, hsf, hkoi⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hi.widen (by omega), hp.widen (by omega)⟩⟩,
       SizeOK.pair_iff.mpr ⟨hsf.widen (by omega), hkoi.widen (by omega)⟩⟩

private instance : Growth keptCompRem := by unfold keptCompRem; infer_instance

private noncomputable def keptCompLoopRegion :
    VerifiedRegion (Countdown.output keptCompRem keptCompFlag keptCompStep) :=
  VerifiedRegion.countdown keptCompRem keptCompFlag keptCompStep keptCompStepRegion keptCompProbe
    (fun s _ => by unfold keptCompRem keptCompStep; dsimp only; split_ifs <;> rfl) keptCompBound

/-- Complete preprocessing output for `KMultiflow`:
`((A_cnt, M_keep, K_act), (actCommIds, actCommKept, grpOfEdge, edgeOfGrp, keptOrigIdx, startFlows))`. -/
abbrev MultiPrepResult :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

/-- Full `O(k * (n + m) + 1)` preprocessing for `KMultiflow`. -/
def prepAllComms (raw : List ℕ) : MultiPrepResult :=
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  let fwd := buildCSR (raw, n, m, 1)
  let bwd := buildCSR (raw, n, m, 2)
  let sf0 := List.replicate (k * m) 0
  let ea0 := List.replicate m 0
  let ids0 := List.replicate k 0
  let kept0 := List.replicate k 0
  let stFin := Countdown.output allCommsRem allCommsFlag allCommsStep
    ((k, 0, 0, 0, n, m), (raw, fwd.1, fwd.2, bwd.1, bwd.2), (sf0, ea0, ids0, kept0))
  let aCnt := stFin.1.2.2.1
  let mKeep := stFin.1.2.2.2.1
  let sf := stFin.2.2.1
  let ea := stFin.2.2.2.1
  let ids := stFin.2.2.2.2.1
  let kepts := stFin.2.2.2.2.2
  let grpFin := Countdown.output grpCompRem grpCompFlag grpCompStep
    ((m, 0, 0), ea, List.replicate m 0, List.replicate m 0)
  let kAct := grpFin.1.2.2
  let gOfE := grpFin.2.2.1
  let eOfG := grpFin.2.2.2
  let koiFin := Countdown.output keptCompRem keptCompFlag keptCompStep
    ((k * m, 0, 0), sf, List.replicate mKeep 0)
  ((aCnt, mKeep, kAct), (ids, kepts, gOfE, eOfG, koiFin.2.2, sf))

/-- Variant of `prepAllComms` retaining `raw` for zero-aliasing composition. -/
def prepAllCommsKeep (raw : List ℕ) : MultiPrepResult × List ℕ :=
  (prepAllComms raw, raw)

private theorem allComms_raw (k : ℕ) (s : AllCommsState) :
    (Countdown.run allCommsFlag allCommsStep k s).2.1.1 = s.2.1.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h := ih (allCommsStep s)
      have h1 : (allCommsStep s).2.1.1 = s.2.1.1 := by
        unfold allCommsStep; dsimp only; split_ifs <;> rfl
      exact h.trans h1
    · rfl

private theorem keptComp_sf (k : ℕ) (s : KeptCompactState) :
    (Countdown.run keptCompFlag keptCompStep k s).2.1 = s.2.1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h := ih (keptCompStep s)
      have h1 : (keptCompStep s).2.1 = s.2.1 := by
        unfold keptCompStep; dsimp only; split_ifs <;> rfl
      exact h.trans h1
    · rfl

-- Zero-aliasing compiled region for `prepAllCommsKeep`
private def pa0 (raw : List ℕ) : List ℕ × ℕ × ℕ × ℕ :=
  (raw, raw.getD 3 0, raw.getD 4 0, 1)
private def pa1 (z : (List ℕ × List ℕ) × List ℕ) :
    (List ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) :=
  ((z.2, z.2.getD 3 0, z.2.getD 4 0, 2), z.1)
private def pa2 (z : ((List ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ)) :
    ℕ × AllCommsGraphs :=
  let raw := z.1.2
  (raw.getD 5 0 * raw.getD 4 0, (raw, z.2.1, z.2.2, z.1.1.1, z.1.1.2))
private def pa3 (z : List ℕ × AllCommsGraphs) : ℕ × (List ℕ × AllCommsGraphs) :=
  (z.2.1.getD 4 0, z)
private def pa4 (z : List ℕ × (List ℕ × AllCommsGraphs)) :
    ℕ × (List ℕ × List ℕ × AllCommsGraphs) :=
  (z.2.2.1.getD 5 0, z)
private def pa5 (z : List ℕ × (List ℕ × List ℕ × AllCommsGraphs)) :
    ℕ × (List ℕ × List ℕ × List ℕ × AllCommsGraphs) :=
  (z.2.2.2.1.getD 5 0, z)
private def pa6 (z : List ℕ × (List ℕ × List ℕ × List ℕ × AllCommsGraphs)) :
    AllCommsState × ℕ :=
  let kept0 := z.1
  let ids0 := z.2.1
  let ea0 := z.2.2.1
  let sf0 := z.2.2.2.1
  let gr := z.2.2.2.2
  let raw := gr.1
  let n := raw.getD 3 0
  let m := raw.getD 4 0
  let k := raw.getD 5 0
  (((k, 0, 0, 0, n, m), gr, (sf0, ea0, ids0, kept0)), k)
private def pa7 (z : AllCommsState × ℕ) : ℕ × (AllCommsState × ℕ) :=
  (z.1.1.2.2.2.2.2, z)
private def pa8 (z : List ℕ × (AllCommsState × ℕ)) :
    ℕ × (List ℕ × AllCommsState × ℕ) :=
  (z.2.1.1.2.2.2.2.2, z)

private abbrev PaGrpRest := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def pa9 (z : List ℕ × (List ℕ × AllCommsState × ℕ)) :
    GrpCompactState × PaGrpRest :=
  let eOfG0 := z.1
  let gOfE0 := z.2.1
  let st := z.2.2.1
  let k := z.2.2.2
  let m := st.1.2.2.2.2.2
  (((m, 0, 0), st.2.2.2.1, gOfE0, eOfG0),
   ((st.1.2.2.1, st.1.2.2.2.1, k, m), (st.2.1.1, st.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2)))

private def pa10 (z : GrpCompactState × PaGrpRest) :
    ℕ × (GrpCompactState × PaGrpRest) :=
  (z.2.1.2.1, z)

private abbrev PaKoiRest :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def pa11 (z : List ℕ × (GrpCompactState × PaGrpRest)) :
    KeptCompactState × PaKoiRest :=
  let koi0 := z.1
  let grpFin := z.2.1
  let rest := z.2.2
  let aCnt := rest.1.1
  let mKeep := rest.1.2.1
  let k := rest.1.2.2.1
  let m := rest.1.2.2.2
  let raw := rest.2.1
  let sf := rest.2.2.1
  let ids := rest.2.2.2.1
  let kepts := rest.2.2.2.2
  (((k * m, 0, 0), sf, koi0),
   ((aCnt, mKeep, grpFin.1.2.2), (raw, ids, kepts, grpFin.2.2.1, grpFin.2.2.2)))

private def pa12 (z : KeptCompactState × PaKoiRest) : MultiPrepResult × List ℕ :=
  let koiFin := z.1
  let sc := z.2.1
  let arr := z.2.2
  (((sc.1, sc.2.1, sc.2.2),
    (arr.2.1, arr.2.2.1, arr.2.2.2.1, arr.2.2.2.2, koiFin.2.2, koiFin.2.1)), arr.1)

private theorem allComms_m (k : ℕ) (s : AllCommsState) :
    (Countdown.run allCommsFlag allCommsStep k s).1.2.2.2.2.2 = s.1.2.2.2.2.2 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run]
    split_ifs
    · have h1 : (allCommsStep s).1.2.2.2.2.2 = s.1.2.2.2.2.2 := by
        unfold allCommsStep; dsimp only; split_ifs <;> rfl
      exact (ih (allCommsStep s)).trans h1
    · rfl

/-- Compiled `O(k * (n + m) + 1)` zero-aliasing region computing `prepAllCommsKeep`. -/
noncomputable def prepAllCommsKeepRegion : VerifiedRegion prepAllCommsKeep :=
  (verified_action(pa0))
    |>.thenDo buildCSRKeepRegion
    |>.thenDo (verified_action(pa1))
    |>.thenDo (buildCSRKeepRegion.first (List ℕ × List ℕ))
    |>.thenDo (verified_action(pa2))
    |>.thenDo (zerosRegion.first AllCommsGraphs)
    |>.thenDo (verified_action(pa3))
    |>.thenDo (zerosRegion.first (List ℕ × AllCommsGraphs))
    |>.thenDo (verified_action(pa4))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × AllCommsGraphs))
    |>.thenDo (verified_action(pa5))
    |>.thenDo (zerosRegion.first (List ℕ × List ℕ × List ℕ × AllCommsGraphs))
    |>.thenDo (verified_action(pa6))
    |>.thenDo (allCommsLoopRegion.first ℕ)
    |>.thenDo (verified_action(pa7))
    |>.thenDo (zerosRegion.first (AllCommsState × ℕ))
    |>.thenDo (verified_action(pa8))
    |>.thenDo (zerosRegion.first (List ℕ × AllCommsState × ℕ))
    |>.thenDo (verified_action(pa9))
    |>.thenDo (grpCompLoopRegion.first PaGrpRest)
    |>.thenDo (verified_action(pa10))
    |>.thenDo (zerosRegion.first (GrpCompactState × PaGrpRest))
    |>.thenDo (verified_action(pa11))
    |>.thenDo (keptCompLoopRegion.first PaKoiRest)
    |>.thenDo (verified_action(pa12))
    |>.congr (fun raw => by
      dsimp only [prepAllCommsKeep, prepAllComms, buildCSRKeep, pa0, pa1, pa2, pa3, pa4, pa5, pa6,
        pa7, pa8, pa9, pa10, pa11, pa12, Countdown.output, allCommsRem, grpCompRem, keptCompRem]
      have hraw := allComms_raw (raw.getD 5 0)
        ((raw.getD 5 0, 0, 0, 0, raw.getD 3 0, raw.getD 4 0),
          (raw, (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).1,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).2,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).1,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).2),
          (List.replicate (raw.getD 5 0 * raw.getD 4 0) 0, List.replicate (raw.getD 4 0) 0,
           List.replicate (raw.getD 5 0) 0, List.replicate (raw.getD 5 0) 0))
      have hm_eq := allComms_m (raw.getD 5 0)
        ((raw.getD 5 0, 0, 0, 0, raw.getD 3 0, raw.getD 4 0),
          (raw, (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).1,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).2,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).1,
           (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).2),
          (List.replicate (raw.getD 5 0 * raw.getD 4 0) 0, List.replicate (raw.getD 4 0) 0,
           List.replicate (raw.getD 5 0) 0, List.replicate (raw.getD 5 0) 0))
      rw [hraw, hm_eq]
      have hsf := keptComp_sf (raw.getD 5 0 * raw.getD 4 0)
        ((raw.getD 5 0 * raw.getD 4 0, 0, 0),
          (Countdown.run allCommsFlag allCommsStep (raw.getD 5 0)
            ((raw.getD 5 0, 0, 0, 0, raw.getD 3 0, raw.getD 4 0),
              (raw, (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).1,
               (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).2,
               (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).1,
               (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).2),
              (List.replicate (raw.getD 5 0 * raw.getD 4 0) 0, List.replicate (raw.getD 4 0) 0,
               List.replicate (raw.getD 5 0) 0, List.replicate (raw.getD 5 0) 0))).2.2.1,
          List.replicate
            (Countdown.run allCommsFlag allCommsStep (raw.getD 5 0)
              ((raw.getD 5 0, 0, 0, 0, raw.getD 3 0, raw.getD 4 0),
                (raw, (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).1,
                 (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 1)).2,
                 (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).1,
                 (buildCSR (raw, raw.getD 3 0, raw.getD 4 0, 2)).2),
                (List.replicate (raw.getD 5 0 * raw.getD 4 0) 0, List.replicate (raw.getD 4 0) 0,
                 List.replicate (raw.getD 5 0) 0, List.replicate (raw.getD 5 0) 0))).1.2.2.2.1 0)
      rw [hsf])

theorem prepAllCommsKeepRegion_cost (raw : List ℕ) :
    let n := raw.getD 3 0
    let m := raw.getD 4 0
    let k := raw.getD 5 0
    prepAllCommsKeepRegion.plan.cost raw ≤ 350 * (k * n + k * m + n + m + k + 1) + 200 := by
  intro n m k
  have hcsr1 := buildCSRKeepRegion_cost (raw, n, m, 1)
  have hcsr2 := buildCSRKeepRegion_cost (raw, n, m, 2)
  have hzkm := zerosRegion_cost (k * m)
  have hzm := zerosRegion_cost m
  have hzk := zerosRegion_cost k
  -- Bound `allCommsLoopRegion` cost and `mKeep ≤ k * m`
  have hall : ∀ (rem : ℕ) (s : AllCommsState), s.1.2.2.2.2.1 = n → s.1.2.2.2.2.2 = m →
      Countdown.charge allCommsFlag allCommsStep allCommsStepRegion.plan.cost rem s ≤
        rem * (105 * (n + m + 1) + 142) + 1 ∧
      (Countdown.run allCommsFlag allCommsStep rem s).1.2.2.2.1 ≤ s.1.2.2.2.1 + rem * m := by
    intro rem
    induction rem with
    | zero => intro s _ _; exact ⟨by simp [Countdown.charge], by simp [Countdown.run]⟩
    | succ rem ih =>
      intro s hn hm
      have hsc := allCommsStepRegion_cost s
      rw [hn, hm] at hsc
      have hn' : (allCommsStep s).1.2.2.2.2.1 = n := by
        unfold allCommsStep; dsimp only; split_ifs <;> exact hn
      have hm' : (allCommsStep s).1.2.2.2.2.2 = m := by
        unfold allCommsStep; dsimp only; split_ifs <;> exact hm
      have hmk' : (allCommsStep s).1.2.2.2.1 ≤ s.1.2.2.2.1 + m := by
        have hcf := commStartFlow_uncond_bounds (acStepOpen s).1
        dsimp only [acStepOpen] at hcf
        have hle : (commStartFlow (s.2.1.1, s.1.2.2.2.2.1, s.1.2.2.2.2.2,
            s.2.1.1.getD (9 + 4 * s.1.2.2.2.2.2 + 1 + 3 * s.1.2.1 + 1) 0,
            s.2.1.1.getD (9 + 4 * s.1.2.2.2.2.2 + 1 + 3 * s.1.2.1 + 2) 0,
            s.2.1.2.1, s.2.1.2.2.1, s.2.1.2.2.2.1, s.2.1.2.2.2.2)).2.1 ≤ s.1.2.2.2.2.2 := hcf.2.1
        unfold allCommsStep; dsimp only; split_ifs
        · dsimp only; omega
        · dsimp only; omega
      have hrec := ih (allCommsStep s) hn' hm'
      refine ⟨?_, ?_⟩
      · simp only [Countdown.charge, allCommsFlag, if_true]
        have hdist : (rem + 1) * (105 * (n + m + 1) + 142) =
            rem * (105 * (n + m + 1) + 142) + (105 * (n + m + 1) + 142) := by ring
        omega
      · simp only [Countdown.run, allCommsFlag, if_true]
        have hdist : (rem + 1) * m = rem * m + m := by ring
        omega
  have hall_k := hall k ((k, 0, 0, 0, n, m),
    (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
      (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
    (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0, List.replicate k 0)) rfl rfl
  have hmkeep_le : (Countdown.run allCommsFlag allCommsStep k
      ((k, 0, 0, 0, n, m),
        (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
          (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
        (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0,
          List.replicate k 0))).1.2.2.2.1 ≤ k * m := by
    have := hall_k.2; simp at this; exact this
  have hzmkeep := zerosRegion_cost (Countdown.run allCommsFlag allCommsStep k
    ((k, 0, 0, 0, n, m),
      (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
        (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
      (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0, List.replicate k 0))).1.2.2.2.1
  have hgrp := countdown_charge_le_const_one grpCompFlag grpCompStep m
    ((m, 0, 0),
      (Countdown.run allCommsFlag allCommsStep k
        ((k, 0, 0, 0, n, m),
          (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
            (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
          (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0,
            List.replicate k 0))).2.2.2.1,
      List.replicate m 0, List.replicate m 0)
  have hkoi := countdown_charge_le_const_one keptCompFlag keptCompStep (k * m)
    ((k * m, 0, 0),
      (Countdown.run allCommsFlag allCommsStep k
        ((k, 0, 0, 0, n, m),
          (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
            (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
          (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0,
            List.replicate k 0))).2.2.1,
      List.replicate
        (Countdown.run allCommsFlag allCommsStep k
          ((k, 0, 0, 0, n, m),
            (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
              (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
            (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0,
              List.replicate k 0))).1.2.2.2.1 0)
  have hm_eq := allComms_m k ((k, 0, 0, 0, n, m),
    (raw, (buildCSR (raw, n, m, 1)).1, (buildCSR (raw, n, m, 1)).2,
      (buildCSR (raw, n, m, 2)).1, (buildCSR (raw, n, m, 2)).2),
    (List.replicate (k * m) 0, List.replicate m 0, List.replicate k 0, List.replicate k 0))
  dsimp only [prepAllCommsKeepRegion, VerifiedRegion.congr, VerifiedRegion.thenDo,
    VerifiedRegion.first, VerifiedRegion.action, Algorithm.congr, Algorithm.thenDo,
    Algorithm.first, Algorithm.act, pa0, pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, pa10,
    pa11, pa12, buildCSRKeep, allCommsLoopRegion, grpCompLoopRegion, keptCompLoopRegion,
    VerifiedRegion.countdown, Countdown.metered, Countdown.output, allCommsRem, grpCompRem,
    keptCompRem, grpCompStepRegion, keptCompStepRegion]
  have hdist : k * (105 * (n + m + 1) + 142) = 105 * (k * n) + 105 * (k * m) + 247 * k := by ring
  have hch := hall_k.1
  dsimp only [n, m, k] at hcsr1 hcsr2 hzkm hzm hzk hmkeep_le hzmkeep hgrp hkoi hdist hch hm_eq ⊢
  rw [hm_eq]
  omega

/-- Exact specification of `prepAllComms` on `Code.encode (Value := ℕ) d.sections`. -/
structure MultiPrepSpec (d : KMultiflowData) (res : MultiPrepResult) : Prop where
  aCnt_le : res.1.1 ≤ d.k
  mKeep_le : res.1.2.1 ≤ d.k * d.m
  kAct_le : res.1.2.2 ≤ d.m
  ids_len : res.2.1.length = d.k
  kepts_len : res.2.2.1.length = d.k
  gOfE_len : res.2.2.2.1.length = d.m
  eOfG_len : res.2.2.2.2.1.length = d.m
  koi_len : res.2.2.2.2.2.1.length = res.1.2.1
  sf_len : res.2.2.2.2.2.2.length = d.k * d.m
  /-- Per-commodity reachability sets & starting flows -/
  comm_active : ∀ i : Fin d.k,
    (∃ a < res.1.1, res.2.1.getD a 0 = i.val) ↔
      ∃ e : Fin d.m, 0 < res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0
  ids_lt : ∀ a < res.1.1, res.2.1.getD a 0 < d.k
  ids_strict : ∀ a₁ a₂, a₁ < a₂ → a₂ < res.1.1 → res.2.1.getD a₁ 0 < res.2.1.getD a₂ 0
  kepts_pos : ∀ a < res.1.1, 1 ≤ res.2.2.1.getD a 0 ∧ res.2.2.1.getD a 0 ≤ d.m
  mKeep_sum : (∑ a ∈ Finset.range res.1.1, res.2.2.1.getD a 0) = res.1.2.1
  inactive_cut : ∀ i : Fin d.k, (∀ a < res.1.1, res.2.1.getD a 0 ≠ i.val) →
    (∀ e : Fin d.m, res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0) ∧
    ∃ R : Fin d.n → Prop, R (d.src i) ∧ ¬ R (d.sink i) ∧
      ∀ e : Fin d.m, R (d.tail e) → R (d.head e)
  active_flow : ∀ a (ha : a < res.1.1),
    let i : Fin d.k := ⟨res.2.1.getD a 0, ids_lt a ha⟩
    ∃ (R B : Fin d.n → Prop),
      R (d.src i) ∧ R (d.sink i) ∧ B (d.sink i) ∧
      (∀ e : Fin d.m, R (d.tail e) → R (d.head e)) ∧
      (∀ e : Fin d.m, B (d.head e) → B (d.tail e)) ∧
      (∀ e : Fin d.m,
        (R (d.tail e) ∧ B (d.head e) →
          1 ≤ res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 ∧
          res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 ≤ 2 * d.m + 1) ∧
        (¬ (R (d.tail e) ∧ B (d.head e)) →
          res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 = 0)) ∧
      (∀ v : Fin d.n, v ≠ d.src i → v ≠ d.sink i →
        d.graph.inflow (fun e => (res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) v = 0) ∧
      d.graph.inflow (fun e => (res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) (d.src i) =
        -(res.2.2.1.getD a 0 : ℤ) ∧
      d.graph.inflow (fun e => (res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 : ℤ)) (d.sink i) =
        (res.2.2.1.getD a 0 : ℤ)
  /-- Group bijection on active edges -/
  eOfG_lt : ∀ b < res.1.2.2, res.2.2.2.2.1.getD b 0 < d.m
  gOfE_inv : ∀ b < res.1.2.2, res.2.2.2.1.getD (res.2.2.2.2.1.getD b 0) 0 = b
  eOfG_active : ∀ b < res.1.2.2,
    ∃ i : Fin d.k, 0 < res.2.2.2.2.2.2.getD (i.val * d.m + res.2.2.2.2.1.getD b 0) 0
  active_in_grp : ∀ (i : Fin d.k) (e : Fin d.m),
    0 < res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 →
      res.2.2.2.1.getD e.val 0 < res.1.2.2 ∧
      res.2.2.2.2.1.getD (res.2.2.2.1.getD e.val 0) 0 = e.val
  /-- Kept-edge bijection `Fin M_keep ↔ {(i, e) | startFlows[i*m + e] > 0}` -/
  koi_lt : ∀ t < res.1.2.1, res.2.2.2.2.2.1.getD t 0 < d.k * d.m
  koi_pos : ∀ t < res.1.2.1, 0 < res.2.2.2.2.2.2.getD (res.2.2.2.2.2.1.getD t 0) 0
  koi_strict : ∀ t₁ t₂, t₁ < t₂ → t₂ < res.1.2.1 →
    res.2.2.2.2.2.1.getD t₁ 0 < res.2.2.2.2.2.1.getD t₂ 0
  koi_surj : ∀ (i : Fin d.k) (e : Fin d.m),
    0 < res.2.2.2.2.2.2.getD (i.val * d.m + e.val) 0 →
      ∃ t < res.1.2.1, res.2.2.2.2.2.1.getD t 0 = i.val * d.m + e.val

/-! ## 4. Flat-stream layout lemmas for `KMultiflowData.sections` & `prepAllComms_spec` -/

theorem kMultiHeader_getD (d : KMultiflowData) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    s.getD 3 0 = d.n ∧ s.getD 4 0 = d.m ∧ s.getD 5 0 = d.k ∧
      s.getD 6 0 = d.U ∧ s.getD 7 0 = d.eps := by
  intro s
  have hs : s = 3 :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps ::
      (encodeSec (List.ofFn fun e => [(d.tail e).val, (d.head e).val, d.cap e]) ++
       encodeSec (List.ofFn fun i => [(d.src i).val, (d.sink i).val])) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KMultiflowData.sections, encodeSec, List.append_assoc]
  rw [hs]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem kMultiEdge_getD (d : KMultiflowData) (e : Fin d.m) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * e.val
    s.getD (o + 1) 0 = (d.tail e).val ∧
    s.getD (o + 2) 0 = (d.head e).val ∧
    s.getD (o + 3) 0 = d.cap e := by
  intro s o
  let edgeRows := (List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cap e']).flatMap
    (fun r => r.length :: r)
  have hs : s = 3 :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps :: d.m ::
      (edgeRows ++ encodeSec (List.ofFn fun i => [(d.src i).val, (d.sink i).val])) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KMultiflowData.sections, encodeSec, edgeRows, List.append_assoc]
  have hlen : edgeRows.length = d.m * 4 := flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hrow (j : ℕ) (hj : j < 3) :
      s.getD (9 + 4 * e.val + 1 + j) 0 = ([(d.tail e).val, (d.head e).val, d.cap e]).getD j 0 := by
    rw [hs]
    have hidx : 9 + 4 * e.val + 1 + j = (e.val * 4 + 1 + j) + 9 := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlt : e.val * 4 + 1 + j < edgeRows.length := by
      rw [hlen]; have := e.isLt
      have : e.val * 4 + 4 ≤ d.m * 4 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 4 (by omega)
      omega
    rw [List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (w := 3) _ (fun _ => rfl) e j hj
  exact ⟨by simpa [o] using hrow 0 (by decide),
    by simpa [o] using hrow 1 (by decide),
    by simpa [o] using hrow 2 (by decide)⟩

theorem kMultiTerm_getD (d : KMultiflowData) (i : Fin d.k) :
    let s := Formalgo.Code.encode (Value := ℕ) d.sections
    let o := 9 + 4 * d.m + 1 + 3 * i.val
    s.getD (o + 1) 0 = (d.src i).val ∧
    s.getD (o + 2) 0 = (d.sink i).val := by
  intro s o
  let edgeRows := (List.ofFn fun e' : Fin d.m => [(d.tail e').val, (d.head e').val, d.cap e']).flatMap
    (fun r => r.length :: r)
  let termRows := (List.ofFn fun i' : Fin d.k => [(d.src i').val, (d.sink i').val]).flatMap
    (fun r => r.length :: r)
  have hs : s = 3 :: 1 :: 5 :: d.n :: d.m :: d.k :: d.U :: d.eps :: d.m ::
      (edgeRows ++ (d.k :: termRows)) := by
    change Formalgo.Code.encode (Value := ℕ) d.sections = _
    rw [code_encode_sections]
    simp [KMultiflowData.sections, encodeSec, edgeRows, termRows, List.append_assoc]
  have hlenE : edgeRows.length = d.m * 4 := flatMap_ofFn_uniform_length _ (fun _ => rfl)
  have hrow (j : ℕ) (hj : j < 2) :
      s.getD (9 + 4 * d.m + 1 + 3 * i.val + 1 + j) 0 = ([(d.src i).val, (d.sink i).val]).getD j 0 := by
    rw [hs]
    have hidx : 9 + 4 * d.m + 1 + 3 * i.val + 1 + j = (d.m * 4 + ((i.val * 3 + 1 + j) + 1)) + 9 := by
      omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hlenE, Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
    exact flatMap_ofFn_uniform_getD (w := 2) _ (fun _ => rfl) i j hj
  exact ⟨by simpa [o] using hrow 0 (by decide), by simpa [o] using hrow 1 (by decide)⟩

theorem prepAllComms_spec (d : KMultiflowData) (hv : d.Valid) :
    MultiPrepSpec d (prepAllComms (Formalgo.Code.encode (Value := ℕ) d.sections)) := by
  set raw := Formalgo.Code.encode (Value := ℕ) d.sections
  have hhdr := kMultiHeader_getD d
  change raw.getD 3 0 = d.n ∧ raw.getD 4 0 = d.m ∧ raw.getD 5 0 = d.k ∧ _ at hhdr
  have htail : ∀ e : Fin d.m, raw.getD (9 + 4 * e.val + 1) 0 = (d.tail e).val :=
    fun e => (kMultiEdge_getD d e).1
  have hhead : ∀ e : Fin d.m, raw.getD (9 + 4 * e.val + 2) 0 = (d.head e).val :=
    fun e => (kMultiEdge_getD d e).2.1
  have hcsrF : CSRSpec d.tail (buildCSR (raw, d.n, d.m, 1)).1 (buildCSR (raw, d.n, d.m, 1)).2 :=
    buildCSR_spec raw 1 d.tail htail
  have hcsrB : CSRSpec d.head (buildCSR (raw, d.n, d.m, 2)).1 (buildCSR (raw, d.n, d.m, 2)).2 :=
    buildCSR_spec raw 2 d.head hhead
  -- Helper for `copyFlowStep`
  have hcopy : ∀ (i : Fin d.k) (fl sf ea : List ℕ),
      fl.length = d.m → sf.length = d.k * d.m → ea.length = d.m →
      (∀ e : Fin d.m, sf.getD (i.val * d.m + e.val) 0 = 0) →
      let cp := Countdown.run copyFlowFlag copyFlowStep d.m ((d.m, 0, i.val * d.m), fl, sf, ea)
      cp.2.2.1.length = d.k * d.m ∧ cp.2.2.2.length = d.m ∧
      (∀ idx < d.k * d.m,
        cp.2.2.1.getD idx 0 =
          if i.val * d.m ≤ idx ∧ idx < i.val * d.m + d.m
          then fl.getD (idx - i.val * d.m) 0 else sf.getD idx 0) ∧
      (∀ e : Fin d.m,
        cp.2.2.2.getD e.val 0 = if 0 < fl.getD e.val 0 then 1 else ea.getD e.val 0) := by
    intro i fl sf ea hfl hsf hea hsf0
    suffices ∀ (rem e : ℕ) (sf' ea' : List ℕ),
        e + rem = d.m → sf'.length = d.k * d.m → ea'.length = d.m →
        (∀ idx < d.k * d.m,
          sf'.getD idx 0 =
            if i.val * d.m ≤ idx ∧ idx < i.val * d.m + e
            then fl.getD (idx - i.val * d.m) 0 else sf.getD idx 0) →
        (∀ e' : Fin d.m,
          ea'.getD e'.val 0 =
            if e'.val < e ∧ 0 < fl.getD e'.val 0 then 1 else ea.getD e'.val 0) →
        let cp := Countdown.run copyFlowFlag copyFlowStep rem ((rem, e, i.val * d.m), fl, sf', ea')
        cp.2.2.1.length = d.k * d.m ∧ cp.2.2.2.length = d.m ∧
        (∀ idx < d.k * d.m,
          cp.2.2.1.getD idx 0 =
            if i.val * d.m ≤ idx ∧ idx < i.val * d.m + d.m
            then fl.getD (idx - i.val * d.m) 0 else sf.getD idx 0) ∧
        (∀ e' : Fin d.m,
          cp.2.2.2.getD e'.val 0 = if 0 < fl.getD e'.val 0 then 1 else ea.getD e'.val 0) by
      exact this d.m 0 sf ea (by omega) hsf hea
        (fun idx _ => by simp) (fun e' => by simp)
    intro rem
    induction rem with
    | zero =>
      intro e sf' ea' hsum hsf' hea' hsfv heav
      have : e = d.m := by omega
      subst this
      exact ⟨hsf', hea', hsfv, fun e' => by dsimp only [Countdown.run]; simpa [e'.isLt] using heav e'⟩
    | succ rem ih =>
      intro e sf' ea' hsum hsf' hea' hsfv heav
      simp only [Countdown.run, copyFlowFlag, if_true]
      have he_lt : e < d.m := by omega
      have hflat : i.val * d.m + e < d.k * d.m := by
        have h1 : (i.val + 1) * d.m ≤ d.k * d.m := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      unfold copyFlowStep; dsimp only
      by_cases hv0 : fl.getD e 0 = 0
      · rw [if_pos hv0]
        refine ih (e + 1) sf' ea' (by omega) hsf' hea' (fun idx hidx => ?_) (fun e' => ?_)
        · rw [hsfv idx hidx]
          by_cases heq : idx = i.val * d.m + e
          · subst heq
            rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, hv0]
            exact hsf0 ⟨e, he_lt⟩
          · split_ifs <;> first | rfl | omega
        · rw [heav e']
          by_cases heq : e'.val = e
          · rw [heq, hv0]; simp
          · split_ifs <;> first | rfl | omega
      · rw [if_neg hv0]
        refine ih (e + 1) _ _ (by omega) (by simp [hsf']) (by simp [hea'])
          (fun idx hidx => ?_) (fun e' => ?_)
        · by_cases heq : idx = i.val * d.m + e
          · subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
              if_pos (by omega), Nat.add_sub_cancel_left]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
              ← List.getD_eq_getElem?_getD, hsfv idx hidx]
            split_ifs <;> first | rfl | omega
        · by_cases heq : e'.val = e
          · rw [heq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
              Option.getD_some, if_pos (by omega)]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq),
              ← List.getD_eq_getElem?_getD, heav e']
            split_ifs <;> first | rfl | omega
  -- Loop invariant for `allCommsStep` over `i = 0 .. k - 1`
  set gr : AllCommsGraphs :=
    (raw, (buildCSR (raw, d.n, d.m, 1)).1, (buildCSR (raw, d.n, d.m, 1)).2,
      (buildCSR (raw, d.n, d.m, 2)).1, (buildCSR (raw, d.n, d.m, 2)).2)
  have hall_inv : ∀ (rem i aCnt mKeep : ℕ) (sf ea ids kepts : List ℕ),
      i + rem = d.k → aCnt ≤ i → mKeep ≤ i * d.m →
      sf.length = d.k * d.m → ea.length = d.m → ids.length = d.k → kepts.length = d.k →
      (∀ i' : Fin d.k, i ≤ i'.val → ∀ e : Fin d.m, sf.getD (i'.val * d.m + e.val) 0 = 0) →
      (∀ e : Fin d.m, ea.getD e.val 0 =
        if ∃ i' : Fin d.k, i'.val < i ∧ 0 < sf.getD (i'.val * d.m + e.val) 0 then 1 else 0) →
      (∀ a < aCnt, ids.getD a 0 < i) →
      (∀ a₁ a₂, a₁ < a₂ → a₂ < aCnt → ids.getD a₁ 0 < ids.getD a₂ 0) →
      (∀ a < aCnt, 1 ≤ kepts.getD a 0 ∧ kepts.getD a 0 ≤ d.m) →
      (∑ a ∈ Finset.range aCnt, kepts.getD a 0) = mKeep →
      (∀ i' : Fin d.k, i'.val < i →
        ((∃ a < aCnt, ids.getD a 0 = i'.val) ↔ ∃ e : Fin d.m, 0 < sf.getD (i'.val * d.m + e.val) 0)) →
      (∀ i' : Fin d.k, i'.val < i → (∀ a < aCnt, ids.getD a 0 ≠ i'.val) →
        (∀ e : Fin d.m, sf.getD (i'.val * d.m + e.val) 0 = 0) ∧
        ∃ R : Fin d.n → Prop, R (d.src i') ∧ ¬ R (d.sink i') ∧
          ∀ e : Fin d.m, R (d.tail e) → R (d.head e)) →
      (∀ a < aCnt, ∀ (hj : ids.getD a 0 < d.k),
        let j : Fin d.k := ⟨ids.getD a 0, hj⟩
        ∃ (R B : Fin d.n → Prop),
          R (d.src j) ∧ R (d.sink j) ∧ B (d.sink j) ∧
          (∀ e : Fin d.m, R (d.tail e) → R (d.head e)) ∧
          (∀ e : Fin d.m, B (d.head e) → B (d.tail e)) ∧
          (∀ e : Fin d.m,
            (R (d.tail e) ∧ B (d.head e) →
              1 ≤ sf.getD (j.val * d.m + e.val) 0 ∧ sf.getD (j.val * d.m + e.val) 0 ≤ 2 * d.m + 1) ∧
            (¬ (R (d.tail e) ∧ B (d.head e)) → sf.getD (j.val * d.m + e.val) 0 = 0)) ∧
          (∀ v : Fin d.n, v ≠ d.src j → v ≠ d.sink j →
            d.graph.inflow (fun e => (sf.getD (j.val * d.m + e.val) 0 : ℤ)) v = 0) ∧
          d.graph.inflow (fun e => (sf.getD (j.val * d.m + e.val) 0 : ℤ)) (d.src j) = -(kepts.getD a 0 : ℤ) ∧
          d.graph.inflow (fun e => (sf.getD (j.val * d.m + e.val) 0 : ℤ)) (d.sink j) = (kepts.getD a 0 : ℤ) ∧
          kepts.getD a 0 = (Finset.univ.filter fun e : Fin d.m => 0 < sf.getD (j.val * d.m + e.val) 0).card) →
      let fin := Countdown.run allCommsFlag allCommsStep rem
        ((rem, i, aCnt, mKeep, d.n, d.m), gr, (sf, ea, ids, kepts))
      fin.1.2.2.1 ≤ d.k ∧ fin.1.2.2.2.1 ≤ d.k * d.m ∧
      fin.2.2.1.length = d.k * d.m ∧ fin.2.2.2.1.length = d.m ∧
      fin.2.2.2.2.1.length = d.k ∧ fin.2.2.2.2.2.length = d.k ∧
      (∀ e : Fin d.m, fin.2.2.2.1.getD e.val 0 =
        if ∃ i' : Fin d.k, 0 < fin.2.2.1.getD (i'.val * d.m + e.val) 0 then 1 else 0) ∧
      (∀ a < fin.1.2.2.1, fin.2.2.2.2.1.getD a 0 < d.k) ∧
      (∀ a₁ a₂, a₁ < a₂ → a₂ < fin.1.2.2.1 → fin.2.2.2.2.1.getD a₁ 0 < fin.2.2.2.2.1.getD a₂ 0) ∧
      (∀ a < fin.1.2.2.1, 1 ≤ fin.2.2.2.2.2.getD a 0 ∧ fin.2.2.2.2.2.getD a 0 ≤ d.m) ∧
      (∑ a ∈ Finset.range fin.1.2.2.1, fin.2.2.2.2.2.getD a 0) = fin.1.2.2.2.1 ∧
      (∀ i' : Fin d.k,
        ((∃ a < fin.1.2.2.1, fin.2.2.2.2.1.getD a 0 = i'.val) ↔
          ∃ e : Fin d.m, 0 < fin.2.2.1.getD (i'.val * d.m + e.val) 0)) ∧
      (∀ i' : Fin d.k, (∀ a < fin.1.2.2.1, fin.2.2.2.2.1.getD a 0 ≠ i'.val) →
        (∀ e : Fin d.m, fin.2.2.1.getD (i'.val * d.m + e.val) 0 = 0) ∧
        ∃ R : Fin d.n → Prop, R (d.src i') ∧ ¬ R (d.sink i') ∧
          ∀ e : Fin d.m, R (d.tail e) → R (d.head e)) ∧
      (∀ a < fin.1.2.2.1, ∀ (hj : fin.2.2.2.2.1.getD a 0 < d.k),
        let j : Fin d.k := ⟨fin.2.2.2.2.1.getD a 0, hj⟩
        ∃ (R B : Fin d.n → Prop),
          R (d.src j) ∧ R (d.sink j) ∧ B (d.sink j) ∧
          (∀ e : Fin d.m, R (d.tail e) → R (d.head e)) ∧
          (∀ e : Fin d.m, B (d.head e) → B (d.tail e)) ∧
          (∀ e : Fin d.m,
            (R (d.tail e) ∧ B (d.head e) →
              1 ≤ fin.2.2.1.getD (j.val * d.m + e.val) 0 ∧ fin.2.2.1.getD (j.val * d.m + e.val) 0 ≤ 2 * d.m + 1) ∧
            (¬ (R (d.tail e) ∧ B (d.head e)) → fin.2.2.1.getD (j.val * d.m + e.val) 0 = 0)) ∧
          (∀ v : Fin d.n, v ≠ d.src j → v ≠ d.sink j →
            d.graph.inflow (fun e => (fin.2.2.1.getD (j.val * d.m + e.val) 0 : ℤ)) v = 0) ∧
          d.graph.inflow (fun e => (fin.2.2.1.getD (j.val * d.m + e.val) 0 : ℤ)) (d.src j) =
            -(fin.2.2.2.2.2.getD a 0 : ℤ) ∧
          d.graph.inflow (fun e => (fin.2.2.1.getD (j.val * d.m + e.val) 0 : ℤ)) (d.sink j) =
            (fin.2.2.2.2.2.getD a 0 : ℤ) ∧
          fin.2.2.2.2.2.getD a 0 =
            (Finset.univ.filter fun e : Fin d.m => 0 < fin.2.2.1.getD (j.val * d.m + e.val) 0).card) := by
    intro rem
    induction rem with
    | zero =>
      intro i aCnt mKeep sf ea ids kepts hsum ha hmk hsf hea hids hkepts _ hea_v
        hids_lt hids_str hkepts_v hsum_mk hcomm hinact hact
      have hi_eq : i = d.k := by omega
      subst i
      simp only [Countdown.run]
      exact ⟨ha, hmk, hsf, hea, hids, hkepts,
        fun e => by simpa [Fin.isLt] using hea_v e,
        hids_lt, hids_str, hkepts_v, hsum_mk,
        fun i' => hcomm i' i'.isLt,
        fun i' => hinact i' i'.isLt,
        fun a ha hj => hact a ha hj⟩
    | succ rem ih =>
      intro i aCnt mKeep sf ea ids kepts hsum ha hmk hsf hea hids hkepts hsf0 hea_v
        hids_lt hids_str hkepts_v hsum_mk hcomm hinact hact
      have hi_lt : i < d.k := by omega
      let i0 : Fin d.k := ⟨i, hi_lt⟩
      have hterm := kMultiTerm_getD d i0
      change raw.getD (9 + 4 * d.m + 1 + 3 * i + 1) 0 = (d.src i0).val ∧
        raw.getD (9 + 4 * d.m + 1 + 3 * i + 2) 0 = (d.sink i0).val at hterm
      have hstep_eq : allCommsStep ((rem + 1, i, aCnt, mKeep, d.n, d.m), gr, sf, ea, ids, kepts) =
          let res := commStartFlow (raw, d.n, d.m, (d.src i0).val, (d.sink i0).val,
            gr.2.1, gr.2.2.1, gr.2.2.2.1, gr.2.2.2.2)
          if res.1 = 1 then
            let cp := Countdown.output copyFlowRem copyFlowFlag copyFlowStep
              ((d.m, 0, i * d.m), res.2.2, sf, ea)
            ((rem, i + 1, aCnt + 1, mKeep + res.2.1, d.n, d.m), gr,
              (cp.2.2.1, cp.2.2.2, ids.set aCnt i, kepts.set aCnt res.2.1))
          else
            ((rem, i + 1, aCnt, mKeep, d.n, d.m), gr, sf, ea, ids, kepts) := by
        unfold allCommsStep; dsimp only
        have hgr1 : gr.1 = raw := rfl
        rw [hgr1, hterm.1, hterm.2, Nat.add_sub_cancel]
      have hrun_succ : Countdown.run allCommsFlag allCommsStep (rem + 1)
          ((rem + 1, i, aCnt, mKeep, d.n, d.m), gr, sf, ea, ids, kepts) =
          Countdown.run allCommsFlag allCommsStep rem
            (allCommsStep ((rem + 1, i, aCnt, mKeep, d.n, d.m), gr, sf, ea, ids, kepts)) := by
        simp [Countdown.run, allCommsFlag]
      rw [hrun_succ, hstep_eq]
      dsimp only
      have hcf := commStartFlow_spec raw gr.2.1 gr.2.2.1 gr.2.2.2.1 gr.2.2.2.2 d.graph
        (d.src i0) (d.sink i0) (hv.distinct i0) htail hhead hcsrF hcsrB
      set res := commStartFlow (raw, d.n, d.m, (d.src i0).val, (d.sink i0).val,
        gr.2.1, gr.2.2.1, gr.2.2.2.1, gr.2.2.2.2)
      by_cases hres1 : res.1 = 1
      · rw [if_pos hres1]
        obtain ⟨R0, B0, hR0s, hR0t, hB0t, hR0c, hB0c, hk1, hkm, hcard0, hfl0, hcons0, hsrc0, hsink0⟩ :=
          hcf.active_spec hres1
        have hcp := hcopy i0 res.2.2 sf ea hcf.flow_len hsf hea (hsf0 i0 le_rfl)
        set cp := Countdown.run copyFlowFlag copyFlowStep d.m ((d.m, 0, i * d.m), res.2.2, sf, ea)
        have hcp_get : ∀ (i' : Fin d.k) (e : Fin d.m),
            cp.2.2.1.getD (i'.val * d.m + e.val) 0 =
              if i' = i0 then res.2.2.getD e.val 0 else sf.getD (i'.val * d.m + e.val) 0 := by
          intro i' e
          have hflat : i'.val * d.m + e.val < d.k * d.m := by
            have h1 : (i'.val + 1) * d.m ≤ d.k * d.m := Nat.mul_le_mul_right _ i'.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          rw [hcp.2.2.1 _ hflat]
          by_cases hie : i' = i0
          · subst hie; rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left]
          · rw [if_neg hie, if_neg]
            intro ⟨h1, h2⟩
            dsimp only [i0] at h1 h2
            have hlt_or : i'.val + 1 ≤ i ∨ i + 1 ≤ i'.val := by
              have : i'.val ≠ i := fun h => hie (Fin.ext h); omega
            rcases hlt_or with hlt | hgt
            · have hm1 : (i'.val + 1) * d.m ≤ i * d.m := Nat.mul_le_mul_right _ hlt
              have he_lt := e.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega
            · have hm1 : (i + 1) * d.m ≤ i'.val * d.m := Nat.mul_le_mul_right _ hgt
              have he_lt := e.isLt
              rw [Nat.add_mul, Nat.one_mul] at hm1; omega
        -- Prove at least one edge has `0 < res.2.2[e]`
        have hex_e0 : ∃ e : Fin d.m, 0 < res.2.2.getD e.val 0 := by
          by_contra hall0
          push Not at hall0
          have h0f : (fun e : Fin d.m => (res.2.2.getD e.val 0 : ℤ)) = fun _ => 0 := by
            funext e; have := hall0 e; omega
          rw [h0f] at hsink0
          simp [Digraph.inflow] at hsink0
          omega
        refine ih (i + 1) (aCnt + 1) (mKeep + res.2.1) cp.2.2.1 cp.2.2.2
          (ids.set aCnt i) (kepts.set aCnt res.2.1)
          (by omega) (by omega)
          (by have : (i + 1) * d.m = i * d.m + d.m := by ring
              omega)
          hcp.1 hcp.2.1 (by simp [hids]) (by simp [hkepts]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro i' hi' e; rw [hcp_get i' e, if_neg (fun h => by subst h; dsimp only [i0] at hi'; omega)]
          exact hsf0 i' (by omega) e
        · intro e
          rw [hcp.2.2.2 e, hea_v e]
          by_cases hpos0 : 0 < res.2.2.getD e.val 0
          · rw [if_pos hpos0, if_pos]
            exact ⟨i0, by simp [i0], by rw [hcp_get i0 e, if_pos rfl]; exact hpos0⟩
          · rw [if_neg hpos0]
            have hiff : (∃ i' : Fin d.k, i'.val < i ∧ 0 < sf.getD (i'.val * d.m + e.val) 0) ↔
                (∃ i' : Fin d.k, i'.val < i + 1 ∧ 0 < cp.2.2.1.getD (i'.val * d.m + e.val) 0) := by
              constructor
              · rintro ⟨i', hi', hsfp⟩
                refine ⟨i', by omega, ?_⟩
                rw [hcp_get i' e, if_neg (fun h => by subst h; simp [i0] at hi')]; exact hsfp
              · rintro ⟨i', hi', hcpp⟩
                rw [hcp_get i' e] at hcpp
                by_cases hie : i' = i0
                · subst hie; rw [if_pos rfl] at hcpp; exact absurd hcpp hpos0
                · rw [if_neg hie] at hcpp
                  exact ⟨i', by have : i'.val ≠ i := fun h => hie (Fin.ext h); omega, hcpp⟩
            simp only [hiff]
        · intro a ha'
          by_cases hae : a = aCnt
          · subst hae
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hae),
              ← List.getD_eq_getElem?_getD]
            exact (hids_lt a (by omega)).trans (Nat.lt_succ_self _)
        · intro a₁ a₂ h12 h2
          by_cases h2e : a₂ = aCnt
          · subst a₂
            have ha1_eq : (ids.set aCnt i).getD a₁ 0 = ids.getD a₁ 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            have ha2_eq : (ids.set aCnt i).getD aCnt 0 = i := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            rw [ha1_eq, ha2_eq]
            exact hids_lt a₁ h12
          · have ha1_eq : (ids.set aCnt i).getD a₁ 0 = ids.getD a₁ 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            have ha2_eq : (ids.set aCnt i).getD a₂ 0 = ids.getD a₂ 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2e),
                ← List.getD_eq_getElem?_getD]
            rw [ha1_eq, ha2_eq]
            exact hids_str a₁ a₂ h12 (by omega)
        · intro a ha'
          by_cases hae : a = aCnt
          · subst hae
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            exact ⟨hk1, hkm⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hae),
              ← List.getD_eq_getElem?_getD]
            exact hkepts_v a (by omega)
        · rw [Finset.sum_range_succ, List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by omega), Option.getD_some]
          have hsum_eq : ∑ x ∈ Finset.range aCnt, (kepts.set aCnt res.2.1).getD x 0 =
              ∑ x ∈ Finset.range aCnt, kepts.getD x 0 :=
            Finset.sum_congr rfl fun x hx => by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_ne (by have := Finset.mem_range.mp hx; omega),
                ← List.getD_eq_getElem?_getD]
          rw [hsum_eq, hsum_mk]
        · intro i' hi'
          by_cases hie : i' = i0
          · subst hie
            constructor
            · intro _; obtain ⟨e, he⟩ := hex_e0
              exact ⟨e, by rw [hcp_get i0 e, if_pos rfl]; exact he⟩
            · intro _
              refine ⟨aCnt, by omega, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          · have hi'_lt : i'.val < i := by have : i'.val ≠ i := fun h => hie (Fin.ext h); omega
            have h1 : (∃ a < aCnt + 1, (ids.set aCnt i).getD a 0 = i'.val) ↔
                (∃ a < aCnt, ids.getD a 0 = i'.val) := by
              constructor
              · rintro ⟨a, ha', hida⟩
                by_cases hae : a = aCnt
                · subst hae
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
                    Option.getD_some] at hida
                  omega
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hae),
                    ← List.getD_eq_getElem?_getD] at hida
                  exact ⟨a, by omega, hida⟩
              · rintro ⟨a, ha', hida⟩
                refine ⟨a, by omega, ?_⟩
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  ← List.getD_eq_getElem?_getD]
                exact hida
            have h2 : (∃ e : Fin d.m, 0 < cp.2.2.1.getD (i'.val * d.m + e.val) 0) ↔
                (∃ e : Fin d.m, 0 < sf.getD (i'.val * d.m + e.val) 0) := by
              simp only [hcp_get i', if_neg hie]
            rw [h1, h2]
            exact hcomm i' hi'_lt
        · intro i' hi' hnot
          have hne_i0 : i' ≠ i0 := by
            intro hEq; subst hEq
            apply hnot aCnt (by omega)
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          have hi'_lt : i'.val < i := by have : i'.val ≠ i := fun h => hne_i0 (Fin.ext h); omega
          have hnot' : ∀ a < aCnt, ids.getD a 0 ≠ i'.val := fun a ha' => by
            have := hnot a (by omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
              ← List.getD_eq_getElem?_getD] at this
          obtain ⟨hsf_z, hcut⟩ := hinact i' hi'_lt hnot'
          refine ⟨fun e => ?_, hcut⟩
          rw [hcp_get i' e, if_neg hne_i0]; exact hsf_z e
        · intro a ha' hj_lt
          by_cases hae : a = aCnt
          · subst a
            have hid_eq : (ids.set aCnt i).getD aCnt 0 = i := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            have hkp_eq : (kepts.set aCnt res.2.1).getD aCnt 0 = res.2.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            have hj_eq : (⟨(ids.set aCnt i).getD aCnt 0, hj_lt⟩ : Fin d.k) = i0 := Fin.ext hid_eq
            have hfl_eq : (fun e : Fin d.m => (cp.2.2.1.getD (i0.val * d.m + e.val) 0 : ℤ)) =
                fun e => (res.2.2.getD e.val 0 : ℤ) := by
              funext e; rw [hcp_get i0 e, if_pos rfl]
            simp only [hj_eq, hid_eq, hkp_eq]
            refine ⟨R0, B0, hR0s, hR0t, hB0t, hR0c, hB0c, fun e => ?_, ?_, ?_, ?_, ?_⟩
            · have hcp0 := hcp_get i0 e; dsimp only [i0] at hcp0; rw [hcp0, if_pos rfl]; exact hfl0 e
            · intro v hvs hvt; exact (hfl_eq ▸ hcons0 v hvs hvt)
            · exact (hfl_eq ▸ hsrc0)
            · exact (hfl_eq ▸ hsink0)
            · rw [hcard0]
              exact congrArg Finset.card (by
                ext e
                have hcp0 := hcp_get i0 e; dsimp only [i0] at hcp0
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcp0, ↓reduceIte])
          · have ha_lt : a < aCnt := by omega
            have hid_eq : (ids.set aCnt i).getD a 0 = ids.getD a 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hae),
                ← List.getD_eq_getElem?_getD]
            have hkp_eq : (kepts.set aCnt res.2.1).getD a 0 = kepts.getD a 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hae),
                ← List.getD_eq_getElem?_getD]
            have hj_old : ids.getD a 0 < d.k := by have := hids_lt a ha_lt; omega
            let j : Fin d.k := ⟨ids.getD a 0, hj_old⟩
            have hj_ne : j ≠ i0 := by
              intro hEq
              have hEq' := congrArg Fin.val hEq
              have hlt := hids_lt a ha_lt
              dsimp only [j, i0] at hEq'
              omega
            have hfl_eq : (fun e : Fin d.m => (cp.2.2.1.getD (j.val * d.m + e.val) 0 : ℤ)) =
                fun e => (sf.getD (j.val * d.m + e.val) 0 : ℤ) := by
              funext e; rw [hcp_get j e, if_neg hj_ne]
            have hj_fin : (⟨(ids.set aCnt i).getD a 0, hj_lt⟩ : Fin d.k) = j := Fin.ext hid_eq
            simp only [hj_fin, hid_eq, hkp_eq]
            obtain ⟨R1, B1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hact a ha_lt hj_old
            refine ⟨R1, B1, h1, h2, h3, h4, h5, fun e => ?_, ?_, ?_, ?_, ?_⟩
            · have hcpj := hcp_get j e; dsimp only [j] at hcpj; rw [hcpj, if_neg hj_ne]; exact h6 e
            · intro v hvs hvt; exact (hfl_eq ▸ h7 v hvs hvt)
            · exact (hfl_eq ▸ h8)
            · exact (hfl_eq ▸ h9)
            · rw [h10]
              exact congrArg Finset.card (by
                ext e
                have hcpj := hcp_get j e
                rw [if_neg hj_ne] at hcpj
                dsimp only [j] at hcpj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcpj])
      · rw [if_neg hres1]
        have hres0 : res.1 = 0 := by
          rcases hcf.active_bin with h0 | h1
          · exact h0
          · exact absurd h1 hres1
        obtain ⟨_, _, hcut0⟩ := hcf.inactive_cut hres0
        refine ih (i + 1) aCnt mKeep sf ea ids kepts
          (by omega) (by omega)
          (by have : (i + 1) * d.m = i * d.m + d.m := by ring
              omega)
          hsf hea hids hkepts
          (fun i' hi' e => hsf0 i' (by omega) e)
          (fun e => by
            rw [hea_v e]
            have hiff : (∃ i' : Fin d.k, i'.val < i ∧ 0 < sf.getD (i'.val * d.m + e.val) 0) ↔
                (∃ i' : Fin d.k, i'.val < i + 1 ∧ 0 < sf.getD (i'.val * d.m + e.val) 0) := by
              constructor
              · rintro ⟨i', hi', hsfp⟩; exact ⟨i', by omega, hsfp⟩
              · rintro ⟨i', hi', hsfp⟩
                by_cases hie : i'.val = i
                · have := hsf0 i' (by omega) e; omega
                · exact ⟨i', by omega, hsfp⟩
            simp only [hiff])
          (fun a ha' => (hids_lt a ha').trans (Nat.lt_succ_self _))
          hids_str hkepts_v hsum_mk
          (fun i' hi' => by
            by_cases hie : i' = i0
            · subst hie
              constructor
              · rintro ⟨a, ha', hida⟩; have := hids_lt a ha'; dsimp only [i0] at hida; omega
              · rintro ⟨e, he⟩; have := hsf0 i0 le_rfl e; omega
            · exact hcomm i' (by have : i'.val ≠ i := fun h => hie (Fin.ext h); omega))
          (fun i' hi' hnot => by
            by_cases hie : i' = i0
            · subst hie; exact ⟨hsf0 i0 le_rfl, hcut0⟩
            · exact hinact i' (by have : i'.val ≠ i := fun h => hie (Fin.ext h); omega) hnot)
          (fun a ha' hj => hact a ha' hj)
  -- Apply `hall_inv` at `rem = d.k`
  have hmain := hall_inv d.k 0 0 0 (List.replicate (d.k * d.m) 0) (List.replicate d.m 0)
    (List.replicate d.k 0) (List.replicate d.k 0)
    (by omega) (Nat.zero_le _) (Nat.zero_le _)
    (by simp) (by simp) (by simp) (by simp)
    (fun i' _ e => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl)
    (fun e => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate])
    (fun _ h => by omega) (fun _ _ _ h => by omega) (fun _ h => by omega)
    (by simp) (fun _ h => by omega) (fun _ h => by omega) (fun _ h _ => by omega)
  set stFin := Countdown.run allCommsFlag allCommsStep d.k
    ((d.k, 0, 0, 0, d.n, d.m), gr,
      (List.replicate (d.k * d.m) 0, List.replicate d.m 0,
       List.replicate d.k 0, List.replicate d.k 0))
  obtain ⟨haCnt_le, hmKeep_le, hsf_len, hea_len, hids_len, hkepts_len, hea_v, hids_lt,
    hids_str, hkepts_v, hsum_mk, hcomm, hinact, hact⟩ := hmain
  -- Group compaction pass invariant
  have hgrp_inv : ∀ (rem e ka : ℕ) (gOfE eOfG : List ℕ),
      e + rem = d.m → ka ≤ e → gOfE.length = d.m → eOfG.length = d.m →
      (∀ b < ka, eOfG.getD b 0 < e ∧ stFin.2.2.2.1.getD (eOfG.getD b 0) 0 = 1 ∧
        gOfE.getD (eOfG.getD b 0) 0 = b) →
      (∀ e' : Fin d.m, e'.val < e → stFin.2.2.2.1.getD e'.val 0 = 1 →
        gOfE.getD e'.val 0 < ka ∧ eOfG.getD (gOfE.getD e'.val 0) 0 = e'.val) →
      let fin := Countdown.run grpCompFlag grpCompStep rem ((rem, e, ka), stFin.2.2.2.1, gOfE, eOfG)
      fin.1.2.2 ≤ d.m ∧ fin.2.2.1.length = d.m ∧ fin.2.2.2.length = d.m ∧
      (∀ b < fin.1.2.2, fin.2.2.2.getD b 0 < d.m ∧
        stFin.2.2.2.1.getD (fin.2.2.2.getD b 0) 0 = 1 ∧
        fin.2.2.1.getD (fin.2.2.2.getD b 0) 0 = b) ∧
      (∀ e' : Fin d.m, stFin.2.2.2.1.getD e'.val 0 = 1 →
        fin.2.2.1.getD e'.val 0 < fin.1.2.2 ∧
        fin.2.2.2.getD (fin.2.2.1.getD e'.val 0) 0 = e'.val) := by
    intro rem
    induction rem with
    | zero =>
      intro e ka gOfE eOfG hsum hka hg heg h1 h2
      have : e = d.m := by omega
      subst this
      exact ⟨hka, hg, heg, h1, fun e' h => h2 e' e'.isLt h⟩
    | succ rem ih =>
      intro e ka gOfE eOfG hsum hka hg heg h1 h2
      simp only [Countdown.run, grpCompFlag, if_true]
      have he_lt : e < d.m := by omega
      unfold grpCompStep; dsimp only
      by_cases hea1 : stFin.2.2.2.1.getD e 0 = 1
      · rw [if_pos hea1]
        refine ih (e + 1) (ka + 1) _ _ (by omega) (by omega) (by simp [hg]) (by simp [heg]) ?_ ?_
        · intro b hb
          by_cases hbe : b = ka
          · subst b
            have heof : (eOfG.set ka e).getD ka 0 = e := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            have hgof : (gOfE.set e ka).getD e 0 = ka := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            rw [heof, hgof]
            exact ⟨by omega, hea1, rfl⟩
          · have heof : (eOfG.set ka e).getD b 0 = eOfG.getD b 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hbe),
                ← List.getD_eq_getElem?_getD]
            obtain ⟨h1a, h1b, h1c⟩ := h1 b (by omega)
            have hgof : (gOfE.set e ka).getD (eOfG.getD b 0) 0 = gOfE.getD (eOfG.getD b 0) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            rw [heof, hgof]
            exact ⟨by omega, h1b, h1c⟩
        · intro e' he' hea'
          by_cases hee : e'.val = e
          · have hgof : (gOfE.set e ka).getD e'.val 0 = ka := by
              rw [hee, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            have heof : (eOfG.set ka e).getD ka 0 = e := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            rw [hgof, heof]
            exact ⟨by omega, hee.symm⟩
          · have hgof : (gOfE.set e ka).getD e'.val 0 = gOfE.getD e'.val 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hee),
                ← List.getD_eq_getElem?_getD]
            obtain ⟨h2a, h2b⟩ := h2 e' (by omega) hea'
            have heof : (eOfG.set ka e).getD (gOfE.getD e'.val 0) 0 =
                eOfG.getD (gOfE.getD e'.val 0) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            rw [hgof, heof]
            exact ⟨by omega, h2b⟩
      · rw [if_neg hea1]
        refine ih (e + 1) ka gOfE eOfG (by omega) (by omega) hg heg
          (fun b hb => let ⟨a, b', c⟩ := h1 b hb; ⟨by omega, b', c⟩)
          (fun e' he' hea' => by
            by_cases hee : e'.val = e
            · rw [hee] at hea'; exact absurd hea' hea1
            · exact h2 e' (by omega) hea')
  have hgrp := hgrp_inv d.m 0 0 (List.replicate d.m 0) (List.replicate d.m 0)
    (by omega) (Nat.zero_le _) (by simp) (by simp) (fun _ h => by omega) (fun _ h => by omega)
  -- Kept-edge compaction pass: first show number of nonzero entries in `sf` equals `M_keep`
  have hnz_count :
      (Finset.univ.filter fun idx : Fin (d.k * d.m) => 0 < stFin.2.2.1.getD idx.val 0).card =
        stFin.1.2.2.2.1 := by
    rw [← hsum_mk]
    by_cases hm0 : d.m = 0
    · have hsf_empty : (Finset.univ.filter fun idx : Fin (d.k * d.m) =>
          0 < stFin.2.2.1.getD idx.val 0) = ∅ := by
        ext idx
        have hlt := idx.isLt
        have h0 : d.k * d.m = 0 := by rw [hm0, Nat.mul_zero]
        omega
      rw [hsf_empty, Finset.card_empty]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have := (hkepts_v a (Finset.mem_range.mp ha)).2
      omega
    · have hm1 : 1 ≤ d.m := by omega
      -- Partition nonzero indices by commodity `i`
      have hpart : (Finset.univ.filter fun idx : Fin (d.k * d.m) =>
          0 < stFin.2.2.1.getD idx.val 0).card =
          ∑ i : Fin d.k, (Finset.univ.filter fun e : Fin d.m =>
            0 < stFin.2.2.1.getD (i.val * d.m + e.val) 0).card := by
        have h1 : (Finset.univ.filter fun idx : Fin (d.k * d.m) =>
            0 < stFin.2.2.1.getD idx.val 0).card =
            (Finset.univ.filter fun p : Fin d.k × Fin d.m =>
              0 < stFin.2.2.1.getD (p.1.val * d.m + p.2.val) 0).card := by
          refine Finset.card_bij (fun idx _ => (⟨idx.val / d.m,
              Nat.div_lt_of_lt_mul (Nat.mul_comm d.k d.m ▸ idx.isLt)⟩,
            ⟨idx.val % d.m, Nat.mod_lt _ hm1⟩)) ?_ ?_ ?_
          · intro idx hidx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            have heq : idx.val / d.m * d.m + idx.val % d.m = idx.val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
            rwa [heq]
          · intro a _ b _ heq
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            have h1v := congrArg Fin.val h1
            have h2v := congrArg Fin.val h2
            dsimp only at h1v h2v
            apply Fin.ext
            have ha := Nat.div_add_mod a.val d.m
            have hb := Nat.div_add_mod b.val d.m
            rw [← ha, ← hb, h1v, h2v]
          · intro ⟨i, e⟩ hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hflat : i.val * d.m + e.val < d.k * d.m := by
              have h1 : (i.val + 1) * d.m ≤ d.k * d.m := Nat.mul_le_mul_right _ i.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega
            refine ⟨⟨i.val * d.m + e.val, hflat⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
            · ext
              · dsimp only
                rw [Nat.mul_comm i.val d.m, Nat.mul_add_div hm1, Nat.div_eq_of_lt e.isLt, Nat.add_zero]
              · dsimp only
                rw [Nat.mul_comm i.val d.m, Nat.mul_add_mod, Nat.mod_eq_of_lt e.isLt]
        rw [h1]
        have h2 : (Finset.univ.filter fun p : Fin d.k × Fin d.m =>
            0 < stFin.2.2.1.getD (p.1.val * d.m + p.2.val) 0) =
            Finset.univ.biUnion fun i : Fin d.k =>
              (Finset.univ.filter fun e : Fin d.m =>
                0 < stFin.2.2.1.getD (i.val * d.m + e.val) 0).image (fun e => (i, e)) := by
          ext ⟨i, e⟩; simp
        rw [h2, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        · intro i1 _ i2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, hEq⟩ := hp2
          exact hne (Prod.mk.inj hEq).1.symm
      rw [hpart]
      -- Sum over active commodities via bijection `a ∈ range aCnt ↦ ids[a] ∈ active`
      let actSet : Finset (Fin d.k) := Finset.univ.filter fun i : Fin d.k =>
        ∃ a < stFin.1.2.2.1, stFin.2.2.2.2.1.getD a 0 = i.val
      have hsub_sum : ∑ i : Fin d.k, (Finset.univ.filter fun e : Fin d.m =>
            0 < stFin.2.2.1.getD (i.val * d.m + e.val) 0).card =
          ∑ i ∈ actSet, (Finset.univ.filter fun e : Fin d.m =>
            0 < stFin.2.2.1.getD (i.val * d.m + e.val) 0).card := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ hpos
        apply hnot
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hcomm i).mpr ⟨e, hpos⟩⟩
      rw [hsub_sum]
      symm
      refine Finset.sum_bij (fun a ha => ⟨stFin.2.2.2.2.1.getD a 0, hids_lt a (Finset.mem_range.mp ha)⟩)
        ?_ ?_ ?_ ?_
      · intro a ha
        simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, Finset.mem_range.mp ha, rfl⟩
      · intro a1 ha1 a2 ha2 heq
        have h1 := Finset.mem_range.mp ha1
        have h2 := Finset.mem_range.mp ha2
        have hv_eq := congrArg Fin.val heq
        dsimp only at hv_eq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hids_str a1 a2 hlt h2; omega
        · have := hids_str a2 a1 hgt h1; omega
      · intro i hi
        simp only [actSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨a, ha, hida⟩ := hi
        exact ⟨a, Finset.mem_range.mpr ha, Fin.ext hida⟩
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcard⟩ := hact a ha' (hids_lt a ha')
        exact hcard
  -- Kept-edge compaction pass invariant
  have hkoi_inv : ∀ (rem idx cnt : ℕ) (koi : List ℕ),
      idx + rem = d.k * d.m →
      cnt = (Finset.univ.filter fun j : Fin (d.k * d.m) =>
        j.val < idx ∧ 0 < stFin.2.2.1.getD j.val 0).card →
      koi.length = stFin.1.2.2.2.1 →
      (∀ t < cnt, koi.getD t 0 < idx ∧ 0 < stFin.2.2.1.getD (koi.getD t 0) 0) →
      (∀ t₁ t₂, t₁ < t₂ → t₂ < cnt → koi.getD t₁ 0 < koi.getD t₂ 0) →
      (∀ j : Fin (d.k * d.m), j.val < idx → 0 < stFin.2.2.1.getD j.val 0 →
        ∃ t < cnt, koi.getD t 0 = j.val) →
      let fin := Countdown.run keptCompFlag keptCompStep rem ((rem, idx, cnt), stFin.2.2.1, koi)
      fin.2.2.length = stFin.1.2.2.2.1 ∧
      (∀ t < stFin.1.2.2.2.1, fin.2.2.getD t 0 < d.k * d.m ∧
        0 < stFin.2.2.1.getD (fin.2.2.getD t 0) 0) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < stFin.1.2.2.2.1 → fin.2.2.getD t₁ 0 < fin.2.2.getD t₂ 0) ∧
      (∀ j : Fin (d.k * d.m), 0 < stFin.2.2.1.getD j.val 0 →
        ∃ t < stFin.1.2.2.2.1, fin.2.2.getD t 0 = j.val) := by
    intro rem
    induction rem with
    | zero =>
      intro idx cnt koi hsum hcnt hlen h1 h2 h3
      have hidx : idx = d.k * d.m := by omega
      subst hidx
      have hcnt_eq : cnt = stFin.1.2.2.2.1 := by
        rw [hcnt, ← hnz_count]; congr 1; ext j; simp [j.isLt]
      subst hcnt_eq
      exact ⟨hlen, h1, h2, fun j hj => h3 j j.isLt hj⟩
    | succ rem ih =>
      intro idx cnt koi hsum hcnt hlen h1 h2 h3
      simp only [Countdown.run, keptCompFlag, if_true]
      have hidx : idx < d.k * d.m := by omega
      let j0 : Fin (d.k * d.m) := ⟨idx, hidx⟩
      unfold keptCompStep; dsimp only
      by_cases hpos : 0 < stFin.2.2.1.getD idx 0
      · rw [if_neg (by omega)]
        have hcnt_lt : cnt < stFin.1.2.2.2.1 := by
          rw [hcnt, ← hnz_count]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
          · intro hEq
            have hmem : j0 ∈ Finset.univ.filter fun j : Fin (d.k * d.m) =>
                0 < stFin.2.2.1.getD j.val 0 := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, j0]; exact hpos
            rw [← hEq] at hmem; simp [j0] at hmem
        have hset_card : (Finset.univ.filter fun j : Fin (d.k * d.m) =>
              j.val < idx + 1 ∧ 0 < stFin.2.2.1.getD j.val 0).card = cnt + 1 := by
          have hun : (Finset.univ.filter fun j : Fin (d.k * d.m) =>
                j.val < idx + 1 ∧ 0 < stFin.2.2.1.getD j.val 0) =
              insert j0 (Finset.univ.filter fun j : Fin (d.k * d.m) =>
                j.val < idx ∧ 0 < stFin.2.2.1.getD j.val 0) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hp⟩
              by_cases hj : j.val = idx
              · left; exact Fin.ext hj
              · right; exact ⟨by omega, hp⟩
            · rintro (rfl | ⟨hlt, hp⟩)
              · exact ⟨by simp [j0], hpos⟩
              · exact ⟨by omega, hp⟩
          have hnot : j0 ∉ Finset.univ.filter fun j : Fin (d.k * d.m) =>
              j.val < idx ∧ 0 < stFin.2.2.1.getD j.val 0 := by simp [j0]
          rw [hun, Finset.card_insert_of_notMem hnot, hcnt]
        refine ih (idx + 1) (cnt + 1) (koi.set cnt idx) (by omega) hset_card.symm
          (by simp [hlen]) ?_ ?_ ?_
        · intro t ht
          by_cases htc : t = cnt
          · subst htc
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            exact ⟨by omega, hpos⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm htc),
              ← List.getD_eq_getElem?_getD]
            have := h1 t (by omega); exact ⟨by omega, this.2⟩
        · intro t1 t2 ht1 ht2
          by_cases h2c : t2 = cnt
          · subst t2
            have ht1_eq : (koi.set cnt idx).getD t1 0 = koi.getD t1 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            have ht2_eq : (koi.set cnt idx).getD cnt 0 = idx := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            rw [ht1_eq, ht2_eq]
            exact (h1 t1 ht1).1
          · have ht1_eq : (koi.set cnt idx).getD t1 0 = koi.getD t1 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            have ht2_eq : (koi.set cnt idx).getD t2 0 = koi.getD t2 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h2c),
                ← List.getD_eq_getElem?_getD]
            rw [ht1_eq, ht2_eq]
            exact h2 t1 t2 ht1 (by omega)
        · intro j hj hjp
          by_cases hje : j.val = idx
          · refine ⟨cnt, by omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
            exact hje.symm
          · obtain ⟨t, ht, htk⟩ := h3 j (by omega) hjp
            refine ⟨t, by omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
              ← List.getD_eq_getElem?_getD]
            exact htk
      · rw [if_pos (by omega)]
        have hset_card : (Finset.univ.filter fun j : Fin (d.k * d.m) =>
              j.val < idx + 1 ∧ 0 < stFin.2.2.1.getD j.val 0).card = cnt := by
          rw [hcnt]; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hp⟩
            refine ⟨?_, hp⟩
            by_cases hj : j.val = idx
            · rw [hj] at hp; exact absurd hp hpos
            · omega
          · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
        refine ih (idx + 1) cnt koi (by omega) hset_card.symm hlen
          (fun t ht => let ⟨a, b⟩ := h1 t ht; ⟨by omega, b⟩) h2
          (fun j hj hjp => by
            by_cases hje : j.val = idx
            · rw [hje] at hjp; exact absurd hjp hpos
            · exact h3 j (by omega) hjp)
  have hkoi := hkoi_inv (d.k * d.m) 0 0 (List.replicate stFin.1.2.2.2.1 0)
    (by omega) (by simp) (by simp) (fun _ h => by omega) (fun _ _ _ h => by omega)
    (fun _ h => by omega)
  -- Assemble `MultiPrepSpec`
  unfold prepAllComms
  dsimp only [Countdown.output, allCommsRem, grpCompRem, keptCompRem]
  change MultiPrepSpec d _
  have h1 := hhdr.1; have h2 := hhdr.2.1; have h3 := hhdr.2.2.1
  dsimp only [raw] at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  refine
    { aCnt_le := haCnt_le
      mKeep_le := hmKeep_le
      kAct_le := hgrp.1
      ids_len := hids_len
      kepts_len := hkepts_len
      gOfE_len := hgrp.2.1
      eOfG_len := hgrp.2.2.1
      koi_len := hkoi.1
      sf_len := hsf_len
      comm_active := hcomm
      ids_lt := hids_lt
      ids_strict := hids_str
      kepts_pos := hkepts_v
      mKeep_sum := hsum_mk
      inactive_cut := hinact
      active_flow := fun a ha => by
        obtain ⟨R, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hact a ha (hids_lt a ha)
        exact ⟨R, B, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      eOfG_lt := fun b hb => (hgrp.2.2.2.1 b hb).1
      gOfE_inv := fun b hb => (hgrp.2.2.2.1 b hb).2.2
      eOfG_active := fun b hb => by
        obtain ⟨hlt, hea1, _⟩ := hgrp.2.2.2.1 b hb
        have h := hea_v ⟨_, hlt⟩
        rw [hea1] at h
        by_contra hnot
        rw [if_neg hnot] at h; omega
      active_in_grp := fun i e hpos => by
        have hea1 : stFin.2.2.2.1.getD e.val 0 = 1 := by
          rw [hea_v e, if_pos ⟨i, hpos⟩]
        exact hgrp.2.2.2.2 e hea1
      koi_lt := fun t ht => (hkoi.2.1 t ht).1
      koi_pos := fun t ht => (hkoi.2.1 t ht).2
      koi_strict := hkoi.2.2.1
      koi_surj := fun i e hpos => by
        have hflat : i.val * d.m + e.val < d.k * d.m := by
          have h1 : (i.val + 1) * d.m ≤ d.k * d.m := Nat.mul_le_mul_right _ i.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact hkoi.2.2.2 ⟨i.val * d.m + e.val, hflat⟩ hpos }

end BlockFlow.Word.Applications.Multi
